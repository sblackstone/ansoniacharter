import AnsoniaCharter.Budget

/-!
# Individual officers
(Secs. 19, 21, 23–25, 29, 30, 34–36, 49, 61, 75)

The collector of taxes, the town and city clerk, the treasurer, the finance
department, the constables, the city engineer, the superintendent of public
works, the director of health and the corporation counsel.
-/

namespace Ansonia

/-! ## The collector of taxes (Secs. 19, 21, 23, 24)

> **Sec. 19.** The term of office of the collector of taxes shall be for two
> years from the first day of March.  The tax collector shall, annually, on or
> before the fifth day of February, render to the Board of Aldermen a statement
> in writing, showing the amount of taxes that are uncollected, and the names
> of the persons from whom the same are due ...  It shall thereupon be the duty
> of the Board of Aldermen at its regular meeting in the month of February, or
> at a special meeting called for that purpose, to investigate the matter
> within fifteen days after the time such statement is filed with the city
> clerk ...; and said Board of Aldermen shall, at the succeeding meeting of
> said board, abate all such unpaid taxes as they find for any cause should be
> abated, and the tax collector shall, within ten days thereafter, pay into the
> city treasury the amount of the unpaid taxes which are not so abated or
> continued by lien by direction of the Board of Aldermen; and the tax
> collector shall thereupon become personally liable for the amount of all
> unpaid or unsecured taxes, and it shall be the duty of the Mayor to institute
> suit against him and his bondsman for the collection of said unpaid taxes.
> A demand for taxes or assessments due, sent by mail, postage paid, directed
> to a taxpayer at his last known place of residence, and deposited in the post
> office at Ansonia, shall constitute a legal demand ...
-/

namespace Collector

/-- The collector's term runs "for two years from the first day of March". -/
def termStart (y : Nat) : Date := onDate y 3 1

/-- The annual statement of uncollected taxes is due "on or before the fifth
day of February". -/
def statementDue (y : Nat) : Date := onDate y 2 5

/-- The aldermen investigate "within fifteen days after ... such statement is filed". -/
def investigationDays : Nat := 15

/-- The collector pays over "within ten days" after the abatement meeting. -/
def paymentDays : Nat := 10

/-- One year's reckoning of uncollected taxes. -/
structure Reckoning where
  /-- Taxes shown as uncollected in the February statement. -/
  uncollected : Dollars
  /-- Abated by the Board of Aldermen. -/
  abated : Dollars
  /-- Continued by lien by direction of the Board of Aldermen. -/
  continuedByLien : Dollars
  /-- Paid into the city treasury by the collector within the ten days. -/
  paidIn : Dollars
  deriving DecidableEq, Repr

/-- What the collector must pay into the treasury: the uncollected taxes
"which are not so abated or continued by lien". -/
def Reckoning.dueFromCollector (r : Reckoning) : Dollars :=
  r.uncollected - r.abated - r.continuedByLien

/-- What the collector is personally liable for, and the Mayor must sue for. -/
def Reckoning.personalLiability (r : Reckoning) : Dollars := r.dueFromCollector - r.paidIn

/-- The Mayor's duty to sue arises exactly when something remains unpaid. -/
def Reckoning.MayorMustSue (r : Reckoning) : Prop := 0 < r.personalLiability

/-- The requirements for a mailed demand to be a "legal demand". -/
structure MailedDemand where
  postagePaid : Bool
  toLastKnownResidence : Bool
  depositedAtAnsoniaPostOffice : Bool
  deriving DecidableEq, Repr

def MailedDemand.IsLegalDemand (d : MailedDemand) : Prop :=
  d.postagePaid = true ∧ d.toLastKnownResidence = true ∧ d.depositedAtAnsoniaPostOffice = true

/-- The collector is never liable for more than was uncollected. -/
theorem liability_le_uncollected (r : Reckoning) : r.personalLiability ≤ r.uncollected := by
  unfold Reckoning.personalLiability Reckoning.dueFromCollector; omega

/-- If the aldermen abate or lien everything, the collector owes nothing. -/
theorem nothing_due_if_all_abated_or_liened (r : Reckoning)
    (h : r.uncollected ≤ r.abated + r.continuedByLien) : ¬ r.MayorMustSue := by
  unfold Reckoning.MayorMustSue Reckoning.personalLiability Reckoning.dueFromCollector; omega

/-- Paying what is due discharges the liability. -/
theorem paying_in_full_discharges (r : Reckoning) (h : r.dueFromCollector ≤ r.paidIn) :
    r.personalLiability = 0 := by
  unfold Reckoning.personalLiability; omega

/-- **The timetable is self-consistent.**  A statement filed on the last lawful
day (5 February) must be investigated by 20 February — still within "the month
of February" in every year, leap or not. -/
theorem investigation_falls_in_february (y : Nat) :
    (statementDue y).day + investigationDays ≤ febLength y := by
  have := febLength_cases y
  simp [statementDue, onDate, investigationDays]; omega

/-- The annual statement is due 24 or 25 days before a new collector's term
would begin on 1 March. -/
theorem statement_before_term_start (y : Nat) :
    (statementDue y).daysUntil (termStart y) = febLength y - 4 := by
  have := febLength_cases y
  simp [statementDue, termStart, onDate, Date.daysUntil, Date.rataDie, Date.dayOfYear,
    daysBeforeMonth]
  omega

/-! > **Sec. 21.** The collector shall report monthly to the Board of Aldermen
> the amount of taxes and assessments collected by him during the preceding
> month, together with the amount paid to the treasurer. -/

/-- A monthly report. -/
structure MonthlyReport where
  collected : Dollars
  paidToTreasurer : Dollars
  deriving DecidableEq, Repr

/-- Collections not yet turned over to the treasurer, as disclosed by a report. -/
def MonthlyReport.retained (r : MonthlyReport) : Dollars := r.collected - r.paidToTreasurer

/-! > **Sec. 23.** All amounts due to said city as special benefits may be
> collected by warrant under the hand of the Mayor of the city, directed to the
> collector thereof ...  Every such amount shall be a lien upon the property in
> reference to which it was made ...
>
> **Sec. 24.** Upon the expiration of the term of office of the collector he
> shall deliver to his immediate successor in office the rate bills not fully
> collected ... and thereupon it shall be the duty of the Mayor to issue to
> said successor warrants for the collection by him of said taxes and
> assessments; and it shall thereupon become the duty of such successor to
> collect the same, and his predecessor in office shall be relieved of any
> liability therefor. -/

/-- Who answers for the uncollected rate bills. -/
inductive Responsible
  | outgoingCollector
  | successor
  deriving DecidableEq, Repr

/-- Sec. 24: liability passes with the books. -/
def responsibleForRateBills (deliveredToSuccessor : Bool) : Responsible :=
  if deliveredToSuccessor then .successor else .outgoingCollector

/-- A collector who does not hand over the rate bills is not relieved. -/
theorem no_relief_without_delivery : responsibleForRateBills false = .outgoingCollector := rfl

end Collector

/-! ## The town and city clerk (Sec. 25)

> The town clerk shall have and perform all the powers and duties required by
> the statute laws of town clerks in this state, and may appoint an assistant
> as provided for by statute law.  He shall also be the city clerk of said
> city, and also be clerk of the Board of Aldermen, and shall make and keep
> true records of all the votes and proceedings of said city and of said board.
> ...  He shall also issue over his signature such licenses and permits as may
> be granted by said board ... shall collect the money therefor, and shall pay
> over the moneys received to the treasurer of said city within the first three
> days of each month.  He shall record all amendments to this Charter and
> ordinances passed by the Board of Aldermen, in a book kept for that purpose.
-/

namespace Clerk

/-- The clerkships one person holds. -/
inductive Role
  | townClerk
  | cityClerk
  | clerkOfBoardOfAldermen
  /-- Sec. 41. -/
  | clerkOfBoardOfApportionmentAndTaxation
  deriving DecidableEq, Repr

/-- All four clerkships are united in the one elected town and city clerk. -/
def holder : Role → Office := fun _ => .townAndCityClerk

/-- Licence and permit moneys go to the treasurer "within the first three days
of each month". -/
def RemittanceTimely (dayOfMonth : Nat) : Prop := 1 ≤ dayOfMonth ∧ dayOfMonth ≤ 3

/-- The records the clerk must keep. -/
inductive Record
  | votesAndProceedings
  | certificateOfPublicationOfOrdinances
  | ownServiceOfNotices
  | noticesRequiredByCharter
  | licensesAndPermits
  | charterAmendmentsAndOrdinances
  deriving DecidableEq, Repr

theorem one_clerk_for_everything (r₁ r₂ : Role) : holder r₁ = holder r₂ := rfl

end Clerk

/-! ## The treasurer (Sec. 29)

> The treasurer of said city shall have the same relative powers and perform
> the same relative duties in said city as town treasurers have and perform in
> their respective towns.  He shall, at the end of each fiscal year, report to
> the Board of Aldermen a detailed statement of the receipts of money into the
> treasury and expenditures therefrom ...  He shall, in a book kept for that
> purpose, enter the date, amount and time payable of all moneys borrowed by
> said city upon note or otherwise, together with the name of the payee ...  He
> shall pay orders drawn upon him by the proper authority, and shall comply
> with all ordinances and orders of the Board of Aldermen concerning his office.
-/

namespace Treasurer

/-- An entry in the book of moneys borrowed. -/
structure LoanEntry where
  date : Date
  amount : Dollars
  payable : Date
  payee : String
  repaid : Bool := false
  deriving Repr

/-- Outstanding borrowings according to the loan book. -/
def outstanding (book : List LoanEntry) : Dollars :=
  ((book.filter (fun e => !e.repaid)).map (·.amount)).sum

/-- An empty loan book shows nothing outstanding. -/
example : outstanding [] = 0 := rfl

end Treasurer

/-! ## The finance department (Sec. 30)

> There shall be in said city a department of fiscal affairs ...  The Mayor
> shall appoint a comptroller with the consent of the Board of Aldermen whom
> shall be chosen exclusively on the basis of his executive and administrative
> qualifications, education, training and experience.
>
> The comptroller shall be the chief fiscal officer of the city ...
>
> Financial reports will be prepared monthly and for each fiscal year for the
> Mayor, Board of Aldermen, Board of Apportionment and Taxation and all city
> departments including the board of education. ...
>
> The department of fiscal affairs will include a collector of revenues and
> assessor who will report directly to the comptroller.
>
> No transaction which is a single unit will be divided for the purpose of
> evading the intent of this section.
>
> The Mayor shall appoint with the approval of the Board of Aldermen, an
> assessor who shall be qualified by training and experience and who shall
> serve on a full-time basis. ...
-/

namespace Finance

/-- The responsibilities of the department of fiscal affairs. -/
inductive Responsibility
  | accountsAndFinancialRecords
  | assessmentAndCollection
  | custodyAndDisbursement
  | controlOverExpendituresAndPurchases
  | delegatedByAldermen
  deriving DecidableEq, Repr

/-- Who receives the comptroller's monthly and annual financial reports. -/
inductive ReportRecipient
  | mayor
  | boardOfAldermen
  | boardOfApportionmentAndTaxation
  | cityDepartment
  | boardOfEducation
  deriving DecidableEq, Repr

/-- Who reports to whom within the department. -/
def reportsTo : Office → Option Office
  | .collectorOfTaxes => some .comptroller
  | .assessor => some .comptroller
  | _ => none

/-- The comptroller's own duties. -/
inductive ComptrollerDuty
  | superviseDepartment
  | prescribeGASBAccounting
  | prepareOperatingAndCapitalBudgets
  | financialReports
  | internalAuditOfInvoices
  | investCityFunds
  | recordsOfFixedAssets
  | reviewInsuranceCoverage
  deriving DecidableEq, Repr

/-- "No transaction which is a single unit will be divided for the purpose of
evading the intent of this section": a transaction is measured by the sum of
its parts. -/
def transactionAmount (parts : List Dollars) : Dollars := parts.sum

/-- Both the collector and the assessor answer to the comptroller. -/
theorem collector_and_assessor_report_to_comptroller :
    reportsTo .collectorOfTaxes = some .comptroller ∧ reportsTo .assessor = some .comptroller :=
  ⟨rfl, rfl⟩

end Finance

/-! ## Constables (Secs. 34, 35) and the city engineer (Sec. 36)

> **Sec. 34.** The constables of said city shall, within the limits of the City
> of Ansonia, have the same power and authority, both criminal and civil, and
> be subject to the same liabilities and penalties as marshals of counties.
>
> **Sec. 35.** Said constables shall serve notices of orders of the Board of
> Aldermen when directed by the Mayor or clerk.
>
> **Sec. 36.** The city engineer shall make all surveys, maps, plans, drawings,
> specifications, and estimates relating to public work.  He shall superintend
> the construction and repair of sewers, bridges, and new pavements, and do any
> other engineering work which the Board of Aldermen or board of public works
> may require ...  He may or may not be a resident of said city.
-/

namespace Constable

/-- A constable's authority is confined to the city. -/
def HasAuthority (withinCityLimits : Bool) : Prop := withinCityLimits = true

/-- Who may direct a constable to serve a notice of an order of the aldermen. -/
def MayDirectService : Office → Prop
  | .mayor | .townAndCityClerk => True
  | _ => False

end Constable

namespace Engineer

/-- Who may require engineering work of the city engineer. -/
inductive Requester
  | boardOfAldermen
  | boardOfPublicWorks
  deriving DecidableEq, Repr

/-- Sec. 36 is the Charter's express exception to Sec. 145's residency rule. -/
theorem need_not_reside : ¬ Office.cityEngineer.MustBeResidentElector := by decide

end Engineer

/-! ## The superintendent of public works (Sec. 49)

> The superintendent of public works shall be hired by the Mayor and shall
> perform his duties under the direction of the Mayor and he may be removed at
> any time by said Mayor for just cause, and the Mayor shall be the sole judge
> as to such cause and the expediency of such removal.  The superintendent of
> public works shall be required to have the following qualifications: A
> four-year degree from a recognized college or university [in] civil
> engineering or a closely related field plus five (5) years of progressively
> responsible public works administration experience including at least three
> (3) years in supervisor capacity, or, a high school diploma or the equivalent
> plus ten (10) years of progressively responsible public works administration
> experience including at least five (5) years in a supervisory capacity, or,
> any combination of experience and training which provides a demonstrated
> potential for performing the duties of the class.
>
> He shall receive such compensation as may be fixed by said board, subject to
> the approval of the board of the aldermen, and he may be a resident of the
> city. ...
-/

namespace Superintendent

/-- A candidate's credentials. -/
structure Candidate where
  /-- Four-year degree in civil engineering or a closely related field. -/
  engineeringDegree : Bool
  /-- High school diploma or the equivalent. -/
  highSchoolDiploma : Bool
  /-- Years of progressively responsible public works administration. -/
  adminYears : Nat
  /-- Of those, years in a supervisory capacity. -/
  supervisoryYears : Nat
  /-- "any combination of experience and training which provides a
  demonstrated potential for performing the duties of the class". -/
  demonstratedPotential : Bool
  deriving DecidableEq, Repr

/-- The degree route. -/
def Candidate.ByDegree (c : Candidate) : Prop :=
  c.engineeringDegree = true ∧ 5 ≤ c.adminYears ∧ 3 ≤ c.supervisoryYears

/-- The experience route. -/
def Candidate.ByExperience (c : Candidate) : Prop :=
  c.highSchoolDiploma = true ∧ 10 ≤ c.adminYears ∧ 5 ≤ c.supervisoryYears

/-- Sec. 49's qualification test. -/
def Candidate.Qualified (c : Candidate) : Prop :=
  c.ByDegree ∨ c.ByExperience ∨ c.demonstratedPotential = true

instance (c : Candidate) : Decidable c.Qualified := by
  unfold Candidate.Qualified Candidate.ByDegree Candidate.ByExperience; infer_instance

/-- **The third route swallows the other two.**  A candidate found to have
"demonstrated potential" qualifies with no degree, no diploma and no
experience at all; the first two routes are safe harbours, not requirements. -/
theorem potential_alone_suffices :
    Candidate.Qualified { engineeringDegree := false, highSchoolDiploma := false,
                          adminYears := 0, supervisoryYears := 0,
                          demonstratedPotential := true } := by decide

/-- Absent that finding, the two objective routes are all there is. -/
theorem without_potential (c : Candidate) (h : c.demonstratedPotential = false) :
    c.Qualified ↔ c.ByDegree ∨ c.ByExperience := by
  unfold Candidate.Qualified; simp [h]

/-- Neither objective route is redundant: each admits someone the other
excludes. -/
theorem routes_independent :
    (∃ c : Candidate, c.ByDegree ∧ ¬ c.ByExperience) ∧
    (∃ c : Candidate, c.ByExperience ∧ ¬ c.ByDegree) :=
  ⟨⟨{ engineeringDegree := true, highSchoolDiploma := true, adminYears := 5,
       supervisoryYears := 3, demonstratedPotential := false },
     by simp [Candidate.ByDegree], by simp [Candidate.ByExperience]⟩,
   ⟨{ engineeringDegree := false, highSchoolDiploma := true, adminYears := 10,
       supervisoryYears := 5, demonstratedPotential := false },
     by simp [Candidate.ByExperience], by simp [Candidate.ByDegree]⟩⟩

/-- The Mayor may remove the superintendent "for just cause, and the Mayor
shall be the sole judge as to such cause": removal turns on the Mayor's own
finding and nothing else. -/
def MayRemove (mayorFindsJustCause : Bool) : Prop := mayorFindsJustCause = true

end Superintendent

/-! ## The director of health (Sec. 61)

> The director of health shall exercise within the city all the authority and
> shall be subject to all the duties conferred upon and required of town health
> officers or boards of health.  Pursuant to the General Statutes, the city may
> enter into a health district which shall act as the city's department of
> health, and its director shall act as the city's director of health.
-/

namespace Health

/-- Who acts as the city's director of health. -/
inductive DirectorSource
  | cityAppointee
  | healthDistrictDirector
  deriving DecidableEq, Repr

def director (cityHasJoinedHealthDistrict : Bool) : DirectorSource :=
  if cityHasJoinedHealthDistrict then .healthDistrictDirector else .cityAppointee

end Health

/-! ## The corporation counsel (Sec. 75)

> (a) There shall be in said city a corporation counsel who shall be nominated
> by the Mayor and confirmed by the Board of Aldermen, as provided for in
> section 9 of this Charter.  He shall be at the time of his election a
> resident elector of said city and an attorney and counselor-at-law of this
> state.  He shall hold no other office in the city government during his term.
> He shall be the legal adviser of the city and its departments ... and to give
> his written opinion upon any legal question which may be submitted to him by
> the Mayor or by the Board of Aldermen, or by any department, or by any public
> official with the written consent of the Mayor. ...  He shall annually, on or
> before the tenth day of October, make a written report to the Mayor of his
> doings for the year ended on the thirtieth of September next preceding ...
>
> (b) In addition to said corporation counsel there may be one or more
> assistants to the corporation counsel as the Mayor shall from time to time
> determine necessary each of whom shall have all of the qualifications of the
> corporation counsel ...
-/

namespace Counsel

/-- Qualifications of the corporation counsel (and of each assistant). -/
def Qualified (p : Person) (holdsOtherCityOffice : Bool) : Prop :=
  p.ResidentElector ∧ p.attorney = true ∧ holdsOtherCityOffice = false

/-- Who is asking for a written opinion. -/
inductive Requester
  | mayor
  | boardOfAldermen
  | department
  | otherPublicOfficial (mayorConsentsInWriting : Bool)
  deriving DecidableEq, Repr

/-- The counsel must give a written opinion. -/
def MustGiveOpinion : Requester → Prop
  | .otherPublicOfficial consent => consent = true
  | _ => True

/-- The reporting year ends 30 September. -/
def reportingYearEnd (y : Nat) : Date := onDate y 9 30

/-- The annual report is due "on or before the tenth day of October". -/
def reportDue (y : Nat) : Date := onDate y 10 10

/-- The counsel has ten days after the reporting year closes... -/
theorem ten_days_to_report (y : Nat) : (reportingYearEnd y).daysUntil (reportDue y) = 10 := by
  simp [reportingYearEnd, reportDue, onDate, Date.daysUntil, Date.rataDie, Date.dayOfYear,
    daysBeforeMonth]
  omega

/-- ...and his report is due fifteen days before the general deadline for
officers' annual reports (25 October, Sec. 8(9)), so the special deadline and
the general one do not conflict. -/
theorem report_before_general_deadline (y : Nat) :
    (reportDue y).daysUntil (Mayor.officersReportsDue y) = 15 := by
  simp [reportDue, Mayor.officersReportsDue, onDate, Date.daysUntil, Date.rataDie,
    Date.dayOfYear, daysBeforeMonth]
  omega

/-- An ordinary public official cannot obtain an opinion over the Mayor's objection. -/
theorem official_needs_mayor : ¬ MustGiveOpinion (.otherPublicOfficial false) := by
  simp [MustGiveOpinion]

/-- A non-resident lawyer cannot be corporation counsel: Sec. 75 restates the
residency rule of Sec. 145 rather than relaxing it. -/
theorem counsel_must_reside (p : Person) (b : Bool) (h : Qualified p b) :
    Office.corporationCounsel.ResidencySatisfied p := fun _ => h.1

end Counsel

end Ansonia

namespace Ansonia.Collector

/-! ### Sec. 23 in detail -/

/-- Sec. 23: special benefits are collected "by warrant under the hand of the
Mayor of the city, directed to the collector". -/
def specialBenefitWarrantIssuer : Office := .mayor

def specialBenefitWarrantAddressee : Office := .collectorOfTaxes

/-- The kinds of lien the collector enforces. -/
inductive LienKind
  | tax
  | specialBenefit
  deriving DecidableEq, Repr

/-- How a lien is enforced.  Sec. 23: a special-benefit lien "shall have the
same validity and effect, and be enforced in the same way as the tax liens". -/
def enforcedLike : LienKind → LienKind := fun _ => .tax

theorem special_benefits_enforced_like_taxes :
    enforcedLike .specialBenefit = enforcedLike .tax := rfl

end Ansonia.Collector
