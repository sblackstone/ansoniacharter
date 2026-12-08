import AnsoniaCharter.Officers

/-!
# The standing boards
(Secs. 44–47 public works; 51–59 education; 67–72 police; 73 assessment
appeals; 78–83 library)
-/

namespace Ansonia

/-! ## The board of public works (Secs. 44–47)

> **Sec. 44.** There shall be a board of public works in said city, consisting
> of four persons nominated by the Mayor and confirmed by the Board of
> Aldermen, as provided for in section nine of this Act.  Said board shall, at
> its first meeting, and annually thereafter, elect a president from its own
> members, who shall preside at all meetings of said board.  It shall also
> elect a clerk, who may or may not be a member of said board ...  Said board
> of public works shall execute and perform any and all reasonable orders and
> directions given to it by the Board of Aldermen.
>
> **Sec. 45.** Said board of public works shall hold meetings at least once a
> month, and as much oftener as the public interest may demand.  Three members,
> exclusive of the Mayor, shall constitute a quorum, and the concurrence of
> three members shall be necessary for the transaction of business.
-/

namespace PublicWorks

def size : Nat := 4
def quorum : Nat := 3
def concurrence : Nat := 3

/-- Sec. 45: the board transacts business.  The tally counts the four
appointed members only ("exclusive of the Mayor"). -/
def Transacts (t : Tally) : Prop :=
  t.present ≤ size ∧ quorum ≤ t.present ∧ concurrence ≤ t.yeas

instance (t : Tally) : Decidable (Transacts t) := by unfold Transacts; infer_instance

/-- Sec. 44 agrees with Sec. 9 on the size of the board. -/
theorem size_agrees_with_sec9 : size = Sec9.publicWorks.size := rfl

/-- Three of four is more than a bare majority: one dissent is tolerated, two
are fatal. -/
theorem two_nays_block (t : Tally) (h : 2 ≤ t.nays + t.abstaining) : ¬ Transacts t := by
  rintro ⟨hp, _, hc⟩
  unfold size at hp; unfold concurrence at hc; unfold Tally.present at hp; omega

/-- With one member absent, the three present must be unanimous. -/
theorem three_present_must_be_unanimous (t : Tally) (h : Transacts t) (hp : t.present = 3) :
    t.Unanimous := by
  obtain ⟨_, _, hc⟩ := h
  unfold concurrence at hc; unfold Tally.Unanimous; unfold Tally.present at *; omega

/-- **Neither party can act alone.**  Sec. 9 divides the four seats "as nearly
as possible equally" between the two leading parties — two each — and Sec. 45
requires three concurring votes.  Every action therefore needs a vote from
across the aisle. -/
theorem no_party_acts_alone {c : Composition} (h : BipartisanSplit size c) :
    c.partyA < concurrence ∧ c.partyB < concurrence := by
  have := bipartisan_even (k := 2) h
  unfold concurrence; omega

/-- Two members staying away deny a quorum. -/
theorem two_absentees_block (t : Tally) (h : t.present ≤ size - 2) : ¬ Transacts t := by
  rintro ⟨_, hq, _⟩
  unfold size at h; unfold quorum at hq; omega

/-! > **Sec. 46.** Said board of public works is hereby authorized and
> empowered, and it is hereby made its duty, subject to the provisions of this
> Act, and saving to the Board of Aldermen such powers as are given to it in
> this Act, to make such rules and regulations as shall be deemed necessary
> ...; to audit and adjust all bills incurred by it and to certify monthly the
> same to the city clerk; to have the care, management, and control of all
> streets, alleys, sidewalks, avenues, bridges, public grounds and parks ...
>
> **Sec. 47.** Said board of public works shall purchase any and all tools and
> implements and supplies that may be necessary to carry out the provisions of
> this Act.  It shall transmit monthly to the city clerk a detailed statement
> of all moneys expended by its direction during the preceding month. -/

/-- The powers and duties of Sec. 46. -/
inductive Duty
  | rulesForItsEmployees
  | auditAndCertifyBillsMonthly
  | careOfStreetsBridgesAndParks
  | sewersDrainsAndCatchBasins
  | publicBuildings
  | surveysMapsAndPlans
  | railwayTracksInStreets
  | pipesAndConduitsInStreets
  | necessaryAndConvenient
  /-- Sec. 47. -/
  | purchaseToolsAndSupplies
  /-- Sec. 47. -/
  | monthlyStatementOfExpenditures
  deriving DecidableEq, Repr

/-- The board's care of the streets is "saving to the Board of Aldermen such
powers as are given to it": laying out, altering and discontinuing streets
stays with the aldermen (Sec. 11.J). -/
theorem cannot_lay_out_streets : ¬ Aldermen.MayLayOutStreets .boardOfPublicWorks := by
  simp [Aldermen.MayLayOutStreets]

end PublicWorks

/-! ## The board of education (Secs. 51, 54, 55, 57–59)

> **Sec. 51.** There shall be in said city a Board of Education which shall
> have the care, management and control of all the schools located in said town
> and shall have the powers conferred and the duties imposed on Boards of
> Education by the General Statutes.
>
> **Sec. 54.** Said board shall hold regular meetings every month, and such
> special meetings from time to time as it may appoint or the Mayor may call.
>
> **Sec. 55.** Said board shall, at its first meeting after its appointment and
> annually thereafter, elect from its number a president ...  It shall also
> appoint from its number a clerk ...  Said board shall elect one or more
> suitable persons truant officers ...
>
> **Sec. 57.** Said board of education shall have the entire charge and
> direction of all the public schools in said city and of the expenditure of
> all moneys appropriated for the support of the same ...
>
> **Sec. 58.** Said board of education shall, during the month of September in
> each year, submit to the Board of Aldermen of said city a detailed estimate
> of the expenses for the support of said schools during the ensuing year for
> which appropriation shall be made, specifying so far as possible the items of
> such expense.
>
> **Sec. 59.** Said board of education shall, annually, at the end of each
> fiscal year, transmit to the Mayor a full report of its proceedings during
> said year, together with a statement showing the total amount of money
> received and expended for the support of said schools.
-/

namespace Education

/-- Who may call a special meeting of the board of education. -/
inductive Convener
  | theBoardItself
  | mayor
  deriving DecidableEq, Repr

/-- Sec. 55: at least one truant officer. -/
def TruantOfficersOK (n : Nat) : Prop := 1 ≤ n

/-- Sec. 58: the estimate is submitted "during the month of September". -/
def EstimateTimely (y : Nat) (d : Date) : Prop := d.year = y ∧ d.month = 9 ∧ 1 ≤ d.day ∧ d.day ≤ 30

/-- Sec. 57: the board, not the city, directs school spending — which is why
the Mayor's role as bargaining agent (Sec. 8(19)) excepts the Board of
Education and the reserve fund (Sec. 133F) may not be used for it. -/
def controlsSchoolSpending : Bool := true

/-- **Sec. 58 is out of step with Sec. 43.**  A September estimate arrives
after that year's budget had to be adopted (30 April) and after the fiscal
year it would have funded has begun (1 July). -/
theorem september_estimate_misses_this_years_budget (y : Nat) (d : Date)
    (h : EstimateTimely y d) :
    Budget.adoptionDeadline y < d ∧ Aldermen.fiscalYearStart y < d := by
  obtain ⟨hy, hm, hd1, hd2⟩ := h
  have hf := febLength_cases y
  constructor <;>
  · apply Date.lt_of_same_year
    · simp [Budget.adoptionDeadline, Aldermen.fiscalYearStart, onDate, hy]
    · simp [Budget.adoptionDeadline, Aldermen.fiscalYearStart, onDate, Date.dayOfYear, hy, hm,
        daysBeforeMonth]
      omega

/-- The only budget it can inform is the next one, and the Mayor's proposal
for that one is not due for at least another 131 days. -/
theorem september_estimate_long_before_next_budget {y : Nat} (hy : 1 ≤ y) :
    131 ≤ (onDate y 9 30).daysUntil (Budget.mayorDeadline (y + 1)) := by
  have hd := nthWeekday_day_range (y + 1) 2 Weekday.monday (n := 2) (by decide)
  have h2 : daysBeforeMonth (y + 1) 2 = 31 := rfl
  have h9 : daysBeforeMonth y 9 = 215 + febLength y := rfl
  simp only [Budget.mayorDeadline, Date.daysUntil, Date.rataDie, Date.dayOfYear, onDate,
    nthWeekday_year, nthWeekday_month, daysBeforeYear_succ hy, h2, h9]
  omega

end Education

/-! ## The police department (Secs. 67, 69, 70, 72)

> **Sec. 67.** There shall be in said city, a police department, which shall
> consist of five (5) commissioners, one chief, and such numbers of
> lieutenants, sergeants, detective sergeants, detectives, and patrolmen as the
> Board of Aldermen shall from time to time determine, all of whom shall be
> appointed by the Mayor and confirmed by the Board of Aldermen.  In the
> absence of the chief, the chief shall designate a lieutenant who shall be
> second in command to fulfill such duties of said chief.  When the office of
> chief is vacated, the Mayor (by using the personnel policy of said city)
> shall appoint a successor with the approval of the Board of Aldermen.
>
> When the office of lieutenant, detective sergeant, sergeant and detective are
> vacated, the Mayor, (after proper testing procedures) shall appoint any
> police officer of said city who has been a member of said department for
> three (3) years, with the approval of the Board of Aldermen.
>
> **Sec. 72.** The Mayor shall be ex officio member of said police commission
> with the power to break any tie vote.
-/

namespace Police

/-- "five (5) commissioners". -/
def commissioners : Nat := 5

/-- The sworn ranks of Sec. 67. -/
inductive Rank
  | chief | lieutenant | detectiveSergeant | sergeant | detective | patrolman
  deriving DecidableEq, Repr

/-- The ranks filled by promotion from within under the second paragraph. -/
def Rank.FilledByPromotion : Rank → Prop
  | .lieutenant | .detectiveSergeant | .sergeant | .detective => True
  | _ => False

/-- Eligibility for promotion: three years in the department (and "proper
testing procedures"). -/
def EligibleForPromotion (yearsInDepartment : Nat) (tested : Bool) : Prop :=
  3 ≤ yearsInDepartment ∧ tested = true

/-- How a vote of the commission comes out.  The Mayor's vote is consulted
only on a tie. -/
def outcome (t : Tally) (mayorVotesYea : Bool) : Bool :=
  if t.yeas = t.nays then mayorVotesYea else decide (t.nays < t.yeas)

/-- Sec. 67 agrees with Sec. 9 on the number of commissioners. -/
theorem size_agrees_with_sec9 : commissioners = Sec9.policeCommissioners.size := rfl

/-- **With all five commissioners voting there is never a tie**, so the
Mayor's tie-breaking vote can only matter when a commissioner is absent,
abstains, or a seat is vacant. -/
theorem full_commission_never_ties (t : Tally) (h : t.voting = commissioners) : ¬ t.Tied := by
  unfold Tally.voting commissioners at h; unfold Tally.Tied; omega

/-- When all five vote, the Mayor's preference is irrelevant to the outcome. -/
theorem mayor_irrelevant_at_full_strength (t : Tally) (h : t.voting = commissioners) (m₁ m₂ : Bool) :
    outcome t m₁ = outcome t m₂ := by
  have := full_commission_never_ties t h
  unfold Tally.Tied at this
  simp [outcome, this]

/-- With four voting, a 2–2 split is possible and the Mayor decides. -/
theorem mayor_decides_two_two (m : Bool) : outcome { yeas := 2, nays := 2 } m = m := rfl

/-- Under Sec. 9's party-balance rule the five seats split three to two. -/
theorem party_split_three_two {c : Composition} (h : BipartisanSplit commissioners c) :
    (c.partyA = 3 ∧ c.partyB = 2) ∨ (c.partyA = 2 ∧ c.partyB = 3) :=
  bipartisan_odd (k := 2) h

/-! > **Sec. 69.** Whenever written complaint shall be presented to said police
> commissioners, signed by any three (3) residents of said city, charging any
> member of said department with a refusal or neglect to discharge the duties
> imposed upon him, it shall be the duty of said commissioners to fix a day and
> place for a hearing upon such charges ...  If said commissioners shall find
> such charges are true, they shall thereupon impose such punishment as in
> their judgment will be just. ...  Said commissioners shall monthly certify to
> the Board of Aldermen the total amount of expenses incurred by them during
> the preceding month ...
>
> **Sec. 70.** It shall be the duty of the members of said police department to
> be vigilant, alert, and active in the discharge of the duties imposed upon
> them ... and any refusal or neglect to discharge said duties, without good
> cause therefor, shall be sufficient to justify said commissioners to impose
> the punishment authorized by this charter or any ordinance of the city. -/

/-- A complaint against a member of the department. -/
structure Complaint where
  written : Bool
  /-- City residents who signed it. -/
  residentSigners : Nat
  deriving DecidableEq, Repr

/-- The commissioners *must* hold a hearing. -/
def HearingRequired (c : Complaint) : Prop := c.written = true ∧ 3 ≤ c.residentSigners

instance (c : Complaint) : Decidable (HearingRequired c) := by
  unfold HearingRequired; infer_instance

/-- Punishment may follow only a finding that the charges are true, and (Sec.
70) only where the neglect was without good cause. -/
def MayPunish (chargesFoundTrue goodCauseShown : Bool) : Prop :=
  chargesFoundTrue = true ∧ goodCauseShown = false

/-- Two signatures do not compel a hearing; three do. -/
example : ¬ HearingRequired { written := true, residentSigners := 2 } ∧
    HearingRequired { written := true, residentSigners := 3 } := by decide

end Police

/-! ## The board of assessment appeals (Sec. 73)

> The board of assessment appeals of said city shall possess all the powers and
> shall annually perform all the duties in and for said city imposed by law
> upon boards of assessment appeals of towns ...
-/

namespace AssessmentAppeals

/-- Sec. 9: four members. -/
def size : Nat := Sec9.assessmentAppeals.size

/-- Under Sec. 9's balance rule the board is split two and two. -/
theorem evenly_split {c : Composition} (h : BipartisanSplit size c) :
    c.partyA = 2 ∧ c.partyB = 2 := bipartisan_even (k := 2) h

end AssessmentAppeals

/-! ## The public library (Secs. 78–83)

> **Sec. 78.** There shall be in said city a department of the public library,
> which shall be under the management and control of a board of nine library
> directors, who shall serve without pay. ...  The directors of said public
> library shall be appointed by the Mayor in the manner provided in section 9
> of this Charter and shall hold office for three years until the first day of
> January next following, and until their successors are appointed and
> confirmed. ...  Upon the passage of this Act, the Mayor of the City of
> Ansonia shall appoint, in the manner specified in section 9 of this Charter,
> three directors of said public library who shall be known and designated in
> such appointment and in all subsequent appointments as Stokes Directors.  One
> of said appointees shall serve for a term of one year from the first day of
> January 1961; one of said appointees shall serve for a term of two years from
> the first day of January 1961, and one of said appointees shall serve for a
> term of three years from the first day of January 1961, and thereafter the
> term of each such Stokes Director shall be three years.
-/

namespace Library

def directors : Nat := 9
def termYears : Nat := 3
def stokesDirectors : Nat := 3

/-- Sec. 78 agrees with Sec. 9: nine directors, three appointed each year. -/
theorem agrees_with_sec9 :
    directors = Sec9.libraryDirectors.size ∧ termYears = Sec9.libraryDirectors.termYears :=
  ⟨rfl, rfl⟩

/-- The term of Stokes seat `i` (`i = 0, 1, 2`, whose first term was `i + 1`
years from 1 January 1961) expires on 1 January of year `y`. -/
def StokesSeatExpires (i y : Nat) : Prop := 1962 + i ≤ y ∧ (y - 1962 - i) % termYears = 0

instance (i y : Nat) : Decidable (StokesSeatExpires i y) := by
  unfold StokesSeatExpires; infer_instance

/-- **The staggering of 1961 still works.**  In every year from 1962 on,
exactly one of the three Stokes seats comes up for appointment — so each
annual class of three directors (Sec. 9) contains exactly one Stokes Director. -/
theorem one_stokes_seat_each_year {y : Nat} (hy : 1962 ≤ y) {i : Nat} (hi : i < stokesDirectors) :
    StokesSeatExpires i y ↔ i = (y - 1962) % 3 := by
  unfold StokesSeatExpires termYears; unfold stokesDirectors at hi; omega

/-- For example, in January 2027 it is seat 2 (the one first appointed for three years). -/
example : StokesSeatExpires 2 2027 ∧ ¬ StokesSeatExpires 0 2027 ∧ ¬ StokesSeatExpires 1 2027 := by
  decide

/-! > **Sec. 80.** Said board of library directors shall, by ballot, biennially
> ... elect one of its number, who shall be a resident of said city, to be
> president ...; and said board shall elect a secretary, a treasurer, and such
> other officers as it may deem necessary, all of whom shall serve without pay
> ...  The offices of secretary and treasurer may be held by the same person. -/

/-- The officers the board of library directors elects. -/
inductive BoardOffice
  | president | secretary | treasurer
  deriving DecidableEq, Repr

/-- Two of the library board's offices may be held together only if they are
secretary and treasurer. -/
def MayCombine (a b : BoardOffice) : Prop :=
  a = b ∨ (a = .secretary ∧ b = .treasurer) ∨ (a = .treasurer ∧ b = .secretary)

instance (a b : BoardOffice) : Decidable (MayCombine a b) := by unfold MayCombine; infer_instance

/-- The president may not also be secretary or treasurer. -/
theorem president_holds_no_second_office (b : BoardOffice) (h : MayCombine .president b) :
    b = .president := by
  cases b <;> simp_all [MayCombine]

/-! > **Sec. 81.** The Board of Apportionment and Taxation of the City of
> Ansonia shall annually appropriate a sum of money, not less than three
> thousand dollars, for the care, maintenance, and support of said public
> library ...  The board of directors of said library shall not, on account of
> city appropriations or as chargeable thereto, expend any money in excess of
> the money therefor appropriated ...; except, however, that any funds not
> derived from city appropriations may be expended to such an amount and for
> such purposes as said board of directors shall deem that the interests of
> said library may require. -/

/-- The annual floor on the library appropriation. -/
def minimumAppropriation : Dollars := 3000

/-- A year of library finances. -/
structure Year where
  cityAppropriation : Dollars
  spentFromCityFunds : Dollars
  otherFunds : Dollars
  spentFromOtherFunds : Dollars
  deriving DecidableEq, Repr

/-- Both halves of Sec. 81: the city appropriates at least the floor, and the
directors do not overspend it. -/
def Year.Lawful (y : Year) : Prop :=
  minimumAppropriation ≤ y.cityAppropriation ∧ y.spentFromCityFunds ≤ y.cityAppropriation

instance (y : Year) : Decidable y.Lawful := by unfold Year.Lawful; infer_instance

/-- Total spending may lawfully exceed the city appropriation, so long as the
excess comes from gifts and other non-city funds. -/
theorem may_exceed_appropriation_with_gifts :
    ∃ y : Year, y.Lawful ∧ y.cityAppropriation < y.spentFromCityFunds + y.spentFromOtherFunds :=
  ⟨{ cityAppropriation := 3000, spentFromCityFunds := 3000, otherFunds := 500,
     spentFromOtherFunds := 500 }, by decide, by decide⟩

/-- The floor is a floor on the appropriation, not on spending: the directors
may underspend. -/
theorem may_underspend :
    Year.Lawful { cityAppropriation := 3000, spentFromCityFunds := 0, otherFunds := 0,
                  spentFromOtherFunds := 0 } := by decide

/-! > **Sec. 79.** ... Said board of library directors shall annually report in
> writing to the Mayor of said city the condition of said library ...
>
> **Sec. 82.** The Mayor and Board of Aldermen of said city are authorized and
> empowered ... to accept any real estate which may be donated to said city
> ...  All moneys, books, and other personal property donated to said city for
> library purposes, or to said library, may be accepted by said board of
> directors ...
>
> **Sec. 83.** The board of library directors of said city shall ... be a board
> of trustees of any permanent fund or any trust for said public library ...
> Such fund shall be kept as a separate fund, and said board shall annually
> report in writing the condition of said fund ... to the Mayor of said city.
> The income of said fund shall semi-annually be turned over to said board of
> directors for the use of said library ... -/

/-- The kinds of gift the library may receive. -/
inductive Gift
  | realEstate
  | moneyOrPersonalProperty
  deriving DecidableEq, Repr

/-- Who may accept a gift. -/
inductive Acceptor
  | mayorAndBoardOfAldermen
  | boardOfLibraryDirectors
  deriving DecidableEq, Repr

/-- Secs. 82: land is accepted by the Mayor and aldermen; money, books and
other personal property by the library directors. -/
def acceptor : Gift → Acceptor
  | .realEstate => .mayorAndBoardOfAldermen
  | .moneyOrPersonalProperty => .boardOfLibraryDirectors

/-- Sec. 83: the trust income is turned over twice a year. -/
def incomeDistributionsPerYear : Nat := 2

/-- The library directors cannot accept land on their own. -/
theorem directors_cannot_accept_land : acceptor .realEstate ≠ .boardOfLibraryDirectors := by
  decide

end Library

end Ansonia

namespace Ansonia.Education

/-! ### Who hears from the board of education -/

/-- The board of education's two annual submissions. -/
inductive Submission
  /-- Sec. 58: the September estimate of expenses. -/
  | estimateOfExpenses
  /-- Sec. 59: the report of proceedings and of money received and expended. -/
  | annualReport
  deriving DecidableEq, Repr

/-- Who receives each. -/
inductive Recipient
  | boardOfAldermen
  | mayor
  deriving DecidableEq, Repr

def recipient : Submission → Recipient
  | .estimateOfExpenses => .boardOfAldermen
  | .annualReport => .mayor

/-- The estimate goes to the Board of Aldermen — not to the Mayor, with whom
Sec. 43 starts the budget — while the year-end report goes to the Mayor. -/
theorem estimate_bypasses_mayor : recipient .estimateOfExpenses ≠ .mayor := by decide

end Ansonia.Education

namespace Ansonia.Library

/-- Sec. 79 and Sec. 83: both the library's annual report and the annual
report on its permanent fund go to the Mayor. -/
def annualReportRecipient : Office := .mayor

/-- Sec. 79: the directors' rules must be "not inconsistent with this Act". -/
def RulesValid (inconsistentWithCharter : Bool) : Prop := inconsistentWithCharter = false

end Ansonia.Library
