import AnsoniaCharter.Aldermen

/-!
# The Mayor (Sec. 8)

> **Sec. 8.** The Mayor of said city shall be the chief executive officer
> thereof, and shall have all of the executive powers vested by law or by this
> Charter, except as otherwise provided or limited by this Charter.  The Mayor
> shall also discharge all the duties imposed upon him by the charter and
> ordinances of the City and shall have and exercise all other executive and
> administrative powers conferred by the laws of the state upon any municipal
> chief executive.  The Mayor shall devote the full time necessary to fill the
> duties of the office including his duty to be vigilant in the execution and
> enforcement of the laws and ordinances.  He shall have power to administer
> oaths and to take depositions in acknowledgment of these and other
> instruments in all cases.  He shall be recognized as the official head of the
> City for all ceremonial purposes, by the courts for the purpose of serving
> civil process and by the Governor for military purposes.

The veto, item 14 of the list, is formalized in `AnsoniaCharter/Aldermen.lean`
alongside the rest of the legislative process.
-/

namespace Ansonia
namespace Mayor

/-- The twenty-two enumerated duties of Sec. 8 ("the duties of the Mayor shall
include, but not be limited to"). -/
inductive Duty
  /-- 1. "Administration and supervision of all departments, agencies and offices of the City" -/
  | administration
  /-- 2. "The enforcement of all laws and ordinances of the City" -/
  | enforcement
  /-- 3. "Causing the laws and ordinances to be executed and enforced; and to conserve the peace" -/
  | conservingThePeace
  /-- 4. "Providing for the good order and efficient government of said City" -/
  | goodOrder
  /-- 5. "Calling special meetings of the Board of Aldermen when he may deem it expedient" -/
  | callingSpecialMeetings
  /-- 6. "Recommending the adoption of all such measures connected with the police, security,
  health, cleanliness, and general well-being of said City" -/
  | recommendingMeasures
  /-- 7. A general statement to the Board of Aldermen "at the end of each fiscal year" -/
  | fiscalYearStatement
  /-- 8. A general statement "during the month of March next succeeding his election, and
  quarterly thereafter" -/
  | quarterlyStatements
  /-- 9. An annual report "on or before the first day in November in each year" -/
  | annualReport
  /-- 10. "Making recommendations to the Board of Aldermen [for] legislative action" -/
  | legislativeRecommendations
  /-- 11. "Warning all city meetings of the City of Ansonia" -/
  | warningCityMeetings
  /-- 12. "Signing all bonds and deeds and all written contracts of the City wherein the amount
  involved exceeds one thousand dollars" -/
  | signingInstruments
  /-- 13. "Executing and signing a note or notes of said City for all money borrowed ...
  countersigned by the treasurer" -/
  | signingNotes
  /-- 14. "Either approving or disapproving in writing every vote, resolution, order, or
  ordinance passed by the Board of Aldermen" -/
  | approvingOrVetoing
  /-- 15. "Making nominations for appointment to the City's various Boards and Commissions" -/
  | nominations
  /-- 16. "Preparation of the Annual Budget of the city as provided in this Charter" -/
  | preparingBudget
  /-- 17. "Mediation and resolution of differences between boards, commissions, committees,
  agencies, authorities and other public bodies" -/
  | mediation
  /-- 18. Investigating "available state and federal funds and grants" -/
  | grantsInvestigation
  /-- 19. "acting as the bargaining agent and personnel director for the City, with the
  exception of the Board of Education" -/
  | bargainingAgent
  /-- 20. "Selection, appointment and hiring of departments heads, except as otherwise provided" -/
  | hiringDepartmentHeads
  /-- 21. A written hiring policy, and a monthly report to the Board of Aldermen on
  "employment vacancies, promotions, and recently hired employees" -/
  | hiringPolicyAndMonthlyReport
  /-- 22. Performance evaluations of all department heads -/
  | performanceEvaluations
  deriving DecidableEq, Repr

/-- The duties that may be performed "by himself or his designee" (items 18 and
19); every other enumerated duty is cast on the Mayor personally. -/
def Duty.Delegable : Duty → Prop
  | .grantsInvestigation | .bargainingAgent => True
  | _ => False

/-- > The Mayor shall have such additional powers and shall perform such other
> duties as may from time to time be required of him or her by ordinance,
> provided that the same are not inconsistent with this Charter or the
> provisions of the Connecticut General Statutes. -/
def AdditionalDutyValid (inconsistentWithCharter inconsistentWithStatutes : Bool) : Prop :=
  inconsistentWithCharter = false ∧ inconsistentWithStatutes = false

/-! ## Item 12 — signing -/

/-- The kinds of instrument item 12 mentions. -/
inductive Instrument
  | bond
  | deed
  | writtenContract (amount : Dollars)
  deriving DecidableEq, Repr

/-- The Mayor must sign "all bonds and deeds and all written contracts of the
City wherein the amount involved exceeds one thousand dollars".  The dollar
threshold is read as qualifying written contracts. -/
def MayorMustSign : Instrument → Prop
  | .bond | .deed => True
  | .writtenContract amount => 1000 < amount

instance (i : Instrument) : Decidable (MayorMustSign i) := by
  cases i <;> simp [MayorMustSign] <;> infer_instance

/-- A contract for exactly \$1,000 does not need the Mayor's signature; one
for \$1,001 does. -/
example : ¬ MayorMustSign (.writtenContract 1000) ∧ MayorMustSign (.writtenContract 1001) := by
  decide

/-! ## Items 7–9 — reports -/

/-- Item 7: the fiscal-year statement must be "entered upon the records of
said City within five days after [its] reception". -/
def fiscalStatementRecordingDays : Nat := 5

/-- Item 9: the Mayor's annual report is due "on or before the first day in
November". -/
def annualReportDue (y : Nat) : Date := onDate y 11 1

/-- Item 9: "the annual reports of all administrative City officers and boards
... shall be made on or before the twenty-fifth day of October". -/
def officersReportsDue (y : Nat) : Date := onDate y 10 25

/-- The officers' reports are due exactly a week before the Mayor's, so the
Mayor's report can draw on them. -/
theorem officers_report_week_before (y : Nat) :
    (officersReportsDue y).daysUntil (annualReportDue y) = 7 := by
  simp [officersReportsDue, annualReportDue, onDate, Date.daysUntil, Date.rataDie,
    Date.dayOfYear, daysBeforeMonth]
  omega

/-- The Mayor's annual report is due just before election day: 1 to 7 days
before it, in every year. -/
theorem annual_report_just_before_election (y : Nat) :
    1 ≤ (annualReportDue y).daysUntil (electionDay y) ∧
    (annualReportDue y).daysUntil (electionDay y) ≤ 7 := by
  simp [annualReportDue, onDate, electionDay, nthWeekday, Date.daysUntil, Date.rataDie,
    Date.dayOfYear, daysBeforeMonth]
  omega

/-- Item 8, counted in months from the December in which the term begins:
the first statement is in March (month 3) and then every third month. -/
def IsQuarterlyStatementMonth (m : Nat) : Prop := 3 ≤ m ∧ m % 3 = 0

instance (m : Nat) : Decidable (IsQuarterlyStatementMonth m) := by
  unfold IsQuarterlyStatementMonth; infer_instance

/-- A two-year term is 24 months (December through November). -/
def termMonths : Nat := 12 * ElectiveOffice.termYears

/-- A Mayor owes exactly seven quarterly statements in a two-year term
(March, June, September, December, March, June, September): the eighth would
fall in the December after the term has ended. -/
theorem seven_quarterly_statements :
    ((List.range termMonths).filter (fun m => decide (IsQuarterlyStatementMonth m))).length = 7 := by
  decide

end Mayor
end Ansonia
