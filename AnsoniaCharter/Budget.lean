import AnsoniaCharter.Apportionment

/-!
# The annual budget process (Sec. 43)

Sec. 43 lays out a five-stage pipeline:

| Stage | Who | Deadline |
|---|---|---|
| I   | Mayor submits proposed budget to the Board of Apportionment and Taxation | second Monday in February |
| II  | Board of Apportionment and Taxation holds a hearing and submits to the Board of Aldermen | second Tuesday in March |
| III | Board of Aldermen holds a public hearing | second Tuesday of April |
| III | Board of Aldermen adopts the budget and fixes the tax rate | April 30 |
| IV  | Referendum, if net taxes rise 3% or more | within 5 days of approval |
| V   | Fallback if no budget is adopted | June 20 |

The fiscal year then begins on July 1.
-/

namespace Ansonia
namespace Budget

/-! ## I. The Mayor's budget

> Not later than the Second Monday in February, the Mayor shall submit to the
> Board of Apportionment and Taxation a proposed fiscal budget.  Said fiscal
> budget shall consist of: (1) A budget message ...; (2) Estimates of revenue,
> presenting in parallel columns the itemized receipts collected in the
> last-completed fiscal year and receipts estimated to be collected in the
> current fiscal year and estimates of the receipts estimated to be collected
> in the ensuing fiscal year; (3) Itemized estimates of expenditures ...; (4)
> As a separate report thereto, a budget of proposed capital projects for the
> ensuing fiscal year and for the four fiscal years thereafter. ...
-/

/-- The four parts a proposed budget must have. -/
structure ProposedBudget where
  budgetMessage : Bool
  /-- Revenue in three parallel columns: last completed year, current year, ensuing year. -/
  revenueColumns : Nat
  /-- Expenditures in three parallel columns: last year, current year, next year. -/
  expenditureColumns : Nat
  /-- Fiscal years covered by the capital projects budget. -/
  capitalPlanYears : Nat
  deriving DecidableEq, Repr

/-- The capital budget covers "the ensuing fiscal year and ... the four fiscal
years thereafter". -/
def capitalPlanHorizon : Nat := 1 + 4

def ProposedBudget.Complete (b : ProposedBudget) : Prop :=
  b.budgetMessage = true ∧ b.revenueColumns = 3 ∧ b.expenditureColumns = 3 ∧
    b.capitalPlanYears = capitalPlanHorizon

/-- "Not later than the Second Monday in February". -/
def mayorDeadline (y : Nat) : Date := nthWeekday y 2 Weekday.monday 2

/-! ## II. The Board of Apportionment and Taxation

> The Board of Apportionment and Taxation, upon receipt of the proposed fiscal
> budget from the Mayor, shall hold a public hearing on the proposed budget and
> thereafter review the budget for the purpose of making recommendations.
>
> Not later than the second Tuesday in March, the Board of Apportionment and
> Taxation shall submit to the Board of Aldermen a proposed fiscal budget in
> the form prescribed in Section I and make a recommendation as to the tax rate
> to be fixed for the ensuing fiscal year.
-/

/-- "Not later than the second Tuesday in March". -/
def batDeadline (y : Nat) : Date := nthWeekday y 3 Weekday.tuesday 2

/-! ## III. The Board of Aldermen

> The Board of Aldermen, upon receipt of the proposed fiscal budget from the
> Board of Apportionment and Taxation, shall review the budget for the purpose
> of making recommendations.  The Board of Aldermen may reduce or delete any
> item therein by a majority of members present and voting but it will require
> a vote of two-thirds of the members present and voting to increase the budget
> or to add any item thereto or increase any item therein.
>
> Not later than the second Tuesday of April, the Board of Aldermen shall hold
> a public hearing on the proposed budget, prior to which said Board of
> Aldermen shall cause said estimate to be published in a daily newspaper of
> general circulation in said city at least once.
>
> Not later than April 30, the Board of Aldermen shall adopt the budget for the
> ensuing fiscal year and fix the tax rate to be levied on property in the City
> in the ensuing year.
-/

/-- "Not later than the second Tuesday of April" (public hearing). -/
def hearingDeadline (y : Nat) : Date := nthWeekday y 4 Weekday.tuesday 2

/-- "Not later than April 30" (adoption). -/
def adoptionDeadline (y : Nat) : Date := onDate y 4 30

/-- The ways the Board of Aldermen may amend the proposed budget. -/
inductive Amendment
  | reduceItem
  | deleteItem
  | increaseItem
  | addItem
  | increaseBudget
  deriving DecidableEq, Repr

/-- Does the amendment cut the budget? -/
def Amendment.IsCut : Amendment → Bool
  | .reduceItem | .deleteItem => true
  | _ => false

/-- The vote an amendment needs.  Cuts carry by a majority of those present
and voting; increases need two-thirds of those present and voting. -/
def Amendment.Carries (a : Amendment) (t : Tally) : Prop :=
  if a.IsCut then IsMajorityOf t.yeas t.voting
  else 0 < t.voting ∧ IsTwoThirdsOf t.yeas t.voting

instance (a : Amendment) (t : Tally) : Decidable (a.Carries t) := by
  unfold Amendment.Carries; infer_instance

/-! ## IV. Referendum

> A public referendum on the budget must be held if the budget approved by the
> Board of Aldermen represents an increase of three percent (3%) or more in net
> taxes to be collected from the previous year's budget.  The referendum vote
> shall be by machine ballot.  The referendum shall be held not more than 5
> days after approval by the Board of Aldermen.  The referendum questions shall
> be presented on the ballot as follows.
>
> a. Shall the city portion of the budget, as recommended by the Board of
>    Aldermen of (dollar amount) for the fiscal year (specify year) be adopted?
> b. Shall the board of education portion of the budget, as recommended by the
>    Board of Aldermen, (of dollar amount) for the City of Ansonia for the
>    fiscal year (specify year) be adopted?
>
> The voters shall be given the option to vote either "Yes" or "No" and
> additionally the option to vote "too high" or "too low" on each of the
> budgets.
>
> If both budgets are rejected, both budgets shall be resubmitted to the ballot
> after revisions by the Board of Aldermen.  In case of further rejections, the
> aforesaid process, under this section, shall be repeated until said budgets
> are accepted, or until the increase in net taxes to be collected is less than
> three percent from the previous year's budget.
>
> If only one of the aforesaid portions of the budget passes, that budget shall
> be deemed to be approved.  The budget question that is rejected shall be
> resubmitted to the ballot after revision by the Board of Aldermen, and
> resubmitted again after further rejection and further revision by the Board
> of Aldermen until said budget is accepted or until the increase in "net taxes
> to be collected" is less than three percent (3%) from the previous year's
> budget.
>
> If the referendum vote rejects the budget, or either part thereof, the
> rejected portion shall be reconsidered by the Board of Aldermen within five
> (5) calendar days.  In case of further rejection this process shall be
> continued using a five (5) calendar day period of reconsideration by the
> Board of Aldermen until the budget is adopted.
-/

/-- "an increase of three percent (3%) or more in net taxes to be collected
from the previous year's budget". -/
def ReferendumRequired (previousNetTaxes newNetTaxes : Dollars) : Prop :=
  103 * previousNetTaxes ≤ 100 * newNetTaxes

instance (a b : Dollars) : Decidable (ReferendumRequired a b) := by
  unfold ReferendumRequired; infer_instance

/-- "The referendum shall be held not more than 5 days after approval". -/
def referendumWindowDays : Nat := 5

/-- "reconsidered by the Board of Aldermen within five (5) calendar days". -/
def reconsiderationDays : Nat := 5

/-- The two questions on the ballot. -/
inductive Portion
  | city
  | education
  deriving DecidableEq, Repr

/-- The count on one ballot question.  Each voter answers Yes or No and may
additionally mark "too high" or "too low". -/
structure QuestionResult where
  yes : Nat
  no : Nat
  tooHigh : Nat := 0
  tooLow : Nat := 0
  deriving DecidableEq, Repr

/-- A question passes when Yes outpolls No.  (The Charter does not say what a
tie does; a tie is treated here as not accepting the budget.) -/
def QuestionResult.Passes (r : QuestionResult) : Prop := r.no < r.yes

instance (r : QuestionResult) : Decidable r.Passes := by
  unfold QuestionResult.Passes; infer_instance

/-- Which portions have been approved by the voters so far. -/
structure Progress where
  cityApproved : Bool
  educationApproved : Bool
  deriving DecidableEq, Repr

/-- Nothing approved yet. -/
def Progress.start : Progress := { cityApproved := false, educationApproved := false }

/-- One trip to the polls. -/
structure Round where
  /-- After the aldermen's (re)vision, is the increase in net taxes still 3% or more? -/
  increaseStillThreePercent : Bool
  /-- The voters' answer on the city question (ignored if already approved). -/
  cityPasses : Bool
  /-- The voters' answer on the education question (ignored if already approved). -/
  educationPasses : Bool
  deriving DecidableEq, Repr

/-- Where the process stands. -/
inductive Status
  /-- Both portions accepted by the voters. -/
  | adoptedByVoters
  /-- The aldermen revised the increase below 3%, so no (further) referendum is required. -/
  | adoptedBelowThreshold
  /-- At least one portion is still rejected and must be revised and resubmitted. -/
  | pending (p : Progress)
  deriving DecidableEq, Repr

/-- One round of Sec. 43.IV.  A portion once approved "shall be deemed to be
approved" and is not resubmitted. -/
def step (p : Progress) (r : Round) : Status :=
  if r.increaseStillThreePercent = false then .adoptedBelowThreshold
  else
    let p' : Progress :=
      { cityApproved := p.cityApproved || r.cityPasses,
        educationApproved := p.educationApproved || r.educationPasses }
    if p'.cityApproved && p'.educationApproved then .adoptedByVoters else .pending p'

/-- Run successive rounds until the budget is adopted or the rounds run out. -/
def run (p : Progress) : List Round → Status
  | [] => .pending p
  | r :: rs =>
    match step p r with
    | .pending p' => run p' rs
    | done => done

/-! ## V. Non-adoption

> If the budget is not adopted by June 20 the city shall send out real estate
> tax bills based on the same taxation figures and adjusted mill rate of the
> prior fiscal year, which would include adjustments for the new revenues, debt
> service, and legal obligations for the next fiscal year, which begins July 1.
> After the complete budget is passed the balance of the real estate plus
> personal property and motor vehicle tax bills shall be sent out based on any
> change brought about by referendum vote.
-/

/-- The date after which the city bills on the prior year's figures. -/
def fallbackDate (y : Nat) : Date := onDate y 6 20

/-- What the first real-estate tax bills are based on. -/
inductive BillingBasis
  | adoptedBudget
  | priorYearAdjusted
  deriving DecidableEq, Repr

def billingBasis (adoptedByJune20 : Bool) : BillingBasis :=
  if adoptedByJune20 then .adoptedBudget else .priorYearAdjusted

/-! # Consequences -/

/-! ### The calendar -/

/-- The Mayor's deadline always falls on 8–14 February, and is a Monday. -/
theorem mayorDeadline_range (y : Nat) :
    (mayorDeadline y).weekday = Weekday.monday ∧
    8 ≤ (mayorDeadline y).day ∧ (mayorDeadline y).day ≤ 14 := by
  refine ⟨nthWeekday_weekday _ _ (by decide) _, ?_⟩
  have := nthWeekday_day_range y 2 Weekday.monday (n := 2) (by decide)
  unfold mayorDeadline; omega

/-- The stages come in order, in every year: Mayor, then the Board of
Apportionment and Taxation, then the aldermen's hearing, then adoption, then
the June 20 fallback, then the new fiscal year. -/
theorem stages_in_order (y : Nat) :
    mayorDeadline y < batDeadline y ∧ batDeadline y < hearingDeadline y ∧
    hearingDeadline y < adoptionDeadline y ∧ adoptionDeadline y < fallbackDate y ∧
    fallbackDate y < Aldermen.fiscalYearStart y := by
  have hf := febLength_cases y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply Date.lt_of_same_year
    · rfl
    simp [mayorDeadline, batDeadline, hearingDeadline, adoptionDeadline, fallbackDate,
      Aldermen.fiscalYearStart, onDate, nthWeekday, Date.dayOfYear, daysBeforeMonth,
      Weekday.monday, Weekday.tuesday]
    omega

/-- **How long the Board of Apportionment and Taxation has.**  Between the
Mayor's deadline and its own, the board has either 29 days or — in a common
year whose 1 February is a Tuesday — only 22. -/
theorem bat_review_window (y : Nat) :
    (mayorDeadline y).daysUntil (batDeadline y) = 22 ∨
    (mayorDeadline y).daysUntil (batDeadline y) = 29 := by
  have hf := febLength_cases y
  simp only [mayorDeadline, batDeadline, nthWeekday, Date.daysUntil, Date.rataDie,
    Date.dayOfYear, Date.weekday, daysBeforeMonth, Weekday.monday, Weekday.tuesday]
  omega

/-- Both cases really occur: 2028 (a leap year) gives 29 days; 2022 gives 22. -/
example : (mayorDeadline 2028).daysUntil (batDeadline 2028) = 29 ∧
    (mayorDeadline 2022).daysUntil (batDeadline 2022) = 22 := by decide

/-- **How long the Board of Aldermen has before its hearing.**  From the
Board of Apportionment and Taxation's deadline to the aldermen's hearing
deadline is always exactly four or five weeks. -/
theorem aldermen_hearing_window (y : Nat) :
    (batDeadline y).daysUntil (hearingDeadline y) = 28 ∨
    (batDeadline y).daysUntil (hearingDeadline y) = 35 := by
  have hf := febLength_cases y
  simp only [batDeadline, hearingDeadline, nthWeekday, Date.daysUntil, Date.rataDie,
    Date.dayOfYear, Date.weekday, daysBeforeMonth, Weekday.tuesday]
  omega

/-- From the hearing deadline to the adoption deadline is 16 to 22 days. -/
theorem hearing_to_adoption (y : Nat) :
    16 ≤ (hearingDeadline y).daysUntil (adoptionDeadline y) ∧
    (hearingDeadline y).daysUntil (adoptionDeadline y) ≤ 22 := by
  simp only [hearingDeadline, adoptionDeadline, onDate, nthWeekday, Date.daysUntil,
    Date.rataDie, Date.dayOfYear, daysBeforeMonth, Weekday.tuesday]
  omega

/-- From the adoption deadline to the June 20 fallback is always 51 days, and
the fiscal year starts 11 days after that. -/
theorem adoption_to_fallback (y : Nat) :
    (adoptionDeadline y).daysUntil (fallbackDate y) = 51 ∧
    (fallbackDate y).daysUntil (Aldermen.fiscalYearStart y) = 11 := by
  simp only [adoptionDeadline, fallbackDate, Aldermen.fiscalYearStart, onDate, Date.daysUntil,
    Date.rataDie, Date.dayOfYear, daysBeforeMonth]
  omega

/-! ### The amendment ratchet -/

/-- Any vote that is enough to increase the budget is enough to cut it: it is
strictly easier to cut than to add. -/
theorem increase_vote_suffices_to_cut (t : Tally) (h : Amendment.increaseItem.Carries t) :
    Amendment.reduceItem.Carries t := by
  simp only [Amendment.Carries, Amendment.IsCut] at h ⊢
  simp at h ⊢
  exact h.2.isMajorityOf h.1

/-- A 5–4 vote cuts an item but cannot restore or add one. -/
theorem five_four_cuts_but_cannot_add :
    Amendment.reduceItem.Carries { yeas := 5, nays := 4 } ∧
    ¬ Amendment.addItem.Carries { yeas := 5, nays := 4 } := by decide

/-- With all nine aldermen voting, six are needed to add; five suffice to cut. -/
theorem nine_voting_thresholds (yeas nays : Nat) (h : yeas + nays = 9) :
    (Amendment.addItem.Carries { yeas := yeas, nays := nays } ↔ 6 ≤ yeas) ∧
    (Amendment.deleteItem.Carries { yeas := yeas, nays := nays } ↔ 5 ≤ yeas) := by
  simp [Amendment.Carries, Amendment.IsCut, IsMajorityOf, IsTwoThirdsOf, Tally.voting]
  omega

/-- Abstentions help: they are not "present and voting", so an increase can
carry with fewer than six yeas.  Four yeas to two nays, three abstaining, adds
an item — with fewer than half the board in favour. -/
theorem abstentions_lower_the_bar :
    Amendment.addItem.Carries { yeas := 4, nays := 2, abstaining := 3 } := by decide

/-! ### The 3% trigger -/

/-- An unchanged tax levy never triggers a referendum. -/
theorem flat_levy_no_referendum (n : Dollars) (h : 0 < n) : ¬ ReferendumRequired n n := by
  unfold ReferendumRequired; omega

/-- A cut never triggers one. -/
theorem cut_no_referendum {prev new : Dollars} (h : 0 < prev) (hc : new ≤ prev) :
    ¬ ReferendumRequired prev new := by
  unfold ReferendumRequired; omega

/-- Exactly 3% *does* trigger a referendum ("three percent (3%) or more"). -/
example : ReferendumRequired 40000000 41200000 := by decide

/-- One dollar under 3% does not. -/
example : ¬ ReferendumRequired 40000000 41199999 := by decide

/-- The trigger is monotone: a larger levy never escapes a referendum that a
smaller one required. -/
theorem trigger_monotone {prev new new' : Dollars} (h : ReferendumRequired prev new)
    (hn : new ≤ new') : ReferendumRequired prev new' := by
  unfold ReferendumRequired at *; omega

/-- The "too high" / "too low" marks are advisory: they never change whether a
question passes. -/
theorem advisory_marks_do_not_count (r : QuestionResult) (h l : Nat) :
    ({ r with tooHigh := h, tooLow := l } : QuestionResult).Passes ↔ r.Passes := Iff.rfl

/-! ### The referendum loop -/

/-- If both questions pass at the first referendum the budget is adopted. -/
theorem both_pass_adopts :
    step .start { increaseStillThreePercent := true, cityPasses := true, educationPasses := true }
      = .adoptedByVoters := rfl

/-- If only the city portion passes, it is banked and only education remains. -/
theorem split_verdict_banks_winner :
    step .start { increaseStillThreePercent := true, cityPasses := true, educationPasses := false }
      = .pending { cityApproved := true, educationApproved := false } := rfl

/-- A portion the voters have approved stays approved, whatever happens in
later rounds: it is never put back at risk. -/
theorem approved_portion_is_safe (p : Progress) (r : Round) (p' : Progress)
    (h : step p r = .pending p') :
    (p.cityApproved = true → p'.cityApproved = true) ∧
    (p.educationApproved = true → p'.educationApproved = true) := by
  unfold step at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · cases h
      simp
      constructor <;> intro hp <;> simp [hp]

/-- **The aldermen can always end it.**  Whatever the voters have done,
revising the increase below 3% ends the referendum process at once. -/
theorem aldermen_can_always_end (p : Progress) (c e : Bool) :
    step p { increaseStillThreePercent := false, cityPasses := c, educationPasses := e }
      = .adoptedBelowThreshold := rfl

/-- `n` rounds in which the aldermen stay at 3% or more and the voters say No
to everything. -/
def deadlock : Nat → List Round
  | 0 => []
  | n + 1 =>
    { increaseStillThreePercent := true, cityPasses := false, educationPasses := false }
      :: deadlock n

/-- **The loop has no built-in end.**  If the aldermen keep the increase at 3%
or more and the voters keep rejecting, the process is still pending after any
number of referenda.  Only the voters or the aldermen can break the cycle; the
Charter's backstop is Part V (bills on the prior year's figures), not a forced
adoption. -/
theorem deadlock_can_last_forever (n : Nat) : run .start (deadlock n) = .pending .start := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [deadlock, run, step, Progress.start] using ih

/-- The latest day, counted from the aldermen's first approval, on which the
`k`-th referendum (`k ≥ 1`) can be held if every five-day limit is used in
full: five days to the first vote, then five to reconsider and five more to
vote again. -/
def latestReferendumDay (k : Nat) : Nat :=
  referendumWindowDays + (reconsiderationDays + referendumWindowDays) * (k - 1)

/-- **Five tries before the fallback.**  If the aldermen adopt on the last
lawful day (April 30) and every later step takes its full five days, exactly
five referenda fit on or before June 20; a sixth would fall on June 24. -/
theorem five_referenda_fit_before_fallback (y k : Nat) (hk : 1 ≤ k) :
    latestReferendumDay k ≤ (adoptionDeadline y).daysUntil (fallbackDate y) ↔ k ≤ 5 := by
  rw [(adoption_to_fallback y).1]
  unfold latestReferendumDay referendumWindowDays reconsiderationDays
  omega

end Budget
end Ansonia
