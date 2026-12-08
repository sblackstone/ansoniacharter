import AnsoniaCharter.Basic
import AnsoniaCharter.Calendar

/-!
# Wards, the ward boundary commission, and freemen (Secs. 3, 3A, 4)

> **Sec. 3.** The City of Ansonia shall be divided into three (3) wards, which
> wards shall be redistricted every ten years, following the decennial census,
> pursuant to applicable state and federal statutes.

> **Sec. 3A.** In January 2015 and thereafter in every October of every year
> ending in the numeral 2 (two) a ward boundary commission shall be created.
> The commission shall consist of seven (7) members, not more than a bare
> majority of whom shall be members of the same political party.  The Mayor
> shall nominate the members subject to aldermanic approval.  The commission
> shall create new wards by adhering to the principal of "one person—one
> vote."  The commission shall submit a proposal after holding two (2) public
> hearings to the Board of Aldermen no later than the next March thirty-first.
> The Board of Aldermen shall adopt or revise the proposal by ordinance no
> later than the next May thirty-first.
>
> The ward boundaries described in section 3 shall be in effect until new
> boundaries are ratified by ordinance, at which time they shall terminate.
> Following May thirty-first the commission shall cease to exist.

> **Sec. 4.** Every elector of this state, having the qualifications and
> complying with the requirements prescribed by law entitling him to vote at any
> city meeting in said city for the election of officers thereof, shall be a
> freeman of said city.
-/

namespace Ansonia

/-! ## Persons (Sec. 4) -/

/-- The facts about a natural person that the Charter's rules turn on. -/
structure Person where
  /-- Resides within the City of Ansonia. -/
  resident : Bool
  /-- Ward of residence (meaningful only if `resident`). -/
  ward : Nat
  /-- An elector of this state entitled by law to vote at city meetings. -/
  elector : Bool
  /-- An attorney and counselor-at-law of this state (relevant to Sec. 75). -/
  attorney : Bool := false
  deriving DecidableEq, Repr

namespace Person

/-- Sec. 4: every qualified elector "shall be a freeman of said city". -/
def Freeman (p : Person) : Prop := p.elector = true

/-- "a resident elector of said city" (Secs. 75, 145). -/
def ResidentElector (p : Person) : Prop := p.resident = true ∧ p.elector = true

/-- A resident and elector of ward `w` (Secs. 5, 11.A). -/
def ResidentElectorOfWard (p : Person) (w : Nat) : Prop :=
  p.ResidentElector ∧ p.ward = w

instance (p : Person) : Decidable p.Freeman := by unfold Freeman; infer_instance
instance (p : Person) : Decidable p.ResidentElector := by unfold ResidentElector; infer_instance
instance (p : Person) (w : Nat) : Decidable (p.ResidentElectorOfWard w) := by
  unfold ResidentElectorOfWard; infer_instance

/-- Every resident elector is a freeman. -/
theorem ResidentElector.freeman {p : Person} (h : p.ResidentElector) : p.Freeman := h.2

end Person

/-! ## Wards (Sec. 3) -/

/-- Sec. 3: "divided into three (3) wards". -/
def wardCount : Nat := 3

/-- Sec. 3: "redistricted every ten years, following the decennial census". -/
def redistrictingPeriodYears : Nat := 10

/-- A federal decennial census year. -/
def IsCensusYear (y : Nat) : Prop := y % 10 = 0

/-- A ward plan: the population assigned to each ward. -/
structure WardPlan where
  populations : List Nat
  deriving Repr

namespace WardPlan

/-- A plan has the number of wards Sec. 3 requires. -/
def HasCharterWardCount (p : WardPlan) : Prop := p.populations.length = wardCount

def totalPopulation (p : WardPlan) : Nat := p.populations.sum

/-- The spread between the most and least populous ward.  Sec. 3A requires
"adhering to the principal of 'one person—one vote'" but fixes no numeric
tolerance, so the Charter itself gives no threshold to compare this against;
the standard comes from the "applicable state and federal statutes" (and case
law) that Sec. 3 incorporates by reference. -/
def spread (p : WardPlan) : Nat :=
  p.populations.foldl max 0 - p.populations.foldl min (p.populations.foldl max 0)

end WardPlan

/-! ## The ward boundary commission (Sec. 3A) -/

namespace WardCommission

/-- Sec. 3A: "The commission shall consist of seven (7) members". -/
def size : Nat := 7

/-- A commission is created in month `m` of year `y`: January 2015, and
thereafter October of every year ending in the numeral 2. -/
def CreatedIn (y m : Nat) : Prop :=
  (y = 2015 ∧ m = 1) ∨ (2015 < y ∧ y % 10 = 2 ∧ m = 10)

instance (y m : Nat) : Decidable (CreatedIn y m) := by unfold CreatedIn; infer_instance

/-- "not more than a bare majority of whom shall be members of the same
political party": the cap on any one party's seats. -/
def maxSameParty : Nat := majorityOf size

/-- A lawful commission: seven members, no party holding more than a bare
majority.  `partySeats` lists the seats held by each political party;
unaffiliated members belong to no party. -/
structure Lawful (partySeats : List Nat) (unaffiliated : Nat) : Prop where
  seven : partySeats.sum + unaffiliated = size
  bare_majority : ∀ s ∈ partySeats, s ≤ maxSameParty

/-- "no later than the next March thirty-first". -/
def proposalDeadline (y m : Nat) : Date :=
  if m ≤ 3 then onDate y 3 31 else onDate (y + 1) 3 31

/-- "no later than the next May thirty-first"; the commission then ceases to exist. -/
def adoptionDeadline (y m : Nat) : Date :=
  if m ≤ 5 then onDate y 5 31 else onDate (y + 1) 5 31

/-- Sec. 3A: the proposal may be submitted only "after holding two (2) public hearings". -/
def publicHearingsRequired : Nat := 2

/-- A proposal is properly submitted. -/
def ProposalTimely (y m : Nat) (hearingsHeld : Nat) (submitted : Date) : Prop :=
  publicHearingsRequired ≤ hearingsHeld ∧ submitted ≤ proposalDeadline y m

/-- "Following May thirty-first the commission shall cease to exist." -/
def Exists (y m : Nat) (today : Date) : Prop :=
  onDate y m 1 ≤ today ∧ today ≤ adoptionDeadline y m

/-! ### Consequences -/

theorem maxSameParty_eq : maxSameParty = 4 := by decide

/-- A 4–3 two-party commission is lawful. -/
example : Lawful [4, 3] 0 :=
  ⟨by decide, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide⟩

/-- A 5–2 commission is not. -/
example : ¬ Lawful [5, 2] 0 := fun h => by
  have := h.bare_majority 5 (by simp)
  revert this; decide

/-- However the seats are filled, at least three commissioners come from
outside any given party. -/
theorem three_outside_any_party {partySeats : List Nat} {unaffiliated : Nat}
    (h : Lawful partySeats unaffiliated) {s : Nat} (hs : s ∈ partySeats) :
    3 ≤ size - s := by
  have := h.bare_majority s hs
  rw [maxSameParty_eq] at this
  show 3 ≤ 7 - s
  omega

/-- After the special January 2015 commission, the first regular commission is
created in October 2022. -/
theorem first_regular_commission {y m : Nat} (h : CreatedIn y m) (hy : 2015 < y) :
    2022 ≤ y ∧ m = 10 := by
  unfold CreatedIn at h; omega

theorem created_2022 : CreatedIn 2022 10 := by decide

/-- Regular commissions recur exactly every ten years, matching Sec. 3's
"redistricted every ten years". -/
theorem recurs_every_ten_years {y : Nat} (hy : 2015 < y) :
    CreatedIn y 10 ↔ CreatedIn (y + redistrictingPeriodYears) 10 := by
  unfold CreatedIn redistrictingPeriodYears; omega

/-- No other year within the decade gets a commission. -/
theorem none_in_between {y k : Nat} (hy : 2015 < y) (h : CreatedIn y 10)
    (hk : 0 < k) (hk' : k < 10) : ¬ CreatedIn (y + k) 10 := by
  unfold CreatedIn at *; omega

/-- A regular commission sits two years after the decennial census it follows. -/
theorem two_years_after_census {y m : Nat} (h : CreatedIn y m) (hy : 2015 < y) :
    IsCensusYear (y - 2) := by
  unfold CreatedIn at h; unfold IsCensusYear; omega

/-- The proposal deadline always precedes the adoption deadline, leaving the
Board of Aldermen exactly 61 days (all of April and May). -/
theorem aldermen_have_61_days (y m : Nat) (h : CreatedIn y m) :
    (proposalDeadline y m).daysUntil (adoptionDeadline y m) = 61 := by
  unfold CreatedIn at h
  have hm : m = 1 ∨ m = 10 := by omega
  rcases hm with rfl | rfl <;>
    simp [proposalDeadline, adoptionDeadline, onDate, Date.daysUntil, Date.rataDie,
      Date.dayOfYear, daysBeforeMonth] <;> omega

/-- A regular commission's work is due in an odd-numbered year, i.e. a year in
which Sec. 5 holds a municipal election. -/
theorem adoption_year_is_odd {y : Nat} (h : CreatedIn y 10) (hy : 2015 < y) :
    (adoptionDeadline y 10).year % 2 = 1 := by
  unfold CreatedIn at h
  simp [adoptionDeadline, onDate]; omega

/-- ...and the deadline (31 May) falls before that year's election day, so the
new wards can be used at the very next municipal election. -/
theorem adoption_before_next_election (y m : Nat) (h : CreatedIn y m) :
    adoptionDeadline y m < electionDay (adoptionDeadline y m).year := by
  unfold CreatedIn at h
  have hm : m = 1 ∨ m = 10 := by omega
  rcases hm with rfl | rfl <;>
  · apply Date.lt_of_same_year
    · simp [adoptionDeadline, onDate, electionDay]
    · simp [adoptionDeadline, onDate, electionDay, nthWeekday, Date.dayOfYear, daysBeforeMonth]
      omega

end WardCommission

end Ansonia
