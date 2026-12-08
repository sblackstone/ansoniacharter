import AnsoniaCharter.Wards

/-!
# Municipal elections and terms of office (Sec. 5)

> **Sec. 5.** All elections hereafter held within the City and Town of Ansonia
> shall be held pursuant to the provisions of the general election laws of this
> state.
>
> On the Tuesday following the first Monday of November of each odd-numbered
> year, the electors of the several wards of said city shall elect from their
> number three (3) aldermen, who shall be residents and electors of their
> representative wards at the time of their election, and at said meeting the
> electors of said city, voting in their respective wards, shall elect from
> their number a Mayor, town and city clerk, a treasurer, a board of education,
> five (5) constables, and such other officers as the laws of this state shall
> prescribe for election at said time, all of whom, except the board of
> education, shall hold their offices for the term of two (2) years from the
> first day of December next succeeding their election and until their
> successors are elected and qualified, except that the town and city clerk
> shall hold his office for the term of two (2) years from the first Monday of
> January next succeeding his election and until his successor is elected and
> qualified.

## A reading that has to be chosen

"the electors of the several wards ... shall elect from their number three (3)
aldermen" can be read two ways:

* **per ward** — each of the three wards elects three aldermen, for a board of
  nine; or
* **in total** — the three wards together elect three aldermen, one each.

This file takes the per-ward reading (`aldermenPerWard = 3`).  The choice is
not arbitrary: `AnsoniaCharter/Aldermen.lean` proves that the in-total reading
makes Sec. 148's emergency procedure ("if seven of the members of said board
are present") impossible ever to use.
-/

namespace Ansonia

/-- Sec. 5: municipal elections are held in odd-numbered years. -/
def IsMunicipalElectionYear (y : Nat) : Prop := y % 2 = 1

instance (y : Nat) : Decidable (IsMunicipalElectionYear y) := by
  unfold IsMunicipalElectionYear; infer_instance

/-- Sec. 5: each ward elects "three (3) aldermen" (per-ward reading). -/
def aldermenPerWard : Nat := 3

/-- The size of the Board of Aldermen: "composed of all the Aldermen" (Sec. 11.A). -/
def boardOfAldermenSize : Nat := wardCount * aldermenPerWard

theorem boardOfAldermenSize_eq : boardOfAldermenSize = 9 := by decide

/-- Sec. 5: "five (5) constables". -/
def constableCount : Nat := 5

/-- The offices Sec. 5 fills at the municipal election. -/
inductive ElectiveOffice
  | mayor
  /-- An alderman for the given ward. -/
  | alderman (ward : Nat)
  | townAndCityClerk
  | treasurer
  | boardOfEducation
  | constable
  deriving DecidableEq, Repr

namespace ElectiveOffice

/-- Sec. 5: the term is two years (for every office the section gives a term to). -/
def termYears : Nat := 2

/-- The day the term begins, for someone elected in year `y`.  Sec. 5 expressly
excepts the board of education, whose terms it leaves to state law. -/
def termStart (o : ElectiveOffice) (y : Nat) : Option Date :=
  match o with
  | boardOfEducation => none
  | townAndCityClerk => some (nthWeekday (y + 1) 1 Weekday.monday 1)
  | _ => some (onDate y 12 1)

/-- The day the two-year term runs out (the holder then holds over "until
[his] successors are elected and qualified"). -/
def termEnd (o : ElectiveOffice) (y : Nat) : Option Date :=
  o.termStart (y + termYears)

/-- Who may be elected.  Aldermen must be "residents and electors of their
representative wards at the time of their election"; everyone else is chosen
by the city's electors "from their number". -/
def Eligible (o : ElectiveOffice) (p : Person) : Prop :=
  match o with
  | alderman w => p.ResidentElectorOfWard w
  | _ => p.ResidentElector

end ElectiveOffice

open ElectiveOffice

/-! ## Consequences -/

/-- Municipal elections are two years apart. -/
theorem next_election_year {y : Nat} (h : IsMunicipalElectionYear y) :
    ¬ IsMunicipalElectionYear (y + 1) ∧ IsMunicipalElectionYear (y + 2) := by
  unfold IsMunicipalElectionYear at *; omega

/-- The term length equals the gap between elections, so terms neither overlap
nor leave a gap. -/
theorem term_matches_cycle {y : Nat} (h : IsMunicipalElectionYear y) :
    IsMunicipalElectionYear (y + termYears) := (next_election_year h).2

/-- Everyone except the clerk and the board of education takes office on
1 December, between 23 and 29 days after being elected. -/
theorem days_from_election_to_office (y : Nat) :
    23 ≤ (electionDay y).daysUntil (onDate y 12 1) ∧
    (electionDay y).daysUntil (onDate y 12 1) ≤ 29 := by
  simp [Date.daysUntil, Date.rataDie, Date.dayOfYear, onDate, electionDay, nthWeekday,
    daysBeforeMonth]
  omega

/-- The clerk's term begins on a Monday in the first week of January. -/
theorem clerk_term_start (y : Nat) :
    ∃ d, townAndCityClerk.termStart y = some d ∧ d.year = y + 1 ∧ d.month = 1 ∧
      d.weekday = Weekday.monday ∧ 1 ≤ d.day ∧ d.day ≤ 7 := by
  refine ⟨nthWeekday (y + 1) 1 Weekday.monday 1, rfl, rfl, rfl, ?_, ?_⟩
  · exact nthWeekday_weekday _ _ (by decide) _
  · have := nthWeekday_day_range (y + 1) 1 Weekday.monday (n := 1) (by decide)
    omega

/-- The clerk therefore takes office 31 to 37 days *after* the Mayor and
aldermen elected on the same day. -/
theorem clerk_starts_after_others {y : Nat} (hy : 1 ≤ y) :
    31 ≤ (onDate y 12 1).daysUntil (nthWeekday (y + 1) 1 Weekday.monday 1) ∧
    (onDate y 12 1).daysUntil (nthWeekday (y + 1) 1 Weekday.monday 1) ≤ 37 := by
  have hd := nthWeekday_day_range (y + 1) 1 Weekday.monday (n := 1) (by decide)
  have h0 : daysBeforeMonth (y + 1) 1 = 0 := rfl
  have h12 : daysBeforeMonth y 12 = 306 + febLength y := rfl
  simp only [Date.daysUntil, Date.rataDie, Date.dayOfYear, onDate, nthWeekday_year,
    nthWeekday_month, daysBeforeYear_succ hy, h0, h12]
  omega

/-- A successor has always been elected before a 1 December term runs out:
the election two years on falls 23–29 days before the term ends. -/
theorem successor_elected_before_term_ends (o : ElectiveOffice) (y : Nat)
    (ho : o ≠ boardOfEducation) (hc : o ≠ townAndCityClerk) :
    ∃ d, o.termEnd y = some d ∧ electionDay (y + termYears) < d := by
  refine ⟨onDate (y + termYears) 12 1, ?_, ?_⟩
  · cases o <;> simp_all [termEnd, termStart]
  · apply Date.lt_of_same_year
    · simp [onDate, electionDay]
    · simp [Date.dayOfYear, onDate, electionDay, nthWeekday, daysBeforeMonth]
      omega

/-- An alderman must live in the ward that elects him. -/
theorem alderman_lives_in_ward {w : Nat} {p : Person}
    (h : (alderman w).Eligible p) : p.ward = w := h.2

/-- Everyone eligible for any Sec. 5 office is a freeman (Sec. 4). -/
theorem eligible_is_freeman {o : ElectiveOffice} {p : Person} (h : o.Eligible p) :
    p.Freeman := by
  cases o <;> first | exact h.1.2 | exact h.2

end Ansonia
