/-!
# Calendar

The Charter fixes many dates by rule rather than by number: "the Tuesday
following the first Monday of November", "the Second Monday in February", "the
first Monday of January next succeeding his election".  To reason about those
rules for *every* year we need a real (proleptic Gregorian) calendar.

Days of the week are residues mod 7 with `0 = Sunday`, so that `omega` can
reason about them directly.
-/

namespace Ansonia

/-! ## Weekdays -/

/-! A day of the week is a natural number read mod 7 (`0 = Sunday`). -/

namespace Weekday
def sunday : Nat := 0
def monday : Nat := 1
def tuesday : Nat := 2
def wednesday : Nat := 3
def thursday : Nat := 4
def friday : Nat := 5
def saturday : Nat := 6
end Weekday

/-! ## Years and months -/

/-- Gregorian leap-year rule. -/
def IsLeap (y : Nat) : Prop := (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0

instance (y : Nat) : Decidable (IsLeap y) := by unfold IsLeap; infer_instance

/-- Length of February in year `y`. -/
def febLength (y : Nat) : Nat := if IsLeap y then 29 else 28

theorem febLength_cases (y : Nat) : febLength y = 28 ∨ febLength y = 29 := by
  unfold febLength; split <;> simp

/-- Number of days in year `y` that precede the first day of month `m`
(`1 = January`). -/
def daysBeforeMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 0
  | 2 => 31
  | 3 => 31 + febLength y
  | 4 => 62 + febLength y
  | 5 => 92 + febLength y
  | 6 => 123 + febLength y
  | 7 => 153 + febLength y
  | 8 => 184 + febLength y
  | 9 => 215 + febLength y
  | 10 => 245 + febLength y
  | 11 => 276 + febLength y
  | 12 => 306 + febLength y
  | _ => 337 + febLength y

/-- Number of days in the proleptic Gregorian calendar before 1 January of
year `y` (so that 1 January of year 1 is day 1, a Monday). -/
def daysBeforeYear (y : Nat) : Nat :=
  365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400

/-! ## Dates -/

/-- A calendar date. -/
structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

namespace Date

/-- Ordinal day within the year (1 January = 1). -/
def dayOfYear (d : Date) : Nat := daysBeforeMonth d.year d.month + d.day

/-- Rata Die day number: 1 January of year 1 is day 1. -/
def rataDie (d : Date) : Nat := daysBeforeYear d.year + d.dayOfYear

/-- Day of the week (`0 = Sunday`). -/
def weekday (d : Date) : Nat := d.rataDie % 7

instance : LE Date := ⟨fun a b => a.rataDie ≤ b.rataDie⟩
instance : LT Date := ⟨fun a b => a.rataDie < b.rataDie⟩
instance (a b : Date) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rataDie ≤ b.rataDie))
instance (a b : Date) : Decidable (a < b) := inferInstanceAs (Decidable (a.rataDie < b.rataDie))

theorem le_def {a b : Date} : a ≤ b ↔ a.rataDie ≤ b.rataDie := Iff.rfl
theorem lt_def {a b : Date} : a < b ↔ a.rataDie < b.rataDie := Iff.rfl

/-- Number of days from `a` to `b` (zero if `b` is earlier). -/
def daysUntil (a b : Date) : Nat := b.rataDie - a.rataDie

theorem weekday_lt (d : Date) : d.weekday < 7 := by
  unfold weekday; omega

end Date

/-! ### Sanity checks against known dates -/

/-- 4 November 2025 (a municipal election day) was a Tuesday. -/
example : (Date.mk 2025 11 4).weekday = Weekday.tuesday := by decide

/-- 1 January 2000 was a Saturday. -/
example : (Date.mk 2000 1 1).weekday = Weekday.saturday := by decide

/-- 29 February 2024 was a Thursday. -/
example : (Date.mk 2024 2 29).weekday = Weekday.thursday := by decide

/-- 1 July 2014 was a Tuesday. -/
example : (Date.mk 2014 7 1).weekday = Weekday.tuesday := by decide

/-! ## "The n-th such-and-such-day of the month" -/

/-- The `n`-th (`n ≥ 1`) occurrence of weekday `wd` in month `m` of year `y`. -/
def nthWeekday (y m : Nat) (wd : Nat) (n : Nat) : Date :=
  { year := y, month := m,
    day := 1 + (wd + 7 - (Date.mk y m 1).weekday) % 7 + 7 * (n - 1) }

/-- `nthWeekday` really does land on the requested weekday. -/
theorem nthWeekday_weekday (y m : Nat) {wd : Nat} (hwd : wd < 7) (n : Nat) :
    (nthWeekday y m wd n).weekday = wd := by
  simp only [nthWeekday, Date.weekday, Date.rataDie, Date.dayOfYear]
  omega

/-- The `n`-th such weekday falls in the `n`-th week of the month:
days `7(n-1)+1` through `7n`. -/
theorem nthWeekday_day_range (y m : Nat) (wd : Nat) {n : Nat} (hn : 0 < n) :
    7 * (n - 1) + 1 ≤ (nthWeekday y m wd n).day ∧ (nthWeekday y m wd n).day ≤ 7 * n := by
  simp only [nthWeekday]
  omega

@[simp] theorem nthWeekday_year (y m : Nat) (wd : Nat) (n : Nat) :
    (nthWeekday y m wd n).year = y := rfl

@[simp] theorem nthWeekday_month (y m : Nat) (wd : Nat) (n : Nat) :
    (nthWeekday y m wd n).month = m := rfl

/-- The second Tuesday of March 2026 is 10 March. -/
example : nthWeekday 2026 3 Weekday.tuesday 2 = ⟨2026, 3, 10⟩ := by decide

/-! ## Election day -/

/-- "the Tuesday following the first Monday of November" of year `y`. -/
def electionDay (y : Nat) : Date :=
  { year := y, month := 11, day := (nthWeekday y 11 Weekday.monday 1).day + 1 }

theorem electionDay_weekday (y : Nat) : (electionDay y).weekday = Weekday.tuesday := by
  simp only [electionDay, nthWeekday, Date.weekday, Date.rataDie, Date.dayOfYear,
    Weekday.monday, Weekday.tuesday]
  omega

/-- Election day always falls on 2–8 November. -/
theorem electionDay_range (y : Nat) : 2 ≤ (electionDay y).day ∧ (electionDay y).day ≤ 8 := by
  simp only [electionDay, nthWeekday, Weekday.monday]
  omega

/-- It is *not* simply "the first Tuesday of November": when 1 November is a
Tuesday (as in 2022), the first Tuesday is the 1st but election day is the 8th. -/
example : electionDay 2022 = ⟨2022, 11, 8⟩ ∧ nthWeekday 2022 11 Weekday.tuesday 1 = ⟨2022, 11, 1⟩ := by
  decide

example : electionDay 2025 = ⟨2025, 11, 4⟩ := by decide

/-! ## Month arithmetic used elsewhere -/

/-- A fixed month-and-day in year `y`. -/
def onDate (y m d : Nat) : Date := ⟨y, m, d⟩

theorem dayOfYear_onDate (y m d : Nat) : (onDate y m d).dayOfYear = daysBeforeMonth y m + d := rfl

/-- Within one year, dates compare by ordinal day. -/
theorem Date.lt_of_same_year {a b : Date} (hy : a.year = b.year)
    (h : a.dayOfYear < b.dayOfYear) : a < b := by
  simp only [Date.lt_def, Date.rataDie, hy]; omega

theorem Date.le_of_same_year {a b : Date} (hy : a.year = b.year)
    (h : a.dayOfYear ≤ b.dayOfYear) : a ≤ b := by
  simp only [Date.le_def, Date.rataDie, hy]; omega

end Ansonia

namespace Ansonia

/-! ## Year lengths -/

/-- A year has `337 + febLength` days (365 or 366). -/
theorem daysBeforeYear_succ {y : Nat} (hy : 1 ≤ y) :
    daysBeforeYear (y + 1) = daysBeforeYear y + 337 + febLength y := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have h1 : (z + 1) / 100 ≤ (z + 1) / 4 := by omega
  have h2 : z / 100 ≤ z / 4 := by omega
  have e4 : (z + 1) / 4 = z / 4 + (if (z + 1) % 4 = 0 then 1 else 0) := by split <;> omega
  have e100 : (z + 1) / 100 = z / 100 + (if (z + 1) % 100 = 0 then 1 else 0) := by split <;> omega
  have e400 : (z + 1) / 400 = z / 400 + (if (z + 1) % 400 = 0 then 1 else 0) := by split <;> omega
  have d1 : (z + 1) % 100 = 0 → (z + 1) % 4 = 0 := by omega
  have d2 : (z + 1) % 400 = 0 → (z + 1) % 100 = 0 := by omega
  simp only [daysBeforeYear, febLength, IsLeap, Nat.add_sub_cancel]
  rw [e4, e100, e400] at *
  by_cases c4 : (z + 1) % 4 = 0 <;> by_cases c100 : (z + 1) % 100 = 0 <;>
    by_cases c400 : (z + 1) % 400 = 0 <;> simp [c4, c100, c400] at * <;> omega

/-- 1 January of the following year, as a day count from the current year. -/
theorem rataDie_next_year {y : Nat} (hy : 1 ≤ y) (m d : Nat) :
    (Date.mk (y + 1) m d).rataDie
      = daysBeforeYear y + 337 + febLength y + daysBeforeMonth (y + 1) m + d := by
  simp only [Date.rataDie, Date.dayOfYear, daysBeforeYear_succ hy]
  omega

end Ansonia
