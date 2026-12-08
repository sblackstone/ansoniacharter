/-!
# Basic vocabulary

Shared definitions used throughout the formalization of the Charter of the
City of Ansonia, Connecticut: money, vote thresholds, tallies and party balance.

Everything here is ordinary arithmetic on natural numbers.  The Charter's vote
thresholds ("a majority", "two-thirds", "one-third") are stated as predicates
(`IsMajorityOf`, `IsTwoThirdsOf`, `IsOneThirdOf`) and, equivalently, as the
least number of votes that meets them (`majorityOf`, `twoThirdsOf`).
-/

namespace Ansonia

/-- Whole U.S. dollars.  `Dollars` is shorthand for `Nat`, written as a macro
(rather than a definition) so that arithmetic decision procedures such as
`omega` see amounts of money as plain natural numbers. -/
macro "Dollars" : term => `(Nat)

/-! ## Vote thresholds -/

/-- `k` is *a majority* of `n`: strictly more than half. -/
def IsMajorityOf (k n : Nat) : Prop := n < 2 * k

/-- `k` is *two-thirds* of `n` (at least). -/
def IsTwoThirdsOf (k n : Nat) : Prop := 2 * n ≤ 3 * k

/-- `k` is *one-third* of `n` (at least). -/
def IsOneThirdOf (k n : Nat) : Prop := n ≤ 3 * k

instance (k n : Nat) : Decidable (IsMajorityOf k n) := by unfold IsMajorityOf; infer_instance
instance (k n : Nat) : Decidable (IsTwoThirdsOf k n) := by unfold IsTwoThirdsOf; infer_instance
instance (k n : Nat) : Decidable (IsOneThirdOf k n) := by unfold IsOneThirdOf; infer_instance

/-- The least number of votes that is a majority of `n`. -/
def majorityOf (n : Nat) : Nat := n / 2 + 1

/-- The least number of votes that is two-thirds of `n`. -/
def twoThirdsOf (n : Nat) : Nat := (2 * n + 2) / 3

theorem isMajorityOf_iff {k n : Nat} : IsMajorityOf k n ↔ majorityOf n ≤ k := by
  unfold IsMajorityOf majorityOf; omega

theorem isTwoThirdsOf_iff {k n : Nat} : IsTwoThirdsOf k n ↔ twoThirdsOf n ≤ k := by
  unfold IsTwoThirdsOf twoThirdsOf; omega

/-- Two-thirds of a non-empty body is in particular a majority of it. -/
theorem IsTwoThirdsOf.isMajorityOf {k n : Nat} (h : IsTwoThirdsOf k n) (hn : 0 < n) :
    IsMajorityOf k n := by
  unfold IsTwoThirdsOf at h; unfold IsMajorityOf; omega

/-- Two-thirds of *zero* votes is satisfied by zero votes, which is not a majority.
This edge case is why `IsTwoThirdsOf.isMajorityOf` needs `0 < n`. -/
theorem twoThirds_of_zero_not_majority : IsTwoThirdsOf 0 0 ∧ ¬ IsMajorityOf 0 0 := by
  decide

/-- Any two majorities of the same body overlap. -/
theorem majorities_overlap {a b n : Nat} (ha : IsMajorityOf a n) (hb : IsMajorityOf b n) :
    n < a + b := by
  unfold IsMajorityOf at ha hb; omega

/-- A threshold is monotone in the number of votes. -/
theorem IsMajorityOf.mono {k k' n : Nat} (h : IsMajorityOf k n) (hk : k ≤ k') :
    IsMajorityOf k' n := by
  unfold IsMajorityOf at *; omega

theorem IsTwoThirdsOf.mono {k k' n : Nat} (h : IsTwoThirdsOf k n) (hk : k ≤ k') :
    IsTwoThirdsOf k' n := by
  unfold IsTwoThirdsOf at *; omega

/-- A member of a list of natural numbers is at most the list's sum. -/
theorem le_sum_of_mem {l : List Nat} {v : Nat} (h : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-! ## Tallies -/

/-- The result of a vote in some body. -/
structure Tally where
  yeas : Nat
  nays : Nat
  /-- Members present who do not vote. -/
  abstaining : Nat := 0
  deriving DecidableEq, Repr

namespace Tally

/-- Members "present and voting". -/
def voting (t : Tally) : Nat := t.yeas + t.nays

/-- Members present. -/
def present (t : Tally) : Nat := t.yeas + t.nays + t.abstaining

/-- The vote is tied. -/
def Tied (t : Tally) : Prop := t.yeas = t.nays

instance (t : Tally) : Decidable t.Tied := by unfold Tied; infer_instance

/-- Every member present voted yea. -/
def Unanimous (t : Tally) : Prop := t.yeas = t.present

instance (t : Tally) : Decidable t.Unanimous := by unfold Unanimous; infer_instance

theorem voting_le_present (t : Tally) : t.voting ≤ t.present := by
  unfold voting present; omega

/-- A tie is only possible when an even number of votes is cast. -/
theorem Tied.even_voting {t : Tally} (h : t.Tied) : t.voting % 2 = 0 := by
  unfold Tied at h; unfold voting; omega

end Tally

/-! ## Party balance -/

/-- The party make-up of a board.  The Charter speaks only of "the two leading
political parties" and of "unaffiliated voters"; it never names a party. -/
structure Composition where
  /-- Members from one of the two leading political parties. -/
  partyA : Nat
  /-- Members from the other leading political party. -/
  partyB : Nat
  /-- Unaffiliated voters. -/
  unaffiliated : Nat := 0
  /-- Members of any other party. -/
  other : Nat := 0
  deriving DecidableEq, Repr

namespace Composition

def size (c : Composition) : Nat := c.partyA + c.partyB + c.unaffiliated + c.other

/-- The largest single-party bloc among the two leading parties. -/
def largestLeadingBloc (c : Composition) : Nat := max c.partyA c.partyB

/-- "divided ... equally between the two leading political parties". -/
def EquallyDivided (c : Composition) : Prop := c.partyA = c.partyB

/-- "as nearly as possible equally between the two (2) leading political
parties" (Sec. 9): the two blocs differ by at most one seat. -/
def NearlyEquallyDivided (c : Composition) : Prop :=
  c.partyA ≤ c.partyB + 1 ∧ c.partyB ≤ c.partyA + 1

instance (c : Composition) : Decidable c.EquallyDivided := by
  unfold EquallyDivided; infer_instance
instance (c : Composition) : Decidable c.NearlyEquallyDivided := by
  unfold NearlyEquallyDivided; infer_instance

end Composition

end Ansonia
