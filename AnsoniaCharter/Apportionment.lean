import AnsoniaCharter.Offices

/-!
# The Board of Apportionment and Taxation (Secs. 38–42)

> **Sec. 38.** In December 2014 the Mayor shall appoint, with the approval of
> the majority of the Board of Aldermen, a Board of Apportionment and Taxation,
> consisting of seven (7) members, two (2) of whom shall be appointed to serve
> for a term of two (2) years, two (2) of whom shall be appointed for a term of
> three (3) years, and three (3) of whom shall be appointed for a term of four
> (4) years.  Thereafter, in December of each succeeding year, commencing in
> December 2016, the Mayor shall appoint, with the approval of the Board of
> Aldermen, members of the Board of Apportionment and Taxation to succeed those
> members whose terms are expiring, for terms of three (3) years.
>
> Said board shall be divided equally between the two leading political parties
> and include at least one unaffiliated voters; and all vacancies in said board
> shall be filled from the political party in which the vacancy occurs, by
> nomination by the Mayor and confirmation by the Board of Aldermen, as
> provided for in section nine of this Act.
>
> Regular meetings of the Board of Apportionment and Taxation shall be held at
> least once a month.
-/

namespace Ansonia
namespace BAT

/-! ## Sec. 38 — size and staggered terms -/

/-- "consisting of seven (7) members". -/
def size : Nat := 7

/-- The first board, appointed December 2014: (members, term in years). -/
def initialCohorts : List (Nat × Nat) := [(2, 2), (2, 3), (3, 4)]

/-- Successors serve "for terms of three (3) years". -/
def successorTermYears : Nat := 3

/-- The year in which the first board is appointed. -/
def firstYear : Nat := 2014

/-- Members of the *first* board whose terms run out in December of `2014 + k`. -/
def initialExpiring (k : Nat) : Nat :=
  ((initialCohorts.filter (fun c => c.2 == k)).map (·.1)).sum

/-- Seats whose terms run out — and which are therefore refilled for three
years — in December of year `2014 + k`. -/
def expiring : Nat → Nat
  | 0 | 1 => 0
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | k + 5 => expiring (k + 2)

/-- `expiring` is exactly what Sec. 38 prescribes: the seats that fall vacant
in a given December are those of the first board whose initial terms end then,
together with the seats filled three years earlier. -/
theorem expiring_rule (k : Nat) :
    expiring k = initialExpiring k + (if successorTermYears ≤ k then expiring (k - successorTermYears) else 0) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k + 5 =>
    have h0 : initialExpiring (k + 5) = 0 := by
      simp [initialExpiring, initialCohorts]
    have h1 : k + 5 - successorTermYears = k + 2 := by unfold successorTermYears; omega
    have h2 : successorTermYears ≤ k + 5 := by unfold successorTermYears; omega
    rw [h0, ite_eq_left h2, h1]
    simp [expiring]

/-- The first board fills all seven seats. -/
theorem initial_board_is_full : (initialCohorts.map (·.1)).sum = size := by decide

theorem expiring_add_three (k : Nat) : expiring (k + 5) = expiring (k + 2) := by
  simp [expiring]

/-- From December 2016 on, the seats expiring each year follow the repeating
pattern 2, 2, 3. -/
theorem expiring_closed_form : ∀ k, expiring (k + 2) = if k % 3 = 2 then 3 else 2
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by
    have h := expiring_closed_form k
    have e : (k + 3) % 3 = k % 3 := by omega
    rw [show k + 3 + 2 = k + 5 from rfl, expiring_add_three, h, e]

/-- "commencing in December 2016": nobody's term expires before then. -/
theorem none_expire_before_2016 : expiring 0 = 0 ∧ expiring 1 = 0 := by decide

/-- Never more than three seats turn over in one year... -/
theorem at_most_three_turn_over (k : Nat) : expiring k ≤ 3 := by
  match k with
  | 0 | 1 => decide
  | k + 2 => rw [expiring_closed_form]; split <;> decide

/-- ...and from 2016 on at least two do, every year. -/
theorem at_least_two_turn_over (k : Nat) : 2 ≤ expiring (k + 2) := by
  rw [expiring_closed_form]; split <;> decide

/-- Over any three consecutive years (from 2016 on) all seven seats come up
exactly once. -/
theorem whole_board_every_three_years (k : Nat) :
    expiring (k + 2) + expiring (k + 3) + expiring (k + 4) = size := by
  rw [show k + 3 = (k + 1) + 2 from rfl, show k + 4 = (k + 2) + 2 from rfl]
  simp only [expiring_closed_form, size]
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h
  · have h1 : (k + 1) % 3 = 1 := by omega
    have h2 : (k + 2) % 3 = 2 := by omega
    simp [h, h1, h2]
  · have h1 : (k + 1) % 3 = 2 := by omega
    have h2 : (k + 2) % 3 = 0 := by omega
    simp [h, h1, h2]
  · have h1 : (k + 1) % 3 = 0 := by omega
    have h2 : (k + 2) % 3 = 1 := by omega
    simp [h, h1, h2]

/-- Members of the first board still serving on their original terms after the
December appointments of year `2014 + k`. -/
def initialRemaining (k : Nat) : Nat :=
  ((initialCohorts.filter (fun c => decide (k < c.2))).map (·.1)).sum

/-- Successor members (three-year terms) serving after the December
appointments of year `2014 + k`: those appointed this December or in either of
the two before. -/
def successorsSeated (k : Nat) : Nat :=
  expiring k + (if 1 ≤ k then expiring (k - 1) else 0) + (if 2 ≤ k then expiring (k - 2) else 0)

/-- Members seated after the December appointments of year `2014 + k`. -/
def seated (k : Nat) : Nat := initialRemaining k + successorsSeated k

/-- **The staggering works.**  In every year from 2014 on, forever, the board
has exactly seven seated members. -/
theorem always_seven_seated (k : Nat) : seated k = size := by
  match k with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    have h0 : initialRemaining (k + 4) = 0 := by
      simp [initialRemaining, initialCohorts]
    have h := whole_board_every_three_years k
    simp only [seated, successorsSeated, h0]
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 2 = k + 2 := by omega
    rw [ite_eq_left (by omega), ite_eq_left (by omega), e1, e2]
    omega

/-- The Sec. 38 board as a `BoardSpec`, in its steady state. -/
def spec : BoardSpec := { size := 7, termYears := 3, cohorts := [2, 2, 3] }

theorem spec_coherent : spec.Coherent := by decide

/-! ### Sec. 9 and Sec. 38 disagree

Sec. 9 still describes "a Board of Apportionment and Taxation, composed of
twelve (12) members, four (4) of whom shall be appointed each year to serve for
the term of three (3) years".  Sec. 38, as revised, makes it seven.  Each
description is internally coherent; they cannot both be true of one board. -/

/-- No board satisfies both Sec. 9 and Sec. 38. -/
theorem sec9_sec38_conflict :
    ¬ ∃ b : BoardSpec, b.size = Sec9.apportionmentAndTaxation.size ∧ b.size = spec.size := by
  rintro ⟨b, h9, h38⟩
  rw [h9] at h38
  revert h38; decide

/-- Nor do the yearly appointments agree: Sec. 9 has four seats filled every
year; under Sec. 38 it is never four. -/
theorem sec9_sec38_cohorts_conflict (k : Nat) : expiring k ≠ 4 := by
  have := at_most_three_turn_over k; omega

/-! ## Sec. 38 — party balance -/

/-- "divided equally between the two leading political parties and include at
least one unaffiliated voters". -/
structure LawfulComposition (c : Composition) : Prop where
  seven : c.size = size
  equal : c.EquallyDivided
  unaffiliated : 1 ≤ c.unaffiliated

/-- Neither leading party can hold more than three of the seven seats. -/
theorem leading_party_at_most_three {c : Composition} (h : LawfulComposition c) :
    c.partyA ≤ 3 ∧ c.partyB ≤ 3 := by
  obtain ⟨h7, he, hu⟩ := h
  unfold Composition.size size at h7
  unfold Composition.EquallyDivided at he
  omega

/-- Seven is odd and the two leading parties are equal, so the members who
belong to neither leading party are odd in number. -/
theorem outsiders_are_odd {c : Composition} (h : LawfulComposition c) :
    (c.unaffiliated + c.other) % 2 = 1 := by
  obtain ⟨h7, he, _⟩ := h
  unfold Composition.size size at h7
  unfold Composition.EquallyDivided at he
  omega

/-- If no minor-party members sit, there are exactly four lawful make-ups:
3–3–1, 2–2–3, 1–1–5 and 0–0–7 (party A – party B – unaffiliated). -/
theorem compositions_classified {c : Composition} (h : LawfulComposition c) (ho : c.other = 0) :
    (c.partyA = 3 ∧ c.partyB = 3 ∧ c.unaffiliated = 1) ∨
    (c.partyA = 2 ∧ c.partyB = 2 ∧ c.unaffiliated = 3) ∨
    (c.partyA = 1 ∧ c.partyB = 1 ∧ c.unaffiliated = 5) ∨
    (c.partyA = 0 ∧ c.partyB = 0 ∧ c.unaffiliated = 7) := by
  obtain ⟨h7, he, hu⟩ := h
  unfold Composition.size size at h7
  unfold Composition.EquallyDivided at he
  omega

/-- The most partisan lawful board: three, three, and one unaffiliated member
who holds the balance. -/
example : LawfulComposition { partyA := 3, partyB := 3, unaffiliated := 1 } :=
  ⟨by decide, by decide, by decide⟩

/-- A seven-member board split 4–3 between the parties, as Sec. 9's "as nearly
as possible equally" would produce, is not lawful under Sec. 38. -/
example : ¬ LawfulComposition { partyA := 4, partyB := 3 } := fun h => by
  have := h.equal; revert this; decide

/-! ## Sec. 40 — chairman, quorum, voting

> Said Board of Apportionment and Taxation, at its first meeting after the
> first day of January in each year, shall appoint a chairman, who shall, when
> present, preside at all meetings of said board.  At all meetings of said
> board four (4) members shall constitute a quorum, and the concurrence of four
> (4) votes shall be necessary for the transaction of business.  Whenever any
> meeting of the board has been regularly called, and no quorum shall be
> present, the Mayor may issue a warrant signed by him, directed to the state
> marshal of New Haven County or some one of his deputies, or to either of the
> constables, to arrest and bring into such meeting a sufficient number to
> constitute a quorum.  The members of said board before entering upon their
> duties shall be sworn to a faithful discharge thereof, and any member of said
> board, who shall, while holding office, directly or indirectly, take or
> bargain for any fee, compensation, or reward, to influence his official vote
> or action upon any resolution or matter pending before said board, shall,
> upon conviction thereof, pay a fine of five hundred dollars, and be removed
> by the Mayor from office, and be forever disqualified from holding any office
> of trust or profit in said city.
-/

def quorum : Nat := 4
def concurrence : Nat := 4

/-- The board transacts business. -/
def Transacts (t : Tally) : Prop :=
  t.present ≤ size ∧ quorum ≤ t.present ∧ concurrence ≤ t.yeas

instance (t : Tally) : Decidable (Transacts t) := by unfold Transacts; infer_instance

/-- The Mayor may issue an arrest warrant to compel a quorum. -/
def MayorMayCompelAttendance (regularlyCalled : Bool) (present : Nat) : Prop :=
  regularlyCalled = true ∧ present < quorum

/-- The consequences of bribery for a member of this board. -/
def briberyConsequence : Aldermen.BriberyConsequence :=
  { fine := 500, removedFromOffice := true, disqualifiedForever := true }

/-- The quorum is a bare majority of the seven. -/
theorem quorum_is_majority : quorum = majorityOf size := by decide

/-- Unlike the Board of Aldermen, this board acts only by a majority of its
*whole membership*, however many attend. -/
theorem acts_by_absolute_majority {t : Tally} (h : Transacts t) : IsMajorityOf t.yeas size := by
  obtain ⟨_, _, hc⟩ := h
  unfold concurrence at hc; unfold IsMajorityOf size; omega

/-- At a bare-quorum meeting, business requires unanimity. -/
theorem bare_quorum_needs_unanimity {t : Tally} (h : Transacts t) (hq : t.present = quorum) :
    t.Unanimous := by
  obtain ⟨_, _, hc⟩ := h
  unfold concurrence at hc; unfold quorum at hq
  unfold Tally.Unanimous; unfold Tally.present at *; omega

/-- Any two votes that carry share at least one member, so the board cannot
adopt contradictory measures through disjoint coalitions. -/
theorem carrying_coalitions_overlap {t₁ t₂ : Tally} (h₁ : Transacts t₁) (h₂ : Transacts t₂) :
    size < t₁.yeas + t₂.yeas := by
  have := h₁.2.2; have := h₂.2.2
  unfold concurrence at *; unfold size; omega

/-- **No party can act alone.**  Under Sec. 38 each leading party holds at most
three seats; Sec. 40 requires four concurring votes.  So every action of the
board needs a vote from outside any one party. -/
theorem no_party_acts_alone {c : Composition} (h : LawfulComposition c) :
    c.partyA < concurrence ∧ c.partyB < concurrence := by
  have := leading_party_at_most_three h
  unfold concurrence; omega

/-- Four members staying away deny a quorum (which is why the Mayor is given
the power to have absentees arrested). -/
theorem four_absentees_block (t : Tally) (h : t.present ≤ size - 4) : ¬ Transacts t := by
  rintro ⟨_, hq, _⟩
  unfold size at h; unfold quorum at hq; omega

/-! ## Secs. 41–42 — clerk, records, information

> **Sec. 41.** The clerk of said city shall also be clerk of said Board of
> Apportionment and Taxation and shall make and keep in suitable books records
> of all the votes and proceedings of said board, which shall at all times be
> open to public inspection ...
>
> **Sec. 42.** Said Board of Apportionment and Taxation shall have full power
> to require the different city officers to furnish all the information which
> they may possess ... and it is hereby made the duty of all the city officers
> to furnish and exhibit the same when so required.
-/

/-- Sec. 41: who keeps the board's records. -/
def clerk : Office := .townAndCityClerk

/-- Sec. 41: the records are "at all times ... open to public inspection". -/
def recordsOpenToPublic : Bool := true

/-- Sec. 42: a city officer must furnish what the board requires of him. -/
def OfficerMustFurnish (requiredByBoard : Bool) : Prop := requiredByBoard = true

/-! ## Sec. 39 — transfers of appropriations

> The Board of Apportionment and Taxation shall be required to make
> recommendations on all transfers of budgetary appropriations that constitute
> a net increase of a department's overall budget. ...  Recommendations on
> transfers of budgetary appropriations made by the Board of Apportionment and
> Taxation shall be submitted to the Board of Aldermen and shall appear on the
> agenda of the next regular meeting of the Board of Aldermen, unless a special
> meeting of the Board of Aldermen is called for that purpose.
>
> The Board of Aldermen may alter any recommendation of the Board of
> Apportionment and Taxation by a vote of two-thirds of its present and voting
> members.  Recommendations not acted on shall be deemed approved by the Board
> of Aldermen.
>
> Transfers of appropriations within a given department, which do not
> constitute a net increase in a department's budget, shall not be reviewed by
> the Board of Apportionment and Taxation or Board of Aldermen.  Such transfers
> shall be reviewed exclusively by the Comptroller and approved or denied in
> writing by the Mayor.
>
> In the event of an emergency, as defined in this section, a budgetary
> transfer may be approved by joint approval of the Mayor, Chairman of the
> Board of Apportionment and Taxation and President of the Board of Aldermen.
>
> An emergency situation is defined as one in which the requested transfer is
> needed immediately to protect the health and safety of the residents of the
> City of Ansonia, and in which it would be impractical to call a meeting of
> the Board of Apportionment and Taxation and Board of Aldermen for the purpose
> of making recommendations to approve the request.
-/

/-- A proposed transfer of appropriations. -/
structure Transfer where
  /-- The money stays within a single department. -/
  withinOneDepartment : Bool
  /-- It is a net increase of some department's overall budget. -/
  netIncreaseToADepartment : Bool
  deriving DecidableEq, Repr

/-- Who reviews a transfer in the ordinary course. -/
inductive Route
  /-- Recommendation by the Board of Apportionment and Taxation, then the Board of Aldermen. -/
  | boardsReview
  /-- Review by the Comptroller, approval or denial in writing by the Mayor. -/
  | comptrollerAndMayor
  deriving DecidableEq, Repr

/-- The ordinary route Sec. 39 prescribes, where it prescribes one. -/
def Transfer.route (t : Transfer) : Option Route :=
  if t.netIncreaseToADepartment then some .boardsReview
  else if t.withinOneDepartment then some .comptrollerAndMayor
  else none

/-- An emergency, as Sec. 39 defines it. -/
structure Emergency where
  neededImmediatelyForHealthAndSafety : Bool
  impracticalToConveneBoards : Bool
  deriving DecidableEq, Repr

def Emergency.Qualifies (e : Emergency) : Prop :=
  e.neededImmediatelyForHealthAndSafety = true ∧ e.impracticalToConveneBoards = true

/-- The three officials whose joint approval suffices in an emergency. -/
structure JointApproval where
  mayor : Bool
  chairmanOfBAT : Bool
  presidentOfAldermen : Bool
  deriving DecidableEq, Repr

def EmergencyTransferApproved (e : Emergency) (a : JointApproval) : Prop :=
  e.Qualifies ∧ a.mayor = true ∧ a.chairmanOfBAT = true ∧ a.presidentOfAldermen = true

/-- What the Board of Aldermen does with a recommendation. -/
inductive AldermenResponse
  | notActedOn
  | acceptedAsRecommended
  /-- A motion to alter, with the vote on it. -/
  | motionToAlter (t : Tally)
  deriving Repr

/-- The recommendation stands as the board made it. -/
def RecommendationStands : AldermenResponse → Prop
  | .notActedOn => True
  | .acceptedAsRecommended => True
  | .motionToAlter t => ¬ IsTwoThirdsOf t.yeas t.voting

/-- Inaction approves: the Board of Aldermen cannot kill a transfer by never
taking it up. -/
theorem inaction_approves : RecommendationStands .notActedOn := trivial

/-- A simple majority of aldermen cannot rewrite the recommendation. -/
theorem majority_cannot_alter : RecommendationStands (.motionToAlter { yeas := 5, nays := 4 }) := by
  simp only [RecommendationStands]; decide

/-- Any one of the three officials can refuse an emergency transfer. -/
theorem emergency_needs_all_three (e : Emergency) (a : JointApproval)
    (h : EmergencyTransferApproved e a) :
    a = { mayor := true, chairmanOfBAT := true, presidentOfAldermen := true } := by
  obtain ⟨_, h1, h2, h3⟩ := h
  cases a; simp_all

/-- Every transfer that enlarges a department goes before the two boards. -/
theorem increases_go_to_boards (t : Transfer) (h : t.netIncreaseToADepartment = true) :
    t.route = some .boardsReview := by
  simp [Transfer.route, h]

/-- **A gap.**  Sec. 39 covers transfers that enlarge a department (boards)
and transfers within a department that do not (Comptroller and Mayor).  It says
nothing about a transfer that leaves one department without enlarging any —
for example a transfer out of a department into a non-departmental account. -/
theorem route_not_exhaustive :
    ∃ t : Transfer, t.route = none :=
  ⟨{ withinOneDepartment := false, netIncreaseToADepartment := false }, rfl⟩

/-- That is the only uncovered case. -/
theorem route_none_iff (t : Transfer) :
    t.route = none ↔ t.withinOneDepartment = false ∧ t.netIncreaseToADepartment = false := by
  cases t with
  | mk w n => cases w <;> cases n <;> simp [Transfer.route]

end BAT
end Ansonia
