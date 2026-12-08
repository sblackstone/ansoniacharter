import AnsoniaCharter.Finance

/-!
# Contracts and purchases (Sec. 138)

> All contracts to be made or let for work to be done, or for supplies to be
> furnished to said city, except as in this Act otherwise provided, and all
> sales of personal property in the custody of the several departments or
> officers of said city, shall be made by direction of the Board of Aldermen.
> Whenever any work is necessary to be done to execute or perfect a particular
> undertaking or any supply is needful for any particular purpose, and the
> several parts of said work or supply shall together involve the expenditure
> of up to two thousand five hundred dollars, such purchase may be made by
> simple award of purchase order.  For expenditures of two thousand five
> hundred dollars to twenty five thousand, such purchase shall require
> solicitation of at least three bids, written or by telephone and followed up
> by a written bid.  For expenditures of more than twenty five thousand dollars
> a written contract for such work or supplies shall be made, under such
> regulations as the Board of Aldermen may by vote direct, which contract shall
> be founded on sealed bids or proposals, made in compliance with public
> notice, duly advertised by publication at least ten days before the time
> fixed for opening said bids or proposals.  If said board shall not deem it
> for the interest of the city to reject all bids, it shall award the contract
> to the lowest responsible bidder, provided, however, that if it shall not
> deem it practicable or for the best interests of the city to proceed as above
> required, for any particular work, or the obtaining of any particular
> supplies, it shall make a written statement to that effect, giving its
> reasons and the manner in which, in its opinion, the work should be done, or
> the supply obtained, and submit the statement to the Mayor.  The Mayor if he
> concurs, shall endorse his approval thereon, and said statement shall then be
> filed with the proper officer for reference, where it shall be, and remain
> subject to public inspection; and then, and not until then, the work may
> proceed or the supply may be obtained in the manner therein stated.
-/

namespace Ansonia
namespace Procurement

/-! ## The three tiers -/

/-- The three ways of buying. -/
inductive Method
  /-- "simple award of purchase order" -/
  | purchaseOrder
  /-- "solicitation of at least three bids, written or by telephone and followed up by a written bid" -/
  | threeBids
  /-- "a written contract ... founded on sealed bids or proposals" after public notice -/
  | sealedBids
  deriving DecidableEq, Repr

/-- The text of Sec. 138, tier by tier: does the sentence describing this
method cover an expenditure of `amount`? -/
def Method.Covers : Method → Dollars → Prop
  | .purchaseOrder, amount => amount ≤ 2500
  | .threeBids, amount => 2500 ≤ amount ∧ amount ≤ 25000
  | .sealedBids, amount => 25000 < amount

instance (m : Method) (a : Nat) : Decidable (m.Covers a) := by
  cases m <;> simp only [Method.Covers] <;> infer_instance

/-- How demanding a method is. -/
def Method.rank : Method → Nat
  | .purchaseOrder => 0
  | .threeBids => 1
  | .sealedBids => 2

/-- The lenient reading: at exactly \$2,500 a purchase order suffices. -/
def methodLenient (amount : Dollars) : Method :=
  if amount ≤ 2500 then .purchaseOrder else if amount ≤ 25000 then .threeBids else .sealedBids

/-- The strict reading: at exactly \$2,500 three bids are required. -/
def methodStrict (amount : Dollars) : Method :=
  if amount < 2500 then .purchaseOrder else if amount ≤ 25000 then .threeBids else .sealedBids

/-- "the several parts of said work or supply shall together involve the
expenditure of ...": an undertaking is measured by the sum of its parts. -/
def undertakingAmount (parts : List Dollars) : Dollars := parts.sum

/-- Sealed bids must be advertised "at least ten days before the time fixed
for opening". -/
def AdvertisementTimely (daysBeforeOpening : Nat) : Prop := 10 ≤ daysBeforeOpening

/-- At least three bids must be solicited in the middle tier. -/
def SolicitationSufficient (bidsSolicited : Nat) : Prop := 3 ≤ bidsSolicited

/-! ### What the tiers add up to -/

/-- Every amount is covered by some tier: there are no gaps. -/
theorem tiers_cover_everything (amount : Dollars) : ∃ m : Method, m.Covers amount := by
  by_cases h1 : amount ≤ 2500
  · exact ⟨.purchaseOrder, h1⟩
  · by_cases h2 : amount ≤ 25000
    · exact ⟨.threeBids, by simp only [Method.Covers]; omega⟩
    · exact ⟨.sealedBids, by simp only [Method.Covers]; omega⟩

/-- **The tiers overlap at exactly one amount.**  An expenditure of precisely
\$2,500 is both "up to two thousand five hundred dollars" (purchase order
allowed) and "two thousand five hundred dollars to twenty five thousand" (three
bids required).  No other amount falls in two tiers. -/
theorem tiers_overlap_only_at_2500 (amount : Dollars) (m₁ m₂ : Method) (hne : m₁ ≠ m₂)
    (h₁ : m₁.Covers amount) (h₂ : m₂.Covers amount) : amount = 2500 := by
  cases m₁ <;> cases m₂ <;> simp only [Method.Covers] at h₁ h₂ <;> first | omega | exact absurd rfl hne

theorem overlap_at_2500 : Method.purchaseOrder.Covers 2500 ∧ Method.threeBids.Covers 2500 := by
  decide

/-- The upper boundary has no such problem: exactly \$25,000 needs three bids,
not sealed bids. -/
theorem no_overlap_at_25000 :
    Method.threeBids.Covers 25000 ∧ ¬ Method.sealedBids.Covers 25000 := by decide

/-- The two readings differ at \$2,500 and nowhere else. -/
theorem readings_differ_only_at_2500 (amount : Dollars) :
    methodLenient amount ≠ methodStrict amount ↔ amount = 2500 := by
  unfold methodLenient methodStrict
  constructor
  · intro h
    by_cases h1 : amount < 2500
    · have : amount ≤ 2500 := by omega
      simp [h1, this] at h
    · by_cases h2 : amount ≤ 2500
      · omega
      · simp [h1, h2] at h
  · rintro rfl; decide

/-- Both readings always pick a method whose sentence covers the amount. -/
theorem readings_are_faithful (amount : Dollars) :
    (methodLenient amount).Covers amount ∧ (methodStrict amount).Covers amount := by
  unfold methodLenient methodStrict
  constructor
  · split
    · assumption
    · split <;> simp only [Method.Covers] <;> omega
  · split
    · simp only [Method.Covers]; omega
    · split <;> simp only [Method.Covers] <;> omega

/-- The required method never gets less demanding as the amount grows. -/
theorem method_monotone {a b : Dollars} (h : a ≤ b) :
    (methodStrict a).rank ≤ (methodStrict b).rank := by
  unfold methodStrict
  by_cases ha1 : a < 2500 <;> by_cases ha2 : a ≤ 25000 <;>
    by_cases hb1 : b < 2500 <;> by_cases hb2 : b ≤ 25000 <;>
    simp [ha1, ha2, hb1, hb2, Method.rank] <;> omega

/-- **Splitting does not help.**  Because an undertaking is measured by the
sum of its parts, the method required for the whole is at least as demanding
as the method any one part would need on its own. -/
theorem splitting_cannot_lower_the_tier (parts : List Dollars) (p : Dollars) (hp : p ∈ parts) :
    (methodStrict p).rank ≤ (methodStrict (undertakingAmount parts)).rank :=
  method_monotone (le_sum_of_mem hp)

/-- Eleven purchase orders of \$2,400 for one undertaking are a \$26,400
undertaking, and need sealed bids. -/
example : methodStrict 2400 = .purchaseOrder ∧
    methodStrict (undertakingAmount (List.replicate 11 2400)) = .sealedBids := by decide

/-- Every sealed-bid contract is a written contract over \$1,000, so the Mayor
must sign it (Sec. 8(12)). -/
theorem sealed_bid_contracts_need_mayor (amount : Dollars) (h : Method.sealedBids.Covers amount) :
    Mayor.MayorMustSign (.writtenContract amount) := by
  simp only [Method.Covers] at h
  simp only [Mayor.MayorMustSign]; omega

/-! ## Bids and the award

> ... No bid shall be accepted from or contract awarded to any person who is in
> arrears to the city upon debt or contract, or who is a defaulter as surety or
> otherwise upon any obligation to the city. ...  Whenever proposals for
> furnishing supplies or doing work are invited by advertisement by any
> department or officer, such department or officer is directed to require, as
> a condition precedent to the reception of any proposal, the deposit with the
> Mayor of a check drawn to the order of the Mayor and certified by some
> reliable bank.  Such checks shall accompany the proposal, and be for an
> amount of not less than five per centum of the amount required by said bid
> to be paid by the city ...
-/

/-- A sealed bid. -/
structure Bid where
  bidder : String
  /-- The amount the city would pay. -/
  amount : Dollars
  /-- The certified cheque deposited with the Mayor. -/
  deposit : Dollars
  /-- The board regards the bidder as "responsible". -/
  responsible : Bool
  /-- "in arrears to the city upon debt or contract, or ... a defaulter". -/
  inArrearsOrDefault : Bool
  deriving DecidableEq, Repr

/-- The deposit is "not less than five per centum" of the bid. -/
def Bid.DepositSufficient (b : Bid) : Prop := b.amount ≤ 20 * b.deposit

/-- The bid may be received and the bidder may be awarded the contract. -/
def Bid.Acceptable (b : Bid) : Prop :=
  b.responsible = true ∧ b.inArrearsOrDefault = false ∧ b.DepositSufficient

instance (b : Bid) : Decidable b.Acceptable := by
  unfold Bid.Acceptable Bid.DepositSufficient; infer_instance

/-- The lowest bid in a list (the earlier bid winning a tie — the Charter does
not say how ties are broken). -/
def lowestOf : List Bid → Option Bid
  | [] => none
  | b :: rest =>
    match lowestOf rest with
    | none => some b
    | some x => if b.amount ≤ x.amount then some b else some x

/-- "it shall award the contract to the lowest responsible bidder". -/
def award (bids : List Bid) : Option Bid :=
  lowestOf (bids.filter (fun b => decide b.Acceptable))

theorem lowestOf_mem {l : List Bid} {w : Bid} (h : lowestOf l = some w) : w ∈ l := by
  induction l generalizing w with
  | nil => simp [lowestOf] at h
  | cons b rest ih =>
    simp only [lowestOf] at h
    cases hr : lowestOf rest with
    | none => simp [hr] at h; simp [h]
    | some x =>
      simp only [hr] at h
      split at h
      · simp at h; simp [h]
      · simp at h; subst h; exact List.mem_cons_of_mem _ (ih hr)

theorem lowestOf_le {l : List Bid} {w : Bid} (h : lowestOf l = some w) :
    ∀ b ∈ l, w.amount ≤ b.amount := by
  induction l generalizing w with
  | nil => intro b hb; cases hb
  | cons a rest ih =>
    simp only [lowestOf] at h
    intro b hb
    cases hr : lowestOf rest with
    | none =>
      simp [hr] at h
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons c t =>
          simp only [lowestOf] at hr
          cases ht : lowestOf t <;> simp [ht] at hr
          split at hr <;> cases hr
      subst hrest; subst h
      simp at hb; subst hb; exact Nat.le_refl _
    | some x =>
      simp only [hr] at h
      have hx := ih hr
      simp only [List.mem_cons] at hb
      split at h
      · next hle =>
        simp at h; subst h
        rcases hb with rfl | hb
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hx b hb)
      · next hnle =>
        simp at h; subst h
        rcases hb with rfl | hb
        · omega
        · exact hx b hb

theorem lowestOf_eq_none {l : List Bid} (h : lowestOf l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons b rest =>
    simp only [lowestOf] at h
    cases hr : lowestOf rest <;> simp [hr] at h
    split at h <;> cases h

/-- The winner is one of the bidders, and is acceptable: responsible, not in
arrears, and properly secured. -/
theorem award_is_acceptable {bids : List Bid} {w : Bid} (h : award bids = some w) :
    w ∈ bids ∧ w.Acceptable := by
  have := lowestOf_mem h
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this

/-- No acceptable bidder undercuts the winner. -/
theorem award_is_lowest {bids : List Bid} {w : Bid} (h : award bids = some w)
    (b : Bid) (hb : b ∈ bids) (hacc : b.Acceptable) : w.amount ≤ b.amount :=
  lowestOf_le h b (by simp [List.mem_filter, hb, hacc])

/-- A contract is awarded whenever at least one acceptable bid is received. -/
theorem award_exists_iff (bids : List Bid) :
    (∃ w, award bids = some w) ↔ ∃ b ∈ bids, b.Acceptable := by
  constructor
  · rintro ⟨w, h⟩; exact ⟨w, award_is_acceptable h⟩
  · rintro ⟨b, hb, hacc⟩
    cases h : award bids with
    | some w => exact ⟨w, rfl⟩
    | none =>
      have := lowestOf_eq_none h
      have hmem : b ∈ bids.filter (fun b => decide b.Acceptable) := by
        simp [List.mem_filter, hb, hacc]
      rw [this] at hmem; cases hmem

/-- **Someone in arrears to the city can never win**, however low the bid. -/
theorem arrears_never_win {bids : List Bid} {w : Bid} (h : award bids = some w) :
    w.inArrearsOrDefault = false := (award_is_acceptable h).2.2.1

/-- A worked example: the cheapest bid is from a bidder in arrears, the next
has too small a deposit, so the third-cheapest wins. -/
example :
    award [ { bidder := "A", amount := 90000, deposit := 4500, responsible := true,
              inArrearsOrDefault := true },
            { bidder := "B", amount := 95000, deposit := 4000, responsible := true,
              inArrearsOrDefault := false },
            { bidder := "C", amount := 98000, deposit := 4900, responsible := true,
              inArrearsOrDefault := false },
            { bidder := "D", amount := 99000, deposit := 5000, responsible := true,
              inArrearsOrDefault := false } ]
      = some { bidder := "C", amount := 98000, deposit := 4900, responsible := true,
               inArrearsOrDefault := false } := by decide

/-! ## Departing from competitive bidding -/

/-- The steps needed before the board may proceed otherwise than by the
prescribed method. -/
structure Waiver where
  /-- The board made a written statement of its reasons and proposed manner. -/
  writtenStatement : Bool
  /-- The Mayor concurred and endorsed his approval. -/
  mayorEndorsed : Bool
  /-- The statement was filed and is open to public inspection. -/
  filedForPublicInspection : Bool
  deriving DecidableEq, Repr

/-- "then, and not until then, the work may proceed". -/
def Waiver.Effective (w : Waiver) : Prop :=
  w.writtenStatement = true ∧ w.mayorEndorsed = true ∧ w.filedForPublicInspection = true

/-- The board cannot dispense with bidding over the Mayor's objection. -/
theorem waiver_needs_mayor (w : Waiver) (h : w.mayorEndorsed = false) : ¬ w.Effective := by
  rintro ⟨_, h2, _⟩; simp_all

/-! ## After the award

> ... If the lowest bidder shall neglect or refuse to accept the contract
> within five days after written notice that the same has been awarded
> according to his bid or proposal, or if he fails to execute his contract or
> to give proper security, it may be re-advertised and re-let, in the manner
> above provided, or with the written approval of the Mayor, filed for public
> record with the city clerk, said contract may be awarded to the next lowest
> responsible bidder.  If any work shall be abandoned by any contractor, it may
> be re-advertised and re-let in the manner provided for the original contract
> or with the written approval of the Mayor, the Board of Aldermen may cause
> said work to be finished without making any new contract, and the original
> contractor shall be liable to the city for any excess in the cost of said
> work over the amount of the original contract. ...  Three copies of every
> contract shall be executed, and one of the original copies thereof shall be
> filed in the city clerk's office. ...  Within three days after it is decided
> who is the lowest bidder, the Mayor shall return all such checks to the
> persons depositing the same, except the check deposited by the lowest bidder
> for such contract; and if the said lowest bidder shall refuse or neglect,
> within five days after due notice that the contract has been awarded to him,
> to execute the same, the amount of the deposit made by him shall be forfeited
> to and retained by said city, as liquidated damages for such neglect or
> refusal ...; but if the lowest bidder shall execute the contract within the
> time aforesaid, the amount of his deposit shall be returned to him.
-/

/-- Days the winner has to accept and execute the contract. -/
def acceptanceDays : Nat := 5

/-- Days within which the Mayor returns the losing bidders' cheques. -/
def depositReturnDays : Nat := 3

/-- Copies of every contract to be executed. -/
def contractCopies : Nat := 3

/-- What becomes of a bidder's deposit. -/
inductive DepositFate
  | returned
  | forfeited
  /-- Still held by the Mayor pending execution of the contract. -/
  | held
  deriving DecidableEq, Repr

/-- `executed` is `none` while the five days are still running, `some true` if
the winner executed the contract in time, `some false` if he did not. -/
def depositFate (isLowestBidder : Bool) (executed : Option Bool) : DepositFate :=
  if isLowestBidder then
    match executed with
    | none => .held
    | some true => .returned
    | some false => .forfeited
  else .returned

/-- The next-lowest responsible bidder, to whom the contract may go (with the
Mayor's written approval) if the winner backs out. -/
def nextLowest (bids : List Bid) (winner : Bid) : Option Bid := award (bids.erase winner)

/-- What an abandoning contractor owes the city. -/
def abandonmentLiability (originalContract costToFinish : Dollars) : Dollars :=
  costToFinish - originalContract

/-- A losing bidder always gets his deposit back; only the winner's is at risk. -/
theorem losers_get_deposits_back (e : Option Bool) : depositFate false e = .returned := rfl

/-- A winner who performs gets his deposit back too. -/
theorem performing_winner_gets_deposit_back : depositFate true (some true) = .returned := rfl

/-- Forfeiture happens in exactly one case: the lowest bidder fails to execute. -/
theorem forfeiture_iff (l : Bool) (e : Option Bool) :
    depositFate l e = .forfeited ↔ l = true ∧ e = some false := by
  cases l <;> rcases e with _ | (_ | _) <;> simp [depositFate]

/-- The minimum the city collects from a defaulting winner: 5% of his bid. -/
theorem forfeited_deposit_at_least_five_percent (b : Bid) (h : b.Acceptable) :
    b.amount ≤ 20 * b.deposit := h.2.2

/-- Going to the next-lowest bidder never costs the city less than the
original award would have. -/
theorem next_lowest_costs_no_less {bids : List Bid} {w n : Bid} (hw : award bids = some w)
    (hn : nextLowest bids w = some n) : w.amount ≤ n.amount := by
  have ⟨hmem, hacc⟩ := award_is_acceptable hn
  exact award_is_lowest hw n (List.mem_of_mem_erase hmem) hacc

/-- If the work is finished for no more than the original price, the
abandoning contractor owes nothing. -/
theorem no_excess_no_liability (orig finish : Dollars) (h : finish ≤ orig) :
    abandonmentLiability orig finish = 0 := by
  unfold abandonmentLiability; omega

/-- The winner's five days to execute outlast the Mayor's three days to return
the other cheques, so the losing bidders are released before it is known
whether the winner will perform. -/
theorem losers_released_first : depositReturnDays < acceptanceDays := by decide

end Procurement
end Ansonia
