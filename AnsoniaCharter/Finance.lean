import AnsoniaCharter.Fire

/-!
# City finance
(Secs. 126, 128, 133, 133A–133D, 133F, 140, 141)

Temporary borrowing, payment of claims, salaries, bonds, the capital reserve
fund, and the funding prerequisites for public improvements.
-/

namespace Ansonia
namespace Finance

/-! ## Sec. 126 — temporary borrowing

> The Board of Aldermen shall have power to borrow money for the temporary
> needs of the city; provided, however, that the amount so borrowed, together
> with the amount expended and on hand, shall at no time be in excess of the
> appropriation as made by the Board of Apportionment and Taxation for said
> year.
-/

/-- The city's position during a fiscal year. -/
structure Position where
  appropriation : Dollars
  borrowed : Dollars
  expended : Dollars
  onHand : Dollars
  deriving DecidableEq, Repr

/-- Sec. 126's limit. -/
def Position.Lawful (p : Position) : Prop := p.borrowed + p.expended + p.onHand ≤ p.appropriation

instance (p : Position) : Decidable p.Lawful := by unfold Position.Lawful; infer_instance

/-- The most that may still be borrowed. -/
def Position.borrowingRoom (p : Position) : Dollars :=
  p.appropriation - (p.borrowed + p.expended + p.onHand)

/-- Borrowing up to the room keeps the city within the limit; a dollar more
breaks it. -/
theorem borrowing_room_is_exact (p : Position) (h : p.Lawful) (extra : Dollars) :
    ({ p with borrowed := p.borrowed + extra } : Position).Lawful ↔ extra ≤ p.borrowingRoom := by
  unfold Position.Lawful at *; unfold Position.borrowingRoom; simp only; omega

/-- Once the year's appropriation has been spent, nothing more may be borrowed:
temporary borrowing can bridge timing, not enlarge the budget. -/
theorem no_borrowing_beyond_budget (p : Position) (h : p.appropriation ≤ p.expended) :
    p.borrowingRoom = 0 := by
  unfold Position.borrowingRoom; omega

/-! ## Sec. 128 — payment of claims

> The Board of Aldermen, before paying any claim, bill, or evidence of debt
> against said city, shall cause said claim, bill, or evidence of debt to be
> certified to by the officer, party, or head of department under whose
> supervision or order said debt was contracted, which claim, bill, or evidence
> of debt, if approved by the Board of Aldermen, shall be paid by an order
> drawn on the treasurer of said city and signed by the city clerk and
> countersigned by the Mayor; and the treasurer of said city is hereby
> prohibited from paying any order not so signed.
-/

/-- The steps a claim has been through. -/
structure Claim where
  certifiedByResponsibleOfficer : Bool
  approvedByAldermen : Bool
  orderSignedByClerk : Bool
  orderCountersignedByMayor : Bool
  deriving DecidableEq, Repr

/-- The treasurer may pay the order. -/
def Claim.TreasurerMayPay (c : Claim) : Prop :=
  c.orderSignedByClerk = true ∧ c.orderCountersignedByMayor = true

/-- The claim has been through the whole of Sec. 128. -/
def Claim.ProperlyPayable (c : Claim) : Prop :=
  c.certifiedByResponsibleOfficer = true ∧ c.approvedByAldermen = true ∧ c.TreasurerMayPay

instance (c : Claim) : Decidable c.ProperlyPayable := by
  unfold Claim.ProperlyPayable Claim.TreasurerMayPay; infer_instance

/-- **Four keys.**  No claim is properly paid without the concurrence of a
department head, the Board of Aldermen, the city clerk and the Mayor — and
then the treasurer pays.  No one of them can spend alone. -/
theorem four_keys (c : Claim) (h : c.ProperlyPayable) :
    c = { certifiedByResponsibleOfficer := true, approvedByAldermen := true,
          orderSignedByClerk := true, orderCountersignedByMayor := true } := by
  cases c; simp_all [Claim.ProperlyPayable, Claim.TreasurerMayPay]

/-- The Mayor can stop any payment by withholding his countersignature. -/
theorem mayor_can_withhold (c : Claim) (h : c.orderCountersignedByMayor = false) :
    ¬ c.TreasurerMayPay := by
  rintro ⟨_, h2⟩; simp_all

/-! ## Sec. 133 — salaries

> Any provision of the city Charter or ordinances to the contrary
> notwithstanding and subject only to the provisions of the statutes or
> Constitution of the State of Connecticut, the salaries of all city officials
> and employees, may be established or altered at any time by resolution of the
> Board of Aldermen.  All salaries shall be paid in monthly installments by
> orders drawn on the city treasurer and shall be in lieu of all other
> compensation ...
-/

/-- A proposed change to an officer's salary. -/
structure SalaryChange where
  /-- The change would take effect during the officer's current term. -/
  takesEffectDuringTerm : Bool
  deriving DecidableEq, Repr

/-- Sec. 11.I: salaries fixed by ordinance "shall be neither raised nor
diminished to take effect during any official term". -/
def PermittedBySec11I (c : SalaryChange) : Prop := c.takesEffectDuringTerm = false

/-- Sec. 133: salaries "may be established or altered at any time". -/
def PermittedBySec133 (_ : SalaryChange) : Prop := True

/-- The rule in force.  Sec. 133 applies "any provision of the city Charter
... to the contrary notwithstanding", so it prevails. -/
def SalaryChangePermitted (c : SalaryChange) : Prop := PermittedBySec133 c

/-- Salaries are paid in twelve monthly installments. -/
def installmentsPerYear : Nat := 12

/-- **Secs. 11.I and 133 conflict on their face**: a mid-term raise is
forbidden by one and allowed by the other. -/
theorem sec11I_sec133_conflict :
    ∃ c : SalaryChange, PermittedBySec133 c ∧ ¬ PermittedBySec11I c :=
  ⟨{ takesEffectDuringTerm := true }, trivial, by simp [PermittedBySec11I]⟩

/-- The "notwithstanding" clause resolves it in favour of Sec. 133: mid-term
changes are permitted. -/
theorem midterm_change_permitted : SalaryChangePermitted { takesEffectDuringTerm := true } :=
  trivial

/-- Sec. 133 never forbids what Sec. 11.I allows, so the conflict runs in one
direction only. -/
theorem sec133_is_weaker (c : SalaryChange) (_ : PermittedBySec11I c) : PermittedBySec133 c :=
  trivial

/-! ## Secs. 133A, 133C, 133D — bonds

> **Sec. 133A.** Bonds of the city may be issued under and subject to the
> limitations of the general statutes for any purpose for which towns are
> authorized to borrow by said general statutes and which shall have been
> approved by the Board of Apportionment and Taxation and by the voters as
> provided in section 133C.  Such bonds shall bear the city seal, be signed by
> the city treasurer and countersigned by the Mayor ...  The Board of Aldermen
> by a vote of the majority of all its members shall determine the form of each
> issue of said bonds ... provided the total amount of bonds to be issued for
> particular purposes may not exceed the amount approved by the electors as
> prescribed in section 133C. ...
>
> **Sec. 133C.** No bonds shall be issued by the city until the Board of
> Aldermen shall have determined that it is for the best interests of the city
> to issue not exceeding a stated amount of bonds for designated purposes nor
> until the proposal to issue such bonds has been favorably acted upon by a
> majority of the electors of the city voting on the question at any regular or
> special municipal election duly warned for that purpose. ...  The Board of
> Aldermen shall determine when the question shall be presented to the
> electors, provided no such question shall be so presented unless the Board of
> Apportionment and Taxation shall have first approved the purpose or purposes
> for which it is proposed to issue bonds and the maximum amount of bonds
> proposed to be issued.  The Mayor shall call a meeting of the Board of
> Apportionment and Taxation, to be held within fifteen days following the
> determination by the Board of Aldermen to issue such bonds, to act upon the
> proposal to issue such bonds.  The necessary approval shall be deemed to have
> been granted by said board if it shall, for any reason, fail to disapprove
> within twenty-eight days after the determination by the Board of Aldermen to
> issue such bonds.
>
> **Sec. 133D.** When a particular issue of general obligation bonds of the
> city has been duly authorized as hereinbefore provided, the Board of Aldermen
> by a majority vote of all of the members thereof may authorize the issue and
> sale of temporary notes in anticipation of such bonds ...
-/

/-- Days within which the Mayor must convene the Board of Apportionment and Taxation. -/
def batMeetingDays : Nat := 15

/-- Days after which that board's silence counts as approval. -/
def batDeemedApprovalDays : Nat := 28

/-- What the Board of Apportionment and Taxation did about a bond proposal. -/
inductive BATAction
  /-- No vote to approve or disapprove has carried. -/
  | none
  | approved
  /-- Disapproved, `day` days after the aldermen's determination. -/
  | disapproved (day : Nat)
  deriving DecidableEq, Repr

/-- The state of a proposal to issue bonds. -/
structure BondProposal where
  /-- The aldermen have determined it is in the city's best interests. -/
  aldermenDetermined : Bool
  /-- "not exceeding a stated amount". -/
  maxAmount : Dollars
  batAction : BATAction
  /-- Days elapsed since the aldermen's determination. -/
  daysSinceDetermination : Nat
  /-- The referendum result (yes, no), if the question has been voted on. -/
  referendum : Option (Nat × Nat)
  /-- Principal already issued under this authorization. -/
  issued : Dollars := 0
  deriving DecidableEq, Repr

/-- The Board of Apportionment and Taxation has approved, expressly or by lapse of time. -/
def BondProposal.BATApproved (p : BondProposal) : Prop :=
  match p.batAction with
  | .approved => True
  | .disapproved day => batDeemedApprovalDays < day
  | .none => batDeemedApprovalDays < p.daysSinceDetermination

instance (p : BondProposal) : Decidable p.BATApproved := by
  unfold BondProposal.BATApproved; split <;> infer_instance

/-- The question may be put to the electors. -/
def BondProposal.MayGoToElectors (p : BondProposal) : Prop :=
  p.aldermenDetermined = true ∧ p.BATApproved

/-- "favorably acted upon by a majority of the electors of the city voting on
the question". -/
def BondProposal.ElectorsApproved (p : BondProposal) : Prop :=
  ∃ yes no, p.referendum = some (yes, no) ∧ no < yes

/-- A further `amount` of bonds may be issued. -/
def BondProposal.MayIssue (p : BondProposal) (amount : Dollars) : Prop :=
  p.MayGoToElectors ∧ p.ElectorsApproved ∧ p.issued + amount ≤ p.maxAmount

/-- Fixing the form of the bonds, and authorizing temporary notes, each take a
majority of *all* the aldermen — five of nine, whoever is present. -/
def AldermenAuthorize (yeas : Nat) : Prop := IsMajorityOf yeas Aldermen.N

instance (y : Nat) : Decidable (AldermenAuthorize y) := by unfold AldermenAuthorize; infer_instance

/-- A bond is validly executed: seal, treasurer's signature, Mayor's countersignature. -/
structure BondExecution where
  citySeal : Bool
  signedByTreasurer : Bool
  countersignedByMayor : Bool
  /-- The signers held office on the date of execution. -/
  signersInOfficeAtExecution : Bool
  /-- The signers still held office at delivery (irrelevant under Sec. 133A). -/
  signersInOfficeAtDelivery : Bool
  deriving DecidableEq, Repr

def BondExecution.Valid (b : BondExecution) : Prop :=
  b.citySeal = true ∧ b.signedByTreasurer = true ∧ b.countersignedByMayor = true ∧
    b.signersInOfficeAtExecution = true

/-- **Silence is consent.**  If the Board of Apportionment and Taxation does
nothing for more than twenty-eight days, its approval is deemed given. -/
theorem bat_silence_is_consent (p : BondProposal) (hn : p.batAction = .none)
    (hd : batDeemedApprovalDays < p.daysSinceDetermination) : p.BATApproved := by
  simp [BondProposal.BATApproved, hn, hd]

/-- That board cannot block bonds by failing to muster a quorum (Sec. 40
requires four of seven present): with no quorum it cannot disapprove, and on
the twenty-ninth day the proposal moves on without it. -/
theorem bat_cannot_block_by_absence (p : BondProposal) (t : Tally) (_ : ¬ BAT.Transacts t)
    (hn : p.batAction = .none) (hd : batDeemedApprovalDays < p.daysSinceDetermination)
    (ha : p.aldermenDetermined = true) : p.MayGoToElectors :=
  ⟨ha, bat_silence_is_consent p hn hd⟩

/-- A disapproval voted after the twenty-eighth day comes too late. -/
theorem late_disapproval_is_void (p : BondProposal) (day : Nat)
    (hn : p.batAction = .disapproved day) (hd : batDeemedApprovalDays < day) : p.BATApproved := by
  simp [BondProposal.BATApproved, hn, hd]

/-- A timely disapproval is an absolute bar: no bonds can be issued. -/
theorem timely_disapproval_bars (p : BondProposal) (day amount : Nat)
    (hn : p.batAction = .disapproved day) (hd : day ≤ batDeemedApprovalDays) :
    ¬ p.MayIssue amount := by
  rintro ⟨⟨_, hb⟩, _⟩
  simp [BondProposal.BATApproved, hn] at hb
  omega

/-- The Mayor must convene that board by day 15, leaving it at least thirteen
further days before its silence becomes approval. -/
theorem thirteen_days_after_latest_meeting : batDeemedApprovalDays - batMeetingDays = 13 := rfl

/-- **The voters have the last word.**  Whatever the two boards do, no bond is
issued without a favourable referendum. -/
theorem no_bonds_without_referendum (p : BondProposal) (amount : Dollars)
    (h : p.referendum = none) : ¬ p.MayIssue amount := by
  rintro ⟨_, ⟨_, _, hr, _⟩, _⟩
  rw [h] at hr; cases hr

/-- A tied referendum does not authorize bonds. -/
theorem tied_referendum_fails (p : BondProposal) (amount n : Nat)
    (h : p.referendum = some (n, n)) : ¬ p.MayIssue amount := by
  rintro ⟨_, ⟨y, no, hr, hlt⟩, _⟩
  rw [h] at hr
  simp at hr
  omega

/-- The total issued can never exceed the stated maximum the voters approved. -/
theorem issuance_capped (p : BondProposal) (amount : Dollars) (h : p.MayIssue amount) :
    p.issued + amount ≤ p.maxAmount := h.2.2

/-- A bond signed by officials who have since left office is still good. -/
theorem valid_despite_turnover :
    BondExecution.Valid
      { citySeal := true, signedByTreasurer := true, countersignedByMayor := true,
        signersInOfficeAtExecution := true, signersInOfficeAtDelivery := false } := by
  simp [BondExecution.Valid]

/-- Five aldermen can fix the terms of a bond issue; four cannot, even if
they are the only ones in the room. -/
theorem five_aldermen_fix_bond_terms : AldermenAuthorize 5 ∧ ¬ AldermenAuthorize 4 := by decide

/-- Bond terms need more than ordinary legislation: an ordinance can pass
with three yeas (`Aldermen.three_yeas_suffice`), bond terms never with fewer
than five. -/
theorem bonds_harder_than_ordinances :
    (∃ t : Tally, Aldermen.OrdinaryAction Aldermen.N t ∧ ¬ AldermenAuthorize t.yeas) :=
  ⟨{ yeas := 3, nays := 2 }, by decide, by decide⟩

/-! ## Sec. 133B — bond proceeds

> The proceeds from the sale of any general obligation bonds, other than
> premiums, shall be used only for the purposes for which the bonds were
> issued, except as otherwise authorized by this section.  If a balance remains
> after the completion of the project for which such bonds were issued, upon
> request of the Board of Aldermen, such balance may be appropriated for any
> generally similar capital project by the Board of Apportionment and Taxation.
> If said Board of Apportionment and Taxation shall make no such appropriation
> within a period of one year from the completion of such project, such balance
> shall be applied to the payment of the principal of such bonds ...  Any
> premium received from the sale of such bonds, less the costs of preparing,
> issuing and marketing them, shall be similarly applied to the payment of bond
> principal.
-/

/-- What becomes of a balance left over when a bonded project is finished. -/
inductive SurplusUse
  | similarCapitalProject
  | repayPrincipal
  /-- Still within the year in which it may be re-appropriated. -/
  | awaitingAppropriation
  deriving DecidableEq, Repr

def surplusUse (aldermenRequested batAppropriated : Bool) (daysSinceCompletion : Nat) :
    SurplusUse :=
  if aldermenRequested && batAppropriated && decide (daysSinceCompletion ≤ 365) then
    .similarCapitalProject
  else if daysSinceCompletion ≤ 365 then .awaitingAppropriation
  else .repayPrincipal

/-- The part of a premium that goes to paying down principal. -/
def premiumToPrincipal (premium issuanceCosts : Dollars) : Dollars := premium - issuanceCosts

/-- Re-using a surplus takes both boards: the aldermen must ask and the Board
of Apportionment and Taxation must appropriate. -/
theorem surplus_reuse_needs_both_boards (a b : Bool) (d : Nat)
    (h : surplusUse a b d = .similarCapitalProject) : a = true ∧ b = true := by
  unfold surplusUse at h
  cases a <;> cases b <;> simp at h <;> (try split at h) <;> simp_all

/-- After a year with no re-appropriation the surplus must retire debt. -/
theorem surplus_retires_debt_after_a_year (a b : Bool) (d : Nat) (h : 365 < d) :
    surplusUse a b d = .repayPrincipal := by
  have : ¬ d ≤ 365 := by omega
  simp [surplusUse, this]

/-! ## Sec. 133F — reserve fund for capital and nonrecurring expenditures

> ... The fund would be financed by the appropriation each year of an amount
> not to exceed one tenth (1/10) of a mill per fiscal year.  The total of the
> fund balance may not exceed two (2) percent of the current operating budget.
> ...
>
> The fund will be used for a physical public betterment or improvement to land
> facilities or procurement of major equipment.  Purchases must have a value of
> fifty thousand dollars ($50,000.00) or more and must not reoccur within a
> five-year period.
>
> The fund may only be used for general government purposes.  It may not be
> used for board of education expenditures. ...
-/

namespace ReserveFund

/-- A year's appropriation to the fund is within one-tenth of a mill on the
grand list (a mill is one-thousandth). -/
def AppropriationLawful (grandList appropriation : Dollars) : Prop :=
  10000 * appropriation ≤ grandList

/-- The balance is within two percent of the current operating budget. -/
def BalanceLawful (operatingBudget balance : Dollars) : Prop := 100 * balance ≤ 2 * operatingBudget

instance (a b : Nat) : Decidable (AppropriationLawful a b) := by
  unfold AppropriationLawful; infer_instance
instance (a b : Nat) : Decidable (BalanceLawful a b) := by
  unfold BalanceLawful; infer_instance

/-- The minimum value of a qualifying purchase. -/
def minimumPurchase : Dollars := 50000

/-- A proposed use of the fund. -/
structure Purchase where
  value : Dollars
  /-- A physical betterment, improvement to land or facilities, or major equipment. -/
  capitalInNature : Bool
  /-- An expenditure of the board of education. -/
  forBoardOfEducation : Bool
  /-- Years since the same purchase was last made, if it ever was. -/
  yearsSinceLastMade : Option Nat
  deriving DecidableEq, Repr

/-- The purchase qualifies. -/
def Purchase.Eligible (p : Purchase) : Prop :=
  minimumPurchase ≤ p.value ∧ p.capitalInNature = true ∧ p.forBoardOfEducation = false ∧
    ∀ y, p.yearsSinceLastMade = some y → 5 ≤ y

/-- The Charter's own example — "the purchase of a fire truck" — qualifies. -/
example : Purchase.Eligible
    { value := 600000, capitalInNature := true, forBoardOfEducation := false,
      yearsSinceLastMade := none } := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro y h; cases h

/-- Nothing for the schools qualifies, however large or capital in nature. -/
theorem no_education_purchases (p : Purchase) (h : p.forBoardOfEducation = true) :
    ¬ p.Eligible := by
  rintro ⟨_, _, h3, _⟩; simp_all

/-- **The cap and the floor interact.**  The balance may not exceed 2% of the
operating budget, and nothing under \$50,000 may be bought.  So unless the
operating budget is at least \$2.5 million, the fund can never hold enough to
make a single qualifying purchase. -/
theorem fund_unusable_below_2_5_million (operatingBudget balance : Dollars)
    (hb : BalanceLawful operatingBudget balance) (hsmall : operatingBudget < 2500000) :
    balance < minimumPurchase := by
  unfold BalanceLawful at hb; unfold minimumPurchase; omega

/-- At \$2.5 million exactly, a full fund just reaches the minimum purchase. -/
example : BalanceLawful 2500000 50000 := by decide

/-- A mill-rate fact: one-tenth of a mill on a grand list of `g` dollars is at
most `g / 10000` whole dollars a year. -/
theorem max_annual_appropriation (grandList appropriation : Dollars)
    (h : AppropriationLawful grandList appropriation) : appropriation ≤ grandList / 10000 := by
  unfold AppropriationLawful at h; omega

end ReserveFund

/-! ## Sec. 140 — prerequisites to ordering public improvements

> No public improvement of any kind shall be ordered by the Board of Aldermen
> or other authority having power to authorize the same, until an appropriation
> for said improvement has been duly made and funds to pay for the same have
> been provided and set apart for that purpose or in the event the public
> improvement is to be financed by bonds, until the same have been authorized
> by the Board of Aldermen and approved by the Board of Apportionment and
> Taxation and by the voters as required by section 133C.
-/

/-- How an improvement is to be paid for. -/
inductive Funding
  | appropriation (made fundsSetApart : Bool)
  | bonds (p : BondProposal)
  deriving Repr

/-- The improvement may be ordered. -/
def MayOrderImprovement : Funding → Prop
  | .appropriation made setApart => made = true ∧ setApart = true
  | .bonds p => p.MayGoToElectors ∧ p.ElectorsApproved

/-- No improvement on credit without the voters. -/
theorem bonded_improvement_needs_voters (p : BondProposal) (h : p.referendum = none) :
    ¬ MayOrderImprovement (.bonds p) := by
  rintro ⟨_, _, _, hr, _⟩
  rw [h] at hr; cases hr

/-- An appropriation on paper is not enough: the money must be set apart. -/
theorem appropriation_must_be_funded : ¬ MayOrderImprovement (.appropriation true false) := by
  simp [MayOrderImprovement]

/-! ## Sec. 141 — official bonds

> All officers of said city receiving, handling, or paying out moneys belonging
> to said city, shall be required to furnish bonds in such amount as may be
> prescribed by the Board of Aldermen. ...  The amount, form, and sureties of
> each bond shall be to the satisfaction of the Board of Aldermen, and the form
> of each bond and the sufficiency of the sureties shall be annually examined
> by said board.
-/

/-- An officer must be bonded. -/
def MustFurnishBond (handlesCityMoney : Bool) : Prop := handlesCityMoney = true

/-- How often the aldermen must re-examine the bonds. -/
def bondExaminationsPerYear : Nat := 1

end Finance
end Ansonia
