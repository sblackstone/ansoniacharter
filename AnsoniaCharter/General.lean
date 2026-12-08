import AnsoniaCharter.Procurement

/-!
# General provisions (Secs. 146, 149, 152)
-/

namespace Ansonia
namespace General

/-! ## Sec. 146 — witnesses, contempt and perjury

> The Board of Aldermen, or any committee appointed by said board, shall have
> power to compel the attendance and testimony of witnesses, and commit for
> contempt in the same manner and to the same extent as the Superior Court, and
> to administer oaths by its chairman, and wilful and false swearing before it
> shall constitute the crime of perjury, and may be punished as such.
-/

/-- Bodies that take testimony. -/
inductive Tribunal
  | superiorCourt
  | boardOfAldermen
  | aldermanicCommittee
  /-- The presiding officers of the other city boards have subpoena power under
  Sec. 11.F, but Sec. 146's contempt power is given only to the aldermen and
  their committees. -/
  | otherCityBoard
  deriving DecidableEq, Repr

/-- May commit a witness for contempt. -/
def MayCommitForContempt : Tribunal → Prop
  | .otherCityBoard => False
  | _ => True

/-- False swearing before the tribunal is perjury. -/
def FalseSwearingIsPerjury (t : Tribunal) (wilful false_ : Bool) : Prop :=
  MayCommitForContempt t ∧ wilful = true ∧ false_ = true

/-- The aldermen and their committees stand on the same footing as the
Superior Court for this purpose. -/
theorem aldermen_like_superior_court :
    MayCommitForContempt .boardOfAldermen ∧ MayCommitForContempt .aldermanicCommittee ∧
    MayCommitForContempt .superiorCourt := ⟨trivial, trivial, trivial⟩

/-- An honest mistake under oath is not perjury: the swearing must be wilful. -/
theorem honest_mistake_not_perjury (t : Tribunal) :
    ¬ FalseSwearingIsPerjury t false true := by
  rintro ⟨_, h, _⟩; cases h

/-! ## Sec. 149 — town burdens and powers pass to the city

> All burdens and all expenses imposed by law upon the Town of Ansonia for the
> conduct of elections, for the care and support of the poor, and incapable
> persons, and for the construction and maintenance of highways and bridges,
> for the support of schools and for the construction and maintenance of
> schoolhouses and other public buildings, for the prosecution of criminal
> offenses, for the payment of the principal and interest of the town debt, for
> the payment of state, military commutation, and county taxes, and for all
> other purposes for which towns now are or hereafter may be liable, shall
> hereafter be borne by said city ...; and said city shall hereafter perform
> all the duties and have and exercise all the rights, powers, and privileges
> of and relative to said purposes and matters by law conferred upon said town
> ...
-/

/-- The town functions Sec. 149 lists. -/
inductive TownFunction
  | elections
  | careOfThePoor
  | highwaysAndBridges
  | schools
  | publicBuildings
  | criminalProsecution
  | townDebt
  | stateMilitaryAndCountyTaxes
  | anyOtherTownPurpose
  deriving DecidableEq, Repr

/-- The two municipal corporations occupying the same territory. -/
inductive Municipality
  | town
  | city
  deriving DecidableEq, Repr

/-- Who bears each function, and holds the matching powers. -/
def bearer (_ : TownFunction) : Municipality := .city

/-- The consolidation is complete: nothing is left with the town. -/
theorem nothing_left_with_town (f : TownFunction) : bearer f ≠ .town := by
  simp [bearer]

/-! ## Sec. 152 — succession to the town, the borough and the fire district

> All the property and rights of action and all securities and liens therefor,
> including liens for taxes, filed by the Town of Ansonia, the Borough of
> Ansonia, and the West Ansonia fire district, are hereby transferred to and
> vested in said City of Ansonia, and the said City of Ansonia is hereby, and
> by the acceptance of this Charter, made liable for all debts, dues, and
> obligations of every kind and nature of the said Town of Ansonia, said
> Borough of Ansonia, and said West Ansonia fire district ...; and any creditor
> and any person whatsoever having any claim or right of action ... may enforce
> the same against the said City of Ansonia in the same manner as if said
> claim, right, or obligation had originally accrued against the said City of
> Ansonia.
-/

/-- The three bodies the city succeeded. -/
inductive Predecessor
  | townOfAnsonia
  | boroughOfAnsonia
  | westAnsoniaFireDistrict
  deriving DecidableEq, Repr

/-- A claim or an asset that belonged to a predecessor. -/
structure Legacy where
  origin : Predecessor
  amount : Dollars
  deriving DecidableEq, Repr

/-- Total of a list of legacy items. -/
def total (items : List Legacy) : Dollars := (items.map (·.amount)).sum

/-- The city's balance sheet after succession: it takes every asset and every
liability of all three predecessors. -/
structure Succession where
  assets : List Legacy
  liabilities : List Legacy

def Succession.cityAssets (s : Succession) : Dollars := total s.assets
def Succession.cityLiabilities (s : Succession) : Dollars := total s.liabilities

/-- A creditor of any predecessor may sue the city directly. -/
def EnforceableAgainstCity (_ : Legacy) : Prop := True

/-- Universal succession: no creditor of the town, the borough or the fire
district is left without a debtor. -/
theorem every_legacy_claim_survives (c : Legacy) : EnforceableAgainstCity c := trivial

/-- The city takes the liabilities of all three predecessors together. -/
theorem liabilities_are_cumulative (a b : List Legacy) :
    total (a ++ b) = total a + total b := by
  simp [total, List.map_append, List.sum_append]

end General
end Ansonia
