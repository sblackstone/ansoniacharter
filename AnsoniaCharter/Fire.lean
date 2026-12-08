import AnsoniaCharter.Improvements

/-!
# The fire department (Secs. 129–132)

> **Sec. 129.** (a) There shall be a fire department for said city which shall
> consist of such numbers of fire companies as the Board of Aldermen shall from
> time to time establish or approve by its action; the officers of said
> department shall be a chief engineer, who shall be designated as the fire
> chief, and one assistant engineer from each of the city's companies, other
> than the one of which the chief shall be a member.  (b) The said officers
> shall rank in the following order: Chief engineer, first assistant engineer
> and similarly through the second, third and fourth assistant engineers.  Any
> vacancies in any of said offices shall be filled by advancement of the
> assistant engineer directly below in rank.  Promotion shall be accomplished
> biennially by advancing each such officer until he shall reach the post of
> chief engineer, in which post he shall serve one full term in addition to any
> unexpired term he may have served by reason of a vacancy appointment.  Upon
> the retirement of the chief engineer at the end of his term, the company of
> which such chief is a member shall appoint a new fourth assistant fire chief
> from among its members.  In the event of its failure to do so within sixty
> days of the end of such term, the Board of Aldermen shall appoint such fourth
> assistant fire chief from among the members of such company.  Any vacancy in
> the office of fourth assistant fire chief shall be filled in the same manner
> as the original appointment.  (c) The chief engineer and his assistants shall
> determine all operating policies for the fire department.  (d) There shall be
> a board of fire commissioners which shall direct and conduct all expenditures
> of funds and establish non-operating administrative policy for the fire
> department.  Said board of fire commissioners shall consist of three aldermen
> appointed by the president of the Board of Aldermen and the chief engineer,
> the first and second engineers ... of said department, ex officio, and the
> Mayor, ex officio.  The chairman of said board of fire commissioners shall be
> elected from among the aldermanic members thereof by a majority vote of all
> of the said board members present and absent.  He shall preside at all
> meetings of said board.  The Mayor shall have the power to vote only in case
> of a tie, in which case he shall vote to break the tie.  (e) The chairman of
> the said board of fire commissioners and the chief engineer shall sign all
> vouchers expending the funds appropriated to the fire department.  (f) The
> Board of Aldermen shall have all and any power necessary to implement the
> provisions of this section ...
-/

namespace Ansonia
namespace Fire

/-! ## (a), (b) — officers and the number of companies -/

/-- The officer ranks, in order of seniority. -/
inductive Rank
  | chief | first | second | third | fourth
  deriving DecidableEq, Repr

/-- Paragraph (b) names four assistant ranks. -/
def assistantRanks : Nat := 4

/-- Paragraph (a): one assistant engineer from each company other than the chief's. -/
def assistantsFor (companies : Nat) : Nat := companies - 1

/-- The two paragraphs fit together. -/
def RanksMatchCompanies (companies : Nat) : Prop :=
  1 ≤ companies ∧ assistantsFor companies = assistantRanks

/-- **The rank ladder fixes the number of fire companies at five.**  Paragraph
(a) and Sec. 132 let the Board of Aldermen set the number of companies, but
paragraph (b)'s ladder — a chief and exactly four assistants, one per other
company — only works with five. -/
theorem exactly_five_companies (n : Nat) : RanksMatchCompanies n ↔ n = 5 := by
  unfold RanksMatchCompanies assistantsFor assistantRanks; omega

/-- With a sixth company, one company would have no officer; with four, the
post of fourth assistant could not be filled. -/
example : ¬ RanksMatchCompanies 6 ∧ ¬ RanksMatchCompanies 4 := by
  simp [exactly_five_companies]

/-! ## (b) — the rotation -/

/-- Which company holds each rank.  `C` is the type of fire companies. -/
structure Ladder (C : Type) where
  chief : C
  first : C
  second : C
  third : C
  fourth : C
  /-- The present chief came up mid-term to fill a vacancy and is serving out
  his predecessor's unexpired term. -/
  chiefServingUnexpiredTerm : Bool := false

namespace Ladder
variable {C : Type}

/-- The companies holding office, from the chief down. -/
def companies (l : Ladder C) : List C := [l.chief, l.first, l.second, l.third, l.fourth]

/-- The company holding a given rank. -/
def at' (l : Ladder C) : Rank → C
  | .chief => l.chief
  | .first => l.first
  | .second => l.second
  | .third => l.third
  | .fourth => l.fourth

/-- Every company has exactly one officer. -/
def OnePerCompany (l : Ladder C) : Prop := l.companies.Nodup

/-- The biennial promotion.  Ordinarily the chief retires, everyone moves up
one rank, and the retiring chief's company appoints the new fourth assistant.
But a chief who is serving out an unexpired term stays for "one full term in
addition", and so nobody moves. -/
def promote (l : Ladder C) : Ladder C :=
  if l.chiefServingUnexpiredTerm then { l with chiefServingUnexpiredTerm := false }
  else { chief := l.first, first := l.second, second := l.third, third := l.fourth,
         fourth := l.chief }

/-- A mid-term vacancy at rank `r`: everyone below advances one rank, and the
company left without an officer supplies the new fourth assistant. -/
def fillVacancy (l : Ladder C) : Rank → Ladder C
  | .chief => { chief := l.first, first := l.second, second := l.third, third := l.fourth,
                fourth := l.chief, chiefServingUnexpiredTerm := true }
  | .first => { l with first := l.second, second := l.third, third := l.fourth, fourth := l.first }
  | .second => { l with second := l.third, third := l.fourth, fourth := l.second }
  | .third => { l with third := l.fourth, fourth := l.third }
  | .fourth => l

/-- The same companies hold office after a promotion as before. -/
theorem promote_companies (l : Ladder C) (c : C) :
    c ∈ l.promote.companies ↔ c ∈ l.companies := by
  unfold promote
  split
  · simp [companies]
  · simp only [companies, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h | h) <;> simp [h]
    · rintro (h | h | h | h | h) <;> simp [h]

/-- ...and after a vacancy is filled. -/
theorem fillVacancy_companies (l : Ladder C) (r : Rank) (c : C) :
    c ∈ (l.fillVacancy r).companies ↔ c ∈ l.companies := by
  cases r <;> simp only [fillVacancy, companies, List.mem_cons, List.not_mem_nil, or_false] <;>
    constructor <;> rintro (h | h | h | h | h) <;> simp [h]

/-- **The chief's post rotates through all five companies in ten years.**
Absent mid-term vacancies, five biennial promotions bring every company back
to where it started. -/
theorem rotation_has_period_five (l : Ladder C) (h : l.chiefServingUnexpiredTerm = false) :
    l.promote.promote.promote.promote.promote = l := by
  cases l with
  | mk a b c d e f =>
    simp only at h
    subst h
    simp [promote]

/-- A company that has just appointed a new fourth assistant waits four
promotions — eight years — for the chief's post. -/
theorem fourth_becomes_chief_after_eight_years (l : Ladder C)
    (h : l.chiefServingUnexpiredTerm = false) :
    l.promote.promote.promote.promote.chief = l.fourth := by
  cases l with
  | mk a b c d e f =>
    simp only at h
    subst h
    simp [promote]

/-- Each promotion hands the chief's post to the first assistant's company. -/
theorem first_assistant_succeeds (l : Ladder C) (h : l.chiefServingUnexpiredTerm = false) :
    l.promote.chief = l.first := by
  simp [promote, h]

/-- **A chief who comes up by vacancy is not rotated out at the next
promotion**: he serves the unexpired term and then a full term of his own. -/
theorem vacancy_chief_serves_full_term (l : Ladder C) :
    (l.fillVacancy .chief).promote.chief = l.first ∧
    (l.fillVacancy .chief).promote.promote.chief = l.second := by
  simp [fillVacancy, promote]

/-- A vacancy below the chief never changes who is chief. -/
theorem lower_vacancy_keeps_chief (l : Ladder C) (r : Rank) (h : r ≠ .chief) :
    (l.fillVacancy r).chief = l.chief := by
  cases r <;> simp_all [fillVacancy]

end Ladder

/-- How long the chief's own company has to name the new fourth assistant
before the Board of Aldermen does it instead. -/
def companyAppointmentDays : Nat := 60

/-- Who appoints the new fourth assistant. -/
inductive FourthAssistantAppointer
  | retiringChiefsCompany
  | boardOfAldermen
  deriving DecidableEq, Repr

def fourthAssistantAppointer (daysSinceEndOfTerm : Nat) (companyHasActed : Bool) :
    FourthAssistantAppointer :=
  if companyHasActed || daysSinceEndOfTerm ≤ companyAppointmentDays then .retiringChiefsCompany
  else .boardOfAldermen

/-- Either way the new officer comes "from among the members of such
company": the aldermen's default power does not let them change the rotation. -/
theorem aldermen_step_in_after_sixty_days (d : Nat) (h : companyAppointmentDays < d) :
    fourthAssistantAppointer d false = .boardOfAldermen := by
  have : ¬ d ≤ companyAppointmentDays := by omega
  simp [fourthAssistantAppointer, this]

/-! ## (c), (d) — who decides what -/

/-- The two kinds of policy Sec. 129 separates. -/
inductive Policy
  | operating
  | nonOperatingAdministrative
  | expenditures
  deriving DecidableEq, Repr

/-- Who sets each. -/
inductive PolicyMaker
  | chiefAndAssistants
  | boardOfFireCommissioners
  deriving DecidableEq, Repr

def policyMaker : Policy → PolicyMaker
  | .operating => .chiefAndAssistants
  | _ => .boardOfFireCommissioners

/-! ## (d) — the board of fire commissioners -/

/-- "three aldermen appointed by the president of the Board of Aldermen". -/
def aldermanicCommissioners : Nat := 3

/-- "the chief engineer, the first and second engineers ... ex officio". -/
def officerCommissioners : Nat := 3

/-- Members with an ordinary vote. -/
def votingCommissioners : Nat := aldermanicCommissioners + officerCommissioners

/-- All members, counting the Mayor (ex officio, voting only to break a tie). -/
def allCommissioners : Nat := votingCommissioners + 1

/-- How a vote of the commissioners comes out; the Mayor votes only on a tie. -/
def outcome (t : Tally) (mayorVotesYea : Bool) : Bool :=
  if t.yeas = t.nays then mayorVotesYea else decide (t.nays < t.yeas)

/-- A candidate with `votes` votes is elected chairman: "a majority vote of all
of the said board members present and absent". -/
def ElectsChairman (votes : Nat) : Prop := IsMajorityOf votes allCommissioners

instance (v : Nat) : Decidable (ElectsChairman v) := by unfold ElectsChairman; infer_instance

/-- Whether or not the Mayor is counted among "all of the said board
members", the chairman needs four votes: the ambiguity makes no difference. -/
theorem chairman_needs_four :
    majorityOf votingCommissioners = 4 ∧ majorityOf allCommissioners = 4 := by decide

/-- **The aldermen cannot choose the chairman by themselves.**  The chairman
must be an alderman, but three aldermanic votes fall short of the four needed:
at least one fire officer (or the Mayor, breaking a tie) must concur. -/
theorem aldermen_alone_cannot_elect_chairman : ¬ ElectsChairman aldermanicCommissioners := by
  decide

/-- The board is evenly balanced between aldermen and fire officers, so a
3–3 deadlock is possible — which is exactly when the Mayor votes. -/
theorem balanced_board : aldermanicCommissioners = officerCommissioners := rfl

/-- The Mayor's vote decides a 3–3 split. -/
theorem mayor_breaks_three_three (m : Bool) : outcome { yeas := 3, nays := 3 } m = m := rfl

/-- Unlike the five-member police commission, a full fire commission *can*
tie; and whenever it does not tie the Mayor's view is irrelevant. -/
theorem mayor_matters_only_on_tie (t : Tally) (h : ¬ t.Tied) (m₁ m₂ : Bool) :
    outcome t m₁ = outcome t m₂ := by
  unfold Tally.Tied at h
  simp [outcome, h]

/-- The president of the Board of Aldermen picks the aldermanic commissioners,
and three of the nine aldermen serve. -/
theorem third_of_aldermen_serve : 3 * aldermanicCommissioners = Aldermen.N := by decide

/-! ## (e) — vouchers -/

/-- Who has signed a voucher. -/
structure Voucher where
  signedByChairman : Bool
  signedByChiefEngineer : Bool
  deriving DecidableEq, Repr

/-- A voucher on the fire department's appropriation needs both signatures. -/
def Voucher.Valid (v : Voucher) : Prop :=
  v.signedByChairman = true ∧ v.signedByChiefEngineer = true

instance (v : Voucher) : Decidable v.Valid := by unfold Voucher.Valid; infer_instance

/-- Every fire-department expenditure therefore carries the signature of one
elected alderman and one fire officer: neither side can spend alone. -/
theorem dual_control (v : Voucher) (h : v.Valid) :
    v = { signedByChairman := true, signedByChiefEngineer := true } := by
  cases v; simp_all [Voucher.Valid]

/-! ## Secs. 130–132

> **Sec. 130.** Said Board of Aldermen shall appoint a superintendent of the
> fire alarm system of said city ...
>
> **Sec. 131.** Said Board of Aldermen may make any and all needful rules and
> regulations, not inconsistent with the laws of this state, relative to said
> fire department, the protection from fire of the property in said city, the
> appointment of fire police ...
>
> **Sec. 132.** Said Board of Aldermen may from time to time prescribe the
> number of fire companies, except as may be otherwise provided, and the number
> of men to each company and their compensation, if any, and shall have control
> of all the property of said city used by said fire department, and may
> appoint a fire police force ...
-/

/-- Sec. 130: the Board of Aldermen appoints the superintendent of the fire
alarm system directly — one of the few offices not nominated by the Mayor. -/
theorem fire_alarm_superintendent_by_aldermen :
    Office.superintendentOfFireAlarm.selection = .boardOfAldermen := rfl

/-- Sec. 132's power to "prescribe the number of fire companies" is expressly
"except as may be otherwise provided"; `exactly_five_companies` shows what
Sec. 129(b) otherwise provides. -/
theorem sec132_number_constrained_by_sec129 (n : Nat) (h : RanksMatchCompanies n) : n = 5 :=
  (exactly_five_companies n).1 h

end Fire
end Ansonia

namespace Ansonia.Fire

/-- Sec. 131: the aldermen's fire regulations must be "not inconsistent with
the laws of this state". -/
def RegulationValid (inconsistentWithStateLaw : Bool) : Prop := inconsistentWithStateLaw = false

/-- Sec. 132: the Board of Aldermen "shall have control of all the property of
said city used by said fire department" — the property, as distinct from the
spending, which Sec. 129(d) gives to the fire commissioners. -/
def controlsFireProperty : Aldermen.StreetAuthority := .boardOfAldermen

end Ansonia.Fire
