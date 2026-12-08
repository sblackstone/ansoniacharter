import AnsoniaCharter.Sections

/-!
# Findings

The headline results of the formalization, gathered in one place.  Each is a
theorem checked by Lean; each simply re-exports a result proved in the module
where the relevant sections are modelled, so the statement here can be read
without knowing the rest of the development.

Part A lists places where the Charter's text is in tension with itself.
Part B lists structural facts that follow from the text but are not stated in it.
Part C asks what would change if the Board of Aldermen had fourteen members.
-/

namespace Ansonia
namespace Findings

/-! ## A. Tensions in the text -/

/-- **A1. Secs. 9 and 38 give the Board of Apportionment and Taxation two
different sizes** (twelve and seven).  No board satisfies both. -/
theorem A1_apportionment_board_size :
    ¬ ∃ b : BoardSpec, b.size = Sec9.apportionmentAndTaxation.size ∧ b.size = BAT.spec.size :=
  BAT.sec9_sec38_conflict

/-- **A2. Sec. 138's purchasing tiers overlap at exactly \$2,500**, which is
both "up to" \$2,500 (purchase order) and "\$2,500 to \$25,000" (three bids). -/
theorem A2_purchasing_tiers_overlap :
    Procurement.Method.purchaseOrder.Covers 2500 ∧ Procurement.Method.threeBids.Covers 2500 ∧
    ∀ amount m₁ m₂, m₁ ≠ m₂ → Procurement.Method.Covers m₁ amount →
      Procurement.Method.Covers m₂ amount → amount = 2500 :=
  ⟨Procurement.overlap_at_2500.1, Procurement.overlap_at_2500.2,
    fun a m₁ m₂ => Procurement.tiers_overlap_only_at_2500 a m₁ m₂⟩

/-- **A3. Sec. 5's "three (3) aldermen" must mean three per ward.**  If it
meant three in all, Sec. 148's emergency procedure ("if seven of the members
of said board are present") could never be used. -/
theorem A3_three_aldermen_per_ward (t : Tally) (h : t.present ≤ wardCount * 1) :
    ¬ Aldermen.EmergencyBypass t :=
  Aldermen.emergency_impossible_with_three_aldermen t h

/-- **A4. Secs. 11.I and 133 disagree about mid-term salary changes.**
Sec. 133's "notwithstanding" clause is what resolves it. -/
theorem A4_salary_conflict :
    ∃ c : Finance.SalaryChange, Finance.PermittedBySec133 c ∧ ¬ Finance.PermittedBySec11I c :=
  Finance.sec11I_sec133_conflict

/-- **A5. Sec. 129(b)'s rank ladder fixes the number of fire companies at
five**, although Secs. 129(a) and 132 speak as if the aldermen may set it. -/
theorem A5_five_fire_companies (n : Nat) : Fire.RanksMatchCompanies n ↔ n = 5 :=
  Fire.exactly_five_companies n

/-- **A6. Sec. 39 leaves one kind of budget transfer with no procedure**: one
that leaves a department without enlarging any department. -/
theorem A6_transfer_gap (t : BAT.Transfer) :
    t.route = none ↔ t.withinOneDepartment = false ∧ t.netIncreaseToADepartment = false :=
  BAT.route_none_iff t

/-- **A7. Sec. 58's September school estimate is out of step with Sec. 43's
budget calendar**: it arrives after that year's budget was due and after the
fiscal year began. -/
theorem A7_school_estimate_timing (y : Nat) (d : Date) (h : Education.EstimateTimely y d) :
    Budget.adoptionDeadline y < d ∧ Aldermen.fiscalYearStart y < d :=
  Education.september_estimate_misses_this_years_budget y d h

/-- **A8. Sec. 49's third qualification route swallows the first two**: a
finding of "demonstrated potential" qualifies a superintendent of public works
with no degree and no experience. -/
theorem A8_superintendent_qualifications :
    Superintendent.Candidate.Qualified
      { engineeringDegree := false, highSchoolDiploma := false, adminYears := 0,
        supervisoryYears := 0, demonstratedPotential := true } :=
  Superintendent.potential_alone_suffices

/-- **A9. Two processes have no tie-breaker.**  A nomination standoff between
Mayor and aldermen (Sec. 9), and a budget the voters keep rejecting (Sec. 43),
can each continue for any number of rounds. -/
theorem A9_no_tie_breakers (n : Nat) :
    Nomination.run .vacant (Nomination.standoff n) = some .vacant ∧
    Budget.run .start (Budget.deadlock n) = .pending .start :=
  ⟨Nomination.standoff_can_last_forever n, Budget.deadlock_can_last_forever n⟩

/-! ## B. Structural facts -/

/-- **B1. Three aldermen can pass an ordinance; six are needed to override a
veto.**  (Quorum is five of nine; action is by a majority of those present.) -/
theorem B1_three_pass_six_override :
    Aldermen.OrdinaryAction Aldermen.N { yeas := 3, nays := 2 } ∧
    (∀ t, Aldermen.OrdinaryAction Aldermen.N t → 3 ≤ t.yeas) ∧
    (∀ yeas, Aldermen.Overrides Aldermen.N yeas ↔ 6 ≤ yeas) :=
  ⟨Aldermen.three_yeas_suffice, fun _ h => Aldermen.three_yeas_needed h,
    Aldermen.override_needs_six⟩

/-- **B2. There is no pocket veto**, and no ordinance can take effect before
the Mayor's five days to veto have run. -/
theorem B2_veto_timing :
    (∀ N o, Aldermen.Operative N .silent o) ∧
    (∀ q : Aldermen.Promulgation, q.Complete → Aldermen.vetoWindowDays < q.daysSinceEnactment) :=
  ⟨Aldermen.silence_is_approval, Aldermen.veto_window_inside_waiting_period⟩

/-- **B3. An ordinance passed under Sec. 148's emergency procedure is already
veto-proof**: seven unanimous yeas exceed the six needed to override. -/
theorem B3_emergency_is_veto_proof (t : Tally) (h : Aldermen.EmergencyBypass t) :
    Aldermen.Overrides Aldermen.N t.yeas :=
  Aldermen.emergency_is_veto_proof h

/-- **B4. Sec. 38's staggered terms keep the Board of Apportionment and
Taxation at exactly seven members in every year from 2014 on**, with two, two
and three seats turning over in rotation. -/
theorem B4_apportionment_board_always_full (k : Nat) :
    BAT.seated k = 7 ∧ BAT.expiring (k + 2) = (if k % 3 = 2 then 3 else 2) :=
  ⟨BAT.always_seven_seated k, BAT.expiring_closed_form k⟩

/-- **B5. No political party can act alone** on the Board of Apportionment and
Taxation (at most three seats, four votes needed) or on the board of public
works (two seats, three votes needed). -/
theorem B5_no_party_acts_alone :
    (∀ c, BAT.LawfulComposition c → c.partyA < BAT.concurrence ∧ c.partyB < BAT.concurrence) ∧
    (∀ c, BipartisanSplit PublicWorks.size c →
      c.partyA < PublicWorks.concurrence ∧ c.partyB < PublicWorks.concurrence) :=
  ⟨fun _ h => BAT.no_party_acts_alone h, fun _ h => PublicWorks.no_party_acts_alone h⟩

/-- **B6. The five-member police commission can never tie at full strength**,
so the Mayor's tie-breaking vote (Sec. 72) matters only when a commissioner is
missing.  The fire commission (three aldermen, three officers) can tie. -/
theorem B6_tie_breaking :
    (∀ t : Tally, t.voting = Police.commissioners → ¬ t.Tied) ∧
    (∀ m, Fire.outcome { yeas := 3, nays := 3 } m = m) :=
  ⟨Police.full_commission_never_ties, Fire.mayor_breaks_three_three⟩

/-- **B7. The budget calendar, for every year.**  The Board of Apportionment
and Taxation has 22 or 29 days with the Mayor's budget; the aldermen then have
28 or 35 days before their hearing; and adoption is always 51 days before the
June 20 fallback. -/
theorem B7_budget_calendar (y : Nat) :
    ((Budget.mayorDeadline y).daysUntil (Budget.batDeadline y) = 22 ∨
      (Budget.mayorDeadline y).daysUntil (Budget.batDeadline y) = 29) ∧
    ((Budget.batDeadline y).daysUntil (Budget.hearingDeadline y) = 28 ∨
      (Budget.batDeadline y).daysUntil (Budget.hearingDeadline y) = 35) ∧
    (Budget.adoptionDeadline y).daysUntil (Budget.fallbackDate y) = 51 :=
  ⟨Budget.bat_review_window y, Budget.aldermen_hearing_window y, (Budget.adoption_to_fallback y).1⟩

/-- **B8. At most five budget referenda fit before the June 20 fallback** if
every five-day limit is used in full. -/
theorem B8_five_referenda (y k : Nat) (hk : 1 ≤ k) :
    Budget.latestReferendumDay k ≤ (Budget.adoptionDeadline y).daysUntil (Budget.fallbackDate y)
      ↔ k ≤ 5 :=
  Budget.five_referenda_fit_before_fallback y k hk

/-- **B9. It is easier to cut the budget than to add to it**: any vote that
can increase an item can also reduce one, but a 5–4 vote can only cut. -/
theorem B9_budget_ratchet :
    (∀ t, Budget.Amendment.increaseItem.Carries t → Budget.Amendment.reduceItem.Carries t) ∧
    Budget.Amendment.reduceItem.Carries { yeas := 5, nays := 4 } ∧
    ¬ Budget.Amendment.addItem.Carries { yeas := 5, nays := 4 } :=
  ⟨Budget.increase_vote_suffices_to_cut, Budget.five_four_cuts_but_cannot_add⟩

/-- **B10. Election day is always 2–8 November, and the clerk takes office 31
to 37 days after everyone else** elected the same day. -/
theorem B10_election_calendar {y : Nat} (hy : 1 ≤ y) :
    (2 ≤ (electionDay y).day ∧ (electionDay y).day ≤ 8) ∧
    (31 ≤ (onDate y 12 1).daysUntil (nthWeekday (y + 1) 1 Weekday.monday 1) ∧
      (onDate y 12 1).daysUntil (nthWeekday (y + 1) 1 Weekday.monday 1) ≤ 37) :=
  ⟨electionDay_range y, clerk_starts_after_others hy⟩

/-- **B11. The fire chief's post rotates through all five companies every ten
years**, and a chief who comes up by vacancy is not rotated out early. -/
theorem B11_fire_rotation {C : Type} (l : Fire.Ladder C) :
    (l.chiefServingUnexpiredTerm = false → l.promote.promote.promote.promote.promote = l) ∧
    (l.fillVacancy .chief).promote.chief = l.first :=
  ⟨Fire.Ladder.rotation_has_period_five l, (Fire.Ladder.vacancy_chief_serves_full_term l).1⟩

/-- **B12. On a public improvement the city's share never exceeds one-third
of the cost**, when the Sec. 99 floor is met; and an assessment lien dies on
the sixty-first day unless recorded. -/
theorem B12_assessments :
    (∀ a : Improvements.Assessment, a.MeetsFloor → 3 * a.cityShare ≤ a.cost) ∧
    (∀ today, Improvements.lienPerfectionDays < today →
      ¬ Improvements.Lien.ExistsOn { certificateLodged := none, dischargeFiled := none } today) :=
  ⟨Improvements.city_share_at_most_one_third, Improvements.unperfected_lien_lapses⟩

/-- **B13. Silence is consent for the Board of Apportionment and Taxation**:
on bonds after twenty-eight days (Sec. 133C), as it is for the aldermen on
transfers (Sec. 39).  But no bond issues without a favourable referendum. -/
theorem B13_silence_and_voters :
    (∀ p : Finance.BondProposal, p.batAction = .none →
      Finance.batDeemedApprovalDays < p.daysSinceDetermination → p.BATApproved) ∧
    BAT.RecommendationStands .notActedOn ∧
    (∀ (p : Finance.BondProposal) amount, p.referendum = none → ¬ p.MayIssue amount) :=
  ⟨Finance.bat_silence_is_consent, BAT.inaction_approves, Finance.no_bonds_without_referendum⟩

/-- **B14. The capital reserve fund is unusable unless the operating budget
is at least \$2.5 million**: its 2% cap would otherwise be below the \$50,000
minimum purchase. -/
theorem B14_reserve_fund (budget balance : Nat)
    (h : Finance.ReserveFund.BalanceLawful budget balance) (hs : budget < 2500000) :
    balance < Finance.ReserveFund.minimumPurchase :=
  Finance.ReserveFund.fund_unusable_below_2_5_million budget balance h hs

/-- **B15. Splitting a purchase cannot lower its bidding tier**, and nobody in
arrears to the city can win a contract. -/
theorem B15_procurement :
    (∀ (parts : List Nat) p, p ∈ parts →
      (Procurement.methodStrict p).rank
        ≤ (Procurement.methodStrict (Procurement.undertakingAmount parts)).rank) ∧
    (∀ (bids : List Procurement.Bid) w, Procurement.award bids = some w →
      w.inArrearsOrDefault = false) :=
  ⟨Procurement.splitting_cannot_lower_the_tier, fun _ _ h => Procurement.arrears_never_win h⟩

/-- **B16. The ward boundary commission sits every ten years from 2022**, and
its work is always due before the next municipal election. -/
theorem B16_ward_commission (y m : Nat) (h : WardCommission.CreatedIn y m) :
    (2015 < y → 2022 ≤ y ∧ m = 10) ∧
    WardCommission.adoptionDeadline y m < electionDay (WardCommission.adoptionDeadline y m).year :=
  ⟨WardCommission.first_regular_commission h, WardCommission.adoption_before_next_election y m h⟩

/-! ## C. The board as it actually sits: fourteen members

The document formalized here provides for three wards and nine aldermen.  That
was a proposal: the question "Shall the Ansonia City Charter be amended to
reduce the number of Wards to three (3) and the number of Aldermen to nine
(9)?" was on the ballot on 4 November 2014 and failed, and the city still has
seven wards electing two aldermen each.

The rules in `AnsoniaCharter/Aldermen.lean` are stated for a board of any size,
so the same rules can be read for a board of fourteen.  One caution: the
"seven of the members" figure in Sec. 148 is taken from this document, and the
text of Sec. 148 in force has not been checked against it. -/

/-- A fourteen-member board. -/
def N14 : Nat := 7 * 2

/-- Quorum would be eight and a veto override ten. -/
theorem C1_thresholds_at_fourteen (k : Nat) :
    (Aldermen.Quorum N14 k ↔ 8 ≤ k) ∧ (Aldermen.Overrides N14 k ↔ 10 ≤ k) := by
  unfold Aldermen.Quorum Aldermen.Overrides IsMajorityOf IsTwoThirdsOf N14; omega

/-- Sec. 148's "seven of the members" would then be *less than a quorum*: the
emergency procedure's own attendance figure could not support a valid vote. -/
theorem C2_emergency_presence_below_quorum : ¬ Aldermen.Quorum N14 Aldermen.emergencyPresence := by
  decide

/-- And an emergency ordinance would no longer be veto-proof: eight unanimous
members could pass one, but ten are needed to override. -/
theorem C3_emergency_not_veto_proof :
    ∃ t : Tally, Aldermen.EmergencyBypass t ∧ Aldermen.OrdinaryAction N14 t ∧
      ¬ Aldermen.Overrides N14 t.yeas :=
  ⟨{ yeas := 8, nays := 0 }, by decide, by decide, by decide⟩

/-- Five aldermen, rather than three, would be the fewest who could legislate. -/
theorem C4_min_yeas_at_fourteen (t : Tally) (h : Aldermen.OrdinaryAction N14 t) : 5 ≤ t.yeas := by
  have := Aldermen.ordinary_action_min_yeas h
  have e : majorityOf (majorityOf N14) = 5 := by decide
  omega

end Findings
end Ansonia
