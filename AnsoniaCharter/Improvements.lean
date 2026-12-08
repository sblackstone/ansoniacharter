import AnsoniaCharter.Boards

/-!
# Streets, sidewalks, sewers and public improvements
(Secs. 95–125 and 150)

These sections govern how the city lays out streets and builds sidewalks and
sewers, who pays, how owners are notified, and how the resulting assessments
are secured.  The recurring idea is a split of cost between the city and the
"property especially benefited".
-/

namespace Ansonia
namespace Improvements

/-! ## Sec. 95 — opening and laying out streets

> No person shall open or lay out, within the limits of said city, any public
> or private way except in the manner herein provided for the laying out of
> streets and highways.  Any person violating this section shall pay a penalty
> of fifty dollars ($50.00) for each and every day such public or private way
> shall remain open in violation of this section.  Said city shall not be
> liable for any damages sustained upon, or by reason of, any street or highway
> that shall hereafter be opened unless the same shall have been laid out as
> herein provided.  The Board of Aldermen shall not be authorized to lay out
> any new highway or street unless at least one-half (½) of all the damages
> occasioned by such layout, and not less than one-half (½) of the estimated
> expense of bringing said street to the grade adopted, can be assessed upon
> property benefited by said layout.  Whenever a new street shall be laid out
> within the limits of said city, the Board of Aldermen shall, at the time of
> adopting such layout, fix and establish the grade of such new street.
-/

/-- Penalty for an unlawfully opened way: \$50 a day. -/
def unlawfulWayPenalty (daysOpen : Nat) : Dollars := 50 * daysOpen

/-- The finances of a proposed new street. -/
structure Layout where
  /-- All the damages occasioned by the layout. -/
  damages : Dollars
  /-- Estimated expense of bringing the street to the grade adopted. -/
  gradingEstimate : Dollars
  /-- Of the damages, the part that can be assessed on property benefited. -/
  assessableDamages : Dollars
  /-- Of the grading expense, the part that can be assessed on property benefited. -/
  assessableGrading : Dollars
  /-- The aldermen fixed the grade when adopting the layout. -/
  gradeEstablished : Bool
  deriving DecidableEq, Repr

/-- The Board of Aldermen is authorized to lay the street out. -/
def Layout.Authorized (l : Layout) : Prop :=
  l.damages ≤ 2 * l.assessableDamages ∧ l.gradingEstimate ≤ 2 * l.assessableGrading ∧
    l.gradeEstablished = true

instance (l : Layout) : Decidable l.Authorized := by unfold Layout.Authorized; infer_instance

/-- The city answers in damages only for streets laid out as the Charter provides. -/
def CityLiableForStreet (laidOutUnderCharter : Bool) : Prop := laidOutUnderCharter = true

/-- For an authorized layout the city's own exposure is at most half the total. -/
theorem city_bears_at_most_half (l : Layout) (h : l.Authorized)
    (ha : l.assessableDamages ≤ l.damages) (hg : l.assessableGrading ≤ l.gradingEstimate) :
    2 * ((l.damages - l.assessableDamages) + (l.gradingEstimate - l.assessableGrading))
      ≤ l.damages + l.gradingEstimate := by
  obtain ⟨h1, h2, _⟩ := h; omega

/-- A month of keeping an unlawful way open costs \$1,500. -/
example : unlawfulWayPenalty 30 = 1500 := rfl

/-! ## Sec. 97 — building lines

> ... and may establish building lines beyond which it shall be unlawful to
> erect any building; but no building line shall be established unless all the
> damages awarded to the owners of land injured by the establishment of said
> lines can be balanced by benefits assessed upon property situated upon said
> street benefited thereby.

## Sec. 107 — designation of building lines

> ... Any person violating this section shall forfeit and pay, for the use of
> said city, a fine not exceeding one hundred dollars ...  All buildings
> hereafter erected in violation of this section may be removed at the owner's
> expense, such expense to be a lien on the real estate of the violator.
-/

/-- A building line may be established only if it costs the city nothing net. -/
def BuildingLineAuthorized (damagesAwarded benefitsAssessable : Dollars) : Prop :=
  damagesAwarded ≤ benefitsAssessable

/-- Sec. 107's cap on the fine for building beyond the line. -/
def BuildingLineFineLawful (fine : Dollars) : Prop := fine ≤ 100

/-- The Sec. 107 cap coincides with the general cap on ordinance fines in
Sec. 11.I. -/
theorem building_line_fine_matches_general_cap (fine : Dollars) :
    BuildingLineFineLawful fine ↔
      Aldermen.Penalty.WithinCharter { fine := fine, imprisonmentDays := 0 } := by
  simp [BuildingLineFineLawful, Aldermen.Penalty.WithinCharter]

/-! ## Secs. 99 and 119 — special assessments: a floor and a ceiling

> **Sec. 99.** ... In making such assessment it shall be the duty of the Board
> of Aldermen or said committee to assess, as benefits, such sums as may be
> assessed for damages, together with not less than two-thirds of the estimated
> cost of such improvements upon the property which is especially benefited
> thereby; provided, said board can find sufficient benefits accruing to any
> property benefited thereby upon which to assess the same.
>
> **Sec. 119.** The Board of Aldermen shall order the damages assessed to be
> paid to any person to whom they are appraised, or his authorized agent, from
> the city treasury within sixty days thereafter. ...; provided always, that
> the whole amount of the benefits assessed from any improvement authorized by
> this Act shall not exceed the whole amount of damages appraised or assessed
> in consequence thereof, together with the estimated cost of constructing and
> completing such improvement.
-/

/-- The money side of one public improvement. -/
structure Assessment where
  /-- Damages appraised to injured owners. -/
  damages : Dollars
  /-- Estimated cost of constructing and completing the improvement. -/
  cost : Dollars
  /-- Total benefits assessed on property especially benefited. -/
  benefits : Dollars
  deriving DecidableEq, Repr

/-- Sec. 99's floor: all the damages plus at least two-thirds of the cost. -/
def Assessment.MeetsFloor (a : Assessment) : Prop := 3 * a.damages + 2 * a.cost ≤ 3 * a.benefits

/-- Sec. 119's ceiling: never more than damages plus cost. -/
def Assessment.WithinCeiling (a : Assessment) : Prop := a.benefits ≤ a.damages + a.cost

instance (a : Assessment) : Decidable a.MeetsFloor := by unfold Assessment.MeetsFloor; infer_instance
instance (a : Assessment) : Decidable a.WithinCeiling := by
  unfold Assessment.WithinCeiling; infer_instance

/-- What the city itself ends up paying. -/
def Assessment.cityShare (a : Assessment) : Dollars := a.damages + a.cost - a.benefits

/-- Sec. 119: damages are paid from the treasury "within sixty days". -/
def damagesPaymentDays : Nat := 60

/-- **The floor and the ceiling are compatible.**  Whatever the damages and
cost, there is an assessment that satisfies both sections (assess everything). -/
theorem floor_and_ceiling_compatible (damages cost : Dollars) :
    ∃ a : Assessment, a.damages = damages ∧ a.cost = cost ∧ a.MeetsFloor ∧ a.WithinCeiling :=
  ⟨{ damages := damages, cost := cost, benefits := damages + cost }, rfl, rfl,
    by unfold Assessment.MeetsFloor; simp only; omega,
    by unfold Assessment.WithinCeiling; simp only; omega⟩

/-- When both are met, the city pays no more than one-third of the cost... -/
theorem city_share_at_most_one_third (a : Assessment) (hf : a.MeetsFloor) :
    3 * a.cityShare ≤ a.cost := by
  unfold Assessment.MeetsFloor at hf; unfold Assessment.cityShare; omega

/-- ...and the city can never turn a profit on an improvement: the assessed
owners together never pay more than the whole outlay. -/
theorem city_never_profits (a : Assessment) (hc : a.WithinCeiling) :
    a.benefits + a.cityShare = a.damages + a.cost := by
  unfold Assessment.WithinCeiling at hc; unfold Assessment.cityShare; omega

/-! ## Secs. 100, 101, 103, 124 — sidewalks, curbs and gutters

> **Sec. 100.** ... and may at the expense of said city, lay out, construct,
> raise, flag, pave, or make in a suitable manner any crosswalk in said city.
>
> **Sec. 101.** ... Whenever any sidewalk, curb or gutter shall be ordered laid
> by the Board of Aldermen, the superintendent of public works shall execute
> such order ... and shall report in writing the expense thereof to the Board
> of Aldermen who shall investigate the same and approve of it for such amount
> as it shall deem proper.  Said Board of Aldermen shall then assess two-thirds
> of the expense thereof against the persons and property specially benefited
> thereby ...  The publication of such assessment twice in a newspaper
> published in New Haven County and having a circulation in said city shall be
> sufficient notice to all parties in interest.
>
> **Sec. 103.** Whenever any sidewalk, curb or gutter shall have been laid by
> order of the Board of Aldermen in accordance with a grade duly established by
> law, and said Board of Aldermen shall deem it necessary at any time within
> ten years thereafter to alter or change the grade ..., such change,
> alteration or relaying shall be done at the expense of said city, provided,
> where such an alteration ... shall be made necessary by any change or
> alteration of any street line, the expense thereof shall be chargeable as is
> provided by law.
>
> **Sec. 124.** All necessary repairs to sidewalks, curbs, and gutters shall be
> made by said city, when the property owner shall fail to make the same, upon
> order of the Board of Aldermen, and the expense thereof shall be paid by said
> property owner.
-/

/-- Who bears a cost. -/
inductive Payer
  | city
  | abuttingOwners
  | asProvidedByLaw
  /-- The Charter does not say. -/
  | unspecified
  deriving DecidableEq, Repr

/-- Sec. 100: crosswalks are built at the city's expense. -/
def crosswalkPayer : Payer := .city

/-- Sec. 101: `assessed` is exactly two-thirds of the approved `expense`. -/
def SidewalkAssessmentCorrect (expense assessed : Dollars) : Prop := 3 * assessed = 2 * expense

/-- Sec. 101: two publications of the assessment suffice as notice. -/
def sidewalkAssessmentPublications : Nat := 2

/-- Sec. 103: who pays to change the grade of a sidewalk laid by order of the
aldermen. -/
def regradePayer (yearsSinceLaid : Nat) (causedByStreetLineChange : Bool) : Payer :=
  if causedByStreetLineChange then .asProvidedByLaw
  else if yearsSinceLaid ≤ 10 then .city
  else .unspecified

/-- Sec. 124: the owner pays for repairs the city has to make for him. -/
def repairPayer (ownerFailedToRepair : Bool) : Payer :=
  if ownerFailedToRepair then .abuttingOwners else .unspecified

/-- On a new sidewalk the city bears exactly one-third. -/
theorem city_pays_one_third_of_sidewalk {expense assessed : Dollars}
    (h : SidewalkAssessmentCorrect expense assessed) : 3 * (expense - assessed) = expense := by
  unfold SidewalkAssessmentCorrect at h; omega

/-- A Sec. 101 sidewalk assessment (no damages, two-thirds of cost) sits
exactly on the Sec. 99 floor and under the Sec. 119 ceiling: the special rule
for sidewalks is consistent with the general rules. -/
theorem sidewalk_rule_consistent_with_general {expense assessed : Dollars}
    (h : SidewalkAssessmentCorrect expense assessed) :
    Assessment.MeetsFloor { damages := 0, cost := expense, benefits := assessed } ∧
    Assessment.WithinCeiling { damages := 0, cost := expense, benefits := assessed } := by
  unfold SidewalkAssessmentCorrect at h
  unfold Assessment.MeetsFloor Assessment.WithinCeiling
  simp only; omega

/-- An owner who has paid for a new sidewalk is protected against paying again
for a regrade for ten years — unless the street line itself moves. -/
theorem ten_year_regrade_protection (years : Nat) (h : years ≤ 10) :
    regradePayer years false = .city := by
  simp [regradePayer, h]

/-- After ten years the Charter is silent about who pays for a regrade. -/
theorem regrade_after_ten_years_unspecified (years : Nat) (h : 10 < years) :
    regradePayer years false = .unspecified := by
  have : ¬ years ≤ 10 := by omega
  simp [regradePayer, this]

/-! ## Secs. 108, 109, 111 — sewers and drains

> **Sec. 111.** No person shall hereafter construct any sewer or drain of any
> kind upon or from any premises in said city or use or permit any said sewer
> or drain to be used without a permit by said Board of Aldermen or its
> designated agent.  Any person or persons constructing a sewer or drain
> without said permit shall forfeit and pay for the use of said city a fine of
> twenty-five dollars ($25.00) for such construction and a fine of five dollars
> ($5.00) for each day that such sewer or drain is used or permitted to be used
> without such permit being given.
-/

/-- The fine for an unpermitted sewer or drain used for `daysUsed` days. -/
def unpermittedSewerFine (daysUsed : Nat) : Dollars := 25 + 5 * daysUsed

/-- Unlike ordinance penalties (capped at \$100 by Sec. 11.I), the Charter's
own sewer fine is uncapped: it passes \$100 on the sixteenth day of use. -/
theorem sewer_fine_exceeds_ordinance_cap (days : Nat) :
    100 < unpermittedSewerFine days ↔ 16 ≤ days := by
  unfold unpermittedSewerFine; omega

/-- The same is true of the \$50-a-day penalty for an unlawful way (Sec. 95):
it exceeds the ordinance cap on the third day. -/
theorem way_penalty_exceeds_ordinance_cap (days : Nat) :
    100 < unlawfulWayPenalty days ↔ 3 ≤ days := by
  unfold unlawfulWayPenalty; omega

/-! ## Secs. 98, 108, 109 — drainage, sewers and takings

> **Sec. 98.** Said Board of Aldermen shall have power to order and make any
> alterations or changes in the channel or banks of any stream or water course
> within the limits of said city and to acquire and take any land to accomplish
> said alterations or changes ...; also to take any land that may be necessary
> for the construction, maintaining, and keeping in repair of any drain or
> drains, sewers, gutters, or passageways for surface water ... provided, that
> compensation shall be made for any land so taken. ...
>
> **Sec. 108.** The Board of Aldermen shall have power by itself or by a
> committee to lay out, construct, maintain, keep, and repair sewers and drains
> through or along any street, highway, public or private ground, within or
> without said city ... and when said sewers or drains shall be laid through
> any lands or shall be made to empty into any water courses within or without
> the limits of said city, the damage thereby done to the owner of said lands
> and water courses shall be assessed as hereinafter provided.
>
> **Sec. 109.** The Board of Aldermen shall have power to order the owners of
> buildings situated upon any street or any highway within said city, where any
> sewer or drain shall have been made, to make connections with any sewer or
> drain ...  No person shall construct any drain or sewer of any kind ...
> without the consent of the said Board of Aldermen or its designated agent.
-/

/-- A taking of land for drainage is lawful only with compensation. -/
def DrainageTakingLawful (compensationMade : Bool) : Prop := compensationMade = true

/-- Sewers may run outside the city, but the damage done must be assessed. -/
def SewerOutsideCityLawful (damageAssessed : Bool) : Prop := damageAssessed = true

/-- The board may order a building connected to the sewer only where a sewer
or drain has been made in its street. -/
def MayOrderSewerConnection (sewerInStreet : Bool) : Prop := sewerInStreet = true

/-- Who may consent to a private drain or sewer. -/
inductive SewerConsent
  | boardOfAldermen
  | designatedAgent
  | none
  deriving DecidableEq, Repr

/-- A private drain or sewer may be built or used. -/
def SewerConsent.Sufficient : SewerConsent → Prop
  | .none => False
  | _ => True

/-- There is no taking without compensation. -/
theorem no_uncompensated_taking : ¬ DrainageTakingLawful false := by
  simp [DrainageTakingLawful]

/-! ## Sec. 112 — notice and hearing before an improvement

> Before said Board of Aldermen, or any committee thereof, shall determine to
> lay out, alter, extend, enlarge, pave, or macadamize, change, or discontinue
> any highway ..., said board or said committee shall cause a notice signed by
> the Mayor or by the city clerk ... which notice shall be published not less
> than three times in some newspaper published in said city, at least ten (10)
> days before the time fixed in said notice for said hearing, and said
> publication shall be legal and sufficient notice ..., or said notice may be
> served by any proper officer or indifferent person upon the owner of any of
> said lands, if a resident of said city, by leaving with him, or at his usual
> place of abode, a copy thereof at least ten days before said hearing, and if
> not a resident, then upon the person in possession or charge of said
> premises, and also by sending by mail, postage paid, to such owner, if his
> address can be learned, a copy of such notice at least ten (10) days before
> the time fixed in said notice for such hearing ...
-/

/-- How notice of a proposed improvement was given. -/
inductive Notice
  /-- Published `times` times, the publication being `daysBefore` days before the hearing. -/
  | publication (times daysBefore : Nat)
  /-- Left with a resident owner or at his usual place of abode. -/
  | serviceOnResidentOwner (daysBefore : Nat)
  /-- For a non-resident owner: left with the person in possession, and mailed
  to the owner if his address can be learned. -/
  | serviceOnNonResidentOwner (daysBefore : Nat) (addressKnown : Bool) (mailedDaysBefore : Option Nat)
  deriving DecidableEq, Repr

/-- The notice is "legal and sufficient". -/
def Notice.Sufficient : Notice → Prop
  | .publication times daysBefore => 3 ≤ times ∧ 10 ≤ daysBefore
  | .serviceOnResidentOwner daysBefore => 10 ≤ daysBefore
  | .serviceOnNonResidentOwner daysBefore addressKnown mailed =>
      10 ≤ daysBefore ∧ (addressKnown = true → ∃ d, mailed = some d ∧ 10 ≤ d)

/-- A notice must be signed by the Mayor or the city clerk. -/
def NoticeSigner : Office → Prop
  | .mayor | .townAndCityClerk => True
  | _ => False

/-- Three publications are needed for a hearing on an improvement — one more
than Sec. 148 requires before an ordinance is put on its passage. -/
example : (Notice.publication 3 10).Sufficient ∧ ¬ (Notice.publication 2 10).Sufficient := by
  simp [Notice.Sufficient]

/-- If a non-resident owner's address is unknown, service on the person in
possession is enough. -/
theorem unknown_address_needs_no_mailing (days : Nat) (h : 10 ≤ days) :
    (Notice.serviceOnNonResidentOwner days false none).Sufficient := by
  simp [Notice.Sufficient, h]

/-! ## Secs. 113, 115, 116 — order, notice of the order, appeal

> **Sec. 115.** It shall be the duty of the city clerk, within five days after
> the passage of any order relative to such improvement or the assessment of
> damages and benefits, to give written notice thereof to any and all persons
> affected thereby ...  No such order shall be deemed to have been passed until
> the Mayor has approved the same or failed to disapprove it within five days
> thereafter as provided in this Act. ...
>
> **Sec. 116.** An appeal shall be allowed to any person aggrieved ... which
> appeal shall be taken to the Superior Court, at the next regular return day,
> or next but one, following the passage of the vote or order appealed from
> ...  No appeal shall prevent the making of any public improvement during the
> pending of such an appeal and the city may immediately enter upon, take and
> hold any real property or interest therein which it determines is necessary
> for use in connection with the making of said public improvement.
-/

/-- What the aldermen must do once they decide, after the hearing, to make an
improvement (Sec. 113): have a survey and map made and filed with the clerk,
record a particular description, and "at the same time appraise and assess all
damages and benefits".  They *may* also fix a time for payment of benefits and
a rate of interest on the unpaid balance. -/
structure ImprovementOrder where
  hearingHeld : Bool
  surveyAndMapFiled : Bool
  descriptionRecorded : Bool
  damagesAndBenefitsAssessed : Bool
  deriving DecidableEq, Repr

def ImprovementOrder.Regular (o : ImprovementOrder) : Prop :=
  o.hearingHeld = true ∧ o.surveyAndMapFiled = true ∧ o.descriptionRecorded = true ∧
    o.damagesAndBenefitsAssessed = true

/-- No improvement order without a prior hearing (Secs. 112–113). -/
theorem no_order_without_hearing (o : ImprovementOrder) (h : o.hearingHeld = false) :
    ¬ o.Regular := by
  rintro ⟨h1, _⟩; simp_all

/-- Sec. 115: the clerk has five days from passage to give notice. -/
def clerkNoticeDays : Nat := 5

/-- The day (counted from the aldermen's vote) on which an improvement order
is "deemed to have been passed", given the day on which the Mayor approved, if
he did.  If he neither approves nor (timely) disapproves, passage is deemed on
the fifth day. -/
def deemedPassedOn (mayorApprovedOnDay : Option Nat) : Nat :=
  match mayorApprovedOnDay with
  | some d => min d Aldermen.vetoWindowDays
  | none => Aldermen.vetoWindowDays

/-- The last day (counted from the aldermen's vote) for the clerk's notice. -/
def clerkNoticeDeadline (mayorApprovedOnDay : Option Nat) : Nat :=
  deemedPassedOn mayorApprovedOnDay + clerkNoticeDays

/-- Sec. 116: "No appeal shall prevent the making of any public improvement
during the pending of such an appeal". -/
def appealStaysImprovement : Bool := false

/-- The clerk's notice is never due later than ten days after the vote... -/
theorem clerk_notice_within_ten_days (m : Option Nat) : clerkNoticeDeadline m ≤ 10 := by
  unfold clerkNoticeDeadline deemedPassedOn clerkNoticeDays Aldermen.vetoWindowDays
  cases m <;> simp <;> omega

/-- ...and if the Mayor signs on the day of the vote, it is due within five. -/
theorem prompt_approval_starts_clock : clerkNoticeDeadline (some 0) = 5 := rfl


/-! ## Secs. 121–123 — petitions for sidewalks and gutters

> **Sec. 121.** Whenever a petition shall be presented ... such petition shall
> be continued to the next regular meeting of said board, and notice of the
> pendency of said petition shall be given ...  A notice signed by the city
> clerk and published in a newspaper published in said city at least five days
> before said meeting shall be deemed sufficient ...
>
> **Sec. 122.** If it shall appear at such next regular meeting that two-thirds
> in number of the persons owning property situated on the street, highway, or
> avenue described in such petition are in favor of having the work done as
> prayed for in said petition, it shall thereupon be the duty of said Board of
> Aldermen to comply with the prayer of said petition ...
-/

/-- Sec. 121: published notice at least five days before the meeting. -/
def PetitionNoticeSufficient (daysBeforeMeeting : Nat) : Prop := 5 ≤ daysBeforeMeeting

/-- Sec. 122: the aldermen *must* grant the petition. -/
def AldermenMustComply (owners inFavor : Nat) : Prop := IsTwoThirdsOf inFavor owners

instance (a b : Nat) : Decidable (AldermenMustComply a b) := by
  unfold AldermenMustComply; infer_instance

/-- Sec. 123: notice of a safeguards order is served "within five days after
the passage of the same". -/
def safeguardNoticeDays : Nat := 5

/-- A street's owners, each with the frontage (in feet) he owns and whether he
favours the petition. -/
structure Owner where
  frontage : Nat
  inFavor : Bool
  deriving DecidableEq, Repr

def ownersInFavor (os : List Owner) : Nat := (os.filter (·.inFavor)).length
def frontageInFavor (os : List Owner) : Nat := ((os.filter (·.inFavor)).map (·.frontage)).sum
def totalFrontage (os : List Owner) : Nat := (os.map (·.frontage)).sum

/-- **Heads, not feet.**  Sec. 122 counts owners "in number", not by frontage.
Two small owners can therefore bind the aldermen over the objection of an
owner who holds more than 98% of the street. -/
theorem petition_counts_heads_not_frontage :
    ∃ os : List Owner, AldermenMustComply os.length (ownersInFavor os) ∧
      50 * frontageInFavor os < totalFrontage os :=
  ⟨[⟨10, true⟩, ⟨10, true⟩, ⟨990, false⟩], by decide, by decide⟩

/-- On a street of nine owners, six must favour the work. -/
example : AldermenMustComply 9 6 ∧ ¬ AldermenMustComply 9 5 := by decide

/-! ## Sec. 150 — assessment liens

> All assessments of benefits for public improvements made under the
> provisions of this Act shall be and remain a lien or real encumbrance upon
> the land or property upon which they are respectively made, and shall take
> precedence of all other liens or encumbrances thereon, except taxes due the
> state; and may be foreclosed in the same manner as if said lien were a
> mortgage ...; provided, however, that such lien shall not continue to exist
> for a longer period than sixty days after the giving of notice as
> hereinbefore prescribed, unless within that period a certificate, signed by
> the collector of taxes of said city, describing the premises on which such
> lien exists, and the amount claimed by said city as the lien thereon, shall
> be lodged with the town clerk of said Town of Ansonia, and that said lien
> shall cease to exist whenever a certificate thereof, signed by the collector
> of taxes, shall be filed with said town clerk. ...
-/

/-- Claims against a parcel, for ranking purposes. -/
inductive Encumbrance
  | stateTaxes
  | improvementAssessment
  | other
  deriving DecidableEq, Repr

/-- Rank (lower is paid first). -/
def Encumbrance.rank : Encumbrance → Nat
  | .stateTaxes => 0
  | .improvementAssessment => 1
  | .other => 2

/-- `a` is paid ahead of `b`. -/
def Encumbrance.Outranks (a b : Encumbrance) : Prop := a.rank < b.rank

/-- The history of one assessment lien, in days counted from the notice. -/
structure Lien where
  /-- Day the collector's certificate was lodged with the town clerk, if ever. -/
  certificateLodged : Option Nat
  /-- Day a certificate of discharge was filed, if ever. -/
  dischargeFiled : Option Nat
  deriving DecidableEq, Repr

/-- The lien lapses unless perfected within sixty days. -/
def lienPerfectionDays : Nat := 60

/-- The certificate was lodged in time. -/
def Lien.Perfected (l : Lien) : Prop := ∃ d, l.certificateLodged = some d ∧ d ≤ lienPerfectionDays

/-- The lien exists on day `today`. -/
def Lien.ExistsOn (l : Lien) (today : Nat) : Prop :=
  (today ≤ lienPerfectionDays ∨ l.Perfected) ∧ ∀ d, l.dischargeFiled = some d → today < d

/-- An assessment lien outranks a mortgage but yields to state taxes. -/
theorem lien_priority :
    Encumbrance.Outranks .stateTaxes .improvementAssessment ∧
    Encumbrance.Outranks .improvementAssessment .other := by
  simp [Encumbrance.Outranks, Encumbrance.rank]

/-- **An unrecorded lien dies on day 61.** -/
theorem unperfected_lien_lapses (today : Nat) (h : lienPerfectionDays < today) :
    ¬ Lien.ExistsOn { certificateLodged := none, dischargeFiled := none } today := by
  rintro ⟨h1 | ⟨d, hd, _⟩, _⟩
  · omega
  · cases hd

/-- A certificate lodged one day late does not save it. -/
theorem late_certificate_is_useless (today : Nat) (h : lienPerfectionDays < today) :
    ¬ Lien.ExistsOn { certificateLodged := some 61, dischargeFiled := none } today := by
  rintro ⟨h1 | ⟨d, hd, hle⟩, _⟩
  · omega
  · cases hd; unfold lienPerfectionDays at hle; omega

/-- A timely certificate keeps the lien alive indefinitely, until discharged. -/
theorem perfected_lien_endures (d today : Nat) (h : d ≤ lienPerfectionDays) :
    Lien.ExistsOn { certificateLodged := some d, dischargeFiled := none } today :=
  ⟨Or.inr ⟨d, rfl, h⟩, fun _ hd => by cases hd⟩

/-- The sixty days the city has to pay damages (Sec. 119) and the sixty days it
has to perfect its lien for benefits (Sec. 150) are the same length. -/
theorem pay_and_perfect_windows_match : damagesPaymentDays = lienPerfectionDays := rfl

/-! ## Sec. 125 — public parks

> The Board of Aldermen shall lay out, alter, exchange, extend, manage,
> improve, and maintain all public parks, and may procure by gift, purchase,
> lease, exchange, or other contract, or by condemnation, in the same manner
> and form as specified in this Charter for the layout, extension, and
> alteration of streets, land for the same, both in and outside the limits of
> said city ...
-/

/-- How park land may be acquired. -/
inductive ParkAcquisition
  | gift | purchase | lease | exchange | otherContract | condemnation
  deriving DecidableEq, Repr

/-- Park land may be acquired "both in and outside the limits of said city". -/
def parkLandMayLieOutsideCity : Bool := true

end Improvements
end Ansonia

namespace Ansonia.Improvements

/-! ## Sec. 120 — payment of special benefits

> Any sums assessed by said Board of Aldermen as special benefits shall be
> ordered paid into the city treasury within such time as said board shall
> order.
-/

/-- A special benefit is paid on time: by the day the board fixed. -/
def BenefitPaidOnTime (dueDay paidDay : Nat) : Prop := paidDay ≤ dueDay

/-- Unlike damages owed *by* the city (sixty days, Sec. 119), the time for
owners to pay benefits is whatever the board orders: the Charter fixes none. -/
theorem benefit_deadline_is_discretionary (dueDay : Nat) : BenefitPaidOnTime dueDay dueDay :=
  Nat.le_refl _

end Ansonia.Improvements
