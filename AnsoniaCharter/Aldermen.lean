import AnsoniaCharter.Elections

/-!
# The Board of Aldermen (Secs. 11 and 148)

Sec. 11 is the heart of the Charter: it creates the legislative body, fixes its
quorum and voting rules, and enumerates what it may legislate about.  Sec. 148
adds the procedure an ordinance must go through.  The Mayor's veto, which
Sec. 11 repeatedly refers to ("subject to the approval or disapproval of the
Mayor as hereinbefore provided"), is in Sec. 8(14) and is modelled here too so
that the life of an ordinance can be followed from start to finish.

Every rule is stated for a board of arbitrary size `N` and then specialized to
the Charter's own board (`boardOfAldermenSize = 9`), so that the consequences
can be re-derived if the number of wards or of aldermen per ward changes.
-/

namespace Ansonia
namespace Aldermen

/-! ## Sec. 11.A — General

> There shall be a Board of Aldermen in said city, composed of all the
> Aldermen, who, with the approval of the Mayor, or over his veto as provided
> for in this Act, shall exercise all the powers conferred upon said city,
> except as otherwise provided.  Said Aldermen shall be residents and electors
> of their respective wards at the time of their election, as hereinbefore
> provided, and no subsequent removal from one ward of the city to another ward
> of said city shall operate to vacate said office of Aldermen ...
-/

/-- The Charter's board: nine aldermen. -/
abbrev N : Nat := boardOfAldermenSize

/-- Whether an alderman keeps his seat after moving, per Sec. 11.A.  Moving to
another ward *of the city* never vacates the seat.  (Sec. 11.A is silent about
moving out of the city; Sec. 145's requirement that elected officers be
resident electors is what speaks to that.) -/
def SeatSurvivesMove (after : Person) : Prop := after.resident = true

/-- Moving between wards does not vacate the seat, whatever the wards are. -/
theorem move_between_wards_keeps_seat (p : Person) (newWard : Nat) (h : p.resident = true) :
    SeatSurvivesMove { p with ward := newWard } := h

/-! ## Sec. 11.B — President

> At the beginning of each municipal year said board at its first meeting shall
> elect a president.  In case of the death, resignation, removal, or disability
> of the Mayor, such president shall perform the duties of said Mayor during
> his absence, or until another Mayor shall be elected as provided for in this
> Act, or until such disability be removed.
-/

/-- Why the Mayor's office is not being exercised by the Mayor. -/
inductive MayoralIncapacity
  | death | resignation | removal | disability
  deriving DecidableEq, Repr

/-- Who performs the Mayor's duties. -/
inductive ActingExecutive
  | mayor
  | presidentOfBoard
  deriving DecidableEq, Repr

/-- Sec. 11.B: the president of the board acts whenever the Mayor is
incapacitated and no successor has yet been elected under Sec. 143. -/
def actingExecutive (incapacity : Option MayoralIncapacity) (successorElected : Bool) :
    ActingExecutive :=
  match incapacity, successorElected with
  | some _, false => .presidentOfBoard
  | _, _ => .mayor

/-- The executive power is never in abeyance: someone always holds it. -/
theorem always_an_executive (i : Option MayoralIncapacity) (s : Bool) :
    actingExecutive i s = .mayor ∨ actingExecutive i s = .presidentOfBoard := by
  cases i <;> cases s <;> simp [actingExecutive]

/-! ## Sec. 11.C — Meetings and quorum

> Said Board of Aldermen shall hold regular meetings and may be specially
> convened at any time by the Mayor or the acting Mayor by a written notice sent
> to each alderman by the city clerk twenty-four hours previous to the holding
> of any special meeting, and the Mayor shall call a special meeting whenever
> requested so to do in writing by a majority of said aldermen.  A majority of
> all the members of said board elected shall constitute a quorum, but any
> number less than a quorum present at any meeting may adjourn from time to
> time, not exceeding one week by any one adjournment, and may compel the
> attendance of absent members in such manner as said board may prescribe.
-/

/-- "A majority of all the members of said board elected shall constitute a quorum". -/
def Quorum (N present : Nat) : Prop := IsMajorityOf present N

instance (N present : Nat) : Decidable (Quorum N present) := by unfold Quorum; infer_instance

/-- Hours of written notice required for a special meeting. -/
def specialMeetingNoticeHours : Nat := 24

/-- The Mayor *must* call a special meeting on the written request of a
majority of the aldermen. -/
def MayorMustCallSpecialMeeting (N requesters : Nat) : Prop := IsMajorityOf requesters N

/-- Less than a quorum may still adjourn, but for no more than a week at a time. -/
def AdjournmentWithoutQuorumOK (days : Nat) : Prop := days ≤ 7

/-! ## Sec. 11.D — Rules, discipline, expulsion, roll calls

> Said board may determine the rules of its proceedings according to the
> general principles of parliamentary law, punish its members for disorderly
> conduct, and, by a two-thirds vote of all the members present and absent,
> expel a member for due cause, provided, that there shall be no such expulsion
> or removal except on charges preferred and after a hearing had thereon.  The
> vote taken upon any question before said board, upon the request of one-third
> of the members present, shall be taken by yeas and nays, and such vote shall
> be duly recorded.
-/

/-- What must be true before a member may be expelled. -/
structure Expulsion where
  yeas : Nat
  chargesPreferred : Bool
  hearingHeld : Bool
  dueCause : Bool
  deriving Repr

/-- "by a two-thirds vote of all the members present and absent ... on charges
preferred and after a hearing had thereon". -/
def Expulsion.Valid (N : Nat) (e : Expulsion) : Prop :=
  IsTwoThirdsOf e.yeas N ∧ e.chargesPreferred = true ∧ e.hearingHeld = true ∧ e.dueCause = true

/-- A recorded yea-and-nay vote is required "upon the request of one-third of
the members present". -/
def RollCallRequired (present requesters : Nat) : Prop := IsOneThirdOf requesters present

/-! ## Sec. 11.E — Bribery of members

> Any member of said board, who shall, while holding office therein, directly
> or indirectly, take or bargain for any fee, compensation, or reward to
> influence his official action or vote upon any proceeding, vote, resolution,
> or matter pending in said Board of Aldermen, shall pay the said city a fine
> of five hundred dollars, and be expelled from said board, and be forever
> disqualified from holding any office in said city.
-/

/-- The consequences the Charter attaches to an official's taking a bribe. -/
structure BriberyConsequence where
  fine : Dollars
  removedFromOffice : Bool
  disqualifiedForever : Bool
  deriving DecidableEq, Repr

/-- Sec. 11.E. -/
def briberyConsequence : BriberyConsequence :=
  { fine := 500, removedFromOffice := true, disqualifiedForever := true }

/-! ## Sec. 11.F — Witnesses

> The presiding officer of said board, of the several committees thereof, and
> of the several boards of said city, shall have power to compel the attendance
> and testimony of witnesses, and the production of books, papers, and other
> evidence, in the same manner as a court of justice may, and to administer
> oaths.  The refusal of any witness to testify ... shall constitute a
> misdemeanor ...  No witness shall be excused from testifying touching his
> knowledge of the matter under inquiry, but such testimony shall not be used
> against him in any prosecution except for perjury.
-/

/-- The kind of prosecution in which compelled testimony is offered. -/
inductive Prosecution
  | perjury
  | other
  deriving DecidableEq, Repr

/-- Sec. 11.F: use immunity for compelled testimony, with a perjury exception. -/
def CompelledTestimonyUsable : Prosecution → Prop
  | .perjury => True
  | .other => False

/-! ## Sec. 11.G — Elections and confirmations by ballot

> All elections to office or to any position by said board, and all nominations
> of the Mayor confirmed by said board, shall be made by ballot, and a majority
> of all the votes cast shall be sufficient to elect or confirm.
-/

/-- "a majority of all the votes cast shall be sufficient to elect or confirm". -/
def ElectsOrConfirms (votesFor votesCast : Nat) : Prop := IsMajorityOf votesFor votesCast

instance (a b : Nat) : Decidable (ElectsOrConfirms a b) := by unfold ElectsOrConfirms; infer_instance

/-! ## Sec. 11.H — Supervision, investigation, rewards

> Said board shall have power to supervise and investigate all departments,
> officers, boards, and employees of the government of the city ...  Said Board
> of Aldermen shall also have power to offer and pay rewards or to authorize the
> police commissioners of said city to offer and pay rewards to persons
> furnishing information leading to the arrest and conviction of any person
> committing crime in said city, provided no such reward shall be paid to any
> member of the police department of said city, and any such reward so offered
> shall be reasonable in amount.
-/

/-- A reward may be paid only to someone outside the police department, and
only in a reasonable amount. -/
def RewardPayable (recipientIsPolice reasonable : Bool) : Prop :=
  recipientIsPolice = false ∧ reasonable = true

/-! ## Sec. 11.I — General powers

> The Board of Aldermen when assembled according to law shall have power by the
> affirmative vote of a majority of its members, present, subject to the
> approval or disapproval of the Mayor as hereinbefore provided, to exercise
> the powers hereinafter conferred and specified, to make, alter, and repeal
> ordinances for the purpose of carrying the same into effect, not inconsistent
> with the provisions of this Act or the statute laws of this state, or with
> the authority given to the standing boards by this Act, and to prescribe
> penalties not exceeding one hundred dollars' fine or thirty days'
> imprisonment, or both, for any violation of the same ...
-/

/-- The board acts "by the affirmative vote of a majority of its members,
present", at a meeting with a quorum. -/
def OrdinaryAction (N : Nat) (t : Tally) : Prop :=
  t.present ≤ N ∧ Quorum N t.present ∧ IsMajorityOf t.yeas t.present

instance (N : Nat) (t : Tally) : Decidable (OrdinaryAction N t) := by
  unfold OrdinaryAction; infer_instance

/-- A penalty attached to an ordinance. -/
structure Penalty where
  fine : Dollars
  imprisonmentDays : Nat
  deriving DecidableEq, Repr

/-- "penalties not exceeding one hundred dollars' fine or thirty days'
imprisonment, or both". -/
def Penalty.WithinCharter (p : Penalty) : Prop := p.fine ≤ 100 ∧ p.imprisonmentDays ≤ 30

instance (p : Penalty) : Decidable p.WithinCharter := by unfold Penalty.WithinCharter; infer_instance

/-- The purposes for which Sec. 11.I says ordinances "may be" made, in the
order the section lists them. -/
inductive Purpose
  /-- "manage, regulate, and control the finances, property, real and personal of the city" -/
  | financesAndProperty
  /-- "regulate the assessment and collection of taxes and the enforcement of liens" -/
  | taxesAndLiens
  /-- "provide the mode of keeping the accounts ... and of adjusting and paying claims" -/
  | accountsAndClaims
  /-- "provide for the police of said city" -/
  | police
  /-- "punish resistance, hindrance or obstruction to any public officer" -/
  | obstructionOfOfficers
  /-- "protect said city from fire" -/
  | fireProtection
  /-- "organize, maintain, and regulate a fire department and fire apparatus" -/
  | fireDepartment
  /-- "regulate the construction and the mode of building and the materials used" -/
  | buildingConstruction
  /-- "regulate the cleaning of chimneys" -/
  | chimneys
  /-- "grant permits for the erection, addition to, repair, and enlargement of buildings" -/
  | buildingPermits
  /-- "districts ... within which it shall not be lawful to remove any wooden building" -/
  | woodenBuildingDistricts
  /-- "prohibit the erection or use ... of buildings which ... are or may become unsafe" -/
  | unsafeBuildings
  /-- "plans and specifications ... submitted to said building inspector for his approval" -/
  | buildingPlanApproval
  /-- "convenient and safe egress, in case of fire or other accident, from theaters" -/
  | egress
  /-- "prohibit the carrying of concealed weapons" -/
  | concealedWeapons
  /-- "firearms, explosives, and inflammable materials and dangerous machinery" -/
  | firearmsAndExplosives
  /-- "public hydrants, cisterns, wells, pumps, and watering troughs" -/
  | hydrantsAndWater
  /-- "protect from injury fire alarm telegraphs ... and public gas and other lamps" -/
  | fireAlarmsAndLamps
  /-- "establish building lines in the streets and ways" -/
  | buildingLines
  /-- "laying out, grading, discontinuing, altering ... highways, streets, walks, bridges" -/
  | layoutOfPublicWays
  /-- "assessment of all damages or benefits for any such work or improvement" -/
  | assessmentOfDamagesAndBenefits
  /-- "forms of proceeding ... in all cases of taking land for public use" -/
  | takingProcedure
  /-- "make, repair, purify, light, and keep open and safe for public use and travel" -/
  | streetMaintenance
  /-- "regulate the width of all streets, highways, gutters, and sidewalks" -/
  | streetWidths
  /-- "shows, parades, assemblages, processions, and music in said streets" -/
  | paradesAndAssemblies
  /-- "erection of poles and stringing of wires for telegraph, telephones, electric lights" -/
  | polesAndWires
  /-- "speed at which animals, carts, bicycles, street cars, or other vehicles shall be ridden" -/
  | speedOfVehicles
  /-- "running at large of animals in the streets or public places" -/
  | animalsAtLarge
  /-- "running at large of dogs ... restraining or killing of dogs" -/
  | dogs
  /-- "license and regulate public hacks, carriages, sleighs, carts, and trucks" -/
  | hacksAndCarriages
  /-- "provide public stands for public conveyances" -/
  | publicStands
  /-- "excavation or opening of streets, highways, and public grounds" -/
  | streetExcavation
  /-- "laying of gas pipes, water pipes, and drains ... in the streets" -/
  | pipesInStreets
  /-- "planting, protection, and removal of trees, plants, and shrubs" -/
  | treesAndShrubs
  /-- "fencing of any lands fronting on a public street" -/
  | fencing
  /-- "distribution of handbills ... and the peddling or vending of any goods" -/
  | handbillsAndPeddling
  /-- "sprinkling of streets ... and for the assessment of the cost thereof" -/
  | streetSprinkling
  /-- "keep the streets and all public places quiet"; bells, steam whistles, crying of goods -/
  | noise
  /-- "require owners ... to make connections with gas, water, sewer ... before permanent improvements" -/
  | utilityConnectionsBeforePaving
  /-- "use of sidewalks ... keep the sidewalks ... free from snow, ice, and other obstructions" -/
  | sidewalksAndSnow
  /-- "throwing or depositing of sweepings, dust, ashes, offal, dirt, garbage" -/
  | litter
  /-- "signs, signposts, awnings, awning-posts, poles, horse-troughs, steps, railings" -/
  | signsAndAwnings
  /-- "regulate the numbering of houses, buildings, and lots" -/
  | houseNumbering
  /-- "regulate or change the names of streets and parks" -/
  | streetNames
  /-- "establish and maintain public parks" -/
  | publicParks
  /-- "lighting the streets, highways, and other public places" -/
  | streetLighting
  /-- "authorize the closing of any street, alley, or public place" -/
  | streetClosing
  /-- "regulate the width of tires on wheels of vehicles" -/
  | tireWidths
  /-- "provide for the health of the city, and the prevention of the spread of ... diseases" -/
  | publicHealth
  /-- "prevent nuisances and summarily to abate the same" -/
  | nuisances
  /-- "inspection of food and to regulate the selling thereof" -/
  | foodInspection
  /-- "sinks, cesspools, sties, drains, sewers, privies, barns, and outhouses" -/
  | cesspoolsAndPrivies
  /-- "carting of manure or other offensive matter" -/
  | manure
  /-- buildings for "business, trade, or manufacture ... prejudicial to public health or safety" -/
  | noxiousTrades
  /-- "inspection of gas pipes, water pipes, plumbing, drainage, sewerage, and electrical lines" -/
  | inspectionOfPipesAndWires
  /-- "regulate trade, markets, commerce, and weights and measures" -/
  | tradeAndMarkets
  /-- "punish the use of false weights and measures" -/
  | falseWeights
  /-- "license, tax, and regulate branch stores and other concerns established for temporary purposes" -/
  | temporaryStores
  /-- "require bonds from all persons undertaking work of a dangerous character" -/
  | bondsForDangerousWork
  /-- "measuring, inspecting, and manner of selling wood and charcoal ... sale of goods by public auction" -/
  | woodCharcoalAndAuctions
  /-- "inspection of produce brought into said city" -/
  | produceInspection
  /-- "establish quarantine regulations" -/
  | quarantine
  /-- "burial and disinterment of the dead ... burial grounds" -/
  | burials
  /-- "preserve the public peace and order" -/
  | publicPeace
  /-- "compel the closing of saloons ... at such suitable hours during the night season" -/
  | saloonClosing
  /-- "suppress and prevent vice" -/
  | vice
  /-- "sports, exhibitions, public amusements and performances, and billiard and bowling saloons" -/
  | amusements
  /-- "suppress gambling, policy playing, pool selling ... houses of ill-fame" -/
  | gamblingAndIllFame
  /-- "destroy any instruments and devices of gaming, and to restrain fraudulent practices" -/
  | gamingDevicesAndFraud
  /-- "protect from injury or defacement all public buildings and other public property" -/
  | protectionOfPublicProperty
  /-- "swimming or bathing in public or exposed places" -/
  | swimming
  /-- "establish and maintain or license and regulate public bathing houses" -/
  | bathingHouses
  /-- "coasting and sliding on the streets and public grounds" -/
  | coasting
  /-- "trespassers in gardens, cemeteries, public places, and enclosures" -/
  | trespass
  /-- "restrain and punish vagrants and beggars" -/
  | vagrancy
  /-- "prevent cruelty to animals" -/
  | crueltyToAnimals
  /-- "construction and operation of street railroads pursuant to the general laws" -/
  | streetRailroads
  /-- "provide a public seal" -/
  | publicSeal
  /-- "authorize a census of the city" -/
  | census
  /-- "receive gifts, donations, and bequests for public purposes and public trusts" -/
  | giftsAndTrusts
  /-- "appropriations for public receptions, parades, concerts, and celebrations" -/
  | receptionsAndCelebrations
  /-- "take, occupy, and appropriate for the purposes of sewerage and drainage ... water courses" -/
  | waterCourses
  /-- "manner of warning all city elections, and meetings of the Board of Aldermen" -/
  | warningOfElectionsAndMeetings
  /-- "prescribe forms of oath for all offices of said city" -/
  | oaths
  /-- "form of bonds to be given by the treasurer and other city officers" -/
  | officialBonds
  /-- "duties of all officers and employees ... not expressly defined by the provisions of this Act" -/
  | dutiesOfOfficers
  /-- "salaries and compensation of all officers and employees ... not expressly designated" -/
  | salaries
  /-- "duties and compensation of employees of the city not otherwise provided for" -/
  | employeeDutiesAndPay
  /-- "removal or expulsion of any officer on account of corruption or malfeasance in office" -/
  | removalForCorruption
  /-- "regulate the conduct of elections, subject to ... the general election laws" -/
  | conductOfElections
  /-- "prevent illegal voting and disorder at city elections" -/
  | illegalVoting
  /-- "do all things necessary to make effectual the powers herein and by law conferred" -/
  | necessaryAndProper
  deriving DecidableEq, Repr

/-- The legal setting of a proposed ordinance. -/
structure OrdinanceContext where
  purpose : Purpose
  penalty : Option Penalty := none
  /-- The matter "is or shall hereafter be regulated by any public statute", or
  the power to regulate it has been conferred by statute on another authority. -/
  preemptedByStatute : Bool
  /-- Inconsistent with the Charter, the statute laws of the state, or "the
  authority given to the standing boards by this Act". -/
  inconsistent : Bool
  deriving Repr

/-- An ordinance is within the Sec. 11.I grant.

> ... provided, however, that nothing herein contained shall authorize said
> Board of Aldermen to enact any ordinance upon any matter which is or shall
> hereafter be regulated by any public statute, or the power to regulate which
> has been or shall be conferred upon any other authority by any public statute.
-/
def OrdinanceContext.WithinPowers (c : OrdinanceContext) : Prop :=
  c.preemptedByStatute = false ∧ c.inconsistent = false ∧
    ∀ p, c.penalty = some p → p.WithinCharter

/-! ### The city clerk's pension

> The Board of Aldermen of the City of Ansonia, with the approval of the Mayor,
> may pension any person who has served as city clerk of said city for
> twenty-five (25) years and who has attained the age of fifty-five (55) years,
> such pension shall be one-half (½) of the annual salary of said city clerk.
> Any person receiving such pension shall be ineligible to hold any other
> salaried position in the government of said city.
-/

/-- Eligibility for the clerk's pension. -/
def ClerkPensionEligible (yearsAsClerk age : Nat) : Prop := 25 ≤ yearsAsClerk ∧ 55 ≤ age

instance (a b : Nat) : Decidable (ClerkPensionEligible a b) := by
  unfold ClerkPensionEligible; infer_instance

/-- The pension, in cents, for an annual salary given in whole dollars: exactly
half.  (Cents are used so that half of an odd salary is represented exactly.) -/
def clerkPensionCents (annualSalary : Dollars) : Nat := annualSalary * 50

/-- Anyone old enough to have served 25 years as clerk from age 18 is at least
43, so the age-55 condition is a real additional constraint, not a redundancy. -/
theorem pension_age_not_redundant : ∃ years age, 25 ≤ years ∧ 18 + years ≤ age ∧
    ¬ ClerkPensionEligible years age :=
  ⟨25, 43, by decide, by decide, by decide⟩

/-! ### The fiscal year

> The Board of Aldermen shall adjust the fiscal year of the City of Ansonia to
> comply with the uniform fiscal year of the state as prescribed in Chapter 110
> of the Connecticut General Statutes ...  This conversion must be accomplished
> by 1980.
-/

/-- The uniform fiscal year begins on 1 July (see also Sec. 43.V: "the next
fiscal year, which begins July 1"). -/
def fiscalYearStart (y : Nat) : Date := onDate y 7 1

/-- The deadline for converting to the uniform fiscal year. -/
def fiscalYearConversionDeadline : Nat := 1980

/-! ## Sec. 11.J — Highway district

> The City of Ansonia shall be a highway district, and the Board of Aldermen
> shall have sole and exclusive authority and control over all streets,
> highways, and bridges ... subject to the approval of the Mayor, as
> hereinbefore provided.
-/

/-- The bodies that might claim authority over a street, highway or bridge. -/
inductive StreetAuthority
  | boardOfAldermen
  | boardOfPublicWorks
  | other
  deriving DecidableEq, Repr

/-- Sec. 11.J: the power to lay out, alter and discontinue streets belongs to
the Board of Aldermen alone.  (The board of public works has their "care,
management, and control" under Sec. 46, "saving to the Board of Aldermen such
powers as are given to it in this Act".) -/
def MayLayOutStreets : StreetAuthority → Prop
  | .boardOfAldermen => True
  | _ => False

/-! ## Sec. 8(14) — The Mayor's veto

> Either approving or disapproving in writing every vote, resolution, order, or
> ordinance passed by the Board of Aldermen.  If he approves it, or fails to
> take action within five days after its passage, such vote, resolution, order,
> or ordinance shall become operative and effectual; if he disapproves it, he
> shall notify the City Clerk, within said five days, of such disapproval in
> writing, and shall transmit in writing his reasons therefor to the Board of
> Aldermen at its next regular meeting, and such vote, resolution, order, or
> ordinance shall not become operative and effectual unless passed over his
> veto by an affirmative vote of two-thirds of the Board of Aldermen.
-/

/-- What the Mayor did with a measure the board passed. -/
inductive MayorResponse
  /-- Approved in writing. -/
  | approved
  /-- Took no action. -/
  | silent
  /-- Disapproved, notifying the City Clerk in writing `day` days after passage. -/
  | disapproved (day : Nat)
  deriving DecidableEq, Repr

/-- The number of days the Mayor has to act. -/
def vetoWindowDays : Nat := 5

/-- A disapproval counts only if the clerk is notified "within said five days". -/
def MayorResponse.IsVeto : MayorResponse → Prop
  | .disapproved day => day ≤ vetoWindowDays
  | _ => False

instance (r : MayorResponse) : Decidable r.IsVeto := by
  cases r <;> simp [MayorResponse.IsVeto] <;> infer_instance

/-- "passed over his veto by an affirmative vote of two-thirds of the Board of
Aldermen".  Read here as two-thirds of the whole board (the section says "of
the Board", not "of the members present"). -/
def Overrides (N yeas : Nat) : Prop := IsTwoThirdsOf yeas N

instance (N yeas : Nat) : Decidable (Overrides N yeas) := by unfold Overrides; infer_instance

/-- Whether a duly passed measure becomes "operative and effectual".
`overrideYeas` is the vote on reconsideration, if one was taken. -/
def Operative (N : Nat) (r : MayorResponse) (overrideYeas : Option Nat) : Prop :=
  ¬ r.IsVeto ∨ ∃ y, overrideYeas = some y ∧ Overrides N y

/-! ## Sec. 148 — Passage of ordinances

> No ordinance shall be put upon its passage until it shall have been published
> at least twice in a newspaper published in said city, and no ordinance shall
> be put upon its passage in the Board of Aldermen until it shall have been
> referred to a suitable committee and reported by such committee, after public
> hearing; provided, that if seven of the members of said board are present,
> said board may, by unanimous consent, expressed by yea and nay vote, pass
> such measure without such reference, hearing, or publication.  In case three
> members of said board, who are present, shall so desire, no ordinance shall
> be passed, amended, or repealed until it shall have lain upon the table for
> one month after it shall have been reported by the committee.  No ordinance
> shall be of force or effect until it shall have been published at least three
> times, after its passage, in a daily paper published in said city, nor until
> one week after its enactment.
-/

/-- The procedural history of a proposed ordinance. -/
structure Procedure where
  /-- Times published in a city newspaper before being put on passage. -/
  publishedBefore : Nat
  /-- Referred to a suitable committee and reported by it. -/
  referredAndReported : Bool
  /-- The committee held a public hearing. -/
  publicHearing : Bool
  /-- Members present who desire that it lie on the table. -/
  membersDesiringTabling : Nat := 0
  /-- It has lain on the table one month since the committee reported. -/
  lainOnTableOneMonth : Bool := false
  deriving Repr

/-- The number of members whose presence unlocks the emergency procedure. -/
def emergencyPresence : Nat := 7

/-- The number of members present who can force a one-month delay. -/
def tablingMembers : Nat := 3

/-- The ordinary route: two publications, committee report, public hearing. -/
def Procedure.RegularOrder (p : Procedure) : Prop :=
  2 ≤ p.publishedBefore ∧ p.referredAndReported = true ∧ p.publicHearing = true

/-- The emergency route: seven members present and unanimous consent by yea
and nay vote. -/
def EmergencyBypass (t : Tally) : Prop := emergencyPresence ≤ t.present ∧ t.Unanimous

instance (t : Tally) : Decidable (EmergencyBypass t) := by unfold EmergencyBypass; infer_instance

/-- An ordinance may be put on its passage. -/
def MayBePutOnPassage (p : Procedure) (t : Tally) : Prop :=
  p.RegularOrder ∨ EmergencyBypass t

/-- The tabling rule is respected: if three members present want delay, the
ordinance must already have lain on the table a month. -/
def Procedure.TablingRespected (p : Procedure) : Prop :=
  tablingMembers ≤ p.membersDesiringTabling → p.lainOnTableOneMonth = true

/-- An ordinance is validly *passed* by the board. -/
structure ValidPassage (N : Nat) (p : Procedure) (t : Tally) : Prop where
  action : OrdinaryAction N t
  putOnPassage : MayBePutOnPassage p t
  tabling : p.TablingRespected

/-- After passage: publication and the one-week wait before the ordinance is
"of force or effect". -/
structure Promulgation where
  /-- Times published in a daily paper of the city after passage. -/
  publishedAfter : Nat
  /-- Days elapsed since enactment. -/
  daysSinceEnactment : Nat
  deriving Repr

def Promulgation.Complete (q : Promulgation) : Prop :=
  3 ≤ q.publishedAfter ∧ 7 ≤ q.daysSinceEnactment

/-- An ordinance is in force: validly passed, not successfully vetoed, and
promulgated. -/
structure InForce (N : Nat) (p : Procedure) (t : Tally) (r : MayorResponse)
    (overrideYeas : Option Nat) (q : Promulgation) : Prop where
  passed : ValidPassage N p t
  operative : Operative N r overrideYeas
  promulgated : q.Complete

/-! # Consequences -/

/-! ### The numbers for a nine-member board -/

theorem quorum_is_five (present : Nat) : Quorum N present ↔ 5 ≤ present := by
  unfold Quorum IsMajorityOf N; rw [boardOfAldermenSize_eq]; omega

theorem override_needs_six (yeas : Nat) : Overrides N yeas ↔ 6 ≤ yeas := by
  unfold Overrides IsTwoThirdsOf N; rw [boardOfAldermenSize_eq]; omega

theorem expulsion_needs_six (e : Expulsion) (h : e.Valid N) : 6 ≤ e.yeas := by
  have := h.1; unfold IsTwoThirdsOf N at this; rw [boardOfAldermenSize_eq] at this; omega

theorem special_meeting_on_request_of_five (requesters : Nat) :
    MayorMustCallSpecialMeeting N requesters ↔ 5 ≤ requesters := by
  unfold MayorMustCallSpecialMeeting IsMajorityOf N; rw [boardOfAldermenSize_eq]; omega

/-! ### How few aldermen can legislate -/

/-- On a board of any size, ordinary action needs at least a majority of a
bare quorum. -/
theorem ordinary_action_min_yeas {N : Nat} {t : Tally} (h : OrdinaryAction N t) :
    majorityOf (majorityOf N) ≤ t.yeas := by
  obtain ⟨_, hq, hm⟩ := h
  unfold Quorum IsMajorityOf at *; unfold majorityOf; omega

/-- On the Charter's nine-member board that is three aldermen. -/
theorem three_yeas_needed {t : Tally} (h : OrdinaryAction N t) : 3 ≤ t.yeas := by
  have := ordinary_action_min_yeas h
  have e : majorityOf (majorityOf N) = 3 := by decide
  omega

/-- And three suffice: a 3–2 vote at a bare-quorum meeting is valid action. -/
theorem three_yeas_suffice : OrdinaryAction N { yeas := 3, nays := 2 } := by decide

/-- A measure can pass and yet be short of the two-thirds needed to survive a
veto: the Mayor's veto has real force. -/
theorem veto_has_teeth : ∃ t : Tally, OrdinaryAction N t ∧ ¬ Overrides N t.yeas :=
  ⟨{ yeas := 3, nays := 2 }, by decide, by decide⟩

/-- Even a majority of the *whole* board (five of nine) cannot override. -/
theorem absolute_majority_cannot_override : IsMajorityOf 5 N ∧ ¬ Overrides N 5 := by decide

/-! ### The veto -/

/-- There is no pocket veto: if the Mayor does nothing, the measure takes effect. -/
theorem silence_is_approval (N : Nat) (o : Option Nat) : Operative N .silent o :=
  Or.inl (by simp [MayorResponse.IsVeto])

theorem approval_makes_operative (N : Nat) (o : Option Nat) : Operative N .approved o :=
  Or.inl (by simp [MayorResponse.IsVeto])

/-- A disapproval that reaches the clerk after the fifth day is no veto at all. -/
theorem late_veto_is_void (N day : Nat) (o : Option Nat) (h : vetoWindowDays < day) :
    Operative N (.disapproved day) o :=
  Or.inl (by simp only [MayorResponse.IsVeto]; omega)

/-- A timely veto, with no override vote, stops the measure. -/
theorem timely_veto_stops (N day : Nat) (h : day ≤ vetoWindowDays) :
    ¬ Operative N (.disapproved day) none := by
  intro hop
  rcases hop with hnv | ⟨y, hy, _⟩
  · exact hnv h
  · cases hy

/-- A timely veto is overcome exactly by a two-thirds vote of the board. -/
theorem vetoed_operative_iff (N day y : Nat) (h : day ≤ vetoWindowDays) :
    Operative N (.disapproved day) (some y) ↔ Overrides N y := by
  constructor
  · rintro (hnv | ⟨y', hy', ho⟩)
    · exact absurd h hnv
    · cases hy'; exact ho
  · intro ho; exact Or.inr ⟨y, rfl, ho⟩

/-! ### Sec. 148's emergency procedure -/

/-- Anything passed under the emergency procedure had a quorum and a majority:
the bypass waives publication, committee and hearing, not the voting rule. -/
theorem emergency_implies_ordinary_action {t : Tally} (h : EmergencyBypass t)
    (hp : t.present ≤ N) : OrdinaryAction N t := by
  obtain ⟨h7, hu⟩ := h
  unfold emergencyPresence at h7
  unfold Tally.Unanimous at hu
  refine ⟨hp, ?_, ?_⟩
  · exact (quorum_is_five _).2 (by omega)
  · unfold IsMajorityOf; omega

/-- Anything passed under the emergency procedure already has the votes to
override a veto: seven unanimous yeas exceed the six that two-thirds requires. -/
theorem emergency_is_veto_proof {t : Tally} (h : EmergencyBypass t) : Overrides N t.yeas := by
  obtain ⟨h7, hu⟩ := h
  unfold emergencyPresence at h7
  unfold Tally.Unanimous at hu
  exact (override_needs_six _).2 (by omega)

/-- A single nay, or a single abstention, defeats the emergency procedure. -/
theorem one_dissent_blocks_emergency {t : Tally} (h : 0 < t.nays + t.abstaining) :
    ¬ EmergencyBypass t := by
  rintro ⟨_, hu⟩
  unfold Tally.Unanimous Tally.present at hu; omega

/-- Up to two members may be absent and the emergency procedure is still available. -/
theorem emergency_tolerates_two_absences :
    EmergencyBypass { yeas := 7, nays := 0 } ∧ ¬ EmergencyBypass { yeas := 6, nays := 0 } := by
  decide

/-- **Why "three aldermen" must mean three per ward.**  If Sec. 5 meant three
aldermen in total, the board could never have seven members present, and the
emergency procedure of Sec. 148 could never be used. -/
theorem emergency_impossible_with_three_aldermen (t : Tally) (h : t.present ≤ wardCount * 1) :
    ¬ EmergencyBypass t := by
  rintro ⟨h7, _⟩
  unfold emergencyPresence at h7
  unfold wardCount at h
  omega

/-- With nine aldermen the emergency procedure is available. -/
theorem emergency_possible_with_nine :
    ∃ t : Tally, t.present ≤ N ∧ EmergencyBypass t :=
  ⟨{ yeas := 7, nays := 0 }, by decide, by decide⟩

/-! ### Tabling -/

/-- Three members present can always force the one-month delay. -/
theorem three_can_force_delay (p : Procedure) (h3 : tablingMembers ≤ p.membersDesiringTabling)
    (hfresh : p.lainOnTableOneMonth = false) : ¬ p.TablingRespected := by
  intro h
  have := h h3
  simp_all

/-- Tabling and the emergency procedure are never in tension: with seven or
more present and everyone voting yea, there are still enough members to demand
delay, and if three do, the ordinance waits.  (The emergency procedure waives
"such reference, hearing, or publication" — not the tabling rule.) -/
theorem emergency_does_not_waive_tabling (N : Nat) (p : Procedure) (t : Tally)
    (h : ValidPassage N p t) (h3 : tablingMembers ≤ p.membersDesiringTabling) :
    p.lainOnTableOneMonth = true :=
  h.tabling h3

/-! ### The fastest an ordinance can take effect -/

/-- However an ordinance is passed, it cannot be in force less than a week
after enactment, nor without three publications. -/
theorem in_force_needs_a_week {N : Nat} {p : Procedure} {t : Tally} {r : MayorResponse}
    {o : Option Nat} {q : Promulgation} (h : InForce N p t r o q) :
    7 ≤ q.daysSinceEnactment ∧ 3 ≤ q.publishedAfter :=
  ⟨h.promulgated.2, h.promulgated.1⟩

/-- The one-week wait always outlasts the Mayor's five-day veto window, so an
ordinance can never take effect before the Mayor's time to veto has run. -/
theorem veto_window_inside_waiting_period (q : Promulgation) (h : q.Complete) :
    vetoWindowDays < q.daysSinceEnactment := by
  have := h.2; unfold vetoWindowDays; omega

/-! ### Elections by the board -/

/-- With all nine aldermen voting, five ballots elect or confirm. -/
theorem five_of_nine_confirm : ElectsOrConfirms 5 9 ∧ ¬ ElectsOrConfirms 4 9 := by decide

/-- A 4–4 ballot (one alderman absent) confirms nobody. -/
theorem tied_ballot_confirms_nobody (k : Nat) : ¬ ElectsOrConfirms k (k + k) := by
  unfold ElectsOrConfirms IsMajorityOf; omega

end Aldermen
end Ansonia
