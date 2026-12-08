import AnsoniaCharter.Mayor

/-!
# Offices, appointments, vacancies and tenure
(Secs. 9, 137, 143, 144, 145, 154)

This file catalogues the offices the Charter creates, how each is filled, and
the rules that apply to office-holders generally.
-/

namespace Ansonia

/-! ## The catalogue of offices -/

/-- Every office or board seat the Charter (as revised) provides for. -/
inductive Office
  -- Sec. 5
  | mayor | alderman | townAndCityClerk | treasurer | boardOfEducationMember | constable
  -- Sec. 9
  | collectorOfTaxes | cityEngineer | corporationCounsel | buildingInspector
  | assessmentAppealsMember | apportionmentAndTaxationMember | publicWorksMember
  | policeCommissioner | libraryDirector
  -- Sec. 3A
  | wardBoundaryCommissioner
  -- Sec. 11.B
  | presidentOfBoardOfAldermen
  -- Sec. 25
  | assistantTownClerk
  -- Sec. 30
  | comptroller | assessor
  -- Sec. 49
  | superintendentOfPublicWorks
  -- Sec. 55
  | truantOfficer
  -- Sec. 61
  | directorOfHealth
  -- Sec. 67
  | policeChief
  -- Sec. 75(b)
  | assistantCorporationCounsel
  -- Sec. 80
  | librarian
  -- Secs. 129–130
  | fireChief | assistantFireChief | aldermanicFireCommissioner | superintendentOfFireAlarm
  deriving DecidableEq, Repr

/-- How an office is filled. -/
inductive Selection
  /-- Chosen by the electors (Sec. 5). -/
  | elected
  /-- Nominated by the Mayor and confirmed by the Board of Aldermen (Sec. 9). -/
  | mayorWithConfirmation
  /-- Hired by the Mayor alone (Sec. 49). -/
  | mayorAlone
  /-- Chosen by the Board of Aldermen (Secs. 11.B, 130). -/
  | boardOfAldermen
  /-- Appointed by the president of the Board of Aldermen (Sec. 129(d)). -/
  | presidentOfAldermen
  /-- Chosen by another officer or board (Secs. 25, 55, 80). -/
  | otherAppointingAuthority
  /-- Reached by rotation through the fire companies (Sec. 129(b)). -/
  | fireCompanyRotation
  /-- Left to the General Statutes or a health district (Sec. 61). -/
  | byStatute
  deriving DecidableEq, Repr

namespace Office

def selection : Office → Selection
  | mayor | alderman | townAndCityClerk | treasurer | boardOfEducationMember | constable =>
      .elected
  | collectorOfTaxes | cityEngineer | corporationCounsel | buildingInspector
  | assessmentAppealsMember | apportionmentAndTaxationMember | publicWorksMember
  | policeCommissioner | libraryDirector | wardBoundaryCommissioner
  | comptroller | assessor | policeChief | assistantCorporationCounsel =>
      .mayorWithConfirmation
  | superintendentOfPublicWorks => .mayorAlone
  | presidentOfBoardOfAldermen | superintendentOfFireAlarm => .boardOfAldermen
  | aldermanicFireCommissioner => .presidentOfAldermen
  | assistantTownClerk | truantOfficer | librarian => .otherAppointingAuthority
  | fireChief | assistantFireChief => .fireCompanyRotation
  | directorOfHealth => .byStatute

/-- The fixed term, in years, where the Charter states one. -/
def termYears : Office → Option Nat
  | mayor | alderman | townAndCityClerk | treasurer | constable => some 2
  | collectorOfTaxes | cityEngineer | corporationCounsel | buildingInspector => some 2
  | assessmentAppealsMember | publicWorksMember | policeCommissioner => some 2
  | apportionmentAndTaxationMember | libraryDirector => some 3
  | presidentOfBoardOfAldermen => some 1
  | fireChief | assistantFireChief => some 2
  | _ => none

/-- Offices for which the Charter expressly lifts the residency requirement.
Sec. 36: the city engineer "may or may not be a resident of said city". -/
def residencyWaived : Office → Bool
  | cityEngineer => true
  | _ => false

/-- **Sec. 145.** "Every officer of said city chosen by the electors, or
nominated by the Mayor and confirmed by the Board of Aldermen, shall be a
resident elector of said city unless otherwise specified in this Charter." -/
def MustBeResidentElector (o : Office) : Prop :=
  (o.selection = .elected ∨ o.selection = .mayorWithConfirmation) ∧ o.residencyWaived = false

instance (o : Office) : Decidable o.MustBeResidentElector := by
  unfold MustBeResidentElector; infer_instance

/-- A person may hold the office, so far as Sec. 145 is concerned. -/
def ResidencySatisfied (o : Office) (p : Person) : Prop :=
  o.MustBeResidentElector → p.ResidentElector

end Office

open Office

/-- The city engineer is the one confirmed officer who need not live in Ansonia. -/
theorem engineer_is_only_confirmed_exception (o : Office)
    (h : o.selection = .mayorWithConfirmation) :
    ¬ o.MustBeResidentElector ↔ o = cityEngineer := by
  cases o <;> simp_all [MustBeResidentElector, selection, residencyWaived]

/-- The superintendent of public works is "hired by the Mayor", not nominated
and confirmed, so Sec. 145 does not reach him — consistently with Sec. 49's
own statement that "he may be a resident of the city". -/
theorem superintendent_need_not_reside : ¬ superintendentOfPublicWorks.MustBeResidentElector := by
  decide

/-- Every elected officer must be a resident elector. -/
theorem elected_must_reside (o : Office) (h : o.selection = .elected) :
    o.MustBeResidentElector := by
  cases o <;> simp_all [MustBeResidentElector, selection, residencyWaived]

/-! ## Sec. 9 — nominations and confirmations

> The Mayor shall, within ten (10) days after his qualification, and at least
> seventy-two (72) hours prior to a regular meeting of the Board of Aldermen,
> or a special meeting of the board duly called for that purpose, file with the
> city clerk the nominations for the following officers and boards as
> hereinafter specified, such nominations to be confirmed or rejected
> separately and individually by said Board of Aldermen at its next meeting
> after they are made.  In the event of any nominations being rejected by said
> board, the Mayor shall, at least seventy-two (72) hours before the next
> regular meeting of said board, or a special meeting of said board duly called
> for that purpose, file with the city clerk nominations for other persons in
> the place of these rejected ...; and in the event of further rejections,
> shall continue to file nominations in the manner and form aforesaid in place
> of those rejected until all of the officers and boards provided for in this
> section shall be confirmed and filed.  In the event of the neglect or the
> refusal of the Mayor to file said nominations as hereinbefore provided, the
> Board of Aldermen, at its next regular meeting, or a special meeting duly
> called for that purpose, may fill the vacant offices and boards hereafter
> specified and confirm other persons in the place of those previously
> rejected; and said nominations and confirmations shall be made in such manner
> as to divide said offices and said boards as nearly as possible equally
> between the two (2) leading political parties.  Whenever any vacancy shall
> occur in any appointive office, it shall be filled for the unexpired term in
> the same manner as herein provided for nominations and confirmations of said
> office.
-/

namespace Nomination

/-- When a nomination was filed, measured in hours. -/
structure Filing where
  /-- Hours since the Mayor qualified. -/
  hoursAfterQualification : Nat
  /-- Hours before the meeting at which it is to be taken up. -/
  hoursBeforeMeeting : Nat
  deriving Repr

/-- Sec. 9 (and Sec. 145): the initial nominations are due within ten days of
qualification and at least seventy-two hours before the meeting. -/
def Filing.Timely (f : Filing) : Prop :=
  f.hoursAfterQualification ≤ 10 * 24 ∧ 72 ≤ f.hoursBeforeMeeting

instance (f : Filing) : Decidable f.Timely := by unfold Filing.Timely; infer_instance

/-- The state of one appointive seat. -/
inductive Seat
  | vacant
  | nominated
  | filled
  deriving DecidableEq, Repr

/-- What can happen to a seat under Sec. 9. -/
inductive Event
  /-- The Mayor files a nomination. -/
  | mayorNominates
  /-- The Board of Aldermen confirms (by ballot, Sec. 11.G). -/
  | boardConfirms
  /-- The Board of Aldermen rejects. -/
  | boardRejects
  /-- The Mayor having neglected or refused to nominate, the board fills the seat itself. -/
  | boardFillsOnMayorsNeglect
  deriving DecidableEq, Repr

/-- One step of the Sec. 9 process; `none` if the event is not available. -/
def step : Seat → Event → Option Seat
  | .vacant, .mayorNominates => some .nominated
  | .nominated, .boardConfirms => some .filled
  | .nominated, .boardRejects => some .vacant
  | .vacant, .boardFillsOnMayorsNeglect => some .filled
  | _, _ => none

/-- Run a sequence of events. -/
def run : Seat → List Event → Option Seat
  | s, [] => some s
  | s, e :: es => (step s e).bind (fun s' => run s' es)

/-- The Mayor cannot keep a seat empty by doing nothing: the board may fill it. -/
theorem mayor_cannot_stall : step .vacant .boardFillsOnMayorsNeglect = some .filled := rfl

/-- The board may fill a seat itself only when there is no nomination pending:
it cannot bypass a nominee without first rejecting him. -/
theorem board_must_reject_first : step .nominated .boardFillsOnMayorsNeglect = none := rfl

/-- A filled seat is final: no Sec. 9 event disturbs it. -/
theorem filled_is_final (e : Event) : step .filled e = none := by cases e <;> rfl

/-- `n` rounds of "nominate, reject". -/
def standoff : Nat → List Event
  | 0 => []
  | n + 1 => .mayorNominates :: .boardRejects :: standoff n

/-- **Sec. 9 has no tie-breaker.**  If the Mayor keeps nominating and the
board keeps rejecting, the process can go on for any number of rounds with the
seat still vacant.  (Sec. 144 is what keeps the government running meanwhile:
the incumbent holds over.) -/
theorem standoff_can_last_forever (n : Nat) : run .vacant (standoff n) = some .vacant := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [standoff, run, step] using ih

end Nomination

/-! ### The boards Sec. 9 creates

> The officers to be appointed shall be: A collector of taxes to serve for two
> (2) years; a city engineer to serve for two (2) years; a corporation counsel
> to serve for two (2) years; a board of assessment appeals composed of four
> (4) members, two (2) of who shall be appointed each year to serve for the
> term of two (2) years; a Board of Apportionment and Taxation, composed of
> twelve (12) members, four (4) of whom shall be appointed each year to serve
> for the term of three (3) years; a board of public works, composed of four
> (4) members, two (2) of whom shall be appointed each year for the term of two
> (2) years; a board of police commissioners, composed of five (5) members,
> three (3) to be appointed one (1) year and two (2) to be appointed the
> following year for terms of two (2) years; ... a building inspector to serve
> for the term of two (2) years; and a board of library directors composed of
> nine (9) members, three (3) of whom shall be appointed each year ...
-/

/-- A board with staggered terms. -/
structure BoardSpec where
  size : Nat
  termYears : Nat
  /-- Seats filled in each successive year of the appointment cycle. -/
  cohorts : List Nat
  deriving DecidableEq, Repr

/-- The staggering is self-consistent: the cycle is as long as a term, and the
cohorts add up to the whole board. -/
def BoardSpec.Coherent (b : BoardSpec) : Prop :=
  b.cohorts.length = b.termYears ∧ b.cohorts.sum = b.size

instance (b : BoardSpec) : Decidable b.Coherent := by unfold BoardSpec.Coherent; infer_instance

namespace Sec9

def assessmentAppeals : BoardSpec := { size := 4, termYears := 2, cohorts := [2, 2] }
def apportionmentAndTaxation : BoardSpec := { size := 12, termYears := 3, cohorts := [4, 4, 4] }
def publicWorks : BoardSpec := { size := 4, termYears := 2, cohorts := [2, 2] }
def policeCommissioners : BoardSpec := { size := 5, termYears := 2, cohorts := [3, 2] }
def libraryDirectors : BoardSpec := { size := 9, termYears := 3, cohorts := [3, 3, 3] }

/-- Every board in Sec. 9 is internally coherent. -/
theorem all_coherent :
    assessmentAppeals.Coherent ∧ apportionmentAndTaxation.Coherent ∧ publicWorks.Coherent ∧
    policeCommissioners.Coherent ∧ libraryDirectors.Coherent := by decide

end Sec9

/-- A board made up only of members of the two leading parties, divided "as
nearly as possible equally" (Sec. 9). -/
def BipartisanSplit (size : Nat) (c : Composition) : Prop :=
  c.size = size ∧ c.unaffiliated = 0 ∧ c.other = 0 ∧ c.NearlyEquallyDivided

/-- On an even-sized bipartisan board the split is exactly even. -/
theorem bipartisan_even {k : Nat} {c : Composition} (h : BipartisanSplit (2 * k) c) :
    c.partyA = k ∧ c.partyB = k := by
  obtain ⟨hs, hu, ho, hn⟩ := h
  unfold Composition.size at hs
  unfold Composition.NearlyEquallyDivided at hn
  omega

/-- On an odd-sized bipartisan board one party has exactly one more seat. -/
theorem bipartisan_odd {k : Nat} {c : Composition} (h : BipartisanSplit (2 * k + 1) c) :
    (c.partyA = k + 1 ∧ c.partyB = k) ∨ (c.partyA = k ∧ c.partyB = k + 1) := by
  obtain ⟨hs, hu, ho, hn⟩ := h
  unfold Composition.size at hs
  unfold Composition.NearlyEquallyDivided at hn
  omega

/-! ## Sec. 137 — bribery; self-dealing by the Mayor and aldermen

> No officer of said city, or of any ward thereof, or of the Town of Ansonia,
> whether elected or appointed, shall take or receive any money, article,
> thing, advantage, or promise thereof as consideration for any vote or act in
> his official capacity ...  Any person offending against any of the provisions
> of this section shall, upon conviction, be punished by imprisonment for a
> term of not less than three months nor more than one year.  Neither the Mayor
> nor any member of the Board of Aldermen shall enter into any contract with
> said city, or shall be, by said Mayor or Board of Aldermen, appointed to any
> office within the gift of said city to which there is any salary,
> compensation, pay, or emolument attached, and upon any Mayor or Aldermen
> making such contract or accepting such office or appointment, his office of
> Mayor or Aldermen shall thereby become vacant, and such vacancy shall be
> filled as herein provided.
-/

namespace Sec137

/-- A sentence for official bribery, in months. -/
def SentenceLawful (months : Nat) : Prop := 3 ≤ months ∧ months ≤ 12

/-- What a Mayor or alderman has done. -/
structure Conduct where
  contractsWithCity : Bool
  acceptsPaidCityAppointment : Bool
  deriving DecidableEq, Repr

/-- The office of Mayor or alderman "shall thereby become vacant". -/
def OfficeVacated (o : Office) (c : Conduct) : Prop :=
  (o = .mayor ∨ o = .alderman) ∧ (c.contractsWithCity = true ∨ c.acceptsPaidCityAppointment = true)

instance (o : Office) (c : Conduct) : Decidable (OfficeVacated o c) := by
  unfold OfficeVacated; infer_instance

/-- The forfeiture reaches only the Mayor and aldermen; other officers who
contract with the city are not removed by this section. -/
theorem only_mayor_and_aldermen (o : Office) (c : Conduct) (h : OfficeVacated o c) :
    o = .mayor ∨ o = .alderman := h.1

/-- An unpaid appointment costs nothing: only offices "to which there is any
salary, compensation, pay, or emolument attached" trigger the forfeiture. -/
theorem unpaid_appointment_is_safe (o : Office) :
    ¬ OfficeVacated o { contractsWithCity := false, acceptsPaidCityAppointment := false } := by
  rintro ⟨_, h | h⟩ <;> cases h

end Sec137

/-! ## Sec. 143 — vacancies in elective offices

> When any vacancy shall occur in any elective office of said city, the Board
> of Aldermen, having been duly called together for that purpose by the city
> clerk, shall proceed by ballot to fill said vacancy; if in the office of the
> Mayor, one of said Aldermen shall be elected, if from any other elective
> office, then from the freemen of said city.  A plurality of ballots shall be
> sufficient to elect, and the person or persons so elected shall fill the
> unexpired term or terms and perform all the duties pertaining to said office.
-/

namespace Sec143

/-- Who may be chosen to fill a vacancy. -/
def EligibleToFill (vacancy : Office) (candidateIsAlderman : Bool) (candidate : Person) : Prop :=
  if vacancy = .mayor then candidateIsAlderman = true else candidate.Freeman

/-- A candidate with `mine` ballots has a plurality over rivals with `others`. -/
def Plurality (mine : Nat) (others : List Nat) : Prop := ∀ v ∈ others, v < mine

/-- A candidate with `mine` ballots has a majority of all ballots cast. -/
def Majority (mine : Nat) (others : List Nat) : Prop := IsMajorityOf mine (mine + others.sum)

instance (mine : Nat) (others : List Nat) : Decidable (Majority mine others) := by
  unfold Majority; infer_instance

/-- Sec. 11.G says a *majority* of votes cast "shall be sufficient to elect";
Sec. 143 says a *plurality* suffices for vacancies.  The two are compatible:
any majority winner is a plurality winner, so Sec. 143 only widens the door. -/
theorem majority_implies_plurality {mine : Nat} {others : List Nat} (h : Majority mine others) :
    Plurality mine others := by
  intro v hv
  have := le_sum_of_mem hv
  unfold Majority IsMajorityOf at h
  omega

/-- But not conversely: with nine ballots split 4–3–2, the leader is elected to
a vacancy under Sec. 143 although he would not be elected under Sec. 11.G. -/
theorem plurality_without_majority : Plurality 4 [3, 2] ∧ ¬ Majority 4 [3, 2] := by
  refine ⟨?_, by decide⟩
  intro v hv
  simp at hv
  rcases hv with rfl | rfl <;> decide

/-- A new Mayor chosen to fill a vacancy must come from the board itself. -/
theorem replacement_mayor_is_alderman {b : Bool} {p : Person}
    (h : EligibleToFill .mayor b p) : b = true := by
  simpa [EligibleToFill] using h

end Sec143

/-! ## Sec. 144 — holding over

> All officers of said city, unless prevented by death, inability, suspension,
> or removal, shall hold their respective offices until their successors shall
> be chosen and shall have duly qualified, unless otherwise provided herein.
-/

namespace Sec144

/-- What can prevent an officer from continuing. -/
inductive Impediment
  | death | inability | suspension | removal
  deriving DecidableEq, Repr

/-- An officer is still in office. -/
def StillInOffice (impediment : Option Impediment) (termExpired successorQualified : Bool) : Prop :=
  impediment = none ∧ (termExpired = false ∨ successorQualified = false)

/-- Expiry of the term alone never empties an office. -/
theorem holds_over (termExpired : Bool) : StillInOffice none termExpired false :=
  ⟨rfl, Or.inr rfl⟩

/-- Combined with `Nomination.standoff_can_last_forever`: during a
nomination standoff the incumbent stays. -/
theorem office_occupied_during_standoff (n : Nat) :
    Nomination.run .vacant (Nomination.standoff n) = some .vacant ∧ StillInOffice none true false :=
  ⟨Nomination.standoff_can_last_forever n, holds_over true⟩

end Sec144

/-! ## Sec. 154 — absentee policy

> A member of any aldermen-appointed board or commission of the City of Ansonia
> who is absent from three (3) consecutive regularly scheduled and duly called
> meetings of said board or commission shall be considered to have resigned
> from such body and the seat occupied by such member shall be deemed to be
> vacant.  Any vacancy shall be filled in the same manner as the original
> appointment.  The requirements of this section may be waived by the Board of
> Aldermen for good cause, duly shown, when illness or other extenuating
> circumstances has made it impossible for a member to have met the attendance
> requirement of this section.
-/

namespace Sec154

/-- The record begins with two absences. -/
def startsWithTwoAbsences : List Bool → Bool
  | false :: false :: _ => true
  | _ => false

/-- Does an attendance record (`true` = present), over regularly scheduled and
duly called meetings in order, contain three consecutive absences? -/
def threeConsecutiveAbsences : List Bool → Bool
  | [] => false
  | a :: rest => (!a && startsWithTwoAbsences rest) || threeConsecutiveAbsences rest

/-- The seat is deemed vacant unless the Board of Aldermen waives the rule. -/
def SeatVacant (record : List Bool) (waivedByAldermen : Bool) : Prop :=
  threeConsecutiveAbsences record = true ∧ waivedByAldermen = false

instance (r : List Bool) (w : Bool) : Decidable (SeatVacant r w) := by
  unfold SeatVacant; infer_instance

/-- Two absences in a row, any number of times, never cost the seat. -/
example : ¬ SeatVacant [false, false, true, false, false, true, false, false] false := by decide

/-- Three in a row do. -/
example : SeatVacant [true, false, false, false, true] false := by decide

/-- A waiver saves the seat. -/
theorem waiver_saves_seat (r : List Bool) : ¬ SeatVacant r true := by
  rintro ⟨_, h⟩; cases h

theorem startsWithTwoAbsences_iff (l : List Bool) :
    startsWithTwoAbsences l = true ↔ ∃ t, l = false :: false :: t := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [startsWithTwoAbsences]
  · simp [startsWithTwoAbsences]
  · cases x <;> cases y <;> simp [startsWithTwoAbsences]

theorem startsWithTwoAbsences_append (l later : List Bool)
    (h : startsWithTwoAbsences l = true) : startsWithTwoAbsences (l ++ later) = true := by
  obtain ⟨t, rfl⟩ := (startsWithTwoAbsences_iff l).1 h
  simp [startsWithTwoAbsences]

/-- Adding later meetings to a record never undoes a deemed resignation: once
the three absences have occurred, later attendance does not cure them. -/
theorem later_attendance_no_cure (r later : List Bool)
    (h : threeConsecutiveAbsences r = true) : threeConsecutiveAbsences (r ++ later) = true := by
  induction r with
  | nil => simp [threeConsecutiveAbsences] at h
  | cons a rest ih =>
    simp only [threeConsecutiveAbsences, Bool.or_eq_true, Bool.and_eq_true, List.cons_append] at h ⊢
    rcases h with ⟨ha, hs⟩ | h
    · exact Or.inl ⟨ha, startsWithTwoAbsences_append _ _ hs⟩
    · exact Or.inr (ih h)

/-- A member who attends at least one of every three consecutive meetings
keeps the seat. -/
theorem attending_one_in_three_is_safe (r : List Bool)
    (h : ∀ pre post a b c, r = pre ++ a :: b :: c :: post → (a || b || c) = true) :
    threeConsecutiveAbsences r = false := by
  induction r with
  | nil => rfl
  | cons a rest ih =>
    have hrest : threeConsecutiveAbsences rest = false :=
      ih (fun pre post x y z e => h (a :: pre) post x y z (by simp [e]))
    have hstart : (!a && startsWithTwoAbsences rest) = false := by
      cases hs : startsWithTwoAbsences rest
      · simp
      · obtain ⟨t, rfl⟩ := (startsWithTwoAbsences_iff rest).1 hs
        have := h [] t a false false rfl
        simp at this
        simp [this]
    simp [threeConsecutiveAbsences, hrest, hstart]

end Sec154

end Ansonia
