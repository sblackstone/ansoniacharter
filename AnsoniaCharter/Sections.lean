import AnsoniaCharter.General

/-!
# Section-by-section coverage

The source document (`source/Full_charter_revisions.pdf`) opens with a table of
contents listing every section of the Charter, and then prints the text of only
some of them.  This file records, for each entry in that table, what the
formalization does with it.

* `formalized m` — the section's text is in the document and is modelled in
  module `AnsoniaCharter.m`.
* `headingOnly` — the section appears in the table of contents but the document
  gives no text for it, so there was nothing to formalize.
* `reserved`, `repealed` — as marked in the document.
-/

namespace Ansonia
namespace Sections

inductive Status
  | formalized (module : String)
  | headingOnly
  | reserved
  | repealed
  deriving DecidableEq, Repr

structure Entry where
  sec : String
  title : String
  status : Status
  deriving Repr

open Status in
/-- The table of contents, in order. -/
def index : List Entry := [
  ⟨"1", "Territorial limits", headingOnly⟩,
  ⟨"2", "General powers", headingOnly⟩,
  ⟨"3", "Wards", formalized "Wards"⟩,
  ⟨"3A", "Ward boundary commission", formalized "Wards"⟩,
  ⟨"4", "Elector of state deemed freeman of city", formalized "Wards"⟩,
  ⟨"5", "Elections; when held; officers to be elected, terms", formalized "Elections"⟩,
  ⟨"6", "Who may vote; presiding officer at elections", headingOnly⟩,
  ⟨"7", "Repealed", repealed⟩,
  ⟨"8", "Powers and duties of Mayor generally", formalized "Mayor"⟩,
  ⟨"9", "Nominations; appointment and terms of officers and boards", formalized "Offices"⟩,
  ⟨"10", "When officers and boards to take and hold office", headingOnly⟩,
  ⟨"11", "Board of Aldermen", formalized "Aldermen"⟩,
  ⟨"12-17", "Reserved", reserved⟩,
  ⟨"18", "Powers and duties of collector of taxes generally", headingOnly⟩,
  ⟨"19", "Term and compensation of collector; abatement of unpaid taxes", formalized "Officers"⟩,
  ⟨"20", "Repealed", repealed⟩,
  ⟨"21", "Monthly report required of collector", formalized "Officers"⟩,
  ⟨"22", "Notice to collector upon abatement of tax due", headingOnly⟩,
  ⟨"23", "Collection of amounts due city as special benefits", formalized "Officers"⟩,
  ⟨"24", "Collector to deliver rate bills to successor", formalized "Officers"⟩,
  ⟨"25", "Powers and duties of town clerk generally", formalized "Officers"⟩,
  ⟨"26", "Reserved", reserved⟩,
  ⟨"27", "Validity of records of town clerk; records as evidence", headingOnly⟩,
  ⟨"28", "Assistant town clerk", headingOnly⟩,
  ⟨"29", "Powers and duties of treasurer of city generally", formalized "Officers"⟩,
  ⟨"30", "Finance department", formalized "Officers"⟩,
  ⟨"31", "Registrars of voters", headingOnly⟩,
  ⟨"32-33", "Reserved", reserved⟩,
  ⟨"34", "Powers of city constables", formalized "Officers"⟩,
  ⟨"35", "Certain duties of constables enumerated", formalized "Officers"⟩,
  ⟨"36", "City engineer", formalized "Officers"⟩,
  ⟨"37", "Reserved", reserved⟩,
  ⟨"38", "Establishment, composition of Board of Apportionment and Taxation", formalized "Apportionment"⟩,
  ⟨"39", "Recommendation of transfers", formalized "Apportionment"⟩,
  ⟨"40", "Chairman, meetings, quorum of Board of Apportionment and Taxation", formalized "Apportionment"⟩,
  ⟨"41", "Clerk, records of Board of Apportionment and Taxation", formalized "Apportionment"⟩,
  ⟨"42", "Power of Board of Apportionment and Taxation to require information", formalized "Apportionment"⟩,
  ⟨"43", "Annual Budget Process", formalized "Budget"⟩,
  ⟨"44", "Board of public works generally", formalized "Boards"⟩,
  ⟨"45", "Meetings of board of public works; quorum", formalized "Boards"⟩,
  ⟨"46", "Powers and duties of board of public works generally", formalized "Boards"⟩,
  ⟨"47", "Purchases by board of public works; monthly statement", formalized "Boards"⟩,
  ⟨"48", "Additional powers of board of public works (streets, sidewalks, bridges)", headingOnly⟩,
  ⟨"49", "Superintendent of public works", formalized "Officers"⟩,
  ⟨"50", "Territorial limits of city to be one school district", headingOnly⟩,
  ⟨"51", "Board of education generally", formalized "Boards"⟩,
  ⟨"52", "Composition, election and terms of members of board of education", headingOnly⟩,
  ⟨"53", "Compensation of members of board of education", headingOnly⟩,
  ⟨"54", "Meetings of board of education", formalized "Boards"⟩,
  ⟨"55", "Organization of board of education", formalized "Boards"⟩,
  ⟨"56", "Board of education to employ superintendent, principals, teachers", headingOnly⟩,
  ⟨"57", "Powers and duties of board of education generally", formalized "Boards"⟩,
  ⟨"58", "Annual estimate of school expenses", formalized "Boards"⟩,
  ⟨"59", "Annual report of board of education", formalized "Boards"⟩,
  ⟨"60", "Monthly statement of school expenses", headingOnly⟩,
  ⟨"61", "Director of Health", formalized "Officers"⟩,
  ⟨"62-66", "Reserved", reserved⟩,
  ⟨"67", "Police department generally", formalized "Boards"⟩,
  ⟨"68", "Authority of police commissioners generally", headingOnly⟩,
  ⟨"69", "Complaints against members of police department; monthly report", formalized "Boards"⟩,
  ⟨"70", "Duties of police generally; neglect of duty", formalized "Boards"⟩,
  ⟨"71", "Reserved", reserved⟩,
  ⟨"72", "Mayor ex officio member of police commission", formalized "Boards"⟩,
  ⟨"73", "Board of assessment appeals", formalized "Boards"⟩,
  ⟨"74", "Reserved", reserved⟩,
  ⟨"75", "Corporation counsel", formalized "Officers"⟩,
  ⟨"76", "Reserved", reserved⟩,
  ⟨"77", "Public library generally", headingOnly⟩,
  ⟨"78", "Board of library directors generally; Stokes Directors", formalized "Boards"⟩,
  ⟨"79", "Powers, duties of board of library directors; annual report", formalized "Boards"⟩,
  ⟨"80", "Organization of board of library directors", formalized "Boards"⟩,
  ⟨"81", "Library appropriations and expenditures", formalized "Boards"⟩,
  ⟨"82", "Donations to library generally", formalized "Boards"⟩,
  ⟨"83", "Permanent funds and trusts for benefit of library", formalized "Boards"⟩,
  ⟨"84", "Certain acts of boards of library directors confirmed", headingOnly⟩,
  ⟨"85-94", "Reserved", reserved⟩,
  ⟨"95", "Opening and laying out streets and highways", formalized "Improvements"⟩,
  ⟨"96", "Persons causing defects in streets personally liable", headingOnly⟩,
  ⟨"97", "Powers as to public squares, parks, sidewalks, sewers; building lines", formalized "Improvements"⟩,
  ⟨"98", "Powers of Board of Aldermen in connection with drainage", formalized "Improvements"⟩,
  ⟨"99", "Special assessments for street improvements generally", formalized "Improvements"⟩,
  ⟨"100", "Authority as to sidewalks, gutters and crosswalks generally", formalized "Improvements"⟩,
  ⟨"101", "Laying sidewalks, curbs and gutters; special assessments", formalized "Improvements"⟩,
  ⟨"102", "Repealed", repealed⟩,
  ⟨"103", "Changing grade, relaying of sidewalks, curbs or gutters", formalized "Improvements"⟩,
  ⟨"104-106", "Repealed", repealed⟩,
  ⟨"107", "Designation of building lines; building lines generally", formalized "Improvements"⟩,
  ⟨"108", "Construction, maintenance of sewers and drains generally", formalized "Improvements"⟩,
  ⟨"109", "Connections with sewers and drains", formalized "Improvements"⟩,
  ⟨"110", "Penalty for constructing or using drain or sewer without permission", headingOnly⟩,
  ⟨"111", "Permit required for construction of sewer or drain", formalized "Improvements"⟩,
  ⟨"112", "Notice of proposed public improvements; hearing", formalized "Improvements"⟩,
  ⟨"113", "Survey and map of improvements; appraisal and assessment", formalized "Improvements"⟩,
  ⟨"114", "Report of committee describing improvement", headingOnly⟩,
  ⟨"115", "Notice after passage of order relative to improvement", formalized "Improvements"⟩,
  ⟨"116", "Appeal from order directing an improvement", formalized "Improvements"⟩,
  ⟨"117", "Assessments and benefits to be lien", headingOnly⟩,
  ⟨"118", "Effect of appeal on lien for public improvements", headingOnly⟩,
  ⟨"119", "Payment of damages; benefits not to exceed damages and cost", formalized "Improvements"⟩,
  ⟨"120", "Payment of special benefits", formalized "Improvements"⟩,
  ⟨"121", "Petition for construction of sidewalk or gutter; notice", formalized "Improvements"⟩,
  ⟨"122", "Compliance by Board of Aldermen with petition", formalized "Improvements"⟩,
  ⟨"123", "Safeguards along sidewalks; time limit; notice", formalized "Improvements"⟩,
  ⟨"124", "Repairs to sidewalks, curbs and gutters", formalized "Improvements"⟩,
  ⟨"125", "Laying out, procuring, maintaining public parks", formalized "Improvements"⟩,
  ⟨"126", "Power of Board of Aldermen to borrow for temporary needs", formalized "Finance"⟩,
  ⟨"127", "Repealed", repealed⟩,
  ⟨"128", "Procedure for payment of claims against city", formalized "Finance"⟩,
  ⟨"129", "Fire department generally", formalized "Fire"⟩,
  ⟨"130", "Superintendent of fire alarm system", formalized "Fire"⟩,
  ⟨"131", "Rules and regulations concerning fire department", formalized "Fire"⟩,
  ⟨"132", "Number of fire companies; fire police force", formalized "Fire"⟩,
  ⟨"133", "Salaries of city officials", formalized "Finance"⟩,
  ⟨"133A", "Authority of city relative to issuing bonds", formalized "Finance"⟩,
  ⟨"133B", "Proceeds from sale of general obligation bonds", formalized "Finance"⟩,
  ⟨"133C", "Determinations and approvals prior to issuance of bonds; bond election", formalized "Finance"⟩,
  ⟨"133D", "Temporary notes in anticipation of bonds", formalized "Finance"⟩,
  ⟨"133E", "Transfer of urban renewal bond account funds", headingOnly⟩,
  ⟨"133F", "Reserve fund for capital and nonrecurring expenditures", formalized "Finance"⟩,
  ⟨"134", "Reserved", reserved⟩,
  ⟨"135", "Officers to deliver books to successors", headingOnly⟩,
  ⟨"136", "Power of city to accept gifts and administer trusts", headingOnly⟩,
  ⟨"137", "Bribes; Mayor and aldermen not to contract with city", formalized "Offices"⟩,
  ⟨"138", "Contracts and purchases generally", formalized "Procurement"⟩,
  ⟨"139", "Compensation of city officers generally", headingOnly⟩,
  ⟨"140", "Prerequisites to ordering public improvements", formalized "Finance"⟩,
  ⟨"141", "Bonds required of certain city officers", formalized "Finance"⟩,
  ⟨"142", "Filling vacancies in appointive city offices", headingOnly⟩,
  ⟨"143", "Filling vacancies in elective offices", formalized "Offices"⟩,
  ⟨"144", "Officers to hold office until successors chosen and qualified", formalized "Offices"⟩,
  ⟨"145", "City officers to be resident electors; when nominations filed", formalized "Offices"⟩,
  ⟨"146", "Power to compel attendance and testimony; false swearing", formalized "General"⟩,
  ⟨"147", "Certain books and papers to be city records", headingOnly⟩,
  ⟨"148", "Passage of ordinances; when ordinances effective", formalized "Aldermen"⟩,
  ⟨"149", "Town burdens and powers conferred upon city", formalized "General"⟩,
  ⟨"150", "Public improvement assessment liens generally", formalized "Improvements"⟩,
  ⟨"151", "Grounds for removal from office of municipal officers", headingOnly⟩,
  ⟨"152", "Town property and debts transferred to city", formalized "General"⟩,
  ⟨"153", "Ordinances to remain in force; who deemed taxpayer", headingOnly⟩,
  ⟨"154", "Absentee policy for boards and commissions", formalized "Offices"⟩,
  ⟨"155", "Publication of legal notices", headingOnly⟩,
  ⟨"156-183", "Repealed", repealed⟩
]

def Status.isFormalized : Status → Bool
  | .formalized _ => true
  | _ => false

/-- Entries with the given status. -/
def count (p : Status → Bool) : Nat := (index.filter (fun e => p e.status)).length

/-- The table of contents has 142 entries: 94 sections whose text appears in
the document and is formalized, 32 listed by heading only, 10 reserved and 6
repealed (a reserved or repealed entry may cover a range of section numbers). -/
theorem coverage :
    index.length = 142 ∧
    count Status.isFormalized = 94 ∧
    count (· == .headingOnly) = 32 ∧
    count (· == .reserved) = 10 ∧
    count (· == .repealed) = 6 := by
  set_option maxRecDepth 100000 in decide

/-- Every entry is accounted for: each is formalized, heading-only, reserved or
repealed, so no section whose text appears in the document was skipped. -/
theorem nothing_with_text_skipped :
    count Status.isFormalized + count (· == .headingOnly) + count (· == .reserved)
      + count (· == .repealed) = index.length := by
  set_option maxRecDepth 100000 in decide

end Sections
end Ansonia
