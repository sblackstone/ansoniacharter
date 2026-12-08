# The Charter of the City of Ansonia, in Lean 4

A formal model of the Charter of the City of Ansonia, Connecticut, written in
[Lean 4](https://lean-lang.org). The charter's rules are written as definitions
(who may hold an office, what counts as a quorum, when a deadline falls, which
bid wins), and consequences of those rules are stated as theorems that Lean
checks.

The source is the document published by the city as
[`Full_charter_revisions.pdf`](https://www.cityofansonia.com/filestorage/2520/Full_charter_revisions.pdf);
a copy is in [`source/`](source/).

> **Read this first.** The source document is the full text of the charter
> *as proposed* in the 2014 revision. Its change to three wards and nine
> aldermen (Secs. 3 and 5) was rejected by the voters on 4 November 2014;
> the city still has seven wards and fourteen aldermen. The other 2014
> questions are reported to have passed. This project formalizes the document
> as written, so everything that depends on the size of the Board of Aldermen
> describes the nine-member board the document provides for. Part C of
> [`Findings.lean`](AnsoniaCharter/Findings.lean) restates the main thresholds
> for fourteen. The charter currently in force (published by Municode) has not
> been compared with this document section by section.
>
> This is a formal model and a reading aid, not legal advice.

## Building

```sh
lake build
```

The project uses only core Lean, with no Mathlib or other dependencies, and
builds in under a minute. The Lean version is pinned in `lean-toolchain`
(v4.36.0); [elan](https://github.com/leanprover/elan) will fetch it. If `lake`
is not on your `PATH`, it is at `~/.elan/bin/lake`.

There is no `sorry` anywhere, and the theorems in `Findings.lean` depend on no
axioms beyond Lean's three standard ones (`propext`, `Classical.choice`,
`Quot.sound`).

## What is in it

About 6,700 lines: roughly 440 definitions and 310 theorems, across these
modules. Each module quotes the charter text it models, section by section,
directly above the definitions.

| Module | Charter sections | Subject |
| --- | --- | --- |
| `Basic` | | Vote thresholds, tallies, party balance |
| `Calendar` | | A Gregorian calendar, weekdays, "the second Monday of February" |
| `Wards` | 3, 3A, 4 | Wards, the ward boundary commission |
| `Elections` | 5 | Elective offices, terms, election day |
| `Aldermen` | 11, 148 | Quorum, ordinances, veto and override, emergency passage |
| `Mayor` | 8 | Duties, reports, signing contracts |
| `Offices` | 9, 137, 143–145, 154 | Appointments, nominations, vacancies, attendance |
| `Apportionment` | 38–42 | Board of Apportionment and Taxation, budget transfers |
| `Budget` | 43 | The budget calendar and the budget referendum |
| `Officers` | 18–36, 49, 61, 75 | Tax collector, clerk, treasurer, counsel and others |
| `Boards` | 44–83 | Public works, education, police, assessment appeals, library |
| `Improvements` | 95–125, 150 | Streets, sewers, assessments, liens, parks |
| `Fire` | 129–132 | Fire department ranks and commissioners |
| `Finance` | 126–141 | Borrowing, claims, salaries, bonds, the reserve fund |
| `Procurement` | 138 | Purchasing tiers and competitive bidding |
| `General` | 146, 149, 152 | Hearings, succession of town to city |
| `Sections` | | An index of every section and where it is modelled |
| `Findings` | | The headline results, in one place |

`Sections.lean` accounts for all 142 entries in the charter's table of
contents: 94 are formalized, 32 appear in the table of contents but have no
text in the source document, 10 are reserved and 6 are repealed.

## Findings

[`Findings.lean`](AnsoniaCharter/Findings.lean) collects the results worth
reading first. Each is a checked theorem.

### Places where the text is in tension with itself

1. **Secs. 9 and 38 give the Board of Apportionment and Taxation two sizes.**
   Sec. 9 says twelve members, Sec. 38 says seven.
2. **Sec. 138's purchasing tiers overlap at exactly $2,500.** That amount is
   both "up to" $2,500 (a purchase order) and "$2,500 to $25,000" (three bids).
   No other amount falls in two tiers, and none falls in no tier.
3. **Sec. 5's "three (3) aldermen" has to mean three per ward.** Read as three
   in total, Sec. 148's "seven of the members present" could never be met.
4. **Secs. 11.I and 133 disagree on mid-term salary changes.** Sec. 133's
   "notwithstanding" clause resolves it.
5. **Sec. 129(b)'s ladder of ranks fixes the number of fire companies at
   five**, although Secs. 129(a) and 132 read as if the aldermen may set it.
6. **Sec. 39 gives no procedure for one kind of budget transfer**: one that
   leaves a department without enlarging any department.
7. **Sec. 58's September school estimate misses Sec. 43's budget calendar.**
   It arrives after that year's budget was due and after the fiscal year began.
8. **Sec. 49's third qualification route swallows the first two.** A finding of
   "demonstrated potential" qualifies a superintendent of public works with no
   degree and no experience.
9. **Two processes have no tie-breaker.** A nomination standoff between Mayor
   and aldermen (Sec. 9) and a budget the voters keep rejecting (Sec. 43) can
   each run for any number of rounds.

### Facts that follow from the text but are not stated in it

For the nine-member board the document provides for:

- Quorum is five, so three aldermen can pass an ordinance. Six are needed to
  override a veto.
- There is no pocket veto: the Mayor's silence for five days is approval. No
  ordinance can take effect before the veto period has run.
- An ordinance passed under Sec. 148's emergency procedure (seven present,
  unanimous) already has the votes to override a veto. One dissent blocks it.

Independent of the board's size:

- Sec. 38's staggered terms keep the Board of Apportionment and Taxation at
  exactly seven members every year, with two, two and three seats turning over
  in rotation. No party can act alone on it, or on the board of public works.
- The five-member police commission cannot tie at full strength, so the
  Mayor's tie-breaking vote matters only when a seat is empty. The fire
  commission (three aldermen, three officers) can tie.
- The budget calendar, for every year: the Board of Apportionment and Taxation
  has 22 or 29 days with the Mayor's budget, the aldermen then have 28 or 35
  days before their hearing, and adoption is 51 days before the 20 June
  fallback. At most five referenda fit in that time.
- Any vote that can increase a budget item can also cut one, but a 5–4 vote
  can only cut.
- Election day always falls on 2–8 November. The clerk takes office 31 to 37
  days after the others elected that day.
- The fire chief's post rotates through all five companies every ten years.
- On a public improvement the city's share never exceeds one-third of the
  cost when the Sec. 99 floor is met. An assessment lien lapses on the
  sixty-first day unless recorded.
- Silence is consent for the Board of Apportionment and Taxation on bonds
  (after 28 days) and for the aldermen on transfers, but no bond issues
  without a favourable referendum.
- The capital reserve fund cannot be used unless the operating budget is at
  least $2.5 million: below that, its 2% cap is under the $50,000 minimum
  purchase.
- Splitting a purchase cannot lower its bidding tier, and nobody in arrears to
  the city can win a contract.
- The ward boundary commission sits every ten years from 2022, and its work
  is always due before the next municipal election.

### With fourteen aldermen

Applying the same rules to the board as it actually sits: quorum is eight, an
override takes ten, and five aldermen are the fewest who can legislate. Sec.
148's "seven of the members" (as worded in this document) would then be less
than a quorum, and emergency passage would no longer be veto-proof.

## How to read the model, and its limits

- **A formalization is an interpretation.** Where the text admits two
  readings, the model picks one and says so in a comment. The main choices:
  - "three (3) aldermen" in Sec. 5 means three from each ward (finding 3);
  - a veto override needs two-thirds of the whole board, not of those present
    (Sec. 11 says "two-thirds of the Board of Aldermen");
  - a tied referendum does not pass;
  - for Sec. 138, both readings of the $2,500 boundary are modelled, and the
    theorems show they differ at that one amount only.
- **Numbers and procedures are modelled closely; judgment is not.** Deadlines,
  thresholds, board compositions, rotations and bidding rules are exact.
  Open-ended standards ("reasonable", "for the best interest of the city",
  "good cause") appear as inputs: the model records that a finding is
  required and who makes it, not whether it is right.
- **Money is in whole dollars and dates are days.** Times of day are ignored.
- **State law is outside the model.** The charter defers to the Connecticut
  General Statutes in many places; those references are recorded, not
  formalized.
- **Checked means consistent with the model.** Lean guarantees the theorems
  follow from the definitions. Whether the definitions capture the charter is
  a matter for a human reader, which is why the charter text sits beside each
  one.

## The source text

The PDF is a scan. `source/charter_ocr.txt` is a machine transcription
(Apple's Vision framework), kept for searching; it has some garbled lines.
The quotations in the Lean files were checked against the page images where
the transcription was doubtful.
