# First-reset declaration split after the original heartbeat failure

## Selection and scope

Selected source: 7c65f5c23f7c88b0f950d6777a1a1ba5ef4cd5ba.
Original source: d9df36da756607ce578540e4859018862a5fd0b8.
Unchanged imported audit: a00d319c14446ac829c329309fb228e37b19584c, full 3 examples / 52 arguments, ordered arities [8, 16, 28].

This is a SOURCE_ONLY_UNCOMPILED proof-organization repair. It adds three private phase lemmas and changes only the proof body of first_source_reset_at_three to compose them. All three public declaration names, the complete public types, imports, options, earlier_band_equation proof, reset-case output, and source/audit query order are literal. No maxHeartbeats/maxRecDepth setting is added. No native invocation, PREPARE, provider proof, authority update, or retry has occurred.

## Measured failure retained

Original capsule: 7f032905f32728a66b93dde694a310c4c8d11a44.
Original aggregate: 1aca3b7415c055666abbe1e2aebf8706ecc654ff.
Original ACK: a84d5d4b462c9aff4f45fd23abba548b2eb33362.
Independent failed-prefix decision: 40b3d4b92da730e01fef4d5fb9e11669afd77154, 31/31 DATA checks.

One strict compile exited 1 after 56.64138061899939 active seconds and 0.04197725299945887 cleanup seconds. The original error identifies deterministic heartbeat exhaustion at 200000, not a controller kill or process resource limit. Lines 242 and 244 are late column-4 proof steps; line 140 is the enclosing declaration; the line285 unknown-constant diagnostic follows its failed elaboration. No replay or imported audit was dispatched. The diagnostic ilean477100f5 remains unaccepted; no olean was produced. These costs remain charged in any future same-target continuation.

## Exact source operation

Two reversible spans:
1. Insert three private declarations immediately before the existing first-reset theorem documentation.
2. Replace only that public theorem's proof body with the same source-cut case split, the three phase applications, and the literal surviving reset branch.

The 28-line column3, 45-line column4, and 22-line column5 arithmetic blocks are copied literally after removing two leading spaces per line. Their omega steps and exact width/index expressions are unchanged. The new private headers expose only the row data and scalar ports required by that phase. Earlier phase proof terms and unrelated source/first-high/band assumptions no longer remain inside the later arithmetic declaration.

This is an elaboration-cost reduction proposal, not a demonstrated runtime improvement. The failure log does not establish that changing one isolated arithmetic line would make the remainder fit the original heartbeat budget. No smaller successful repair is claimed.

## Phase 3: derived ports, no new caller premise

pause_column_three takes the SAME P/Q/Z/Y/A rows, K, 3<K, P3=9, carry P3=0, backCarry P K3=0, and the original Q2/Q-low/Q-back/Z-low/Z-back/Y-low/Y-back inputs.

The public proof supplies P3=9 from the genuine source-nine pause arm. Its carry P3=0 is the existing FirstHighCut.low_carries result. The original public hQprev, hQlow, hQback, hZlow, hZback, hYlow and hYback are passed literally. Room follows from 3<m<K.

The retained column equations give:
- P3=9 with forward/reflected input 0/0 yields next P carries 0/0 and Q3=18.
- Q3=18 with Q2=0 and the original Q ports yields carry Q4=1, backCarry Q K3=1 and Z3=9.
- Z3=9 with input 1/0 yields carry Z4=1, backCarry Z (K+1)4=0 and Y3=9.
- Y3=9 with input 0/1 yields carry Y4=0, backCarry Y (K+1)4=1 and A3=9.

All ten returned facts are proved by the original arithmetic block. A3=9 together with A j<=8 excludes j=3, yielding the original 4<=j derivation.

## Phase 4: positivity is still derived internally

The original source-preimage call at column4 and its two-arm positivity proof are literal inside the public proof. In the pause arm P4=9; in the reset arm
P4 = 2*S4 + 1 + carry S (K-5).
Both imply 1<=P4. Thus hP4positive is a derived private-lemma argument, never a new public caller premise.

FirstHighCut.before supplies P4<=9 literally. The private binder uses <=9, matching the exact accepted EarlierHighCore field. A4<=9 is obtained from the SAME original departure: if j=4 it follows from A j<=8; if 4<j it follows from the existing A-nine band. Room follows from 4<m<K.

With the ten phase3 ports, P4 in 1..9 and A4<=9:
- Nongrowth gives Q4=2*P4+backCarry P K5, with carry P5=0.
- The growing Q equation and the Z reflected input 0 force Q4=9. Values <=8 or >=10 contradict the retained bounds, exactly as in the copied original case split.
- If backCarry Q K4=0, then Z4=8. Its Z/Y/A equations force an A4 value above9, contradicting the already-derived A4 bound. Therefore backCarry Q K4=1.
- The resulting ports are P4=4, backCarry P K5=1, Q4=9, carry Q5=1, backCarry Q K5=1, Z4=9, carry Z5=1, backCarry Z (K+1)5=0, Y4=9, carry Y5=0, backCarry Y (K+1)5=1 and A4=9.

Only the ten facts needed by the next phase and room argument are returned. The other intermediate facts remain proved locally in the unchanged block. A4=9 excludes j=4, yielding the original 5<=j derivation.

## Phase 5: copied contradiction from the same widths

FirstHighCut.before supplies P5<=9 and 5<m<K supplies room. The private contradiction uses only those facts, SAME FourStepRows and the preceding derived ports.

P's reflected input1 and forward input0 force P5=9, carry P6=0, backCarry P K6=1 and Q5=9. Together with Q4=9 and its derived carries, the exact growing equation forces Z5=0. The Z equation then gives Y5<=2. The Y reflected input1 and bounded next reflected carry require Y5>=9. The copied original omega contradiction closes False. It does not assume any post-departure band.

The public pause branch eliminates this False. Its reset branch remains literal:
S3<=4, carry S4=0, the full low-emission equation, backCarry S K4<=1, and the implication S3=4 -> backCarry S K4=0 are all preserved.

## Mapping every original diagnostic

- Original242: hZ4 : Z4=9 moves to private column4 line216. Its proof remains omega. The exact Q growing equation becomes Z4+20=29 after the already-derived Q ports.
- Original244: hZb5 : backCarry Z (K+1)5=0 moves to private column4 line218. Its proof remains omega. Z4=9 and reflected input0 imply 9+backCarry Z (K+1)5<=9.
- Original140: the unchanged public conclusion now has a composition proof; the long arithmetic blocks are separate private declarations.
- Original285: the exact final axiom query is preserved at selected line339. Whether elaboration now reaches it successfully is explicitly UNVERIFIED pending Root's measured native validation.

## Exact retained public scope

The theorem remains conditional on the same 28 explicit arguments. No m<=j theorem, actual196 witness existence, post-departure invariant, stronger caller assumption, or global P196 conclusion is introduced. The source/audit remain a raw first-reset leaf. All original failed records and costs remain preserved, and no partial failed product is a usable provider.

## Construction history

An unpublished first draft typed two new private smallness inputs as P4<10 and P5<10. A narrow read of the exact accepted FirstHighCut API showed its literal supplier is <=9. Before publication or execution, those two private helper types were aligned to <=9. The draft, exact corrected source, and full original inverse are retained. Public types were never changed. The selected source has not been compiled.
