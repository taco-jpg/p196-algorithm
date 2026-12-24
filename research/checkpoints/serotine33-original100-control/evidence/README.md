# Fixed whole-profile carry-guard control

Status: complete Lean source draft; no Lean/native acceptance gate has run for this module. The transparent arithmetic scripts ran once for each of two task-owner-supplied candidates. No search or broad census was performed.

## Selected16-column control

Canonical least-significant-first digits:

```
[1,9,0,0,9,0,0,1,9,9,9,9,0,0,9,9]
```

The exact numeral trace is

```
9900999910090091
-> 11801900110080190
-> 20909901210991001
-> 30929802421981903.
```

The widths are16,17,17,17 和 the terminal carries are1,0,0. None of these four numerals is a palindrome. The literal paired-coefficient rows are

```
q = [10,18,0,0,18,9,9,10,10,9,9,18,0,0,18,10]
r = [1,10,9,0,9,9,0,1,2,1,0,9,9,0,9,10,1]
s = [3,0,9,1,18,18,0,2,4,2,0,18,18,1,9,0,3].
```

Every coefficient of r lies in the accepted LowSource alphabet. The original maximal nine runs are exactly `[5,7)` 和 `[9,11)`, with original flank pairs `(18,10)` 和 `(10,18)`. Each satisfies the accepted75-pair `LongNineFlanks` predicate.

Nevertheless, at r position5 the coefficient is9 和 both actual incoming carries at positions5 和11 are0. Its accepted LowGuard is false, 和 the second coefficient s(5) is18. The Lean draft invokes the accepted `canonical_hundred_palindrome_iff_small` to exclude a palindrome at step3. It does not depend on pending RunCompletion.

`RunGuardControl.lean` includes exact canonical, coefficient, carry, 和 numeral traces; complete first LowSource profile; exhaustive maximal-run locations for this fixed word; all maximal-run flank compatibility; failed actual LowGuard; no palindrome through step3; 和 an existential insufficiency statement combining these properties. All proofs are present with no placeholders. Thirteen public endpoints are listed for the owner's native gate.

This proves no196 orbit-membership or all-time claim. The intended checked result is that the complete first alphabet plus all accepted maximal-run flank restrictions do not suffice to force a palindrome by step3, even under the actual100 clock 和 absence of an earlier palindrome.

## Preserved first attempt

The original14-column candidate is kept unchanged in `check_control.py` 和 `control_trace.json`, with complete inactive Lean snapshot `FirstCandidate.lean.txt`. Its trace is

```
90099991009001
-> 100190011008010
-> 110990121099011
-> 221980242198022.
```

Its clock is also100, but step2 is already palindromic. This makes it inadequate as a control retaining absence of earlier palindromes. That scope issue was identified before using it as the final control; the owner supplied the fixed16-column replacement. The first snapshot remains source-only 和 outside the active Lean tree.

## Executed arithmetic commands

```
python3 work/run_guard_control/check_control.py
python3 work/run_guard_control/check_control_second.py
```

Each returned exit0. Each script checks the single supplied digit word by direct column addition, verifies the resulting numeral against ordinary decimal reversal/addition, records every actual carry, 和 scans just that fixed source's nine runs. The complete output records retain input origin, source-script hash, all row data, clock, 和 scope. These calculations are supporting evidence, not a substitute for the pending Lean gates.

## Complementary pattern review

`pattern_source_review.json` binds the independent semantic/index review of `PatternZeroEighteen.lean` sourcefaf6fc28. No defect was found in its actual reset at j+3, maximal-run start, length condition, or complete100 adapters. The selected control contains this literal pattern at j=2. That module still depends on separately accepted RunCompletion; no native acceptance is claimed by the review.
