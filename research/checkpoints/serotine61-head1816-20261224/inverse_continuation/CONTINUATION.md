# Continuation packet: exact1816 closing constraints

Status: **UNCOMPILED_SOURCE_ONLY**. No Lean process, native decision procedure,
replay process, external post, or external claim was made by this subagent.
The root owns validation, publication, and the serialized execution gate.
The original four Lean draft files remain byte-for-byte frozen.

## Actual progress

All statements below are mathematical arguments with complete Lean proof
drafts. They are not established Lean-verified theorems until the root gate
compiles their dependencies, checks the exact statements, and audits axioms.

### Complementary third-nine closing record

`ThirdNine.lean.txt` preserves each actual finite word and its suffix carry.
For root `18::16::9::T`, the phase75 source is `6::9::8::4::C`, with
`exitCarry C.reverse 0 = 1`. The four coherent phase74/phase73 alternatives are:

| Phase74 source prefix | Phase73 source prefix | Actual phase73 reverse carry after fourth cell |
| --- | --- | --- |
| `[1,8,0,4]` | `[10,3,10,1]` | 1 |
| `[1,8,0,13]` | `[10,3,10,6]` | 0 |
| `[10,8,0,4]` | `[14,13,9,11]` | 1 |
| `[10,8,0,13]` | `[14,13,9,16]` | 0 |

Main endpoint: `N228ClosingPair1816.closing_four_third_nine`.
Every alternative is necessary only. No tail realization converse is asserted.

### Eliminate the fourth18 branch without a width premise

`RootCompatibility.lean.txt` proves the scalar implication

`a ≤ 18`, `k ≤ 1`, `(a+k)/10 = 1` imply
`a%10 + (a+k)%10 ≤ 17`.

The actual final moving edge maps the source suffix after the forced fourth4
with low inlet0 and reverse exit1. This excludes every root
`18::16::9::18::T`, including all possible fifth coefficients and all tails.

Requested original-root endpoint:

```lean
N228ClosingPair1816.first228_no_1816918
  (Q : Nat → List Nat)
  (h : N228Construction.First228 Q)
  (k : Fin 3) (T : List Nat)
  (hroot : Q (76*k.val)=18::16::9::18::T) : False
```

This endpoint retains the actual227-to-0 closure at k=0; no separate minimum
width is assumed.

### Stronger fourth-cell bound9

`FourthBound.lean.txt` strengthens the same argument using the actual phase74
source. Write that source as `[x,8,0,w,u] ++ B`, with x in {1,10}, w in {4,13},
and j = `exitCarry B.reverse 1`. Its fifth emitted coefficient is

`a = (u+w/10)%10 + (w+(u+j)/10)%10 ≤ 14`.

For a root `[18,16,9,d] ++ T`, that same a is the fifth cell of the phase75
source. Its actual suffix provides k, with `(a+k)/10=1` and
`d=a%10+(a+k)%10`. The bound a≤14 forces d≤9.

Physical endpoint: `closing_four_nine_fourth_bound`.
Original-root endpoint: `first228_nine_fourth_bound`.
With the parent's independently generated forward23 support, this removes
seven of its eight third-nine pairs and leaves only `(9,9)` in that branch.
The support intersection must be proved separately by the parent; this packet
does not treat a computed forward table as a verified theorem.

### Fifth-cell bound11 for the remaining third-nine/fourth-nine root

`FifthBound.lean.txt` keeps the next source cell as well. For root
`[18,16,9,9,e] ++ T`, phase75 source is `[6,9,8,4,a,b] ++ A`, where
a∈{9,14}, `k=exitCarry A.reverse 0`, `(b+k)/10=1`, and

`e = (b+a/10)%10 + (b+k)%10`.

At phase74, let source be `[x,8,0,w,u,v] ++ B` and
`j=exitCarry B.reverse 1`. The exact adjacent output equations are

`a = (u+w/10)%10 + (w+(u+(v+j)/10)/10)%10`,

`b = (v+(u+w/10)/10)%10 + (u+(v+j)/10)%10`.

For a9 these require u5 or14 and give b≤15. For a14 they require w4,u9,
`(v+j)/10=1` and give b≤9. The second case forces e0. The first case gives
e≤11. Therefore e≤11 in every case.

Original-root endpoint: `first228_nine_nine_fifth_bound`.
The parent's saved five-cell opening table for this branch has only
e∈{9,10,11,12,14,15,16}; after its own Lean gate, combining it with this bound
would retain only {9,10,11}. No fourth-to-fifth query was rerun here.

### Earlier phase71/72 ancestry for a third-zero root

`EarlierScalar.lean.txt` and `ThirdZeroEarlier.lean.txt` consume the frozen
`ThirdZero` result: phase73 source is `[14,13,9,9] ++ A`.
At the preceding actual phase72, its source `[a,b,c,d] ++ B` necessarily has

`a∈{5,14}`, `b∈{8,17}`, `c∈{1,10}`, `d∈{8,17}`.

The phase71 source `[a,b,c,d] ++ C`, with the actual reverse inlet
`k=exitCarry C.reverse 0`, is one of the following sixteen joint records:

```text
[12,13,10,3,1]   [12,13,10,8,0]
[12,13,14,13,1]  [12,13,14,18,0]
[12,18,0,4,0]    [12,18,0,8,1]
[12,18,4,14,0]   [12,18,4,18,1]
[17,3,10,13,1]   [17,3,10,18,0]
[17,3,15,3,1]    [17,3,15,8,0]
[17,8,0,14,0]    [17,8,0,18,1]
[17,8,5,4,0]     [17,8,5,8,1]
```

The fifth entry is the actual carry of C, not a freely selected bit. The
endpoint `first228_third_zero_phase71` binds this record to the original
phase71 source preceding each independent root. These conditions leave
nonempty alternatives; they are not a contradiction.

The single new scalar control in `earlier_scalar_controls.py/json` checked
the four separate inverse columns of phases71 and72, without a temporal path
or arbitrary-tail realization claim. It produced32 phase72 prefix/bit pairs
and16 phase71 prefix/bit pairs. It did not rerun the old m3 model, the parent's
forward-four model, or its forward-five refinement. No further enumeration
was used for the fourth/fifth bounds.

## Gate dependencies and recovery

Install source basenames as Lean modules under `P196/N228ClosingPair1816/`.
Initial four modules and their original dependencies are pinned by `manifest.json`
and `dependencies.json`. Continuation import order after those is:

1. `ThirdNine`
2. `RootCompatibility`
3. `FourthBound`
4. `FifthBound`
5. `EarlierScalar`
6. `ThirdZeroEarlier`

The last two are independent of the third-nine branch. All source modules
contain complete proof terms/tactic proofs and axiom-print requests. No
placeholder proof, explicit new axiom, native decision tactic, or unsafe
proof evaluation is introduced. The source is inactive `.lean.txt` research
material until the root performs the compilation gate. No compiler error has
been observed because no compiler was invoked; elaboration and tactic success
remain unverified obligations.

No P196 proof, disproof, or complete1816 cap exclusion is claimed. The earlier
third-zero alternatives and the remaining third-nine prefix remain unresolved.
