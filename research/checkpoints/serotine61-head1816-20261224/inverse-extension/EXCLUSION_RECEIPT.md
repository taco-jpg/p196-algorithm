# Further closing-edge progress: source-only receipt

Status: **UNCOMPILED_SOURCE_ONLY**. The four new modules below have complete
Lean proof drafts, but no compiler/native process was run by this subagent.
No new enumeration was used. Previous four-source and six-source packets
remain frozen byte-for-byte. The root owns gates and remote publication.

## Main result: complete third-nine branch exclusion

`ThirdNineExcludedScalar.lean.txt` and `ThirdNineExcluded.lean.txt` draft

```lean
N228ClosingPair1816.first228_no_18169
  (Q : Nat → List Nat)
  (h : N228Construction.First228 Q)
  (k : Fin 3) (T : List Nat)
  (hroot : Q (76*k.val)=18::16::9::T) : False
```

There is no extra width premise. The proof consumes the same four original
closing edges72,73,74,75 and retains the true227-to-0 closure for k=0.

The previously saved exact third-nine record has four phase73 source
prefixes: `[10,3,10,1]`, `[10,3,10,6]`, `[14,13,9,11]`, `[14,13,9,16]`.
Their actual suffix carries are respectively1,0,1,0.

The new phase72 inverse constraints eliminate them as follows:

1. Phase72 output `[10,3,10,x]` forces its source first three cells into
   `{1,10} × {2,11} × {8,17}`. Its fourth output is therefore at least7.
   This excludes both x1 and x6.
2. Phase72 output `[14,13,9,x]` forces its source first three cells into
   `{5,14} × {8,17} × {1,10}`. Its fourth output is at most11. This excludes x16.
3. Equality x11 forces the phase72 source third cell1, fourth cell9, and
   actual reverse carry of its remaining suffix1. Its next emitted cell s
   is at most9: the preceding high digit is `(9+1)%10=0` and the low inlet0.
4. The only remaining phase73 source is `[14,13,9,11,s] ++ A`, with actual
   `(s+exitCarry A.reverse 0)/10=1`. Together with s≤9 and the binary actual
   suffix carry, this forces s9 and `exitCarry A.reverse 0=1`.
5. Phase73 emits next coefficient0 from that source9. The same phase74
   source is consequently `[10,8,0,4,0] ++ B`; its next output is4.
6. Phase75 third9 required its source after `[6,9,8,4]` to have actual
   reverse carry1. It now begins4, so its carry is0 for every bounded
   remaining word. This is the contradiction.

All needed next cells are justified by the actual carry1 and accepted word
lengths. No unmentioned minimum length, independently selected bit, or
physical realization converse is used.

Physical endpoint: `literal_no_18169`.
Supporting endpoints: `phase72_low_fourth_bound`,
`phase72_high_fourth_record`, `phase72_high_fifth_bound`.

The minimal new import chain is the frozen `Scalar`, `Core`, `ThirdNine`,
then `ThirdNineExcludedScalar`, `ThirdNineExcluded`, with the original
`PeriodicAdapter`. The fourth/fifth/tail refinements and earlier71/72 packet
are not dependencies of this stronger exclusion. Combined with the parent's
forward23 support after its gate, all eight third-nine pairs disappear;
only the fifteen third-zero pairs remain.

## Extra third-zero compatibility: fourth18

`ZeroEighteen.lean.txt` drafts the original-root endpoint

```lean
N228ClosingPair1816.first228_zero_eighteen_fifth
  (Q : Nat → List Nat)
  (h : N228Construction.First228 Q)
  (k : Fin 3) (T : List Nat) (e : Nat)
  (hroot : Q (76*k.val)=18::16::0::18::e::T) : e=4 ∨ 16≤e
```

The phase75 source is `[6,9,8,0,9] ++ A`, where A's actual reverse carry0
and the complete returned remainder are retained. If A is empty, the actual
last returned border gives e4. If A begins b, the phase74 source is
`[10,8,0,0,u,v] ++ B`. Fifth output9 implies either u9 with actual following
high carry0, or u18. In both cases the next emitted b is at least8. The same
A's reverse carry0 forces b≤9, and the phase75 output is e≥16.

The companion endpoint `first228_no_zero_eighteen_zero_or_nine` is a direct
contradiction with an explicit premise e0 or e9. The parent's saved opening
five-cell table has exactly those two values for this four-prefix; after
that table is Lean-verified, this removes the third-zero/fourth18 pair.
No opening computation is assumed in the unconditional bound theorem.

## Preserved finite-tail result, superseded for the third-nine branch

`TailCarry.lean.txt` was developed before the full third-nine exclusion. It
proves the stronger fifth bound10, compared with the earlier bound11.
Its new mechanism is a complete finite-tail induction:

```text
bounded B, bounded A,
exitCarry B.reverse 1 = 1,
window B 0 1 [exitCarry B 0] [0] [] = A ++ [2]
  imply exitCarry A.reverse 0 = 0.
```

A leading source9 preserves the exact state and emits9. A leading source
at least10 emits at most8, forcing the output reverse carry0. An empty
source emits `[0]`, contradicting the true border2. Thus arbitrarily long
finite9 runs are handled without a cap or an independently chosen tail bit.

Returned `[18,16,9,9,11]` forces phase75 source
`[6,9,8,4,9,15] ++ A` with A reverse carry1. Phase74 outputs9,15 force
source `[x,8,0,w,5,9] ++ B` and B reverse carry1. Six actual window cuts
give the displayed equality; the finite-tail lemma contradicts A's carry1.

Endpoints: `even_zero_low_high_one_tail`,
`closing_four_no_nine_nine_eleven`,
`first228_nine_nine_fifth_bound_ten`.

The independent source reviewer found this finite-tail argument coherent,
including the genuine terminal border and the exact `emit_length` and
`window_cons` APIs. This is a source review, not a compiler verification.

## Separate static gate repair

`static_gate_patch.diff` contains a proposed explicit binary carry split for
the frozen `ThirdZero.phase74_zero_tail` and `ThirdNine.phase74_four_tail`.
The reviewer identified a possible simplifier elaboration issue involving
the conditional `highLeft` singleton. This was not an observed compiler
error. The patch has not been applied to any frozen source; the root can
apply it to the corresponding copies in its gate workspace.

The reviewer also found one concrete proof-script gap in the newly added
`ThirdNineExcluded.phase72_high_fifth_bound`: the empty source suffix with
high inlet1 has carry1, so that carry equation alone is not a contradiction.
The corrected source uses `accepted_length`: its target has at least five
cells while that empty-tail source would have four. `exclusion_review_fix.diff`
records the applied correction. The corrected module hash supersedes its
initial review hash; its mathematical statement is unchanged. No earlier
frozen module was modified.

## Remaining scope

P196 remains unresolved. The entire third-zero branch has not been excluded.
All original-source assumptions, compilation results, and dependency axioms
must be verified by the root gate before any claim is marked Lean-verified.
All source changes here are dedicated inactive `.lean.txt` research files;
the verified source tree was never modified.
