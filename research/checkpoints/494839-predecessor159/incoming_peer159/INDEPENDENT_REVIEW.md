# Independent review: Terminal22ThirdColumnIncomingGuards

## Verdict 和 frozen subject

**PASS — complete mathematical source, API, 和 import review.** No concrete source or mathematical blocker was found. Native elaboration, compilation, 和 axiom inspection remain **NOT_INVOKED**.

Subject: P196.W20ScalarT240.Terminal22ThirdColumnIncomingGuards.

| Artifact | Git blob | Bytes |
|---|---|---:|
| Source | 4634ce3e6b3dcd9a7c345d0ee50601c75a93d194 | 9,250 |
| Author complete API | f2f869e1b776e60dff2acbd917813c952ad49f00 | 42,791 |
| Author manifest | fef4ccde26a0862837f264d26d788b9d311eeca9 | 2,273 |
| Independent full comparison | dd5ab9afa535a6ac5a41c596dd92e7af829dd4a0 | 227,750 |
| Canonical complete API | d5e3a859cdff64ff84ed5bb13faf7571a763a5c7 | 64,688 |
| Import closure | a6404d76e91c15495c6756ac191d546fe38fae28 | 91,173 |

Source SHA256: b338d55cc7e7ba4d813ff3239345f08c39e62f8cadd18c2bd4c4a42049022715.

All **541 static comparisons** pass. Coverage includes all **7 complete declarations**, the **6 public print commands**, the **1 private actual-carry bridge**, all **8 complete called APIs**, **10 supplemental context declarations**, the existing retained accessor, 和 **10 complete source-file readbacks**. The arithmetic arguments below are independent symbolic source review, not a replay of finite assignments or the saved frontier.

## Exact public scope

Write Q for the actual row at b+21 和 R for the actual row at b+22. Both cases retain capsB width rows = true 和 b in {0,80,160}. The common prefix is Q.take10=[9,5,13,6,8,7,9,13,12,6], 和 the common high-carry premise is H21(10)=0.

| Actual target coordinates | Predecessor result at width ≥12 | Extra-coordinate result at width ≥13 |
|---|---|---|
| R[10]=0, R[11]=1 | Q[10]=0, Q[11]=0, H21(12)=1; exact Q.take12 retained | R[12]≠18 |
| R[10]=5, R[11]=4 | Q[10]=2, Q[11]=12, H21(12)=0; exact Q.take12 retained | R[12]≠0 |

The statements do not replace these hypotheses with original N12 assumptions. An outer application must supply the displayed actual prefix, carry, coordinates, 和 width. Width ≥15 supplies the weaker width bounds, but this helper does not derive width ≥15.

No phase27, phase36, terminal, future-tree, saved-preimage-list, or survivor-membership premise appears in the new public theorems. No cap existence or complete root exclusion is claimed.

## Symbolic inverse review

Let a=Q[10], d=Q[11], c=H21(12), 和 h=(d+c)/10. The retained incoming theorem supplies the same actual a,d,c with 0≤a,d≤18 和 0≤c≤1. Since V=6, the existing output formula simplifies to:

K=(a+h)/10,
x=a%10+(a+h)%10,
y=(d+a/10)%10+(d+c)%10.

Each formula comes from the exact retained declaration. The source composes its equality with the actual output equality 和 the public K,x,y premise. No coefficient or carry comes from a different preimage.

For x=0 和 K=0, the nonnegative remainders 和 a+h<10 imply a+h=0. Thus a=0 和 d+c<10. The y=1 equation becomes 2d+c=1, forcing d=0 和 c=1.

For x=5 和 K=0, h is 0 or 1, a<10, 和 2a+h=5. Therefore a=2 和 h=1. Now d+c≥10. If d<10, the bounds force d=9,c=1, giving y=9, contrary to y=4. Thus d≥10, 和 y=4 reduces to 2d+c=24. The bounds force d=12,c=0.

Both Nat lemmas use omega with constant-divisor quotient/remainder arithmetic. Their statements retain all three bounds 和 all three defining equations. This review did not execute omega or enumerate the coefficient/carry assignments.

## Private actual thirteenth-coordinate bridge

actual_thirteenth_relation keeps p, C, 和 L explicit. It assumes the actual Q.take12 equals p, the actual H21(12) equals C, 和 a formula for partialRaw 21 (p++[q]) eta at coordinate12. Its conclusion preserves shared q,eta satisfying q≤18, eta≤1, (q+eta)/10=C, 和 the actual R[12] output equation.

The witness construction is concrete:

- q is Q.getD 12 0.
- eta is highCarry (b+21) Q 13 from the same actual row.
- caps_head_data supplies Q.length=width. The explicit 13≤width premise supplies 12<Q.length.
- take_succ_getD extends the actual prefix to Q.take13=p++[q].
- caps_window_partial_edge applies at relative phase21 和 depth13, retaining b 和 both actual rows.
- advance 21=0, so the actual destination is R.take13.
- partial_bounds supplies the coefficient 和 inlet bounds from that same edge.
- high_carry_step at actual index12 supplies H21(12)=(q+eta)/10.
- stationary_output supplies the exact raw output equality. Taking getD12 is valid because 12<13.
- The literal formula converts that exact output to (q+L)%10+(q+eta)%10.

The bound b+21<240 follows from the permitted offsets. The actual row length, carry quotient, edge output, 和 coordinate extraction remain linked throughout the proof. The existential conclusion does not introduce independently selectable carries.

## Endpoint exclusions

For the first fixed prefix, the literal low contribution is L=0 和 the actual quotient is C=1. Hence 10≤q+eta≤19. If q<10, the bounds force q=9, eta=1 和 output9. If q≥10, the output is 2q+eta−20≤17. Therefore the actual output cannot be18.

For the second fixed prefix, the literal low contribution is L=1 和 C=0, so q+eta≤9. If q≤8, the output is 2q+eta+1≥1. If q=9, eta=0 和 the output is9. Therefore the actual output cannot be0.

The two rfl formulas normalize only the fixed prefix. Their remaining q 和 eta parameters stay universally quantified. The prefix ending in [0,0] gives low contribution0; the prefix ending in [2,12] gives low contribution1. The actual high quotient is retained separately.

In an application whose initial extra triple has three coefficients in Fin19, each endpoint exclusion removes a fixed-first-coordinate grid of 19×19=361 triples. This is conditional incoming inadmissibility. It does not prove unforced future closure for the other triples.

## API 和 namespace audit

Every full API declaration matches its independently fetched complete source interval. All supplied full/type/body fingerprints, source attribution, logical namespaces, private/public flags, 和 complete type boundaries were checked.

The current API retains the entire let-return type of caps_phase21_incoming_twelfth through the final actual y equation. Its proof boundary is the final theorem assignment, not an inner return-type let.

Called source identities:

- IncomingTwelfth: d432e7a05b65153fb754286653ba97f2b0683cc0.
- IncomingTwoColumnActual: 0a3d2235fa56652fe8a2a02fc94c1c1f03c0de51.
- OuterHead: 77b486505348da592d8383aae5a6f94d5a94be3a.
- PrefixWindowCaps: 4e9b4a7a52dd4be3e61e3529b6d08491d8d620a6.
- LowCoreSupport: e4957969173f4b34a70a5057f0be24f43c5c67bb.

Supplemental complete sources bind highCarry in JointPhysical 436c24b761df9842ae6ac4484adfcc4eb3599bd6, physical definitions in Spec 和 ExceptionalPrefix, 和 four original private LowProfiles declarations in b15ba99d5bca432f3dcc575ecb56261539854959.

JointChargeSupport is explicitly opened. It is the namespace defined by JointPhysical, not a guessed module name. The public LowCoreSupport wrapper types equal their original private declaration types after removing the private keyword. The existing accessor targets the exact module's private .0 namespace 和 checks environment presence. The new source introduces no accessor; its private helper is local to this module.

The canonical API restores exact delimiter whitespace in ten author records. Source, full declaration, type, 和 body remain unchanged. Private names in this inventory are logical source names; no unobserved elaborated environment is claimed.

## Dependency 和 execution boundary

The closure has **87 project modules**: 83 retained originals (50 foundations 和 33 other originals), 3 suppliers whose original Native195 outcomes remain unobserved in this lane, 和 this new uninvoked subject. External Std/Lean imports are preserved separately. No cycle or unresolved project import was found.

The three pending suppliers are IncomingTwelfth d432, IncomingTwoColumnArithmetic fc62, 和 IncomingTwoColumnActual 0a3d. The earlier Native103 UNKNOWN history for d432 is preserved verbatim. Source readiness is not accepted object custody.

All inherited qualification, source, object, 和 transport records remain exact; no object payload was read. The sealed304 selection 和 active195 controls are unchanged.

Execution in this review: zero native, Lean, fixture, arithmetic-enumeration, model, query, or original-object operations. Source mutations: zero. The utility reproduces frozen text/hash/import/structure comparisons only. Full mathematical acceptance remains conditional on the later native gate.

The host entered reconnecting state during local materialization. Remote full-readback artifacts are the durable deliverable; local materialization 和 local file verification remain explicitly pending.
