# Necessary even-source-centre profile for the SAME first exit

Status: complete source-only Lean draft, not yet compiled.
Source: c3891a627f19f747f90ab218f834329941560056 (16,881 UTF-8 bytes).
Module: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenSourceCentre.
Root-owned mathematical task:6190. Public coordination 和 the exact external claim identity are maintained by root90.
Sole import: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift.
Imported accepted source:131e77b6c9413127d2de7a864901ee244f9cbb46.
Its accepted first replay key:01de760d317795a787358ae8ed94c1584b94e9f181d17fb37051ac7122a24dc1.

## Two public conclusions

1. physical_state21_even_source_centre_profile is a generic actual four-row result:
```lean
theorem physical_state21_even_source_centre_profile
    (e : Nat → Nat) (N v r G : Nat)
    (hN : N = 2*v+4) (ha : Admissible N e)
    (hp : State21Ports e N v)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hr : r = 4 ∨ r = 5) (hG : G = 4 ∨ G = 7 ∨ G = 8)
    (houter : e v = G+10) (hcouple : e (v+1)+2*r = 3*G) :
    r = 5 ∧ G = 7 ∧ EvenSourceCentreProfile e N v
```

EvenSourceCentreProfile explicitly binds the SAME e, h=nextColumns e N, k=nextColumns h N, m=nextColumns k N. At v,v+1,v+2,v+3, it asserts respectively:
e:17,11,11,17;
h:15,4,4,15;
k:10,9,9,10;
m:1,0,0,1.

2. physical_four_marker_even_source_centre_exit retains the complete public type of accepted physical_four_marker_source_exit_lift, changing only the endpoint name 和 appending this final conjunction for its SAME existential witness v:
```lean
(L = 2*v+2 → (v-1-j)%2 = 1 ∧
  (q v = 2 ∨ q v = 11) ∧ EvenSourceCentreProfile e N v)
```
A programmatic reverse comparison confirms all inherited hypothesis/conclusion bytes are identical to131e. The source does not identify two separately chosen existential witnesses.

## Shared finite-word computation

For admissible x at N=2*v+4, symmetry gives [A,C,C,A] at v..v+3. The actual low carry atv is0. Its successive actual carries, rather than free edge variables, are
p=A/10,
d=(C+p)/10,
b=(C+d)/10.
The reflected inlet atv is the SAME actual carry atv+3, namelyb; the reflected inlet atv+1 isd.

Foundation folded_emission_no_overflow gives the next outer/inner pair
A'=A%10+(A+b)%10,
C'=(C+p)%10+(C+d)%10.
The private actual_even_pair derives this formula with exact indices 和 actual source symmetry. The next row is admissible at the SAME width because its source terminal carry is0. Four_from_pair then supplies the two reflected coefficients in that actual row. Admissibility of m uses the third nongrowth only; no fourth terminal-carry premise is added.

For r4/5, G4/7/8, A=G+10 和 C+2r=3G, the six direct evaluations of this physical formula are:

| r | G | e pair | h pair | k pair | m pair |
|---|---|---|---|---|---|
|4|4|(14,4)|(8,9)|(16,18)|(13,18)|
|4|7|(17,13)|(15,8)|(10,17)|(1,16)|
|4|8|(18,16)|(17,14)|(15,10)|(11,2)|
|5|4|(14,2)|(8,5)|(16,10)|(13,2)|
|5|7|(17,11)|(15,4)|(10,9)|(1,0)|
|5|8|(18,14)|(17,10)|(15,2)|(10,5)|

Every row except r5/G7 contradicts m_v<=9 or m_(v+1)<=9. The Lean proof evaluates six literal expressions by definitional equality; it introduces no finite-state table, inverse search, numerical orbit search, or independence assumption for carries. All broad physical contexts avoid omega: arithmetic is isolated in small private Nat lemmas.

## Actual two-growth source coupling

The accepted SAME SourceExit witness supplies
G=g_v in{4,7,8},
g_(v+1) incoming carry0,
e_v=G+10,
G+10*d=B+r+b,
where B=q_v, a=c_q(v), d=c_q(v+1), b=c_q(L-v), 和
r=(if(v-1-j)%2=0 then4 else5).

Under L=2*v+2, q symmetry gives q_(v+1)=B 和 L-v=v+2. Therefore
d=(B+a)/10,
b=(B+d)/10.
The actual bounds B<=18,a<=1 imply b=d; middle_carry_stable is a two-variable ordinary arithmetic proof.

Let o=DecimalDigits.output q(v+1), the RIGHT member of the even source middle pair. The actual column equation is
o+10*b=B+d.
Together with the accepted source equation 和 b=d, this gives G=o+r.
Foundation even_center_overflow at k=v+1 gives
g_(v+1)=2*o,
hence g_(v+1)+2r=2G 和 g_(v+1)<=8.

The actual intermediate width is W=L+1=2*v+3. With incoming carry0 atv+1 和 this small middle coefficient, its outgoing carry atv+2 is also0. Odd g symmetry gives g_(v+2)=g_v=G. Foundation folded_emission_overflow atv+1 then gives
e_(v+1)=g_(v+1)+G.
Consequently e_(v+1)+2r=3G, exactly the generic theorem's coupling.

The critical growth index is respected: g_v combines original positionsv 和v+2. The proof never asserts a false formula pairing q_v withq_(v+1).

## Source phase 和 coefficient

The generic theorem forces r=5,G=7. The existing public SourceExitSupport's fifth row gives q_v=2 or11, preserving the accepted actual source carry interpretation. No old source-fibre classification is reproved. The defining r expression with r5 gives (v-1-j)%2=1 by the ordinary bound t%2<2.

All inherited source clauses remain explicit: first-exit minimality, closed state21 ports, emitted nine strips, exact g/source strips, centre bound2v<=L, outgoing g carry0, source carry equality, reduced actual source equation, 和 the accepted six-fibre support.

## Reuse 和 limits

Root's bounded prior-work search reported the literal17,11,11,17 word in historical Agent104Prefix620DataShortWords/SAT material. This module claims no discovery of that word. The contribution is its necessary full physical profile, source phase 和 source-middle coefficient at the SAME first-exit witness.

No exclusion, converse, realizability, original196 membership, or all-time result follows from this conditional alone. The source's two endpoints require the existing four-marker/next-four history in its physical adapter. It does not take over the seven-marker, empty-collar, or seven/eight-neighbour branches.

## Durable work 和 verification

Initial complete helper partial:cbf8ab7c46fefbfa9a8f25e3a18681ade886a236.
Initial argument:08f980d4fa1bf00d7e12cbe379db757bd44639ae.
Generic endpoint partial:b70543ffa9f97e7a94c9e281cee82def959beecf.
Actual coupling partial:9ddeb34ec02722fd627d50d5e519a5a1394371b4.
Complete source:c3891a627f19f747f90ab218f834329941560056.

The complete source contains exactly two public theorem declarations 和 two #print axioms commands. Its sole import 和 original options are fixed. No sorry, admit, custom axiom or native_decide occurs. A source/API peer review was requested from zero_gap_review; canonical compilation/first replays/audits remain root-owned 和 pending.
Native/compiler/replay executions:0. Archive payload downloads/exports:0. Ref mutations:0.
