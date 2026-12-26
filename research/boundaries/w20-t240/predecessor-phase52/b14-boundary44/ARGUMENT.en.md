> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/b14-boundary44/ARGUMENT.md). The [preserved original](ARGUMENT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Original44 boundary and a surviving head9 history

Status: SOURCE REVIEWED; compilation, official replay, and axiom audit pending.

Canonical candidate: `P196.W20ScalarT240.Terminal44B14Boundary`.
Source blob `ecde053029a15d5fecae2924f46e3af09f9451cc`, SHA256 `020f64e523385a7214665833fbd204e14afceca570715dd768eb2d62566769ab`,7354B.
Independent root review: `f5c12c1dac3335c4c441b09bf4c20cf7c35298cd`.

## Reuse and novelty audit

The inspected accepted `PrefixWindow45Data` explicitly contains `[4,7,13,1]` in `domain45`; `PrefixWindowForward.forwardDomain 45` retains that same domain. Their backward/forward application concerns the45–53 window, so membership is a necessary condition, with no claim of extension through44. Existing `ExceptionalPrefix` exclusion endpoints concern the saved47–53 path. None of these inspected statements supplies the new44 boundary inequality.

Exact dependency sources were read:
- `PrefixWindow45Data`: blob e6da6a3caf654b1cd3498ba18f035e275281da89.
- `PrefixWindowForward`: bdba8cd8f20a64cb2fd8e7b77073992a6386308e.
- `PrefixWindowCaps`: 4e9b4a7a52dd4be3e61e3529b6d08491d8d620a6.
- `ExceptionalPrefix`: 964b3449b2540a42500384fc6acd7d3fcd5ecbaf.
- `HeadDomains`: 4ff24bf0716b9f395b5ba8ef16223f320932193e.
- `Spec`: de7351243e4138128234e625253cd72c0a45e6e8.
- `JointPhysical`: 436c24b761df9842ae6ac4484adfcc4eb3599bd6.

The window sources were read at frozen mathematical sourcea7842ebf; the foundation sources were also inspected on main46709ada. No statement about absence from every historical branch is inferred.

## Symbolic obstruction for the old head4 prefix

Use the genuine moving44 prefix equation on source `[3,a,b,c,d]`, target `[4,7,13,z]`, with coefficients≤18 and inward carry k≤1. Define the same source's reverse carry bits

```text
R4=(d+k)/10
R3=(c+R4)/10
R2=(b+R3)/10
R1=(a+R2)/10.
```

All four are≤1. The first three original raw output coordinates force a∈{1,10}, b∈{6,15}, c∈{7,16}. The fourth output is

```text
z=(d+(c+(b+a/10)/10)/10)%10+(c+R4)%10.
```

Its high summand is at least6. Thus z≥6; z=1 is impossible. The endpoint `phase44_four_seven_thirteen_bound` proves these constraints symbolically with bounded arithmetic, without a tuple census.

The actual-caps endpoint `caps_phase45_four_seven_thirteen_one_excluded` discharges the physical prerequisites from original `capsB`. Existing `caps_width_five` supplies the required length. Existing bulk-head necessity fixes actual44 head3 separately at b=0,80,160. Existing `caps_window_partial_edge` permits s44/k5 and retains exactly

```text
highCarry (b+44) (rows.getD (b+44) []) 5.
```

The source's actual four following coefficients and its actual omitted-suffix carry enter the symbolic lemma. No unknown rows or scalar inlets are identified between laps.

## Surviving head9 control

The head9 alternative admits a different coherent complete local history. Here r(n,v) abbreviates `List.replicate n v`.

| Actual time | Complete width23 word |
|---:|---|
|124|[3,6,1,2,0,1,2,7,3] ++ r(14,2)|
|125|[9,7,3,2,1,3,9,10,5] ++ r(14,4)|
|126|[9,15,6,4,2,7,9,0,11] ++ r(14,8)|
|127|[13,5,12,10,6,9,16,9,2,10] ++ r(13,16)|
|128|[7,12,5,1,14,9,12,9,6,1] ++ r(13,14)|
|129|[10,8,6,6,5,3,2,16,7,6] ++ r(13,10)|
|130|[0,17,12,12,10,6,5,12,15,13,1] ++ r(12,2)|
|131|[6,8,11,6,4,7,11,8,9,10,5,3] ++ r(11,4)|
|132|[13,17,2,13,8,15,2,18,9,0,11,6] ++ r(11,8)|
|133|[12,10,6,12,14,8,11,8,10,2,8,14] ++ r(11,16)|

For the124 source, the genuine low inlet is1, the high exit is0, and the scalar carry is0. Its high digits are the source coefficients. Its low digits differ only at the head3→4. The genuine preceding exterior digit7 gives the consumed marker11. The remaining original moving output is exactly the displayed125 word; the appended scalar cell is4.

At125, the full low digits are `[0,8,3,2,1,3,9,0,6] ++ r(14,4)`; the high digits in source order are `[9,7,3,2,1,4,0,0,5] ++ r(14,4)`. Both required exits are0, and their sum is the displayed126 word. The later words follow the same original physical normalization, stationary crop/append, or moving drop rule.

The closed endpoint `head_nine_nine_edge_control` checks all nine full `edgeB 23 t` predicates for t124..132, with each intermediate word shared literally. It also checks:
- actual125 take4=[9,7,3,2];
- actual126 take6=[9,15,6,4,2,7];
- actual127 depth6 low/high=0/1;
- actual128 take6=[7,12,5,1,14,9] and depth6 low/high=1/1;
- actual129 fifth5 and H129(5)=0;
- actual130 fifth10;
- actual131 fifth4 and H131(5)=0;
- actual132 take5=[13,17,2,13,8] and H132(5)=1;
- actual133 take4=[12,10,6,12] and H133(4)=1.

Actual H132(5) remains distinct from actual H129(5). The complementary nine-tail premise is still absent at128 because its actual low/high carries are1/1.

## Exact limits

The new original-caps exclusion applies to the old specific phase45 prefix[4,7,13,1], independently at45/125/205. It does not exclude the B14 branch. The new literal history uses head9 and different deeper coefficients; neither frozen849 nor eb662 is changed or asserted extendible.

The candidate contains three public endpoints, three matching axiom-print targets, no sorry/admit/new axiom, and no native evaluation shortcut. No compiler, checker, native constructor, solver, full census, or ref mutation occurred in this investigation.

No predecessor before124, successor after133,240-row `capsB` witness, original196 orbit capture, or P196 decision is asserted. The full original predicate is retained for every claimed local transition; global closure remains a separate obligation.
