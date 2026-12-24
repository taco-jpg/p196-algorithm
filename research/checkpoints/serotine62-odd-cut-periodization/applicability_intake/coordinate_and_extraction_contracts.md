# Cap-return applicability: exact accepted coordinate 和 extraction contracts

Status: source/API review complete for the requested contracts. No new Lean theorem, proof, counterexample, enumeration, wrapper, or native verification was produced. Existing accepted declarations are quoted exactly; deductions about applicability below are source-level contract analysis.

## Source integrity

The original 128-pair archive was recovered from its 35 existing immutable Git chunks at commit `ca0afa15290ad0c3edae058a381a1f0a67b5006d`, under `research/checkpoints/serotine58-returned-twelve/hosted/accepted_dependency_parts/`. Every chunk matched its pinned size, SHA256, 和 Git blob identity. The reconstructed `accepted_dependencies.tar.gz` is 18,120,827 bytes with SHA256 `f1b06444b8f1a60c3d468d35141d27003ee3f75297d635d69bbbbde4f12942b8`.

Only selected source members were extracted. Each matched the accepted source hash 和 size in `periodic_core_hosted/dependency_manifest.json.gz`. No Lean object was extracted, loaded, compiled, or replayed. `source_index.json` records every retained source identity. `archive_intake.json` records the exact extraction bindings.

The earlier historical CoherentFourthStream snapshot `e12fad97...` remains excluded. The exact accepted replacement is now present: 12,111 bytes, SHA256 `5e3cd923079a59a0fa8455671d5abb9c4d4b68bf22765d761782fb90775bd9a7`.

## 1. What returns after 228

Accepted `P196.N228CycleLift.Target` defines:

```lean
def edge228 (Q : Nat → List Nat) (t : Nat) : MWEdge :=
  localEdge t (Q (t % 228)) (Q ((t + 1) % 228))

def First228 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 228 → mwedgeOK 10 (edge228 Q t) = true

theorem displacement_rate (t : Nat) : t * 30 / 228 = displacement t
```

The outer `localEdge` keeps absolute time. Exact accepted `P196.N76CycleLift.Junction` defines:

```lean
def localEdge (t : Nat) (Q Z : List Nat) : MWEdge :=
  makeEdge (pieces t) (pieces (t + 1)) Q Z (trims t)
```

Accepted `P196.UniformTwoCap.Geometry` defines 和 proves:

```lean
def origin (t : Nat) : Nat := 20*(displacement t/20)

theorem left_length (t : Nat) :
    (pieces t).left.length=displacement t%20

theorem origin_left (t : Nat) :
    origin t+(pieces t).left.length=displacement t

theorem displacement_period456 (t : Nat) :
    displacement (t+456)=displacement t+60

theorem edge_period456 (Q : Nat → List Nat) (t : Nat) :
    edge228 Q (t+456)=edge228 Q t
```

Accepted `P196.SpatialFourRigidity.PeriodFree.Fields` defines:

```lean
def column (E : Nat → MWEdge) (t c : Nat) : Nat :=
  coeff (E t) (c-origin t)

def inlet (E : Nat → MWEdge) (t c : Nat) : Nat :=
  lowCarry (E t) (c-origin t)

def high (E : Nat → MWEdge) (t c : Nat) : Nat :=
  highCarry (E t) (c-origin t)
```

These contracts distinguish a seam-word return from the return premises of a fixed-column consumer. At time 0 the seam starts at displacement 0; at time 228 it starts at displacement 30. The latter origin is 20 和 its left fragment length is 10. These numerical readings are immediate source arithmetic, not additional Lean-verified endpoints. The repeated seam word therefore occupies a physically shifted location. Neither `First228` nor the inspected cap-return interface supplies the equalities at the same absolute `K` required by the closed-twelve consumer. A time-12 return is also absent from these interfaces.

Even the accepted full-edge equality at 456 must be read together with the changed origin; it does not identify values at the same absolute `K`. No shifted-inlet theorem, fixed-column return, universal counterexample, or physical realization is claimed here.

## 2. What original First228 supplies

Exact accepted `UniformSixRelaxationProbe.First228Fields.first228_column_laws`:

```lean
theorem first228_column_laws (Q : Nat → List Nat) (h : First228 Q) (T : Nat) :
    Fields.Laws (edge228 Q) (Q 0).length T
```

The field law contract is:

```lean
structure Laws (E : Nat → MWEdge) (M T : Nat) : Prop where
  width : ∀ t, t<T → M≤(E t).J.length
  coefficient_bound : ∀ t, t<T → ∀ i, coeff (E t) i≤18
  low_bound : ∀ t, t<T → ∀ i, lowCarry (E t) i≤1
  high_bound : ∀ t, t<T → ∀ i, highCarry (E t) i≤1
  transition : ∀ t, t<T → ∀ c, c<M →
    origin t+1≤c → origin (t+1)≤c →
    coeff (E (t+1)) (c-origin (t+1)) =
      (coeff (E t) (c-origin t)+lowCarry (E t) (c-origin t))%10+
      (coeff (E t) (c-growth t-origin t)+
        highCarry (E t) (c-growth t+1-origin t))%10
```

This gives arbitrary finite law horizons. It does not supply two uniform-right columns, their phase-zero clock, or returning observations.

## 3. Existing physical extraction API 和 exact margins

The accepted field primitives in `SpatialFourRigidity.PeriodFree.Physical` are:

```lean
theorem inlet_step {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (t c : Nat) (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.inlet E t (c+1)=(Fields.column E t c+Fields.inlet E t c)/10

theorem high_step {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (t c : Nat) (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.high E t c=(Fields.column E t c+Fields.high E t (c+1))/10

theorem column_step {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) (hc : c<M)
    (ho : origin t+1≤c) (hn : origin (t+1)≤c) :
    Fields.column E (t+1) c =
      (Fields.column E t c+Fields.inlet E t c)%10+
      (Fields.column E t (c-growth t)+Fields.high E t (c-growth t+1))%10
```

The inspected accepted adapter already containing the coupled three-column relation is `UniformSixRelaxationProbe.CoherentFourthStream.fields_four_tail_step`:

```lean
theorem fields_four_tail_step {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M (T+1)) (t K : Nat)
    (ht : t<T) (hK : K+5<M)
    (ho : origin t+3≤K) (hn : origin (t+1)+3≤K)
    (hu0 : Fields.column E t (K+3)=sixValue 0 t)
    (hu1 : Fields.column E t (K+4)=sixValue 0 t)
    (huN : Fields.column E (t+1) (K+3)=sixValue 0 (t+1)) :
    FourTailStep (decide (t%2=0)) false (sixValue 0 t)
      (Fields.column E t (K-2)) (Fields.column E t (K-1))
      (Fields.column E t K) (Fields.column E t (K+1))
      (Fields.column E t (K+2)) (Fields.inlet E t (K-2))
      (Fields.column E (t+1) (K-1)) (Fields.column E (t+1) K)
      (Fields.column E (t+1) (K+1)) (Fields.column E (t+1) (K+2))
```

Its nested `ThreeTailStep` uses the same physical predecessor 和 quotient carry. The finite-stream adapter `first228_coherent_fourth_up_to` keeps `K+5<(Q 0).length`, `origin t+3≤K` for every `t≤T`, 和 both uniform columns at `K+3,K+4` at every `t≤T` as explicit hypotheses. Its conclusion uses the same absolute time 和 fixed `K`.

A weaker direct field-to-three-column theorem was not identified in the inspected source/API chain. This is not a repository-wide nonexistence claim. No new weaker wrapper is being asserted or implemented in this intake.

## 4. Original cap-tail extraction sources

`N76UniformLeftTemporal.accepted_left_third_tail` in `P196.UniformCapLeftTailDynamics.ThirdTail` uses a full accepted source
`P++[v,w,z,x,u,u]` 和 target
`Z++[w',z',x',d+d,d+d]`.
It assumes `Shape f`, `u≤18`, uniform reset/digit equations, 和 the exact high/target alignment lengths. Its source carry is the actual `exitCarry P f.lowIn`; the retained third target equation uses
`k=(v+exitCarry P f.lowIn)/10`.

`N76UniformLeftTemporal.accepted_two_tail_relation` in `P196.UniformLeftTemporal.Relation` uses source
`P++[w,z,x,u,u]` 和 target
`Z++[z',x',d+d,d+d]`,
with `LeftTail.Six u`, `Shape f`, 和 the same alignment premises. It concludes
`TwoTailStep H m u z x w (exitCarry P f.lowIn) z' x'`.

The accepted `accepted_four_tail_relation` in `FourthTail` composes those existing tail theorems with the fourth-target theorem. This intake does not redo their proofs. Exact definitions of `ThreeTailStep` 和 imported `TwoTailStep` are preserved in their source files 和 were supplied to the parent's separately owned clock-complement task.

## 5. Clock premise remains explicit

Accepted `N76UniformCapGluing.sixValue` is:

```lean
def sixValue (rotation t : Nat) : Nat :=
  sixCycle.getD ((t+rotation)%6) 0
```

The cap checker 和 `first228_of_checked` retain an arbitrary shared `rotation`. They do not produce `rotation=0` or a field-level `sixValue 0` alignment theorem. `First228` itself imposes no uniform-six premise. Consequently an applicability argument must supply the actual clock at the same absolute coordinates. An even starting time controls parity but does not by itself settle the six-phase offset.

## Supported applicability conclusion

The original witness supplies finite physical laws. The inspected interfaces leave the following consumer premises to be discharged: actual uniform-right realization with the required absolute clock, the displayed finite coordinate margins, 和 the four same-absolute-coordinate observation returns or periodicity clauses. Their absence from these interfaces is a missing-hypothesis finding, not a proof that every original witness violates them. The recovered geometry does rule out treating the modulo-228 seam-word notation itself as such a fixed-coordinate return certificate.

No pending arbitrary-N or closed-cap composition is created by this report. The fixed three-module/nine-endpoint gate remains unchanged.
