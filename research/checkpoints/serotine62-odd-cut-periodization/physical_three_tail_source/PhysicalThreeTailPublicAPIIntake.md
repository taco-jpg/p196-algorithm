# Public physical-to-three-tail API intake

Status: bounded exact-source API review only. No new theorem, source implementation, Lean execution, replay, workflow, ref update, or mathematical acceptance.

## Result

No inspected public endpoint has all requested properties simultaneously: arbitrary `sixValue rotation t`, original `ThreeTailStep`, the same physical source coefficient/inlet, source `origin t+1≤K`, 和 target `origin (t+1)≤K`. This is a bounded statement about the listed inspected sources, not a repository-wide nonexistence claim.

Public scalar primitives already have the needed asymmetric spatial margins. The missing composition remains in agent6's physical closing lane.

## Directly reusable accepted APIs

Namespace `SpatialFourRigidity.PeriodFree.Physical`:

```lean
theorem inlet_step {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat)
    (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.inlet E t (c+1) =
      (Fields.column E t c+Fields.inlet E t c)/10

theorem high_step {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat)
    (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.high E t c =
      (Fields.column E t c+Fields.high E t (c+1))/10

theorem column_step {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat)
    (htime : t<T) (hc : c<M)
    (ho : origin t+1≤c) (hn : origin (t+1)≤c) :
    Fields.column E (t+1) c =
      (Fields.column E t c+Fields.inlet E t c)%10+
      (Fields.column E t (c-growth t)+
        Fields.high E t (c-growth t+1))%10
```

The same module exposes `column_bound`, `inlet_bound`, 和 `high_bound`. Its exact accepted source is 10026 bytes, SHA256 `bcfd9e8c2946c2ccf3c074b00f5e1aed730765a814c9da14e943fa8030f27324`, computed Git blob `4852dac073fb665b235a689ee121d59dd221ea70`, original128 archive member `sources/P196/SpatialFourRigidity/PeriodFree/Physical.lean`.

`N76UniformCapGluing.six_bound` 和 `six_reset` take arbitrary `rotation`; `six_next228` is the existing rotation-generic successor equation with successor time modulo228. The accepted SixChecker source is SHA256 `c536758c71108e20411fc2cf5c00de4d91c155799561418f1ecd70981d3be506`, Git blob `c446b86d2418d1cc80c8aae32413ddc732d2496e`. Its successor modulo228 must be transported explicitly if used at an absolute successor.

## Why the existing wrappers do not supply this contract

The exact accepted `FinitePhysicalTripleProjection` source, Git blob `aca84b577b295255cd39c0c47aa17f4d85353ecc`, SHA256 `d43b11fd2fe4a82df664d7bb5b192128bf2e57f204f238db6374d97733c46483`, exposes four theorem endpoints:

- `fields_valid`: source `origin t+1≤K`, next `origin (t+1)≤K+3`, uniform source columns K+3/K+4 和 next column K+3; conclusion is source `Valid`, with fixed reference `uniform t`.
- `fields_step`: `t+2≤T`, source `origin t+1≤K`, next `origin (t+1)+1≤K`, next-next `origin (t+2)≤K+3`, five uniform boundary premises across three rows; conclusion is the full `Step`.
- `fields_finite_projection` 和 `first228_finite_projection`: reuse that full Step contract with an additional boundary row, fixed reference clock, 和 explicit absolute origin/uniform premises.

The relevant internal `stationary_step` 和 `row_ports` declarations are both `private`. Their source supports how the scalar interfaces connect, but they are not the missing public one-edge theorem.

`CoherentFourthStream.fields_four_tail_step` is public but requires `sixValue 0`, `origin t+3≤K`, `origin (t+1)+3≤K`, 和 the preceding physical source column K-2/inlet. Its nested ThreeTailStep keeps the exact shared quotient, but projecting it does not remove those stronger premises. Accepted source: 12111 bytes, SHA256 `5e3cd923079a59a0fa8455671d5abb9c4d4b68bf22765d761782fb90775bd9a7`.

`N76UniformLeftTemporal.accepted_left_third_tail`, `accepted_two_tail_relation`, 和 `accepted_four_tail_relation` start from complete accepted cap-window decompositions. They are not Fields-based extraction at the requested margins. `N76UniformTwoCap.physical_transition` 和 `N76PhysicalBridge.checked_nextJ_digit` are lower-level scalar equations, without a ThreeTailStep conclusion.

## Precise missing public interface

The conclusion needed by the clock consumer is:

```lean
ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
  (Fields.column E t (K-1))
  (Fields.column E t K)
  (Fields.column E t (K+1))
  (Fields.column E t (K+2))
  (Fields.inlet E t (K-1))
  (Fields.column E (t+1) K)
  (Fields.column E (t+1) (K+1))
  (Fields.column E (t+1) (K+2))
```

Relevant physical hypotheses are the existing finite `Fields.Laws` time/width hypotheses, `K+5<M`, source `origin t+1≤K`, target `origin (t+1)≤K`, two source equalities at K+3/K+4 to `sixValue rotation t`, 和 one target equality at K+3 to `sixValue rotation (t+1)`. No optimal temporal or spatial margin claim is made here.

The coefficient at K-1 和 its inlet must remain the same source witnesses in the low quotient 和 third-target equation. `ThreeTailStep` mentions only target columns K/K+1/K+2. It does not require a target K-1 witness or target inlet, so the full-Step wrapper's next-row source-port requirement is extra to this one-edge conclusion. This observation is an interface inspection, not a new Lean-verified extraction theorem.

## Arbitrary-start consumer boundary

At local index j use the original physical edge at absolute time `s+j`. Invoke `StationaryClockComplement.normalized_step rotation (s+j)` with the exact row witnesses. The accepted finite-core API accepts arbitrary

```lean
p j := normalizedPhase rotation (s+j)
a j := normalizeRow rotation (actualRow E (s+j) K)
```

Its only phase premise is `p (j+1)=next (p j)` for `j<T`; it has no `p 0=0` requirement. The accepted `reference_phase_successor` handles absolute-time phase advancement. Full target Valid must still be supplied from the next original source edge or an explicit terminal hypothesis. The existing `2≤j`, `j+6≤T` margins remain unchanged.

Do not reindex `Fields.Laws` by replacing E with `fun j => E (s+j)`: that would also require transporting the fixed origin 和 growth clock. No such field-law transformation is asserted.

## Review scope 和 retained evidence

The review scanned the already recovered23 accepted source texts, the exact finite physical projection blob, 和 the exact accepted Transitions source. A single canonical-path read of PhysicalCore at the original source commit returned404; this source was not silently substituted or included in the inspected-source claim. The exact original128 source index 和 archive identities remain preserved. The completed Words/Classification intake payloads 和 historical acceptance qualifications remain unchanged in functions memory 和 their existing packet paths.
