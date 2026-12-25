# Peer88 query6101: accepted generic State21 APIs

Read-only API handoff; no new theorem, producer, native run, export or ref.
All enclosing names start P196.Actual196NongrowthAdjacency.

Exact accepted sources:
- ZeroGapMarkerState21NineStrip:292603a7227de020e7034a8bfc683f8b91bd63c1;
  keyfde60d3c47f7e6b9e79f145160f83a26c469f4e528b99a3a16718a2d061bb46e.
- ZeroGapMarkerState21CentreExit:01ce71e70cd09dab227668c3253b01eb58025773;
  key0843c12683b71741b984fdd3d3ad7c484ba930c24036bbe0a7220e77ead7c418.
Active paths:lean/P196/Actual196NongrowthAdjacency/<module>.lean.
Original accepted source65623c03e303c66d49d0596e5a6feadeaca3e470,
run51696254809/job159806537735,artifact17812972249.
The original2/6 authority is retained in SevenEight's original_structural_producer.

These generic endpoints have NO source qj4, source-prefix, two-growth,
or j>=6 premise. They require the literal SAME E/H/K successors at widthN.

```lean
def State21Ports (e : Nat → Nat) (N i : Nat) : Prop :=
  let h := nextColumns e N
  let k := nextColumns h N
  carry e i = 0 ∧ carry h i = 0 ∧ carry k i = 0 ∧
  carry e (N-i) = 1 ∧ carry h (N-i) = 1 ∧ carry k (N-i) = 1
```

At u6 the supplied high ports atN-6 establish only the last three fields.
The explicit missing fields are carry E6=carry H6=carry K6=0.
Given6<N, actual symmetry/zero terminal carries andbinary carry bounds,
the supplied E6=H6=K6=M6=9 plus actual high inlets atN-7=1 imply those
lows through Foundation.folded_emission_no_overflow:
9=(9+low)%10+(9+1)%10, low<=1, hence low0.
High ports alone do not establish the lows.
Admissibility of H/K follows from admissible_next andactual zero carries
if it is not already included in the caller's full physical profile.

For generic centre existence, the separate starting-left premise is
2*u<=N: at u6 this is12<=N; at u7 it is14<=N.
Strip propagation requires u<=v<=N. First-non9 classification requires
v<N andthe complete final-small premise. Centre classification also
requires that global-small premise; first-non9 existence alone does not.

## Exact accepted type excerpts

### ZeroGapMarkerState21NineStrip.physical_state21_nine_strip

```lean
theorem physical_state21_nine_strip
    (e : Nat → Nat) (N u v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (huv : u ≤ v) (hv : v ≤ N)
    (hp : State21Ports e N u)
    (hstrip : ∀ i, u ≤ i → i < v → e i = 9) :
    (∀ i, u ≤ i → i ≤ v → State21Ports e N i) ∧
    (∀ i, u ≤ i → i < v →
      nextColumns e N i = 9 ∧
      nextColumns (nextColumns e N) N i = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N i = 9)
```

### ZeroGapMarkerState21NineStrip.physical_state21_first_non_nine

```lean
theorem physical_state21_first_non_nine
    (e : Nat → Nat) (N u v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (huv : u ≤ v) (hv : v < N)
    (hp : State21Ports e N u)
    (hstrip : ∀ i, u ≤ i → i < v → e i = 9)
    (hnine : e v ≠ 9) :
    (∀ i, u ≤ i → i ≤ v → State21Ports e N i) ∧
    (∀ i, u ≤ i → i < v →
      nextColumns e N i = 9 ∧
      nextColumns (nextColumns e N) N i = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
    (e v = 14 ∨ e v = 17 ∨ e v = 18)
```

### ZeroGapMarkerState21CentreExit.physical_state21_first_non_nine_before_centre

```lean
theorem physical_state21_first_non_nine_before_centre
    (e : Nat → Nat) (N u : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hu : 2*u ≤ N) (hp : State21Ports e N u) :
    ∃ v, u ≤ v ∧ 2*v < N ∧ e v ≠ 9 ∧
      ∀ i, u ≤ i → i < v → e i = 9
```

### ZeroGapMarkerState21CentreExit.physical_state21_centre_exit

```lean
theorem physical_state21_centre_exit
    (e : Nat → Nat) (N u : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hu : 2*u ≤ N) (hp : State21Ports e N u) :
    ∃ v, u ≤ v ∧ 2*v < N ∧ e v ≠ 9 ∧
      (∀ i, u ≤ i → i < v → e i = 9) ∧
      (∀ i, u ≤ i → i ≤ v → State21Ports e N i) ∧
      (∀ i, u ≤ i → i < v →
        nextColumns e N i = 9 ∧
        nextColumns (nextColumns e N) N i = 9 ∧
        nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
      (e v = 14 ∨ e v = 17 ∨ e v = 18)
```

### ZeroGapMarkerState21CentreExit.physical_state21_odd_centre_exit_is_eighteen

```lean
theorem physical_state21_odd_centre_exit_is_eighteen
    (e : Nat → Nat) (N v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hp : State21Ports e N v) (hcentre : N = 2*v+1) :
    e v = 18
```

For E7=14/17, the existing first-non-nine endpoint can takeu6,v7;
E6=9 is its entire open strip. If E7=9, the generic strip endpoint continues.
This is API compatibility, not a newly accepted actual-empty-q5 producer.
That literal caller, width premise andcarry tuple remain88-owned.
P196 remains unresolved.
