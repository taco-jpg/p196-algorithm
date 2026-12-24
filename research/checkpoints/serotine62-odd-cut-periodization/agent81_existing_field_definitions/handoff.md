# Existing field declarations for agent81

Exact accepted source identities; no new proof or native action.

## Source carriers

| Module | Git blob | Bytes | SHA256 |
|---|---|---:|---|
| P196.UniformTwoCap.Geometry | ae6293d9a5c8f6a283b1f3b548d55b9da5a82a4a | 4348 | bf02bbfbd61411c184679ee0ab1a3f5c43041a300427b4609dcae89f554cab5c |
| P196.N228CycleLift.Target | 9c5414b2dcc136bc569278d265063c2b9526f5e2 | 2524 | 6eb18af0c984aecbb7fe40eb34d1814a7fbf0855bcbda82a7fd547df1b13b821 |
| P196.UniformCapGluing.SixChecker | c446b86d2418d1cc80c8aae32413ddc732d2496e | 6396 | c536758c71108e20411fc2cf5c00de4d91c155799561418f1ecd70981d3be506 |
| P196.UniformSixRelaxationProbe.First228Fields | 6c614322307a9ea55f88ac542594b992bdf594c3 | 3652 | 2c5185a7fa5f16ffdaedd8af4a43ccf35f200714eb63cfb8616d47ac7c7b88c6 |
| P196.N76CycleLift.Junction | 5fd97b692d571b4dade36fb5844f01e36a959e8d | 1887 | 9ed766a2e396e4601296fff95ce314d56057f566bd938bbd3da07773ed517777 |
| P196.UniformCapGluing.First228 | 46b258d34a4c3965e8137fa06098990eb4ea2243 | 3250 | adbb943cece2876364902c899be5afd04805c38fe2917fde9d5b12401d02fe4e |
| P196.MovingWall.Cert | 55f39f3f21e113d6e0b14f21af7fe6066b3f759f | 10981 | a4f55c0a3f3a78680ab07b9d81d3fa3bf17372bbb4731fda328011a686f94d01 |
| P196.N76CycleLift.Normalization | f72ded9dda2d62f8bb04aa7185fa4621ef40b358 | 5087 | 80281e5581c440760145975aa0f674128cb565bc7534e4acc108953ce45110b7 |
| P196.N76AssemblyMod11.Core | fb33fad351d25aa15bf413dbbaec50d6e741f4f8 | 3579 | ff42fdd059ddd67bef8928cf88de01d75ee54b3db4c609803ac5a1a14f10b80a |
| P196.N76CycleLift.PhaseFacts | c3e75ff95b92d96228c0130f25ba7b445e08f85f | 5298 | a72ca7d2f8182068b07df8b0f89f6542376a54581fc7f876551bbe87065d60c3 |
| P196.N76AssemblyMod11.Data | c887783d9b123447551d98269b24513e74f18bb8 | 10221 | 29400393b6a90517f252774ceb299fe3d5ef3fbfff2627df86bcd4585761de09 |
| P196.SpatialFourRigidity.PeriodFree.Fields | 3aaeb4301e38e880d6bfbc9c8038d3b33f3e36aa | 1566 | 6fb60195c69948e456badd9bfccea137f2ed391caa892888e7471d5a4612c3f2 |
| P196.SpatialFourRigidity.Coordinates | cc6adce5d649dfeb3f560faf231bf8220de1b676 | 776 | 43864ce2698a75e7bd3531f5951b9373b6bd56f26ab6763ff5ca95f31383b6f0 |
| P196.N76PhysicalBridge.Core | a9ee65ac9a8a987caac4b2bd48407a7340666798 | 2986 | 7ff8e7feb14a57ef820a0e2c4f3bf4761256dc646b9bdb01217f65763e6c5f04 |

## Clock 和 interface qualifications

- Existing accepted declarations only. This intake performs source identity 和 import-metadata checks; no Lean/checker action, new proof, or new acceptance audit was performed.
- Fields.Laws is a required Prop on a supplied MWEdge stream E. Its fixed growth t 和 origin t are the N76 fixture clock. It is not an automatic law for an arbitrary reverse-and-add orbit.
- The first-hit mapping must establish the SAME absolute clock: N76AssemblyMod11.growth t = 1 - t % 2, displacement t = t * 10 / 76, 和 N76UniformTwoCap.origin t = 20 * (displacement t / 20). A time translation cannot silently replace these definitions.
- All coordinates 和 subtraction in Fields use Nat. origin t + 1 <= c means (origin t) + 1 <= c; it differs from origin (t + 1) <= c. Both occur separately in Laws.transition.
- Fields.column E t c = coeff (E t) (c - origin t), 和 Fields.inlet uses the actual lowCarry of the SAME E t 和 coordinate. No independent inlet witness is chosen.
- edge228 wraps only the seam-word indices Q (t % 228) 和 Q ((t + 1) % 228). localEdge still receives absolute t, 和 makeEdge uses pieces t, pieces (t + 1), 和 trims t.
- First228 Q is the original full mwedgeOK 10 check for every t < 228. first228_column_laws uses that explicit premise to produce Fields.Laws (edge228 Q) (Q 0).length T for arbitrary T. It does not instantiate Q or prove an actual first-hit certificate exists.
- sixValue rotation t is sixCycle.getD ((t + rotation) % 6) 0, with sixCycle = [2,4,8,16,14,10]. This is a separate declaration from the fixture growth clock; any application must establish its uniform-column equalities explicitly.
- The sixValue carrier is P196.UniformCapGluing.SixChecker; its direct import is P196.UniformCapGluing.First228. The separate absolute growth clock remains defined in N76AssemblyMod11.Data.
- The older source_index status labels are preserved as historical metadata. The accepted-context source identities, rather than historical pending labels for unrelated later drafts, are used here.

## Complete relevant definitions

### MovingWall.MWEdge

```lean
structure MWEdge where
  B : List Nat
  U : List Nat
  J : List Nat
  V : List Nat
  C : List Nat
  B2 : List Nat
  U2 : List Nat
  J2 : List Nat
  V2 : List Nat
  C2 : List Nat
  pB : Nat
  pJL : Nat
  pJR : Nat
  pC : Nat
  deriving DecidableEq, Repr
```

### MovingWall.mwedgeOK

```lean
def mwedgeOK (b : Nat) (E : MWEdge) : Bool :=
  decide (2 ≤ b) &&
    E.B.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.U.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.J.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.V.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    E.C.all (fun v => decide (v ≤ 2 * (b - 1))) &&
    decide (E.B ≠ []) && decide (E.B.head? ≠ some 0) &&
    decide (E.U ≠ []) && decide (E.V ≠ []) &&
    decide ((mwLext b E.B E.U ++ mwYU b E.B E.U).take ((mwRext b E.B E.U E.J E.V E.C).length + E.U.length) ≠
      (mwRext b E.B E.U E.J E.V E.C).reverse ++ (mwYUb b E.B E.U E.J E.V E.C).reverse) &&
    decide (mwNextU b E.B E.U E.J E.V E.C = E.U2) &&
    decide (mwNextV b E.B E.U E.J E.V E.C = E.V2) &&
    decide (mwNextB b E.B E.U E.J E.V E.C = E.B2 ++ rp E.U2 E.pB) &&
    decide (mwNextJ b E.B E.U E.J E.V E.C = rp E.U2 E.pJL ++ (E.J2 ++ rp E.V2 E.pJR)) &&
    decide (mwNextC b E.B E.U E.J E.V E.C = rp E.V2 E.pC ++ (E.C2 ++ rp E.V2.reverse E.pC))
```

### N76AssemblyMod11.displacement

```lean
def displacement (t : Nat) : Nat := t * 10 / 76
```

### N76AssemblyMod11.growth

```lean
def growth (t : Nat) : Nat := 1 - t % 2
```

### N76AssemblyMod11.pieces

```lean
def pieces (t : Nat) : Pieces :=
  let U := outerBands.getD (t % 8) []
  let V := innerBands.getD (t % 6) []
  let s := displacement t
  { B := rootHeads.getD (t % 8) []
    U := U
    left := U.take (s % 20)
    right := (List.range ((3 - s % 3) % 3)).map (fun j => V.getD ((s + j) % 3) 0)
    V := V
    C := (List.range ((2 + (t + 1) / 2) % 6)).map (fun j => V.getD (j % 3) 0) }
```

### N76AssemblyMod11.trims

```lean
def trims (t : Nat) : Trims :=
  let s := displacement t
  let sn := displacement (t + 1)
  { pB := 1
    pJL := 1 + sn / 20 - s / 20
    pJR := 1 - ((sn + 2) / 3 - (s + 2) / 3)
    pC := 1 + ((pieces t).C.length + growth t) / 6 }
```

### N76AssemblyMod11.makeEdge

```lean
def makeEdge (p q : Pieces) (Q Q' : List Nat) (r : Trims) : MWEdge :=
  ⟨p.B, p.U, junction p Q, p.V, p.C,
   q.B, q.U, junction q Q', q.V, q.C, r.pB, r.pJL, r.pJR, r.pC⟩
```

### N76CycleLift.localEdge

```lean
def localEdge (t : Nat) (Q Z : List Nat) : MWEdge :=
  makeEdge (pieces t) (pieces (t + 1)) Q Z (trims t)
```

### N228Construction.edge228

```lean
def edge228 (Q : Nat → List Nat) (t : Nat) : MWEdge :=
  localEdge t (Q (t % 228)) (Q ((t + 1) % 228))
```

### N228Construction.First228

```lean
def First228 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 228 → mwedgeOK 10 (edge228 Q t) = true
```

### N228Construction.Target

```lean
def Target (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 456 → mwedgeOK 10 (edge228 Q t) = true
```

### N76UniformTwoCap.origin

```lean
def origin (t : Nat) : Nat := 20*(displacement t/20)
```

### N76PhysicalBridge.coeff

```lean
def coeff (E : MWEdge) (i : Nat) : Nat := E.J.getD i 0
```

### N76PhysicalBridge.lowCarry

```lean
def lowCarry (E : MWEdge) (i : Nat) : Nat :=
  (norm 10 (E.J.take i) (mwcU 10 E.B E.U)).2
```

### N76PhysicalBridge.highCarry

```lean
def highCarry (E : MWEdge) (i : Nat) : Nat :=
  (norm 10 (E.J.drop i).reverse (mwcVb 10 E.B E.U E.J E.V E.C)).2
```

### SpatialFourRigidity.PeriodFree.Fields.column

```lean
def column (E : Nat → MWEdge) (t c : Nat) : Nat :=
  coeff (E t) (c-origin t)
```

### SpatialFourRigidity.PeriodFree.Fields.inlet

```lean
def inlet (E : Nat → MWEdge) (t c : Nat) : Nat :=
  lowCarry (E t) (c-origin t)
```

### SpatialFourRigidity.PeriodFree.Fields.high

```lean
def high (E : Nat → MWEdge) (t c : Nat) : Nat :=
  highCarry (E t) (c-origin t)
```

### SpatialFourRigidity.PeriodFree.Fields.Laws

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

### N76UniformCapGluing.sixCycle

```lean
def sixCycle : List Nat := [2,4,8,16,14,10]
```

### N76UniformCapGluing.sixValue

```lean
def sixValue (rotation t : Nat) : Nat := sixCycle.getD ((t+rotation)%6) 0
```

### N76UniformCapGluing.sixCarry

```lean
def sixCarry (rotation t : Nat) : Nat := sixValue rotation t / 10
```

### N76UniformCapGluing.sixDigit

```lean
def sixDigit (rotation t : Nat) : Nat :=
  (sixValue rotation t + sixCarry rotation t)%10
```

## Existing First228Fields theorem interfaces

### UniformSixRelaxationProbe.First228Fields.first228_constant_width

```lean
theorem first228_constant_width (Q : Nat → List Nat) (h : First228 Q) :
    ∀ t, t<228 → (Q t).length=(Q 0).length
```

### UniformSixRelaxationProbe.First228Fields.first228_width_at_least

```lean
theorem first228_width_at_least (Q : Nat → List Nat) (h : First228 Q) :
    WidthAtLeast Q (Q 0).length
```

### UniformSixRelaxationProbe.First228Fields.first228_column_laws

```lean
theorem first228_column_laws (Q : Nat → List Nat) (h : First228 Q) (T : Nat) :
    Fields.Laws (edge228 Q) (Q 0).length T
```

## Relevant accepted import paths

- P196.SpatialFourRigidity.PeriodFree.Fields → P196.SpatialFourRigidity.Coordinates → P196.UniformTwoCap.Physical → P196.N76PhysicalBridge.Transitions → P196.N76PhysicalBridge.Core → P196.N76AssemblyMod11.Data → P196.N76AssemblyMod11.Core → P196.MovingWall.Cert
- P196.SpatialFourRigidity.PeriodFree.Fields → P196.SpatialFourRigidity.Coordinates → P196.UniformTwoCap.Physical → P196.UniformTwoCap.Geometry
- P196.SpatialFourRigidity.PeriodFree.Fields → P196.SpatialFourRigidity.Coordinates → P196.UniformTwoCap.Physical → P196.N76PhysicalBridge.Transitions → P196.N76PhysicalBridge.Core → P196.N76AssemblyMod11.Data
- P196.SpatialFourRigidity.PeriodFree.Fields → P196.SpatialFourRigidity.Coordinates → P196.UniformTwoCap.Physical → P196.N76PhysicalBridge.Transitions → P196.N76PhysicalBridge.Core
- P196.UniformSixRelaxationProbe.First228Fields → P196.SpatialFourRigidity.PeriodFree.Fields
- P196.UniformSixRelaxationProbe.First228Fields → P196.UniformTwoCap.Physical → P196.UniformTwoCap.Geometry → P196.N228CycleLift.Target
- P196.UniformCapGluing.SixChecker → P196.UniformCapGluing.First228
