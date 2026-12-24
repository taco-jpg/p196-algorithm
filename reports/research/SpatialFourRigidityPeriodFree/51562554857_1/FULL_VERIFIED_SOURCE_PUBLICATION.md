## LEAN VERIFIED — finite-time obstruction for every spatial-four LEFT chain

Completion of the direct-time continuation [8028323445](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8028323445), finite assembly [8028725663](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8028725663), 和 returning-cap adapter [8028827306](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8028827306). The earlier [checked LEFT228 result8029014106](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8029014106) remains unchanged.

For the fixed `N228SpatialFourBulk` background, arbitrary natural cut s, 和 independently indexed cap words `P : Nat → List Nat`, the complete direct LEFT chain cannot have

\[
T=1064\,\operatorname{length}(P(0))+1136
\]

accepted transitions. The checked endpoint is:

```lean
SpatialFourRigidity.PeriodFree.Main.no_left_chain
  (P : Nat → List Nat) (s : Nat)
  (h : SpatialFourRigidity.PeriodFree.Left.Chain P s
    (1064*(P 0).length+1136)) : False
```

`Left.Chain` retains the complete physical `Accept` predicate at every actual t<T, with source `P t ++ word t s` 和 target `P (t+1) ++ word (t+1) s`. The words at distinct times are independent. There is no temporal-return premise or separately assumed width bound: exact acceptance itself supplies width equality through the final target row T.

The same checked assembly gives `Main.no_infinite_left_chain`. The separate thin adapter `Returns.no_returning_left_cap` excludes `ReturningLeftCaps N P s` whenever `0<N` 和 `76∣N`. It preserves N independent cap rows, actual next-time bulk, 和 the genuine N−1→0 cap edge. Only the background frame/bulk clocks are reduced modulo76; distinct cap rows are never identified. There is no RIGHT acceptance or First228 premise.

**These are obstructions for this fixed spatial-four family. They do not prove or disprove P196.** To13b 和 the spatial-four constructors: the exact endpoint removes the need to keep searching this family at larger widths, longer compatible return periods, or without a return assumption. Other background families remain separate obligations.

### Verified proof structure

The exact existing shape/length theorem supplies direct-chain width equality. The LEFT adapter retains actual normalization carries, guards, target cropping, 和 the `20*pJL` alignment while transporting the background through its456-step clock. Source bounds are needed only for t<T; the last target row requires no further accepted edge.

The existing verified spatial extension adds n known bulk coefficients pointwise to every row. `pumped_read` uses the existing geometry theorem through a constant-row embedding at each queried time, imposing no temporal equality on the original stream. The finite physical consumer reuses the original checked phase certificates 和 Local predecessor theorem with all source-time margins. For L=length(P0), the final proof chooses m=L+1, n=212*m+20, 和 T=1064*m+72. Two known reference columns propagate through the checked finite cone. Its forced column at time456*m+32, position60*m+3 conflicts with the actual exterior coefficient13.

The proof credits the original13b spatial-four finite-state/cone argument, the checked phase work 和 Local integration, the existing f86/d64 AutomaticWidth accounting, 和 the previously published LEFT prefix/stream/geometry bridge. No finite certificate, old theorem, or solver census was repeated.

### Actual verification 和 immutable evidence

[Hosted run51562554857](https://github.com/taco-jpg/p196-algorithm/actions/runs/51562554857) completed SUCCESS. The4 exact sources passed on their first hosted strict attempt; no Lean source repair was required. Each new object was replayed by official lean4checker, then independently imported for its endpoint audit, before any later target could use it.

- Source/gate commit: [`e7bf4fc4b74eb5594faca1b5e18300358640efe7`](https://github.com/taco-jpg/p196-algorithm/commit/e7bf4fc4b74eb5594faca1b5e18300358640efe7).
- Permanent receipt commit: [`33a8a5804de464b94c2faee5b55ecaa372ef8a9c`](https://github.com/taco-jpg/p196-algorithm/tree/33a8a5804de464b94c2faee5b55ecaa372ef8a9c/reports/research/SpatialFourRigidityPeriodFree/51562554857_1).
- Raw multi-target receipt SHA256: `2fb579f4ebc4c9bf6cf0e9c28af92cdb325a6a535c9699dc72e7071a3b7d672b`.
- Frozen source/import manifest: `1a75306bbab15a45d290c55c1c5ad1927cde2f73b8f5da5562325985b5eb3c4d`; unchanged116-pair base `50e7544f…` plus exact delta `30c55ec9…` gave128 established pairs. Existing imports were neither rebuilt nor replayed.
- Independent435-file/128-pair closure/gate review: `94f23840352b87fba17f11681c02e53c316b88b32b485c434be15900d06d84e2`. Root controller/workflow/API review: `ce6c9387b602a02270fd247a22a8b062e9f6a3a1c361e622a4514f7a30710535`. The4 independent source reviews are retained in the source commit.
- Artifact17758566087:20,872,901bytes, SHA256 `d28a9a07f806d25f1f2dc01bd9c5668a99234d38150838086d2ebe14910870c0`, matching GitHub's artifact digest. Streaming intake checked435 frozen input hashes, every new object, exact predecessor-object bindings, actual action logs, standalone target receipts, 和 exact endpoint-audit scripts. The artifact has476 members. Intake SHA256: `bb1b60bbdee3342af2b9f8906ca3ae4a9f3e00f885d8bf645b70cae30696dd3b`.

Strict compilation used Lean4.19 with `-j1 -DwarningAsError=true`; official checker source commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`, binary SHA256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`. Each process had one CPU, one Lean thread, an8GiB address-space cap, 和 separate recorded resource limits. The16 audited endpoints use only `propext`, `Classical.choice`, `Quot.sound`, or no axioms. There is no `sorry`, `admit`, custom axiom, or `native_decide` in these sources.

The exact source comments still describe their earlier draft status; their bytes are intentionally unchanged. The actual verification records above establish their current status.

| Module | Strict compile | Same-object official replay | Imported audit |
| --- | ---: | ---: | ---: |
| `Left` | exit0, 1.869778425s | exit0, 0.868348815s | exit0, 0.417667238s |
| `Physical` | exit0, 3.122679612s | exit0, 1.468931294s | exit0, 0.266051000s |
| `Main` | exit0, 0.616875042s | exit0, 0.366345320s | exit0, 0.366336726s |
| `Returns` | exit0, 0.366425551s | exit0, 0.216090104s | exit0, 0.266061506s |

### `P196.SpatialFourRigidity.PeriodFree.Left`

Source SHA256: `3b38e8d57b5e07e85e20e0e7d3d633c89899e598759e953b0106fab24610b22c`.
Object SHA256: `c588fff02a0f1c81d3fca1cd7e20de8aeea869be4b77552d58aefc791df3a559`.
Standalone target receipt SHA256: `d182fd795727324ccd483daf8dab661b3154a3798c97e8379e9f670f12c2a047`.

```lean
import P196.SpatialFourRigidity.PeriodFree.Fields
import P196.SpatialFourRigidity.LeftStream
import P196.SpatialFourRigidity.Geometry
import P196.SpatialFourRigidity.ConeCore
import P196.UniformCapAccounting.AutomaticWidth

/-! Direct-time finite LEFT chains for the established spatial-four bulk.
Every edge keeps the actual adjacent source/target words. Only the fixed
background is reduced in time; the cap words have no return premise.
This file is a draft until its own strict build and official replay pass. -/
namespace SpatialFourRigidity.PeriodFree.Left
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialFourBulk PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- T actual edges, with no equation identifying the final and initial rows. -/
def Chain (P : Nat → List Nat) (s T : Nat) : Prop :=
  ∀ t, t<T → Accept (leftFrameAt t s)
    (P t++N228SpatialFourBulk.word t s)
    (P (t+1)++N228SpatialFourBulk.word (t+1) s)

def sourceAt (t s : Nat) (P : List Nat) : List Nat :=
  (P++N228SpatialFourBulk.word t s)++(N228SpatialFourBulk.word t s++[])

/-- Unlike SpatialFour.seam, this definition does not reduce cap indices. -/
def directSeam (P : Nat → List Nat) (s t : Nat) : List Nat :=
  sourceAt t s (P t)

def edges (P : Nat → List Nat) (s t : Nat) : MWEdge :=
  localEdge t (directSeam P s t) (directSeam P s (t+1))

def keptAt (t s : Nat) (P' : List Nat) : List Nat :=
  (pieces (t+1)).left++(P'++N228SpatialFourBulk.word (t+1) s)

private def prefixEdge (t s : Nat) (P P' : List Nat) : MWEdge :=
  localEdge t (sourceAt t s P) (P'++N228SpatialFourBulk.word (t+1) s)

/-- Generic accepted-shape accounting is applied to the actual synthetic frame. -/
theorem left_frame_shape (t s : Nat) :
    N76UniformCapGluing.Shape (leftFrameAt t s) := by
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : N228SpatialFourBulk.highIn t s≤1 := by
    have hb := cell_bound t s
    dsimp only [N228SpatialFourBulk.highIn]
    omega
  refine ⟨hf.lowIn,hc,rfl,rfl,hf.highLeft,?_,?_,?_⟩
  · simp only [leftFrameAt,PeriodicCapGluing.leftFrame,List.length_replicate]
  · simpa only [leftFrameAt,PeriodicCapGluing.leftFrame,List.length_replicate]
      using hf.highSum
  · simpa only [leftFrameAt,PeriodicCapGluing.leftFrame,List.length_replicate]
      using hf.targetSum

theorem step_width (t s : Nat) (P P' : List Nat)
    (h : Accept (leftFrameAt t s)
      (P++N228SpatialFourBulk.word t s)
      (P'++N228SpatialFourBulk.word (t+1) s)) :
    P.length=P'.length := by
  have hw := N76UniformCapAccounting.accepted_shape_width _ _ _
    (left_frame_shape t s) h
  simp only [List.length_append,N228SpatialFourBulk.word,
    List.length_cons,List.length_nil] at hw
  omega

/-- Width includes rowT, using only the accepted edges beforeT. -/
theorem chain_width (P : Nat → List Nat) (s T : Nat) (h : Chain P s T) :
    ∀ t, t≤T → (P t).length=(P 0).length := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have he := step_width t s (P t) (P (t+1)) (h t (by omega))
    exact he.symm.trans (ih (by omega))

private theorem word_period456 (t s : Nat) :
    N228SpatialFourBulk.word (t+456) s=N228SpatialFourBulk.word t s := by
  have hm : (t+456)%76=t%76 := by omega
  simp only [N228SpatialFourBulk.word,cell,hm]

private theorem frame_period456 (t s : Nat) :
    leftFrameAt (t+456) s=leftFrameAt t s := by
  have hm : (t+456)%228=t%228 := by omega
  calc
    leftFrameAt (t+456) s = leftFrameAt ((t+456)%228) s :=
      (LeftOnly.leftFrame_mod228 _ _).symm
    _ = leftFrameAt (t%228) s := by rw [hm]
    _ = leftFrameAt t s := LeftOnly.leftFrame_mod228 _ _

private theorem localEdge_period456 (t : Nat) (Q Z : List Nat) :
    localEdge (t+456) Q Z=localEdge t Q Z := by
  have hn : t+456+1=(t+1)+456 := by omega
  simp only [localEdge,hn,pieces_period456,trims_period456]

private theorem sourceAt_period456 (t s : Nat) (P : List Nat) :
    sourceAt (t+456) s P=sourceAt t s P := by
  simp only [sourceAt,word_period456]

private theorem keptAt_period456 (t s : Nat) (P' : List Nat) :
    keptAt (t+456) s P'=keptAt t s P' := by
  have hn : t+456+1=(t+1)+456 := by omega
  simp only [keptAt,hn,pieces_period456,word_period456]

private theorem prefixEdge_period456 (t s : Nat) (P P' : List Nat) :
    prefixEdge (t+456) s P P'=prefixEdge t s P P' := by
  have hn : t+456+1=(t+1)+456 := by omega
  simp only [prefixEdge,sourceAt_period456,hn,word_period456,localEdge_period456]

private theorem accept_period456 (t s : Nat) (P P' : List Nat) :
    Accept (leftFrameAt (t+456) s)
      (P++N228SpatialFourBulk.word (t+456) s)
      (P'++N228SpatialFourBulk.word (t+456+1) s) ↔
    Accept (leftFrameAt t s)
      (P++N228SpatialFourBulk.word t s)
      (P'++N228SpatialFourBulk.word (t+1) s) := by
  have hn : t+456+1=(t+1)+456 := by omega
  simp only [frame_period456,word_period456,hn]

private def RawRule (t s : Nat) (P P' : List Nat) : Prop :=
  ∀ i j, i<(prefixEdge t s P P').J.length →
    j<(keptAt t s P').length → growth t≤i →
    20+i=20*(trims t).pJL+j →
    (keptAt t s P').getD j 0 =
      N76PhysicalBridge.lowDigit (prefixEdge t s P P') i+
      N76PhysicalBridge.highDigit (prefixEdge t s P P') (i-growth t)

private theorem raw_rule_period456 (t s : Nat) (P P' : List Nat) :
    RawRule (t+456) s P P' ↔ RawRule t s P P' := by
  have hg : growth (t+456)=growth t := by unfold growth; omega
  simp only [RawRule,prefixEdge_period456,keptAt_period456,trims_period456,hg]

/-- Time reduction keeps these two actual words fixed; only background fields move. -/
private theorem raw_rule : ∀ (t s : Nat) (P P' : List Nat),
    Accept (leftFrameAt t s)
      (P++N228SpatialFourBulk.word t s)
      (P'++N228SpatialFourBulk.word (t+1) s) → RawRule t s P P' := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro s P P' h
    by_cases ht : t<456
    · intro i j hi hj hg ha
      exact LeftOnly.left_column_rule t s ht P [] P'
        (by intro x hx; simp only [List.not_mem_nil] at hx)
        h (outer_length (t+1)) i j hi hj hg ha
    · have he : t-456+456=t := by omega
      have hprev := (accept_period456 (t-456) s P P').mp
        (by simpa only [he] using h)
      have hr := (raw_rule_period456 (t-456) s P P').mpr
        (ih (t-456) (by omega) s P P' hprev)
      simpa only [he] using hr

private theorem source_bounded (P : Nat → List Nat) (s T t : Nat)
    (h : Chain P s T) (ht : t<T) : bounded (directSeam P s t) := by
  exact (LeftOnly.prefix_data_of_left t s (P t) [] (P (t+1))
    (by intro x hx; simp only [List.not_mem_nil] at hx) (h t ht)).1

private theorem junction_bounded (P : Nat → List Nat) (s T t : Nat)
    (h : Chain P s T) (ht : t<T) : bounded (edges P s t).J := by
  exact LeftOnly.junction_bounded_all_time _ (source_bounded P s T t h ht) t

/-- The target read ends before the unknown right suffix of its actual source row. -/
theorem keptAt_coeff (P : Nat → List Nat) (s t j : Nat)
    (hj : j<(keptAt t s (P (t+1))).length) :
    coeff (edges P s (t+1)) j=(keptAt t s (P (t+1))).getD j 0 := by
  change (((pieces (t+1)).left++directSeam P s (t+1))++
    (pieces (t+1)).right).getD j 0=_
  have hs : ((pieces (t+1)).left++directSeam P s (t+1))++
      (pieces (t+1)).right =
      keptAt t s (P (t+1))++
        (N228SpatialFourBulk.word (t+1) s++(pieces (t+1)).right) := by
    simp only [directSeam,sourceAt,keptAt,List.append_nil,List.append_assoc]
  rw [hs]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]

/-- Complete finite LEFT acceptance supplies the direct-time physical contract.
No bounds or further acceptance are requested from the final target row. -/
theorem column_laws (P : Nat → List Nat) (s T M : Nat)
    (h : Chain P s T) (hM : M≤(P 0).length) :
    Fields.Laws (edges P s) M T := by
  have hlen := chain_width P s T h
  have hw : ∀ t, t<T → M≤(edges P s t).J.length := by
    intro t ht
    change M≤((pieces t).left++directSeam P s t++(pieces t).right).length
    simp only [directSeam,sourceAt,List.length_append]
    have he := hlen t (by omega)
    omega
  have hJ : ∀ t, t<T → bounded (edges P s t).J :=
    fun t ht => junction_bounded P s T t h ht
  have hb : ∀ t, t<T → MWHyp 10 (pieces t).B (pieces t).U
      (junction (pieces t) (directSeam P s t)) (pieces t).V (pieces t).C := by
    intro t ht
    exact actual_background t _ (hJ t ht)
  refine ⟨hw,?_,?_,?_,?_⟩
  · intro t ht i
    unfold coeff
    by_cases hi : i<(edges P s t).J.length
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
        Option.getD_some] using hJ t ht _ (List.getElem_mem hi)
    · simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : (edges P s t).J.length≤i),
        Option.getD_none]
      omega
  · intro t ht i
    exact norm_carry_le_one 10 (by decide) _ _
      (fun v hv => hJ t ht v (List.mem_of_mem_take hv)) (hb t ht).cU_le
  · intro t ht i
    exact norm_carry_le_one 10 (by decide) _ _
      (fun v hv => hJ t ht v (List.mem_of_mem_drop (List.mem_reverse.mp hv)))
      (hb t ht).cVb_le
  · intro t ht c hc ho hn
    have hi : c-origin t<(edges P s t).J.length := by
      have hh := hw t ht
      omega
    have hj : c-origin (t+1)<(keptAt t s (P (t+1))).length := by
      have hh := hlen (t+1) (by omega)
      simp only [keptAt,List.length_append] at *
      omega
    have hg := growth_bound t
    have ha := origin_step t
    have he := raw_rule t s (P t) (P (t+1)) (h t ht)
      (c-origin t) (c-origin (t+1)) hi hj (by omega) (by omega)
    rw [← keptAt_coeff P s t (c-origin (t+1)) hj] at he
    change coeff (edges P s (t+1)) (c-origin (t+1)) =
      N76PhysicalBridge.lowDigit (edges P s t) (c-origin t)+
      N76PhysicalBridge.highDigit (edges P s t) (c-origin t-growth t) at he
    have h2 : c-origin t-growth t=c-growth t-origin t := by omega
    have h3 : c-growth t-origin t+1=c-growth t+1-origin t := by omega
    simpa only [N76PhysicalBridge.lowDigit,N76PhysicalBridge.highDigit,h2,h3] using he

theorem chain_shift (P : Nat → List Nat) (s T : Nat) (h : Chain P s T) :
    Chain (shiftLeft P s) (s+1) T := by
  intro t ht
  exact left_cap_shift t s (P t) (P (t+1)) (h t ht)

theorem chain_extend (P : Nat → List Nat) (s T n : Nat) (h : Chain P s T) :
    Chain (extendLeft P s n) (s+n) T := by
  induction n with
  | zero => simpa only [extendLeft,Nat.add_zero] using h
  | succ n ih =>
    simpa only [extendLeft,Nat.add_assoc] using
      chain_shift (extendLeft P s n) (s+n) T ih

theorem pumped_laws (P : Nat → List Nat) (s T n : Nat) (h : Chain P s T) :
    Fields.Laws (edges (extendLeft P s n) (s+n)) n T := by
  apply column_laws (extendLeft P s n) (s+n) T n (chain_extend P s T n h)
  rw [extendLeft_length]
  omega

/-- This is a pointwise constant-row embedding, not temporal periodicity of P. -/
private theorem extended_at_constant (P : Nat → List Nat) (s n t : Nat) :
    extendLeft (fun _ => P t) s n (t%228)=extendLeft P s n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [extendLeft,shiftLeft,ih,cell_mod228]

private theorem extended_source_constant (P : Nat → List Nat) (s n t : Nat) :
    directSeam (extendLeft P s n) (s+n) t =
      PeriodicCapGluing.SpatialFour.seam
        (extendLeft (fun _ => P t) s n) (fun _ => []) (s+n) (t%228) := by
  simp only [directSeam,sourceAt,PeriodicCapGluing.SpatialFour.seam,
    Nat.mod_mod,word_mod228,extended_at_constant P s n t]

/-- Reuse the checked strip read with exactly the same source at this one time. -/
theorem pumped_read (P : Nat → List Nat) (s n L t c : Nat)
    (hL : (P t).length=L)
    (hl : displacement t+L≤c) (hr : c<displacement t+L+n) :
    Fields.column (edges (extendLeft P s n) (s+n)) t c=
      reference (s+3*L) t c := by
  change (((pieces t).left++directSeam (extendLeft P s n) (s+n) t)++
    (pieces t).right).getD (c-origin t) 0=_
  rw [extended_source_constant]
  exact SpatialFourRigidity.pumped_read (fun _ => P t) (fun _ => [])
    s n L t c hL hl hr

/-- The established outer-prefix read is independent of every seam word. -/
theorem outer_thirteen (P : Nat → List Nat) (s m : Nat) :
    Fields.column (edges P s) (456*m+32) (60*m+3)=13 := by
  exact ConeCore.outer_thirteen (fun _ => directSeam P s (456*m+32)) m

#print axioms step_width
#print axioms chain_width
#print axioms column_laws
#print axioms chain_extend
#print axioms pumped_laws
#print axioms pumped_read
#print axioms outer_thirteen
end SpatialFourRigidity.PeriodFree.Left

```

### `P196.SpatialFourRigidity.PeriodFree.Physical`

Source SHA256: `bcfd9e8c2946c2ccf3c074b00f5e1aed730765a814c9da14e943fa8030f27324`.
Object SHA256: `6c97f0d3c828b61ed17ac47c8a4ab8030aec869bd674a51cdf849cbbce500430`.
Standalone target receipt SHA256: `427b7694bb7f9211f60029a0efba0cb3caf4db30174bf00123bdab79163da2fe`.

```lean
import P196.SpatialFourRigidity.PhysicalCore
import P196.SpatialFourRigidity.PeriodFree.Fields

/-! Finite direct-time consumer of the already checked seven-state certificate.
The moving-frame edges are arbitrary. Every source bound and transition is
used strictly before T; the last row in the eight-time window is only read.
Public wave arithmetic and the finite rank certificates are reused unchanged. -/
namespace SpatialFourRigidity.PeriodFree.Physical
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PhysicalCore (phase wave_reset phase_next phase_parity)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem column_bound {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) : Fields.column E t c≤18 :=
  h.coefficient_bound t htime (c-origin t)
theorem inlet_bound {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) : Fields.inlet E t c≤1 :=
  h.low_bound t htime (c-origin t)
theorem high_bound {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) : Fields.high E t c≤1 :=
  h.high_bound t htime (c-origin t)

theorem inlet_step {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (t c : Nat) (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.inlet E t (c+1)=(Fields.column E t c+Fields.inlet E t c)/10 := by
  have hj : c-origin t<(E t).J.length := by
    have hw := h.width t htime
    omega
  have he := lowCarry_step (E t) (c-origin t) hj
  have hi : c+1-origin t=c-origin t+1 := by omega
  simpa only [Fields.inlet,Fields.column,hi] using he

theorem high_step {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (t c : Nat) (htime : t<T) (hc : c<M) (ho : origin t≤c) :
    Fields.high E t c=(Fields.column E t c+Fields.high E t (c+1))/10 := by
  have hj : c-origin t<(E t).J.length := by
    have hw := h.width t htime
    omega
  have he := highCarry_step (E t) (c-origin t) hj
  have hi : c+1-origin t=c-origin t+1 := by omega
  simpa only [Fields.high,Fields.column,hi] using he

theorem column_step {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat) (htime : t<T) (hc : c<M)
    (ho : origin t+1≤c) (hn : origin (t+1)≤c) :
    Fields.column E (t+1) c =
      (Fields.column E t c+Fields.inlet E t c)%10+
      (Fields.column E t (c-growth t)+Fields.high E t (c-growth t+1))%10 := by
  simpa only [Fields.column,Fields.inlet,Fields.high] using h.transition t htime c hc ho hn

def actualState (E : Nat → MWEdge) (t c : Nat) : State :=
  ⟨Fields.column E t (c-1),Fields.column E t c,Fields.inlet E t (c-1)⟩

private theorem reference_here (r t c : Nat) :
    wave (phase r t c).val=reference r t c := by
  apply wave_congr
  dsimp only [phase,reference]
  omega

private theorem reference_next (r t c : Nat) :
    wave ((phase r t c).val+1)=reference r (t+1) c := by
  apply wave_congr
  dsimp only [phase,reference]
  omega

private theorem reference_right (r t c : Nat) :
    wave ((phase r t c).val+2)=reference r t (c+1) := by
  apply wave_congr
  dsimp only [phase,reference]
  omega

private theorem ports {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T) (r t c : Nat)
    (htime : t<T) (hc : c+2<M) (ho : origin t+2≤c)
    (hq : Fields.column E t (c+1)=reference r t (c+1))
    (hr : Fields.column E t (c+2)=reference r t (c+2)) :
    Fields.inlet E t c=(Fields.column E t (c-1)+Fields.inlet E t (c-1))/10 ∧
    Fields.inlet E t (c+1)=(Fields.column E t c+
      (Fields.column E t (c-1)+Fields.inlet E t (c-1))/10)/10 ∧
    Fields.high E t (c+1)=wave (phase r t (c+1)).val/10 ∧
    Fields.high E t c=(Fields.column E t c+wave (phase r t (c+1)).val/10)/10 ∧
    Fields.high E t (c+2)=wave ((phase r t (c+1)).val+2)/10 := by
  have hc0 : c-1+1=c := by omega
  have hl0 := inlet_step E h t (c-1) htime (by omega) (by omega)
  rw [hc0] at hl0
  have hl1 := inlet_step E h t c htime (by omega) (by omega)
  rw [hl0] at hl1
  have hh0 := high_step E h t (c+1) htime (by omega) (by omega)
  rw [hq,← reference_here] at hh0
  rw [wave_reset _ _ (high_bound E h t (c+1+1) htime)] at hh0
  have hh1 := high_step E h t c htime (by omega) (by omega)
  rw [hh0] at hh1
  have hh2 := high_step E h t (c+2) htime hc (by omega)
  rw [hr,show reference r t (c+2)=wave ((phase r t (c+1)).val+2) from
    (by simpa only [Nat.add_assoc] using (reference_right r t (c+1)).symm)] at hh2
  rw [wave_reset _ _ (high_bound E h t (c+2+1) htime)] at hh2
  exact ⟨hl0,hl1,hh0,hh1,hh2⟩

/-- The graph's source equation is read from the actual next value of the
known right column. Both high carries are forced by the real nonneutral
bulk coefficients, rather than supplied independently. -/
theorem actual_valid {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T) (r t c : Nat)
    (htime : t<T) (hc : c+2<M)
    (ho : origin t+2≤c) (hn : origin (t+1)+2≤c)
    (hq : Fields.column E t (c+1)=reference r t (c+1))
    (hr : Fields.column E t (c+2)=reference r t (c+2))
    (hq' : Fields.column E (t+1) (c+1)=reference r (t+1) (c+1)) :
    Valid (phase r t (c+1)) (actualState E t c) := by
  obtain ⟨hl0,hl1,hh0,hh1,hh2⟩ := ports E h r t c htime hc ho hq hr
  refine ⟨column_bound E h t (c-1) htime,column_bound E h t c htime,inlet_bound E h t (c-1) htime,?_⟩
  have he := column_step E h t (c+1) htime (by omega) (by omega) (by omega)
  rw [hq',← reference_next] at he
  rw [hq,← reference_here,hl1] at he
  have hp := phase_parity r t (c+1)
  by_cases hparity : t%2=0
  · have hg : growth t=1 := by unfold growth; omega
    have heven : (phase r t (c+1)).val%2=0 := by omega
    rw [hg,show c+1-1=c by omega,hh0] at he
    simpa only [actualState,highX,heven,ite_true] using he.symm
  · have hg : growth t=0 := by unfold growth; omega
    have hodd : ¬(phase r t (c+1)).val%2=0 := by omega
    rw [hg,Nat.sub_zero,show c+1+1=c+2 by omega,hh2,hq,← reference_here] at he
    simpa only [actualState,hodd,ite_false] using he.symm

/-- The two unknown columns evolve coherently. The only relaxed value is
the actual high digit of the next earlier column, which lies in0..9. -/
theorem actual_edge {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T) (r t c : Nat)
    (htime : t<T) (hc : c+2<M)
    (ho : origin t+2≤c) (hn : origin (t+1)+2≤c)
    (hq : Fields.column E t (c+1)=reference r t (c+1))
    (hr : Fields.column E t (c+2)=reference r t (c+2))
    (hv : Valid (phase r t (c+1)) (actualState E t c))
    (hv' : Valid (phase r (t+1) (c+1)) (actualState E (t+1) c)) :
    Edge (phase r t (c+1)) (actualState E t c) (actualState E (t+1) c) := by
  refine ⟨hv,by simpa only [phase_next] using hv',?_⟩
  obtain ⟨hl0,hl1,hh0,hh1,hh2⟩ := ports E h r t c htime hc ho hq hr
  let d := (Fields.column E t (c-2)+Fields.high E t (c-1))%10
  refine ⟨d,Nat.mod_lt _ (by decide),?_,?_⟩
  · have he := column_step E h t c htime (by omega) (by omega) (by omega)
    rw [hl0] at he
    have hp := phase_parity r t (c+1)
    by_cases hparity : t%2=0
    · have hg : growth t=1 := by unfold growth; omega
      have hpar : (phase r t (c+1)).val%2=0 := by omega
      rw [hg,show c-1+1=c by omega,hh1] at he
      simpa only [actualState,nextX,lowX,highZ,hpar,ite_true] using he
    · have hg : growth t=0 := by unfold growth; omega
      have hpar : ¬(phase r t (c+1)).val%2=0 := by omega
      rw [hg,Nat.sub_zero,hh0] at he
      simpa only [actualState,nextX,lowX,highX,hpar,ite_false] using he
  · have he := column_step E h t (c-1) htime (by omega) (by omega) (by omega)
    have hp := phase_parity r t (c+1)
    by_cases hparity : t%2=0
    · have hg : growth t=1 := by unfold growth; omega
      have hpar : (phase r t (c+1)).val%2=0 := by omega
      rw [hg,show c-1-1=c-2 by omega,show c-2+1=c-1 by omega] at he
      simpa only [actualState,nextZ,lowZ,hpar,ite_true,d] using he
    · have hg : growth t=0 := by unfold growth; omega
      have hpar : ¬(phase r t (c+1)).val%2=0 := by omega
      rw [hg,Nat.sub_zero,show c-1+1=c by omega,hh1] at he
      simpa only [actualState,nextZ,lowZ,highZ,hpar,ite_false] using he

/-- Finite phase-tracked backward propagation on arbitrary actual edge data.
Only the seven source times are bounded; the eighth time is a target read.
The known interval has eight times and the conclusion is three steps in. -/
theorem physical_predecessor {M T : Nat} (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (r t c : Nat) (hT : t+7≤T) (hc : c+2<M)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+2≤c)
    (hb : ∀ u, t≤u → u≤t+7 →
      Fields.column E u (c+1)=reference r u (c+1) ∧
      Fields.column E u (c+2)=reference r u (c+2)) :
    Fields.column E (t+3) c=reference r (t+3) c := by
  let P := fun i => phase r (t+i) (c+1)
  let S := fun i => actualState E (t+i) c
  have hv : ∀ i, i≤6 → Valid (P i) (S i) := by
    intro i hi
    have h0 := hb (t+i) (by omega) (by omega)
    have h1 := hb (t+i+1) (by omega) (by omega)
    exact actual_valid E h r (t+i) c (by omega) hc
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega))
      h0.1 h0.2 h1.1
  have he : ∀ i, i<6 → Edge (P i) (S i) (S (i+1)) := by
    intro i hi
    have h0 := hb (t+i) (by omega) (by omega)
    have hstep := actual_edge E h r (t+i) c (by omega) hc
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega))
      h0.1 h0.2 (hv i (by omega)) (by
        simpa only [P,S,Nat.add_assoc] using hv (i+1) (by omega))
    simpa only [P,S,Nat.add_assoc] using hstep
  have hf := center_forced P S
    (by intro i hi; simpa only [P,Nat.add_assoc] using phase_next r (t+i) (c+1))
    hv he
  change Fields.column E (t+3) c=wave ((phase r (t+3) (c+1)).val+6) at hf
  rw [hf]
  apply wave_congr
  dsimp only [phase,reference]
  omega

#print axioms column_step
#print axioms actual_valid
#print axioms actual_edge
#print axioms physical_predecessor
end SpatialFourRigidity.PeriodFree.Physical
```

### `P196.SpatialFourRigidity.PeriodFree.Main`

Source SHA256: `97de5282fd278baf24c8e153fe0e21c24b2eb65f9da7b8c68b4654d24dd77cfd`.
Object SHA256: `6bcfce1395dcaef843aeaa7f0b3f67d846aef5e87371d0a4a007f20183f18965`.
Standalone target receipt SHA256: `fb12cdeb231bf7799730caf4ee457089800cfdb396a418505753346009ac9552`.

```lean
import P196.SpatialFourRigidity.PeriodFree.Left
import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.SpatialFourRigidity.PeriodFree.Cone

/-! Finite actual LEFT-chain obstruction for the established spatial-four bulk.
The chain has independent adjacent cap rows and no return premise. Its width
is derived from accepted edges. No further edge is needed from the final row.
This assembly is a draft until strict compilation and official replay pass. -/
namespace SpatialFourRigidity.PeriodFree.Main
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialFourBulk PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The actual complete LEFT predicate cannot persist this long, at any cut
or initial width. The final target row is independent of the initial row. -/
theorem no_left_chain (P : Nat → List Nat) (s : Nat)
    (h : Left.Chain P s (1064*(P 0).length+1136)) : False := by
  let L := (P 0).length
  let m := L+1
  let n := 212*m+20
  have horizon : 1064*(P 0).length+1136=1064*m+72 := by
    dsimp [m,L]
    omega
  rw [horizon] at h
  let E := Left.edges (extendLeft P s n) (s+n)
  have hphysical : Fields.Laws E n (1064*m+72) :=
    Left.pumped_laws P s (1064*m+72) n h
  have hpred : Cone.PredecessorRule (Fields.column E) n (s+3*L) (1064*m+72) := by
    intro t c hT hc ho hb
    exact Physical.physical_predecessor E hphysical (s+3*L) t c hT hc ho hb
  refine Cone.no_long_spatial_four (Fields.column E) n (s+3*L) m hpred
    (by dsimp [n]; omega) ?_ ?_
  · intro t ht
    have hlen : (P t).length=L :=
      Left.chain_width P s (1064*m+72) h t ht
    have hd : displacement t≤140*m+9 := by unfold displacement; omega
    constructor
    · apply Left.pumped_read P s n L t (212*m+13) hlen
      · dsimp [m] at *; omega
      · dsimp [n]; omega
    · apply Left.pumped_read P s n L t (212*m+14) hlen
      · dsimp [m] at *; omega
      · dsimp [n]; omega
  · exact Left.outer_thirteen (extendLeft P s n) (s+n) m

/-- An infinite direct-time LEFT trajectory would contain the forbidden
finite prefix; no periodicity of the cap rows is assumed. -/
theorem no_infinite_left_chain (P : Nat → List Nat) (s : Nat)
    (h : ∀ t, Accept (leftFrameAt t s)
      (P t++N228SpatialFourBulk.word t s)
      (P (t+1)++N228SpatialFourBulk.word (t+1) s)) : False := by
  exact no_left_chain P s (fun t _ => h t)

#print axioms no_left_chain
#print axioms no_infinite_left_chain
end SpatialFourRigidity.PeriodFree.Main
```

### `P196.SpatialFourRigidity.PeriodFree.Returns`

Source SHA256: `cbb8490c5f15d1aebf0a1494f869546ff8b283d0c0ef943572244695f31c5bf6`.
Object SHA256: `77165a441ab2b81406b67a4dc9627880ff80e44cf872ef41995f73104e2d1fc7`.
Standalone target receipt SHA256: `e20e92e0f45d2380db115c005e95853c3e5f93ee190fa9b08669c41907f04099`.

```lean
import P196.SpatialFourRigidity.PeriodFree.Main

/-! Clock-compatible returning LEFT caps are a special case of a direct
infinite LEFT chain. Only the frame and bulk clocks are reduced modulo76;
the N cap rows remain independent, including the genuine last-to-first edge.
This source remains a draft until its imported assembly and this leaf pass
strict compilation and official replay. -/
namespace SpatialFourRigidity.PeriodFree.Returns
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialFourBulk PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every actual LEFT edge is retained. The cap target wraps moduloN, while
the target bulk is evaluated at the actual next time t+1. -/
def ReturningLeftCaps (N : Nat) (P : Nat → List Nat) (s : Nat) : Prop :=
  ∀ t, t<N → Accept (leftFrameAt t s)
    (P t++N228SpatialFourBulk.word t s)
    (P ((t+1)%N)++N228SpatialFourBulk.word (t+1) s)

private theorem leftFrame_mod (N t s : Nat) (h76 : 76∣N) :
    leftFrameAt (t%N) s=leftFrameAt t s := by
  have h0 : (t%N)%76=t%76 := Nat.mod_mod_of_dvd t h76
  have h1 : (t%N+1)%76=(t+1)%76 := by
    simp only [Nat.add_mod,Nat.mod_mod,h0]
  simp only [leftFrameAt,N228SpatialFourBulk.lowDigit,N228SpatialFourBulk.highDigit,
    N228SpatialFourBulk.lowIn,N228SpatialFourBulk.highIn,cell,h0,h1]

private theorem word_mod (N t s : Nat) (h76 : 76∣N) :
    N228SpatialFourBulk.word (t%N) s=N228SpatialFourBulk.word t s := by
  have h0 : (t%N)%76=t%76 := Nat.mod_mod_of_dvd t h76
  simp only [N228SpatialFourBulk.word,cell,h0]

private theorem word_next_mod (N t s : Nat) (h76 : 76∣N) :
    N228SpatialFourBulk.word (t%N+1) s=N228SpatialFourBulk.word (t+1) s := by
  have h0 : (t%N)%76=t%76 := Nat.mod_mod_of_dvd t h76
  have h1 : (t%N+1)%76=(t+1)%76 := by
    simp only [Nat.add_mod,Nat.mod_mod,h0]
  simp only [N228SpatialFourBulk.word,cell,h1]

/-- Extend the N independently accepted rows using only compatible clocks.
The original closing cap edge is used whenever t%N=N-1. -/
theorem returning_left_all_time (N : Nat) (P : Nat → List Nat) (s : Nat)
    (hN : 0<N) (h76 : 76∣N) (h : ReturningLeftCaps N P s) (t : Nat) :
    Accept (leftFrameAt t s)
      (P (t%N)++N228SpatialFourBulk.word t s)
      (P ((t+1)%N)++N228SpatialFourBulk.word (t+1) s) := by
  have he := h (t%N) (Nat.mod_lt t hN)
  have hn : (t%N+1)%N=(t+1)%N := by
    simp only [Nat.add_mod,Nat.mod_mod]
  simpa only [leftFrame_mod N t s h76,word_mod N t s h76,
    word_next_mod N t s h76,hn] using he

/-- No complete spatial-four LEFT return at any positive multiple of76.
No separate periodicity assumption is placed on the cap-row function P. -/
theorem no_returning_left_cap (N : Nat) (P : Nat → List Nat) (s : Nat)
    (hN : 0<N) (h76 : 76∣N) (h : ReturningLeftCaps N P s) : False := by
  apply Main.no_infinite_left_chain (fun t => P (t%N)) s
  intro t
  exact returning_left_all_time N P s hN h76 h t

#print axioms ReturningLeftCaps
#print axioms returning_left_all_time
#print axioms no_returning_left_cap
end SpatialFourRigidity.PeriodFree.Returns
```

