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

