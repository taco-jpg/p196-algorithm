import P196.SpatialFourRigidity.LeftPrefix
import P196.PeriodicCapGluing.First228
import P196.SpatialFourRigidity.ColumnLaws

/-! Source-only all-time local interface for an independently returning LEFT
cap. The absent RIGHT cap is replaced only by an empty bounded source tail;
no accepted right successor or complete First228 assertion is introduced. -/
namespace SpatialFourRigidity.LeftOnly
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialFourBulk PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def leftSeam (P : Nat → List Nat) (s : Nat) : Nat → List Nat :=
  PeriodicCapGluing.SpatialFour.seam P (fun _ => []) s

def retainedTarget (P : Nat → List Nat) (s t : Nat) : List Nat :=
  (pieces (t+1)).left++(P ((t+1)%228)++word (t+1) s)

theorem leftFrame_mod228 (t s : Nat) : leftFrameAt (t%228) s=leftFrameAt t s := by
  have h0 : (t%228)%76=t%76 := by omega
  have h1 : (t%228+1)%76=(t+1)%76 := by omega
  simp only [leftFrameAt,N228SpatialFourBulk.lowDigit,N228SpatialFourBulk.highDigit,
    N228SpatialFourBulk.lowIn,N228SpatialFourBulk.highIn,cell,h0,h1]

theorem word_next_mod228 (t s : Nat) : word (t%228+1) s=word (t+1) s := by
  have h1 : (t%228+1)%76=(t+1)%76 := by omega
  simp only [N228SpatialFourBulk.word,cell,h1]

/-- Modulo reduction extends the explicitly checked 228 edges, including
227 to0. No equality between the three separate 76-row laps is assumed. -/
theorem left_edge_all_time (P : Nat → List Nat) (s : Nat) (h : LeftCaps228 P s)
    (t : Nat) : Accept (leftFrameAt t s) (P (t%228)++word t s)
      (P ((t+1)%228)++word (t+1) s) := by
  have he := h (t%228) (Nat.mod_lt _ (by decide))
  have hn : (t%228+1)%228=(t+1)%228 := by omega
  simpa only [leftFrame_mod228,word_mod228,word_next_mod228,hn] using he

theorem leftSeam_source (P : Nat → List Nat) (s t : Nat) :
    leftSeam P s (t%228)=(P (t%228)++word t s)++(word t s++[]) := by
  simp only [leftSeam,PeriodicCapGluing.SpatialFour.seam,Nat.mod_mod,word_mod228]

theorem leftSeam_bounded (P : Nat → List Nat) (s : Nat) (h : LeftCaps228 P s)
    (t : Nat) : bounded (leftSeam P s (t%228)) := by
  rw [leftSeam_source]
  exact (prefix_data_of_left t s (P (t%228)) [] (P ((t+1)%228))
    (by intro x hx; simp only [List.not_mem_nil] at hx)
    (left_edge_all_time P s h t)).1

theorem junction_bounded_all_time (Q : List Nat) (hQ : bounded Q) :
    ∀ t, bounded (junction (pieces t) Q) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t<456
    · exact junction_bounded t ht Q hQ
    · have he := pieces_period456 (t-456)
      rw [show t-456+456=t by omega] at he
      rw [he]
      exact ih (t-456) (by omega)

theorem left_junction_bounded (P : Nat → List Nat) (s : Nat) (h : LeftCaps228 P s)
    (t : Nat) : bounded (edge228 (leftSeam P s) t).J := by
  exact junction_bounded_all_time _ (leftSeam_bounded P s h t) t

theorem retainedTarget_period456 (P : Nat → List Nat) (s t : Nat) :
    retainedTarget P s (t+456)=retainedTarget P s t := by
  have hn : t+456+1=(t+1)+456 := by omega
  have hm : (t+456+1)%228=(t+1)%228 := by omega
  have hw : word (t+456+1) s=word (t+1) s := by
    have h76 : (t+456+1)%76=(t+1)%76 := by omega
    simp only [N228SpatialFourBulk.word,cell,h76]
  have hp : (pieces (t+456+1)).left=(pieces (t+1)).left := by
    rw [hn,pieces_period456]
  simp only [retainedTarget,hp,hm,hw]

/-- An index-level interface before converting to fixed physical columns. -/
def RawColumnRule (P : Nat → List Nat) (s t : Nat) : Prop :=
  ∀ i j, i<(edge228 (leftSeam P s) t).J.length →
    j<(retainedTarget P s t).length → growth t≤i →
    20+i=20*(trims t).pJL+j →
    (retainedTarget P s t).getD j 0 =
      N76PhysicalBridge.lowDigit (edge228 (leftSeam P s) t) i +
      N76PhysicalBridge.highDigit (edge228 (leftSeam P s) t) (i-growth t)

theorem raw_column_rule_first456 (P : Nat → List Nat) (s : Nat)
    (h : LeftCaps228 P s) (t : Nat) (ht : t<456) : RawColumnRule P s t := by
  intro i j hi hj hg halign
  have he := left_column_rule t s ht (P (t%228)) [] (P ((t+1)%228))
    (by intro x hx; simp only [List.not_mem_nil] at hx)
    (left_edge_all_time P s h t) (outer_length (t+1)) i j
    (by simpa only [edge228,localEdge,makeEdge,leftSeam_source] using hi)
    hj hg halign
  simpa only [retainedTarget,edge228,localEdge,makeEdge,leftSeam_source,
    N76PhysicalBridge.lowDigit,N76PhysicalBridge.highDigit,coeff,lowCarry,highCarry]
    using he

theorem raw_column_rule_period456 (P : Nat → List Nat) (s t : Nat) :
    RawColumnRule P s (t+456) ↔ RawColumnRule P s t := by
  have hg : growth (t+456)=growth t := by unfold growth; omega
  simp only [RawColumnRule,edge_period456,retainedTarget_period456,trims_period456,hg]

theorem left_raw_column_rule (P : Nat → List Nat) (s : Nat)
    (h : LeftCaps228 P s) : ∀ t, RawColumnRule P s t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t<456
    · exact raw_column_rule_first456 P s h t ht
    · have he := raw_column_rule_period456 P s (t-456)
      rw [show t-456+456=t by omega] at he
      exact he.mpr (ih (t-456) (by omega))

theorem retainedTarget_coeff (P : Nat → List Nat) (s t j : Nat)
    (hj : j<(retainedTarget P s t).length) :
    coeff (edge228 (leftSeam P s) (t+1)) j=(retainedTarget P s t).getD j 0 := by
  change (((pieces (t+1)).left++leftSeam P s ((t+1)%228))++
    (pieces (t+1)).right).getD j 0=_
  rw [leftSeam_source]
  have hs : ((pieces (t+1)).left++
      ((P ((t+1)%228)++word (t+1) s)++(word (t+1) s++[])))++
      (pieces (t+1)).right =
      retainedTarget P s t++(word (t+1) s++(pieces (t+1)).right) := by
    simp only [retainedTarget,List.append_nil,List.append_assoc]
  rw [hs]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]

/-- Compatibility name for the separate generic physical interface. -/
abbrev ColumnLaws := SpatialFourRigidity.PhysicalCore.ColumnLaws

/-- An independent LEFT cap supplies every local physical law on any
uniformly available left width. Spatial extension can make that width large. -/
theorem left_column_laws (P : Nat → List Nat) (s M : Nat)
    (h : LeftCaps228 P s) (hM : ∀ t, M≤(P (t%228)).length) :
    ColumnLaws (leftSeam P s) M := by
  have hw : WidthAtLeast (leftSeam P s) M := by
    intro t
    rw [leftSeam_source]
    simp only [List.length_append]
    have hb := hM t
    omega
  have hJ : ∀ t, bounded (edge228 (leftSeam P s) t).J :=
    left_junction_bounded P s h
  have hb : ∀ t, MWHyp 10 (pieces t).B (pieces t).U
      (junction (pieces t) (leftSeam P s (t%228))) (pieces t).V (pieces t).C := by
    intro t
    exact actual_background t _ (hJ t)
  refine ⟨hw,?_,?_,?_,?_⟩
  · intro t i
    unfold coeff
    by_cases hi : i<(edge228 (leftSeam P s) t).J.length
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
        Option.getD_some] using hJ t _ (List.getElem_mem hi)
    · simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : (edge228 (leftSeam P s) t).J.length≤i),
        Option.getD_none]
      omega
  · intro t i
    exact norm_carry_le_one 10 (by decide) _ _
      (fun v hv => hJ t v (List.mem_of_mem_take hv)) (hb t).cU_le
  · intro t i
    exact norm_carry_le_one 10 (by decide) _ _
      (fun v hv => hJ t v (List.mem_of_mem_drop (List.mem_reverse.mp hv))) (hb t).cVb_le
  · intro t c hc ho hn
    have hi := physical_index (leftSeam P s) M t c hw hc
    have hj : c-origin (t+1)<(retainedTarget P s t).length := by
      have hm := hM (t+1)
      simp only [retainedTarget,List.length_append] at *
      omega
    have hg := growth_bound t
    have ha := origin_step t
    have he := left_raw_column_rule P s h t (c-origin t) (c-origin (t+1))
      hi hj (by omega) (by omega)
    rw [← retainedTarget_coeff P s t (c-origin (t+1)) hj] at he
    have h2 : c-origin t-growth t=c-growth t-origin t := by omega
    have h3 : c-growth t-origin t+1=c-growth t+1-origin t := by omega
    simpa only [N76PhysicalBridge.lowDigit,N76PhysicalBridge.highDigit,h2,h3] using he

#print axioms left_edge_all_time
#print axioms left_raw_column_rule
#print axioms left_column_laws
end SpatialFourRigidity.LeftOnly
