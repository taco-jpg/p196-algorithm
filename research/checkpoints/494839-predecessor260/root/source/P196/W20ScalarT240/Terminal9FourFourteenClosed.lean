import P196.W20ScalarT240.Terminal9FourFourteenSmallActual
import P196.W20ScalarT240.Terminal17PairProfileActual

namespace W20ScalarT240.Terminal9FourFourteenClosed
open ExceptionalPrefix ColumnNormalization Terminal9FourFourteenSmall
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem extend_one (q : List Nat) (hl : 2≤q.length) (hh : q.take 1=[10]) :
    q.take 2=[10,q.getD 1 0] := by
  rcases q with _ | ⟨x,q⟩
  · simp at hl
  rcases q with _ | ⟨y,q⟩
  · simp at hl
  simp_all

theorem caps_phase17_selection_of_head
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 2≤width)
    (hhead : (rows.getD (base+17) []).take 1=[10]) :
    Selection ((rows.getD (base+17) []).getD 1 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 2) := by
  have len := (caps_head_data width rows hc (base+17) (by omega)).source_length
  have entry := extend_one (rows.getD (base+17) []) (by rw [len]; exact hw) hhead
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have kb : (rows.getD (base+17) []).getD 1 0≤18 :=
    ports.2.2.1 _ (List.mem_of_mem_take (by rw [entry]; simp))
  have profile := Terminal17PairProfile.caps_phase17_pair_profile
    width rows hc base hb hw _ kb entry
  rcases profile with h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩))

theorem caps_phase9_5121414_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=8 ∨ p=9 ∨ p=10)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,14,p]) : False := by
  have hw2 : 2≤width := by omega
  have hw3 : 3≤width := by omega
  have entry2 : (rows.getD (base+9) []).take 2=[5,12] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have entry3 : (rows.getD (base+9) []).take 3=[5,12,14] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  obtain ⟨t,a,b,r,n,_tb,_ab,_bb,_aa,_ba,q9,_q10,q11,profile,_c9,_c11⟩ :=
    Terminal9TwelveThirdProfile.caps_phase9_512_third_profile width rows hc base hb hw3 entry2
  have t14 : t=14 := congrArg (fun q : List Nat => q.getD 2 0) (q9.symm.trans entry3)
  have n6 : n=6 := by
    rcases profile with low | middle | high <;> omega
  have q11six : (rows.getD (base+11) []).take 3=[1,7,6] := by
    simpa only [n6] using q11
  obtain ⟨_n6,_c11,_c13,_c15,_q12,_q13,_q14,_q15,_q16,q17⟩ :=
    Terminal11SevenFuture.caps_phase11_17_third_six width rows hc base hb hw3
      6 (by decide) q11six
  exact caps_phase9_5121414_small_excluded_of_selection width rows hc base hb hw p hp hentry
    (caps_phase17_selection_of_head width rows hc base hb hw2 q17)

#print axioms caps_phase17_selection_of_head
#print axioms caps_phase9_5121414_small_fifth_excluded
end W20ScalarT240.Terminal9FourFourteenClosed
