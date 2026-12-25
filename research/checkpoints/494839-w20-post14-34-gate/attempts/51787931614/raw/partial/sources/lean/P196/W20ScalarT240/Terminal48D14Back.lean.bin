import P196.W20ScalarT240.Terminal48D14BackFinite
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.JointPhysical

/-!
Same actual47/48 sixth-column alternatives for original48[7,12,5,10,14].
The fixed heads use the accepted exceptional-head theorem. No domain table
or pending forward law is imported. List/guard/carry adapters are credited
to C13Boundary, B14Back and accepted MovingNineTail/JointPhysical.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal48D14Back
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,h3,h2,h1] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+46) []).getD 0 0=9 ∧
      (rows.getD (b+47) []).getD 0 0=13 := by
  have h46 := caps_head_bulk_except45 width rows hc (b+46) (by omega) (by omega)
  have h47 := caps_head_bulk_except45 width rows hc (b+47) (by omega) (by omega)
  have hp : (leftRow (b+46)).getD (cut (b+46)%20) 0=9 ∧
      (leftRow (b+47)).getD (cut (b+47)%20) 0=13 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at h46 h47
  rw [hp.1] at h46
  rw [hp.2] at h47
  exact ⟨h46,h47⟩

/-- All original D14 alternatives under actual49 fifth5/7.
Width5 is excluded using row49's scalar, not row47's possible scalar16. -/
theorem caps_phase49_d_fourteen_sixth_branches
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,10,14])
    (h49 : (rows.getD (b+49) []).getD 4 0=5 ∨
      (rows.getD (b+49) []).getD 4 0=7) :
    let Q (s : Nat) := rows.getD (b+s) []
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    ((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=9 ∧ c 47 6=1 ∧
      (Q 48).getD 5 0=0 ∧ c 48 5=0) ∨
    ((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=14 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=9 ∧ c 48 5=1 ∧ c 48 6=1) ∨
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=10 ∧ c 47 6=1 ∧
      (Q 48).getD 5 0=2 ∧ c 48 5=0) ∨
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=15 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=11 ∧ c 48 5=1) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 48).take 5=[7,12,5,10,14] at h48
  change (Q 49).getD 4 0=5 ∨ (Q 49).getD 4 0=7 at h49
  have hw5 := caps_width_five width rows hc
  have hw6 : 6≤width := by
    by_cases h : 6≤width
    · exact h
    · have hw : width=5 := by omega
      have ht := caps_scalar_tail width rows hc (b+49) (by omega)
      rw [hw] at ht
      change (Q 49).getD 4 0=scalar (b+49) at ht
      have hs : scalar (b+49)=16 ∨ scalar (b+49)=10 ∨ scalar (b+49)=4 := by
        rcases hb with rfl | rfl | rfl <;> decide
      omega
  have hlen (s : Nat) (hs : s≤49) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  obtain ⟨_,hhead47⟩ := actual_heads width rows hc b hb
  change (Q 47).getD 0 0=13 at hhead47
  have p5 : (Q 47).take 5=[13,(Q 47).getD 1 0,(Q 47).getD 2 0,
      (Q 47).getD 3 0,(Q 47).getD 4 0] := by
    rw [five_prefix (Q 47) (by have := hlen 47 (by decide); omega),hhead47]
  have e47five := caps_window_partial_edge width rows hc b hb 47 (by decide)
    5 (by decide) hw5
  change partialEdgeB 47 ((Q 47).take 5) ((Q 48).take 5) (c 47 5)=true at e47five
  rw [p5,h48] at e47five
  have g47five := partial_bounds 47 _ _ _ e47five
  obtain ⟨ha,hz,hx,hy,hc47⟩ := phase47_d_fourteen_predecessor
    ((Q 47).getD 1 0) ((Q 47).getD 2 0) ((Q 47).getD 3 0)
    ((Q 47).getD 4 0) (c 47 5)
    (g47five.1 _ (by simp)) (g47five.1 _ (by simp))
    (g47five.1 _ (by simp)) (g47five.1 _ (by simp)) g47five.2 e47five
  have h47 : (Q 47).take 5=[13,5,12,14,16] := by
    rw [p5,ha,hz,hx,hy]
  have p47 : (Q 47).take 6=[13,5,12,14,16,(Q 47).getD 5 0] := by
    have hp := take_succ_getD (Q 47) 5 (by have := hlen 47 (by decide); omega)
    rw [hp,h47] <;> rfl
  have p48 : (Q 48).take 6=[7,12,5,10,14,(Q 48).getD 5 0] := by
    have hp := take_succ_getD (Q 48) 5 (by have := hlen 48 (by decide); omega)
    rw [hp,h48] <;> rfl
  have e47 := caps_window_partial_edge width rows hc b hb 47 (by decide)
    6 (by decide) hw6
  change partialEdgeB 47 ((Q 47).take 6) ((Q 48).take 6) (c 47 6)=true at e47
  rw [p47,p48] at e47
  have e48 := caps_window_partial_edge width rows hc b hb 48 (by decide)
    6 (by decide) hw6
  change partialEdgeB 48 ((Q 48).take 6) ((Q 49).take 5) (c 48 6)=true at e48
  rw [p48] at e48
  have g47 := partial_bounds 47 _ _ _ e47
  have g48 := partial_bounds 48 _ _ _ e48
  have hstep47 := high_carry_step (b+47) (Q 47) 5
    (by have := hlen 47 (by decide); omega)
  change c 47 5=((Q 47).getD 5 0+c 47 6)/10 at hstep47
  have hentry : ((Q 47).getD 5 0+c 47 6)/10=1 := by
    rw [hc47] at hstep47
    exact hstep47.symm
  have h49' : ((Q 49).take 5).getD 4 0=5 ∨
      ((Q 49).take 5).getD 4 0=7 := by
    simpa only [getD_take_lt (Q 49) 5 4 (by decide)] using h49
  have hbranches := phase47_48_d_fourteen_sixth_branches
    ((Q 47).getD 5 0) ((Q 48).getD 5 0) (c 47 6) (c 48 6)
    ((Q 49).take 5) (g47.1 _ (by simp)) (g48.1 _ (by simp)) g47.2 g48.2 hentry e47 e48 h49'
  have hstep48 := high_carry_step (b+48) (Q 48) 5
    (by have := hlen 48 (by decide); omega)
  change c 48 5=((Q 48).getD 5 0+c 48 6)/10 at hstep48
  rw [←hstep48] at hbranches
  simpa only [getD_take_lt (Q 49) 5 4 (by decide)] using hbranches

#print axioms caps_phase49_d_fourteen_sixth_branches
end W20ScalarT240.Terminal48D14Back
