import P196.W20ScalarT240.Terminal48B14BackFinite
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.JointPhysical

/-!
Earlier actual47/46 information for original48[7,12,5,1,14].
The fixed heads use the accepted exceptional-head theorem. No domain table
or pending forward law is imported. List/guard/carry adapters are credited
to C13Boundary and accepted MovingNineTail/JointPhysical.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal48B14Back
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

/-- The SAME original47 and46 rows are restricted, including the actual
depth-five inlet at47 and the next sixth coefficient bound12. -/
theorem caps_phase48_b_fourteen_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    let Q (s : Nat) := rows.getD (b+s) []
    6≤width ∧ (Q 47).take 5=[13,5,12,10,6] ∧
      highCarry (b+47) (Q 47) 5=1 ∧
      (Q 46).getD 1 0=15 ∧
      ((Q 46).getD 2 0=6 ∨ (Q 46).getD 2 0=15) ∧
      ((Q 46).getD 3 0=4 ∨ (Q 46).getD 3 0=13) ∧
      ((Q 46).getD 4 0=2 ∨ (Q 46).getD 4 0=11) ∧
      (Q 47).getD 5 0≤12 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw5 := caps_width_five width rows hc
  have hlen (s : Nat) (hs : s≤48) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p5 (s : Nat) (hs : s≤48) :
      (Q s).take 5=[(Q s).getD 0 0,(Q s).getD 1 0,
        (Q s).getD 2 0,(Q s).getD 3 0,(Q s).getD 4 0] :=
    five_prefix (Q s) (by have := hlen s hs; omega)
  obtain ⟨hhead46,hhead47⟩ := actual_heads width rows hc b hb
  change (Q 46).getD 0 0=9 at hhead46
  change (Q 47).getD 0 0=13 at hhead47
  change (Q 48).take 5=[7,12,5,1,14] at h48
  have e47 := caps_window_partial_edge width rows hc b hb 47 (by decide)
    5 (by decide) hw5
  change partialEdgeB 47 ((Q 47).take 5) ((Q 48).take 5) (c 47 5)=true at e47
  rw [p5 47 (by decide),hhead47,h48] at e47
  have g47 := partial_bounds 47 _ _ _ e47
  obtain ⟨ha47,hz47,hx47,hy47,hc47⟩ := phase47_b_fourteen_predecessor
    ((Q 47).getD 1 0) ((Q 47).getD 2 0) ((Q 47).getD 3 0)
    ((Q 47).getD 4 0) (c 47 5)
    (g47.1 _ (by simp)) (g47.1 _ (by simp))
    (g47.1 _ (by simp)) (g47.1 _ (by simp)) g47.2 e47
  have h47five : (Q 47).take 5=[13,5,12,10,6] := by
    rw [p5 47 (by decide),hhead47,ha47,hz47,hx47,hy47]
  have hw6 : 6≤width := by
    by_cases h : 6≤width
    · exact h
    · have hw : width=5 := by omega
      have ht := caps_scalar_tail width rows hc (b+47) (by omega)
      rw [hw] at ht
      change (Q 47).getD 4 0=scalar (b+47) at ht
      have hs : scalar (b+47)=4 ∨ scalar (b+47)=16 ∨ scalar (b+47)=10 := by
        rcases hb with rfl | rfl | rfl <;> decide
      omega
  have e46 := caps_window_partial_edge width rows hc b hb 46 (by decide)
    5 (by decide) hw5
  change partialEdgeB 46 ((Q 46).take 5) ((Q 47).take 5) (c 46 5)=true at e46
  rw [p5 46 (by decide),hhead46,h47five] at e46
  have g46 := partial_bounds 46 _ _ _ e46
  obtain ⟨ha46,hz46,hx46,hy46⟩ := phase46_b_fourteen_predecessor
    ((Q 46).getD 1 0) ((Q 46).getD 2 0) ((Q 46).getD 3 0)
    ((Q 46).getD 4 0) (c 46 5)
    (g46.1 _ (by simp)) (g46.1 _ (by simp))
    (g46.1 _ (by simp)) (g46.1 _ (by simp)) g46.2 e46
  have p6 : (Q 46).take 6=
      [9,15,(Q 46).getD 2 0,(Q 46).getD 3 0,
        (Q 46).getD 4 0,(Q 46).getD 5 0] := by
    have hp := take_succ_getD (Q 46) 5 (by have := hlen 46 (by decide); omega)
    rw [hp,p5 46 (by decide),hhead46,ha46] <;> rfl
  have e46six := caps_window_partial_edge width rows hc b hb 46 (by decide)
    6 (by decide) hw6
  change partialEdgeB 46 ((Q 46).take 6) ((Q 47).take 6) (c 46 6)=true at e46six
  rw [p6] at e46six
  have g46six := partial_bounds 46 _ _ _ e46six
  have hnext := phase46_b_next_sixth_bound
    ((Q 46).getD 2 0) ((Q 46).getD 3 0) ((Q 46).getD 4 0)
    ((Q 46).getD 5 0) (c 46 6) ((Q 47).take 6)
    hz46 hx46 hy46 (g46six.1 _ (by simp)) g46six.2 e46six
  have hnext' : (Q 47).getD 5 0≤12 := by
    simpa only [getD_take_lt (Q 47) 6 5 (by decide)] using hnext
  exact ⟨hw6,h47five,hc47,ha46,hz46,hx46,hy46,hnext'⟩

/-- With actual49 fifth5/7, the SAME adjacent47/48 edges leave only
three sixth-column branches. Unspecified deeper bits remain free. -/
theorem caps_phase49_b_fourteen_sixth_branches
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h49 : (rows.getD (b+49) []).getD 4 0=5 ∨
      (rows.getD (b+49) []).getD 4 0=7) :
    let Q (s : Nat) := rows.getD (b+s) []
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    ((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=10 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=0 ∧ c 48 5=0) ∨
    ((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=9 ∧ c 47 6=1 ∧
      (Q 48).getD 5 0=9 ∧ c 48 5=1 ∧ c 48 6=1) ∨
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=11 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=2 ∧ c 48 5=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  obtain ⟨hw6,h47,hc47,_,_,_,_,hv⟩ :=
    caps_phase48_b_fourteen_history width rows hc b hb h48
  change (Q 47).take 5=[13,5,12,10,6] at h47
  change c 47 5=1 at hc47
  change (Q 48).take 5=[7,12,5,1,14] at h48
  have hlen (s : Nat) (hs : s≤48) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p47 : (Q 47).take 6=[13,5,12,10,6,(Q 47).getD 5 0] := by
    have hp := take_succ_getD (Q 47) 5 (by have := hlen 47 (by decide); omega)
    rw [hp,h47] <;> rfl
  have p48 : (Q 48).take 6=[7,12,5,1,14,(Q 48).getD 5 0] := by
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
  have hbranches := phase47_48_b_sixth_branches
    ((Q 47).getD 5 0) ((Q 48).getD 5 0) (c 47 6) (c 48 6)
    ((Q 49).take 5) hv (g48.1 _ (by simp)) g47.2 g48.2 hentry e47 e48 h49'
  have hstep48 := high_carry_step (b+48) (Q 48) 5
    (by have := hlen 48 (by decide); omega)
  change c 48 5=((Q 48).getD 5 0+c 48 6)/10 at hstep48
  rw [←hstep48] at hbranches
  simpa only [getD_take_lt (Q 49) 5 4 (by decide)] using hbranches

#print axioms caps_phase48_b_fourteen_history
#print axioms caps_phase49_b_fourteen_sixth_branches
end W20ScalarT240.Terminal48B14Back
