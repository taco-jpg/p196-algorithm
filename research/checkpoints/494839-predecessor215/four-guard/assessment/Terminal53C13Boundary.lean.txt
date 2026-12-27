import P196.W20ScalarT240.Terminal53C13BoundaryFinite
import P196.W20ScalarT240.Terminal53C13Back
import P196.W20ScalarT240.Terminal53C4Back
import P196.W20ScalarT240.Tail

/-!
The SAME actual48-to49 edge excludes the remaining C13 fifth18 branch.
At width5 the accepted scalar-tail theorem fixes source48's fifth cell.
At larger width the sixth-cell low digit and actual H48(5) are retained.
List and carry helpers are credited unchanged copies from C13Back, itself
crediting TwelveBack, accepted MovingNineTail and JointPhysical.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53C13Boundary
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

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,
      Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  have h6 := take_succ_getD Q 5 (by omega)
  rw [h6,h5,h4,h3,h2,h1] <;> rfl

/-- Reusable actual48-to49 fifth-coordinate inequality. The source depth5
carry is the actual normalization carry; no independent bit is introduced. -/
theorem caps_phase48_fifth_ge_high
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw6 : 6≤width) :
    ((rows.getD (b+48) []).getD 4 0+
      highCarry (b+48) (rows.getD (b+48) []) 5)%10≤
        (rows.getD (b+49) []).getD 4 0 := by
  let Q := rows.getD (b+48) []
  let Z := rows.getD (b+49) []
  let c := highCarry (b+48) Q 6
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+48) (by omega)).source_length
  have p6 := six_prefix Q (by omega)
  have he := caps_window_partial_edge width rows hc b hb 48 (by decide)
    6 (by decide) hw6
  change partialEdgeB 48 (Q.take 6) (Z.take 5) c=true at he
  rw [p6] at he
  have hcoord := moving_target_fifth_ge_high
    (Q.getD 0 0) (Q.getD 1 0) (Q.getD 2 0) (Q.getD 3 0)
    (Q.getD 4 0) (Q.getD 5 0) c (Z.take 5) he
  have hstep := high_carry_step (b+48) Q 5 (by omega)
  change highCarry (b+48) Q 5=(Q.getD 5 0+c)/10 at hstep
  rw [←hstep] at hcoord
  change (Q.getD 4 0+highCarry (b+48) Q 5)%10≤Z.getD 4 0
  simpa only [getD_take_lt Z 5 4 (by decide)] using hcoord

/-- No original cap has the C13 fifth18 source. This statement has no
phase53 condition and covers width5 separately from the six-cell edge. -/
theorem caps_phase52_c13_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+52) []).take 5≠[13,17,11,13,18] := by
  intro h52
  obtain ⟨_,_,_,_,_,h49,_,_⟩ :=
    Terminal53C13Back.caps_phase52_c13_eighteen_history width rows hc b hb h52
  have hp := Terminal53C13Back.caps_phase48_c13_predecessors
    width rows hc b hb h52
  let Q := rows.getD (b+48) []
  let Z := rows.getD (b+49) []
  change Z.take 5=[10,8,8,9,4] at h49
  change Q.take 5∈
    [[7,3,14,12,6],[7,3,14,12,15],[7,12,5,3,6],
     [7,12,5,3,15],[7,12,5,12,6],[7,12,5,12,15]] at hp
  have hshape : ∃ a z x y : Nat,
      Q.take 5=[7,a,z,x,y] ∧ (y=6 ∨ y=15) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    · exact ⟨3,14,12,6,hp,Or.inl rfl⟩
    · exact ⟨3,14,12,15,hp,Or.inr rfl⟩
    · exact ⟨12,5,3,6,hp,Or.inl rfl⟩
    · exact ⟨12,5,3,15,hp,Or.inr rfl⟩
    · exact ⟨12,5,12,6,hp,Or.inl rfl⟩
    · exact ⟨12,5,12,15,hp,Or.inr rfl⟩
  obtain ⟨a,z,x,y,hQ,hy⟩ := hshape
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+48) (by omega)).source_length
  have hyQ : Q.getD 4 0=y := by
    have hv := congrArg (fun A : List Nat => A.getD 4 0) hQ
    change (Q.take 5).getD 4 0=y at hv
    simpa only [getD_take_lt Q 5 4 (by decide)] using hv
  by_cases hw : width=5
  · have hc5 : capsB 5 rows=true := by simpa only [hw] using hc
    have ht := caps_scalar_tail 5 rows hc5 (b+48) (by omega)
    change Q.getD 4 0=scalar (b+48) at ht
    have hs : scalar (b+48)=8 ∨ scalar (b+48)=14 ∨ scalar (b+48)=2 := by
      rcases hb with rfl | rfl | rfl <;> decide
    omega
  · have hw6 : 6≤width := by omega
    let w := Q.getD 5 0
    let c := highCarry (b+48) Q 6
    have p6 : Q.take 6=Q.take 5++[w] :=
      take_succ_getD Q 5 (by omega)
    have he := caps_window_partial_edge width rows hc b hb 48 (by decide)
      6 (by decide) hw6
    change partialEdgeB 48 (Q.take 6) (Z.take 5) c=true at he
    rw [p6,hQ,h49] at he
    change partialEdgeB 48 [7,a,z,x,y,w] [10,8,8,9,4] c=true at he
    have hg := partial_bounds 48 _ _ _ he
    have hwbound : w≤18 := hg.1 w (by simp)
    have hcbit : c≤1 := hg.2
    have hstep := high_carry_step (b+48) Q 5 (by omega)
    change highCarry (b+48) Q 5=(w+c)/10 at hstep
    have hactual5 : highCarry (b+48) Q 5≤1 := by
      rw [hstep]
      omega
    have hin : (w+c)/10≤1 := by
      simpa only [hstep] using hactual5
    have htarget := target_fifth_lower a z x y w c [10,8,8,9,4] hy hin he
    change 5≤4 at htarget
    omega

/-- Under the explicit target lower12, only the B13 predecessor remains.
The forward lower bound is an ordinary premise, not a theorem imported here. -/
theorem caps_phase53_six_lower_B_predecessors
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    (rows.getD (b+52) []).take 5∈
      [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]] := by
  let Q := rows.getD (b+52) []
  have hfour := Terminal53C4Back.caps_phase53_six_lower_source_two
    width rows hc b hb h6 h12
  change Q.take 4∈[[13,17,2,13],[13,17,11,13]] at hfour
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hfour
  have hx13 : Q.getD 3 0=13 := by
    rcases hfour with hp | hp
    all_goals
      have he := congrArg (fun A : List Nat => A.getD 3 0) hp
      change (Q.take 4).getD 3 0=13 at he
      simpa only [getD_take_lt Q 4 3 (by decide)] using he
  obtain ⟨_,hxy⟩ :=
    Terminal53SixPredecessor.caps_phase53_six_predecessor_of_twelve
      width rows hc b hb h6 h12
  have hy : Q.getD 4 0=8 ∨ Q.getD 4 0=17 ∨ Q.getD 4 0=18 := by
    rcases hxy with ⟨hx4,_⟩ | ⟨_,hy⟩
    · change Q.getD 3 0=4 at hx4
      exact False.elim ((by decide : (4 : Nat)≠13) (hx4.symm.trans hx13))
    · exact hy
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have p5 : Q.take 5=Q.take 4++[Q.getD 4 0] :=
    take_succ_getD Q 4 (by omega)
  have hsmall := Terminal53TwelveBack.caps_phase52_small_fifth_excluded
    width rows hc b hb
  change Q.take 5∉[[13,17,11,13,8],[13,17,11,13,17]] at hsmall
  have hlast := caps_phase52_c13_eighteen_excluded width rows hc b hb
  change Q.take 5≠[13,17,11,13,18] at hlast
  change Q.take 5∈[[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]
  rcases hfour with hp | hp
  · rcases hy with hy | hy | hy
    all_goals rw [p5,hp,hy]; decide
  · rcases hy with hy | hy | hy
    · exact False.elim (hsmall (by rw [p5,hp,hy]; decide))
    · exact False.elim (hsmall (by rw [p5,hp,hy]; decide))
    · exact False.elim (hlast (by rw [p5,hp,hy] <;> rfl))

#print axioms caps_phase48_fifth_ge_high
#print axioms caps_phase52_c13_eighteen_excluded
#print axioms caps_phase53_six_lower_B_predecessors
end W20ScalarT240.Terminal53C13Boundary
