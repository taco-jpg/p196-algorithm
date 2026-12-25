import P196.W20ScalarT240.Terminal49OneBackFinite
import P196.W20ScalarT240.Terminal53Caps
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Tail

/-!
Original actual48-to49 obstruction for target49 take4=[10,8,6,1].
The actual target fifth lower bound and equality10 carry condition remain
explicit. No earlier51-to49 bridge or future forward law is assumed.
Private list, guard, and carry helpers are credited unchanged copies from
C13Boundary/C13Back and accepted MovingNineTail/JointPhysical.
The local caps_edge_at projection is copied exactly from FourteenBack5f71f309.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal49OneBack
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open PrefixWindow45.Terminal53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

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

/-- The original four1 target cannot have fifth>=10 together with the
actual equality10 high-carry condition. The target depth-four bit is not
assumed; the final contradiction uses its SAME actual depth-five bit. -/
theorem caps_phase49_four_one_large_fifth_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h49 : (rows.getD (b+49) []).take 4=[10,8,6,1])
    (hlarge : 10≤(rows.getD (b+49) []).getD 4 0)
    (hcarry : (rows.getD (b+49) []).getD 4 0=10 →
      highCarry (b+49) (rows.getD (b+49) []) 5=1) : False := by
  let Q := rows.getD (b+48) []
  let Z := rows.getD (b+49) []
  let q := Q.take 4
  let y := Q.getD 4 0
  let c5 := highCarry (b+48) Q 5
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+48) (by omega)).source_length
  have p5 : Q.take 5=q++[y] :=
    take_succ_getD Q 4 (by omega)
  change Z.take 4=[10,8,6,1] at h49
  have hprofile := (PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb) 48 (by decide) (by decide)
  change q∈terminalDomain 48 at hprofile
  have e5 := caps_window_partial_edge width rows hc b hb 48 (by decide)
    5 (by decide) hw5
  change partialEdgeB 48 (Q.take 5) (Z.take 4) c5=true at e5
  rw [p5,h49] at e5
  have g5 := partial_bounds 48 _ _ _ e5
  have hybound : y≤18 := g5.1 y (by simp)
  obtain ⟨hshape,hyc⟩ := phase48_four_one_predecessor
    q y c5 hprofile hybound g5.2 e5
  by_cases hw : width=5
  · have hc5 : capsB 5 rows = true := by
      simpa only [hw] using hc
    have ht := caps_scalar_tail 5 rows hc5 (b+48) (by omega)
    change y=scalar (b+48) at ht
    have hs : scalar (b+48)=8 ∨ scalar (b+48)=14 ∨ scalar (b+48)=2 := by
      rcases hb with rfl | rfl | rfl <;> decide
    omega
  · have hw6 : 6≤width := by omega
    let w := Q.getD 5 0
    let c := highCarry (b+48) Q 6
    have p6 : Q.take 6=q++[y,w] := by
      have hp := take_succ_getD Q 5 (by omega)
      rw [hp,p5,List.append_assoc] <;> rfl
    have e6 := caps_window_partial_edge width rows hc b hb 48 (by decide)
      6 (by decide) hw6
    change partialEdgeB 48 (Q.take 6) (Z.take 5) c=true at e6
    rw [p6] at e6
    have g6 := partial_bounds 48 _ _ _ e6
    have hwbound : w≤18 := g6.1 w (by simp)
    have hcbit : c≤1 := g6.2
    have hstep := high_carry_step (b+48) Q 5 (by omega)
    change c5=(w+c)/10 at hstep
    have hyc6 : y=0 ∨ (y=9 ∧ (w+c)/10=1) := by
      simpa only [hstep] using hyc
    have hlarge' : 10≤(Z.take 5).getD 4 0 := by
      simpa only [getD_take_lt Z 5 4 (by decide)] using hlarge
    obtain ⟨hy0,hw9,hc1,hz10⟩ := phase48_large_fifth_forcing
      q (Z.take 5) y w c hshape hyc6 hwbound hcbit e6 hlarge'
    have hz10' : Z.getD 4 0=10 := by
      simpa only [getD_take_lt Z 5 4 (by decide)] using hz10
    have htarget : highCarry (b+49) Z 5=1 := hcarry hz10'
    have hports : leftLow (b+48) (cut (b+48))=0 ∧
        clock (b+48)=1 ∧ advance (b+48)=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have hlow : lowCarry (b+48) Q 6=0 := by
      change (norm (Q.take 6) (leftLow (b+48) (cut (b+48)))).2=0
      rw [p6,hy0,hw9,hports.1]
      rcases hshape with hq | hq | hq | hq <;> rw [hq] <;> rfl
    have he := caps_edge_at width rows hc (b+48) (by omega)
    have hnext : (b+48+1)%240=b+49 := by omega
    rw [hnext] at he
    change edgeB width (b+48) Q Z=true at he
    exact MovingNineTail.moving_nine_tail_dual_impossible
      width (b+48) (b+49) Q Z 6 he hports.2.1 hports.2.2
      (by decide) hw6 hw9 hlow hc1 htarget

#print axioms caps_phase49_four_one_large_fifth_impossible
end W20ScalarT240.Terminal49OneBack
