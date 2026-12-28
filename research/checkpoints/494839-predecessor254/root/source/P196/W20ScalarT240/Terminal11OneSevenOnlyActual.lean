import P196.W20ScalarT240.Terminal11OneSevenOnlyAlgebra
import P196.W20ScalarT240.Terminal10ZeroPairActual
import P196.W20ScalarT240.Terminal5NineLargeActual

namespace W20ScalarT240.Terminal11OneSevenOnly
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem extend_head (q : List Nat) (a : Nat)
    (hp : headDigit q=a) (hl : 2≤q.length) : q.take 2=[a,q.getD 1 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys => simp_all [headDigit]

theorem caps_phase11_12_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+11) []).take 2=[1,2]) : False := by
  have ports := edge_ports width (base+10) _ _
    (actual_edge width rows hc (base+10) (by omega))
  have head10 : headDigit (rows.getD (base+10) [])=11 := by
    have hd := caps_head_domain width rows hc (base+10) (by omega)
    have dom : headDomain (base+10)=[11] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    simpa only [dom,List.mem_singleton] using hd
  have q10 := extend_head _ 11 head10 (by rw [ports.1]; omega)
  let n := (rows.getD (base+10) []).getD 1 0
  have nb : n<19 := by
    have h := ports.2.2.1 n (List.mem_of_mem_take (by rw [q10]; simp [n]))
    omega
  obtain ⟨c,_ca,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 2 (by decide) (Nat.le_trans (by decide : 2≤3) hw) 2 (by decide)
  have selected : (step 10 [11,n] c.val).take 2=[1,2] := by
    change (rows.getD (base+11) []).take 2=
      (step 10 ((rows.getD (base+10) []).take 2) c.val).take 2 at e10
    rw [q10] at e10
    exact e10.symm.trans hentry
  change (rows.getD (base+10) []).take 2=[11,n] at q10
  have predecessor : n=0 ∨ n=9 := predecessor_pair_gate ⟨n,nb⟩ c selected
  rcases predecessor with zero | nine
  · exact Terminal10ZeroPair.caps_phase10_110_pair_excluded width rows hc base hb hw
      (by simpa only [zero] using q10)
  · exact Terminal5NineLarge.caps_phase10_119_pair_excluded width rows hc base hb hw
      (by simpa only [nine] using q10)

theorem caps_phase11_one_second_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hn : n≤18)
    (hentry : (rows.getD (base+11) []).take 2=[1,n]) :
    n=7 ∧ highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 2=0 := by
  have prof := Terminal11OneSecond.caps_phase11_one_second_profile
    width rows hc base hb (Nat.le_trans (by decide : 2≤3) hw) n hn hentry
  rcases prof with two | seven
  · exact False.elim (caps_phase11_12_excluded width rows hc base hb hw
      (by simpa only [two.1] using hentry))
  · exact seven

#print axioms caps_phase11_12_excluded
#print axioms caps_phase11_one_second_seven
end W20ScalarT240.Terminal11OneSevenOnly
