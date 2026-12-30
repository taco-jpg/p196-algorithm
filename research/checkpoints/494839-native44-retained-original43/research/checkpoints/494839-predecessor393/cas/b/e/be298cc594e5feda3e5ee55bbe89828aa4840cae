import P196.W20ScalarT240.Terminal11TenFutureAlgebra
import P196.W20ScalarT240.Terminal11OneSecondActual

/-! Future required heads are attached to the SAME actual words and suffixes. -/
namespace W20ScalarT240.Terminal11TenFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl
private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤17) : base+t<240 := by omega

theorem caps_phase11_1210_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+11) []).take 3=[1,2,10]) :
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=1 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 2=0 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 2=0 ∧
    (rows.getD (base+12) []).take 3=[3,5,1] ∧
    (rows.getD (base+13) []).take 2=[8,6] ∧
    (rows.getD (base+14) []).take 2=[17,12] ∧
    (rows.getD (base+15) []).take 2=[8,11] ∧
    (rows.getD (base+16) []).take 2=[17,2] := by
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw
  obtain ⟨g,g_actual,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 3 (by decide) hw 3 (by decide)
  have gb : g.val≤1 := Nat.le_of_lt_succ g.isLt
  have q12 : (rows.getD (base+12) []).take 3=[3,5,g.val] := by
    change (rows.getD (base+12) []).take 3=
      (step 11 ((rows.getD (base+11) []).take 3) g.val).take 3 at e11
    rw [hentry,step11_ten g.val gb] at e11
    exact e11
  obtain ⟨a,_aa,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 3 (by decide) hw 2 (by decide)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have q13 : (rows.getD (base+13) []).take 2=[8,5+g.val] := by
    change (rows.getD (base+13) []).take 2=
      (step 12 ((rows.getD (base+12) []).take 3) a.val).take 2 at e12
    rw [q12,step12_five g.val a.val gb ab] at e12
    exact e12
  obtain ⟨b,b_actual,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 2 (by decide) hw2 2 (by decide)
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q14 : (rows.getD (base+14) []).take 2=[17,10+2*g.val+b.val] := by
    change (rows.getD (base+14) []).take 2=
      (step 13 ((rows.getD (base+13) []).take 2) b.val).take 2 at e13
    rw [q13,step13_five g.val b.val gb bb] at e13
    exact e13
  obtain ⟨c,_ca,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 2 (by decide) hw2 2 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q15 : (rows.getD (base+15) []).take 2=[8,9+2*g.val+b.val] := by
    change (rows.getD (base+15) []).take 2=
      (step 14 ((rows.getD (base+14) []).take 2) c.val).take 2 at e14
    rw [q14,step14_ten g.val b.val c.val gb bb cb] at e14
    exact e14
  obtain ⟨d,d_actual,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 2 (by decide) hw2 2 (by decide)
  have q16 : (rows.getD (base+16) []).take 2=
      (step 15 [8,9+2*g.val+b.val] d.val).take 2 := by
    change (rows.getD (base+16) []).take 2=
      (step 15 ((rows.getD (base+15) []).take 2) d.val).take 2 at e15
    simpa only [q15] using e15
  obtain ⟨e,_ea,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 2 (by decide) hw2 1 (by decide)
  have q17 : (rows.getD (base+17) []).take 1=
      (step 16 ((step 15 [8,9+2*g.val+b.val] d.val).take 2) e.val).take 1 := by
    change (rows.getD (base+17) []).take 1=
      (step 16 ((rows.getD (base+16) []).take 2) e.val).take 1 at e16
    simpa only [q16] using e16
  have hd16 := caps_head_domain width rows hc (base+16) (phase_lt base 16 hb (by decide))
  have dom16 : headDomain (base+16)=[17] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual16 : headDigit (rows.getD (base+16) [])=17 := by
    simpa only [dom16,List.mem_singleton] using hd16
  have out16 := congrArg headDigit q16
  rw [take_head _ 2 (by decide)] at out16
  have hd17 := caps_head_domain width rows hc (base+17) (phase_lt base 17 hb (by decide))
  have dom17 : headDomain (base+17)=[10] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual17 : headDigit (rows.getD (base+17) [])=10 := by
    simpa only [dom17,List.mem_singleton] using hd17
  have out17 := congrArg headDigit q17
  rw [take_head _ 1 (by decide)] at out17
  have gates := future_gate g b d e (out16.symm.trans actual16) (out17.symm.trans actual17)
  have gEq : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=g.val :=
    g_actual.symm
  have bEq : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 2=b.val :=
    b_actual.symm
  have dEq : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 2=d.val :=
    d_actual.symm
  refine ⟨gEq.trans gates.1,bEq.trans gates.2.1,dEq.trans gates.2.2,?_,?_,?_,?_,?_⟩
  · simpa only [gates.1] using q12
  · simpa only [gates.1] using q13
  · simpa only [gates.1,gates.2.1] using q14
  · simpa only [gates.1,gates.2.1] using q15
  · have st : step 15 [8,9+2*g.val+b.val] d.val=[17,2] := by
      simpa only [gates.1,gates.2.1,gates.2.2] using step15_selected
    rw [st] at q16
    exact q16

theorem caps_phase11_1210_inlet_three_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+11) []).take 3=[1,2,10]) :
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=1 := by
  exact (caps_phase11_1210_late_profile width rows hc base hb hw hentry).1

#print axioms caps_phase11_1210_late_profile
#print axioms caps_phase11_1210_inlet_three_one
end W20ScalarT240.Terminal11TenFuture
