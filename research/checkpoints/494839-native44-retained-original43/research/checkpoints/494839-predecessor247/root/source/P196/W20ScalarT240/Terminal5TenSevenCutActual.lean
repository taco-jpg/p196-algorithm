import P196.W20ScalarT240.Terminal5TenSevenCutAlgebra
import P196.W20ScalarT240.Terminal5SevenSecond
import P196.W20ScalarT240.ColumnNormalization

/-! An actual phase5 [7,10,7] prefix forces its genuine inward cut3 to one. -/
namespace W20ScalarT240.Terminal5TenSevenCut
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem phase10_lt (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+10<240 := by omega

private theorem five_bit_bound (a b : Nat) (ha : a≤1) (hb : b≤1) :
    7+2*a+b≤18 := by omega

theorem caps_phase5_7107_cut3_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,7]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 3=1 := by
  obtain ⟨a,a_actual,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 3 (by decide) hw 3 (by decide)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have q6 : (rows.getD (base+6) []).take 3=[15,0,15+a.val] := by
    change (rows.getD (base+6) []).take 3=
      (step 5 ((rows.getD (base+5) []).take 3) a.val).take 3 at e5
    rw [hentry,step5_7107 a.val ab] at e5
    exact e5
  obtain ⟨b,_b_actual,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 3 (by decide) hw 3 (by decide)
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q7 : (rows.getD (base+7) []).take 3=[10,6,6+a.val] := by
    change (rows.getD (base+7) []).take 3=
      (step 6 ((rows.getD (base+6) []).take 3) b.val).take 3 at e6
    rw [q6,step6_15015 a.val b.val ab bb] at e6
    exact e6
  obtain ⟨c,_c_actual,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 3 (by decide) hw 3 (by decide)
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have q8 : (rows.getD (base+8) []).take 3=[1,13,12+2*a.val+c.val] := by
    change (rows.getD (base+8) []).take 3=
      (step 7 ((rows.getD (base+7) []).take 3) c.val).take 3 at e7
    rw [q7,step7_1066 a.val c.val ab cb] at e7
    exact e7
  obtain ⟨d,_d_actual,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 3 (by decide) hw 2 (by decide)
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q9 : (rows.getD (base+9) []).take 2=[5,7+2*a.val+c.val] := by
    change (rows.getD (base+9) []).take 2=
      (step 8 ((rows.getD (base+8) []).take 3) d.val).take 2 at e8
    rw [q8,step8_11312 a.val c.val d.val ab cb db] at e8
    exact e8
  obtain ⟨e,_e_actual,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 2 (by decide) (Nat.le_trans (by decide : 2≤3) hw) 1 (by decide)
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have q10 : (rows.getD (base+10) []).take 1=[10+(7+2*a.val+c.val+e.val)/10] := by
    change (rows.getD (base+10) []).take 1=
      (step 9 ((rows.getD (base+9) []).take 2) e.val).take 1 at e9
    rw [q9,step9_five_head (7+2*a.val+c.val) e.val
      (five_bit_bound a.val c.val ab cb) eb] at e9
    exact e9
  have hd := caps_head_domain width rows hc (base+10) (phase10_lt base hb)
  have domain : headDomain (base+10)=[11] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual : headDigit (rows.getD (base+10) [])=11 := by
    simpa only [domain,List.mem_singleton] using hd
  have out : headDigit ((rows.getD (base+10) []).take 1)=10+(7+2*a.val+c.val+e.val)/10 :=
    congrArg headDigit q10
  rw [take_head _ 1 (by decide)] at out
  exact a_actual.symm.trans (phase10_gate a.val c.val e.val ab cb eb (out.symm.trans actual))

#print axioms caps_phase5_7107_cut3_one
end W20ScalarT240.Terminal5TenSevenCut
