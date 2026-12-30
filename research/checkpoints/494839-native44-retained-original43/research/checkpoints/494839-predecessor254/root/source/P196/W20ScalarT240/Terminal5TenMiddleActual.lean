import P196.W20ScalarT240.Terminal5TenMiddleAlgebra
import P196.W20ScalarT240.Terminal11OneSevenOnlyActual

namespace W20ScalarT240.Terminal5TenMiddle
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

theorem caps_phase5_ten_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hn : n=3 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,n]) :
    (n=3 ∨ n=6 ∨ n=8) ∧
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 3=(if n=3 then 1 else 0) ∧
    highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 3=(if n=6 then 0 else 1) ∧
    highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 2=1 ∧
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 2=0 ∧
    (rows.getD (base+8) []).take 3=[1,13,if n=6 then 8 else 17] ∧
    (rows.getD (base+9) []).take 2=[5,12] ∧
    (rows.getD (base+10) []).take 2=[11,5] ∧
    (rows.getD (base+11) []).take 2=[1,7] := by
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 3 (by decide) hw 3 (by decide)
  have q6 : (rows.getD (base+6) []).take 3=row6 n a := by
    change (rows.getD (base+6) []).take 3=
      (step 5 ((rows.getD (base+5) []).take 3) a.val).take 3 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 3 (by decide) hw 3 (by decide)
  have q7 : (rows.getD (base+7) []).take 3=row7 n a b := by
    change (rows.getD (base+7) []).take 3=
      (step 6 ((rows.getD (base+6) []).take 3) b.val).take 3 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 3 (by decide) hw 3 (by decide)
  have q8 : (rows.getD (base+8) []).take 3=row8 n a b c := by
    change (rows.getD (base+8) []).take 3=
      (step 7 ((rows.getD (base+7) []).take 3) c.val).take 3 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 3 (by decide) hw 2 (by decide)
  have q9 : (rows.getD (base+9) []).take 2=row9 n a b c d := by
    change (rows.getD (base+9) []).take 2=
      (step 8 ((rows.getD (base+8) []).take 3) d.val).take 2 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,_ea,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 2 (by decide) (Nat.le_trans (by decide : 2≤3) hw) 2 (by decide)
  have q10 : (rows.getD (base+10) []).take 2=row10 n a b c d e := by
    change (rows.getD (base+10) []).take 2=
      (step 9 ((rows.getD (base+9) []).take 2) e.val).take 2 at e9
    simpa only [q9,row10] using e9
  obtain ⟨f,_fa,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 2 (by decide) (Nat.le_trans (by decide : 2≤3) hw) 2 (by decide)
  have q11 : (rows.getD (base+11) []).take 2=row11 n a b c d e f := by
    change (rows.getD (base+11) []).take 2=
      (step 10 ((rows.getD (base+10) []).take 2) f.val).take 2 at e10
    simpa only [q10,row11] using e10
  have head6 : headDigit (row6 n a)=15 := by
    have actual := caps_head_domain width rows hc (base+6) (by omega)
    have dom : headDomain (base+6)=[15] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q6
    rw [take_head _ 3 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head9 : headDigit (row9 n a b c d)=5 := by
    have actual := caps_head_domain width rows hc (base+9) (by omega)
    have dom : headDomain (base+9)=[5] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q9
    rw [take_head _ 2 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head10 : headDigit (row10 n a b c d e)=11 := by
    have actual := caps_head_domain width rows hc (base+10) (by omega)
    have dom : headDomain (base+10)=[11] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q10
    rw [take_head _ 2 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have head11 : headDigit (row11 n a b c d e f)=1 := by
    have actual := caps_head_domain width rows hc (base+11) (by omega)
    have dom : headDomain (base+11)=[1] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q11
    rw [take_head _ 2 (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
  have nn : n<9 := by omega
  obtain ⟨bound11,shape11,reduce⟩ := middle_certificate ⟨n,nn⟩ hn a b c d e f
  have pair11 := q11.trans (shape11 head11)
  have prof := Terminal11OneSevenOnly.caps_phase11_one_second_seven
    width rows hc base hb hw ((row11 n a b c d e f).getD 1 0) bound11 pair11
  obtain ⟨values,av,cv,ev,p8,p9,p10,p11⟩ :=
    reduce head6 head9 head10 head11 prof.1
  exact ⟨values,_aa.symm.trans av,_ca.symm.trans cv,_ea.symm.trans ev,
    prof.2,q8.trans p8,q9.trans p9,q10.trans p10,q11.trans p11⟩

#print axioms caps_phase5_ten_middle_profile

theorem caps_phase5_7105_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,5]) : False := by
  have h := (caps_phase5_ten_middle_profile width rows hc base hb hw
    5 (by decide) hentry).1
  omega

#print axioms caps_phase5_7105_excluded

theorem caps_phase5_7107_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+5) []).take 3=[7,10,7]) : False := by
  have h := (caps_phase5_ten_middle_profile width rows hc base hb hw
    7 (by decide) hentry).1
  omega

#print axioms caps_phase5_7107_excluded
end W20ScalarT240.Terminal5TenMiddle
