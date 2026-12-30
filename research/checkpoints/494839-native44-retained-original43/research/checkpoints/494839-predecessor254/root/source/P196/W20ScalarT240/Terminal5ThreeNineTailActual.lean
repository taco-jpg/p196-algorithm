import P196.W20ScalarT240.Terminal5ThreeNineTailAlgebra
import P196.W20ScalarT240.Terminal5TenMiddleActual

namespace W20ScalarT240.Terminal5ThreeNineTail
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_phase5_71039_tail_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+5) []).take 4=[7,10,3,9]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 4=1 ∧
    ∃ n : Nat, 6≤n ∧ n≤9 ∧ (rows.getD (base+11) []).take 3=[1,7,n] ∧
      (n=6 →
        highCarryAt (rows.getD (base+6) []) (scalarCarry (base+6)) 4=0 ∧
        highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 4=1 ∧
        highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 3=1 ∧
        (rows.getD (base+7) []).take 4=[10,6,8,17] ∧
        (rows.getD (base+8) []).take 4=[1,13,17,15] ∧
        (rows.getD (base+9) []).take 3=[5,12,14] ∧
        (rows.getD (base+10) []).take 3=[11,5,10]) := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤4) hw
  have entry3 : (rows.getD (base+5) []).take 3=[7,10,3] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  obtain ⟨_values,cut5,_cut7,_cut9,cut11,_rest⟩ :=
    Terminal5TenMiddle.caps_phase5_ten_middle_profile
      width rows hc base hb hw3 3 (by decide) entry3
  have cut5one : highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 3=1 := cut5
  obtain ⟨a,_aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw 4 (by decide)
  have val5 : (rows.getD (base+5) []).getD 3 0=9 := by
    have h : ((rows.getD (base+5) []).take 4).getD 3 0=9 :=
      congrArg (fun q : List Nat => q.getD 3 0) hentry
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len5 := (caps_head_data width rows hc (base+5) (by omega)).source_length
  have acut : highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 4=a.val := _aa.symm
  have rec5 := highCarryAt_eq (rows.getD (base+5) []) (scalarCarry (base+5)) 3
    (by rw [len5]; omega)
  rw [val5,acut] at rec5
  have quotient : (9+a.val)/10=1 := rec5.symm.trans cut5one
  have a1 : a.val=1 := by have ab := a.isLt; omega
  have q6 : (rows.getD (base+6) []).take 4=row6 a := by
    change (rows.getD (base+6) []).take 4=
      (step 5 ((rows.getD (base+5) []).take 4) a.val).take 4 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,_ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 4 (by decide) hw 4 (by decide)
  have q7 : (rows.getD (base+7) []).take 4=row7 a b := by
    change (rows.getD (base+7) []).take 4=
      (step 6 ((rows.getD (base+6) []).take 4) b.val).take 4 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,_ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 4 (by decide) hw 4 (by decide)
  have q8 : (rows.getD (base+8) []).take 4=row8 a b c := by
    change (rows.getD (base+8) []).take 4=
      (step 7 ((rows.getD (base+7) []).take 4) c.val).take 4 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,_da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 4 (by decide) hw 3 (by decide)
  have q9 : (rows.getD (base+9) []).take 3=row9 a b c d := by
    change (rows.getD (base+9) []).take 3=
      (step 8 ((rows.getD (base+8) []).take 4) d.val).take 3 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,_ea,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 3 (by decide) hw3 3 (by decide)
  have q10 : (rows.getD (base+10) []).take 3=row10 a b c d e := by
    change (rows.getD (base+10) []).take 3=
      (step 9 ((rows.getD (base+9) []).take 3) e.val).take 3 at e9
    simpa only [q9,row10] using e9
  obtain ⟨f,_fa,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) hw3 3 (by decide)
  have q11 : (rows.getD (base+11) []).take 3=row11 a b c d e f := by
    change (rows.getD (base+11) []).take 3=
      (step 10 ((rows.getD (base+10) []).take 3) f.val).take 3 at e10
    simpa only [q10,row11] using e10
  obtain ⟨g,ga,_e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 3 (by decide) hw3 3 (by decide)
  have value : (rows.getD (base+11) []).getD 2 0=(row11 a b c d e f).getD 2 0 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) q11
    dsimp only at h
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have len11 := (caps_head_data width rows hc (base+11) (by omega)).source_length
  have gcut : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=g.val := ga.symm
  have rec11 := highCarryAt_eq (rows.getD (base+11) []) (scalarCarry (base+11)) 2
    (by rw [len11]; omega)
  rw [value,gcut] at rec11
  have gate : ((row11 a b c d e f).getD 2 0+g.val)/10=0 := rec11.symm.trans cut11
  obtain ⟨shape,reduce⟩ := nine_tail_certificate a b c d e f g a1
  obtain ⟨lower,upper,six⟩ := reduce gate
  refine ⟨_aa.symm.trans a1,(row11 a b c d e f).getD 2 0,lower,upper,q11.trans shape,?_⟩
  intro eqsix
  obtain ⟨bv,cv,ev,p7,p8,p9,p10,_p11⟩ := six eqsix
  exact ⟨_ba.symm.trans bv,_ca.symm.trans cv,_ea.symm.trans ev,
    q7.trans p7,q8.trans p8,q9.trans p9,q10.trans p10⟩

#print axioms caps_phase5_71039_tail_profile
end W20ScalarT240.Terminal5ThreeNineTail
