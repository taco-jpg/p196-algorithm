import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal52OneElevenHighExcluded
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem one_eleven_preimage (r d : Nat) (hr : r≤18) (hd : d≤1)
    (image : r%10+(1+(r+d)/10)%10=11) : r=9 ∧ d=1 := by
  have hq : (r+d)/10≤1 := by omega
  have high : (1+(r+d)/10)%10=1+(r+d)/10 := by omega
  rw [high] at image
  have remainder : r%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt r (by decide : 0<10))
  have quotient : (r+d)/10=1 := by omega
  have residue : r%10=9 := by omega
  have split : r%10+10*(r/10)=r := Nat.mod_add_div r 10
  have rdiv : r/10≤1 := by omega
  have value : r=9 := by omega
  refine ⟨value,?_⟩
  rw [value] at quotient
  omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
      intro hq i
      cases i with
      | zero => exact hq x (by simp)
      | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+52-1=base+51 ∧ (base+51+1)%240=base+52 ∧
    (base+52+1)%240=base+53 ∧ clock (base+51)=0 ∧
    advance (base+51)≠1 ∧ clock (base+52)=1 ∧ advance (base+52)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem one_low_zero (c : Nat) (hc : c≤1) : (1+c)/10=0 := by omega

theorem caps_phase52_one_phase53_eleven_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (value52 : (rows.getD (base+52) []).getD 6 0=1)
    (value53 : (rows.getD (base+53) []).getD 6 0=11)
    (cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=1) :
    False := by
  obtain ⟨pred,next51,next52,clock51,advance51,clock52,advance52⟩ := phases base hb
  have edge51 : edgeB width (base+51) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    simpa only [next51] using
      actual_edge width rows hc (base+51) (phase_lt base 51 hb (by decide))
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by
    simpa only [next52] using
      actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide))
  have edgeA : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by simpa only [pred] using edge51
  have clockA : clock (base+52-1)=0 := by simpa only [pred] using clock51
  have advanceA : advance (base+52-1)≠1 := by simpa only [pred] using advance51
  have ports52 := edge_ports width (base+52) _ _ edge52
  have index6 : 6<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8
  have index7 : 7<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  have low7 : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7=0 := by
    calc
      _=((rows.getD (base+52) []).getD 6 0+
          lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 :=
        lowCarryAt_succ _ _ 6 index6
      _=(1+lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 := by
        rw [value52]
      _=0 := one_low_zero _ (ports52.2.2.2.1 6)
  have image := moving_cell width (base+52) _ _ edge52 clock52 advance52 6
    (Nat.lt_of_lt_of_le (by decide : 6+1<8) hw8)
  have scalarImage := image.symm.trans value53
  rw [lowDigitAt_eq _ _ 7 index7,highDigitAt_eq _ _ 6 index6,
    low7,value52,highCarryAt_eq _ _ 7 index7] at scalarImage
  simp only [Nat.add_zero] at scalarImage
  have selected := one_eleven_preimage
    ((rows.getD (base+52) []).getD 7 0)
    (highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8)
    (getD_bound _ ports52.2.2.1 7) (ports52.2.2.2.2.1 8) scalarImage
  have low8 : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 8=0 := by
    simpa only [selected.1,low7] using
      lowCarryAt_succ (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7 index7
  have previous : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=0 := by
    simpa only [selected.1,selected.2] using
      highDigitAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 7 index7
  have target : highCarryAt (rows.getD (base+53) []) (scalarCarry ((base+52+1)%240)) 7=1 := by
    simpa only [next52] using cut53
  exact MovingColumnTrap.moving_no_trap width (base+52)
    (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
    edgeA edge52 clockA advanceA clock52 advance52 8 (by decide) hw8
    low8 selected.2 target previous

private theorem bit_zero (c : Nat) (bound : c≤1) (notOne : c≠1) : c=0 := by omega

theorem caps_phase52_one_phase53_eleven_cut53_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (value52 : (rows.getD (base+52) []).getD 6 0=1)
    (value53 : (rows.getD (base+53) []).getD 6 0=11) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0 := by
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  exact bit_zero _ (ports53.2.2.2.2.1 7)
    (fun cut53 => caps_phase52_one_phase53_eleven_high_excluded
      width rows hc base hb hw8 value52 value53 cut53)

#print axioms one_eleven_preimage
#print axioms caps_phase52_one_phase53_eleven_high_excluded
#print axioms caps_phase52_one_phase53_eleven_cut53_zero
end W20ScalarT240.Terminal52OneElevenHighExcluded
