import P196.W20ScalarT240.Terminal21SevenEightAlgebra
import P196.W20ScalarT240.Terminal25OtherFourthActual
import P196.W20ScalarT240.Terminal17ElevenReturnClosed
import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal21SevenEight
open ColumnNormalization ActualPrefixForward ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hs : s≤25) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+24)-1=base+23 ∧ (base+23+1)%240=base+24 ∧
    (base+24+1)%240=base+25 ∧ base+23<240 ∧ base+24<240 ∧
    clock ((base+24)-1)=0 ∧ advance ((base+24)-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem width_four (width : Nat) (hw : 5≤width) : 4≤width := by omega
private theorem width_five (width : Nat) (hw : 6≤width) : 5≤width := by omega
private theorem width_lt (width : Nat) (hw : 5≤width) : 4<width := by omega
private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem low_exit_zero (l : Nat) (hl : l≤1) :
    (norm [14,3,18,5,9] l).2=0 := by
  rcases bit_cases l hl with rfl | rfl <;> rfl

private theorem eight_carry_zero (e q : Nat) (he : e≤1)
    (h : q=(8+e)/10) : q=0 := by omega

theorem caps_phase24_1431859_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q24 : (rows.getD (base+24) []).take 5=[14,3,18,5,9])
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1) :
    False := by
  obtain ⟨prev,next23,next24,lt23,lt24,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+23) lt23
  have edgeA : edgeB width ((base+24)-1) (rows.getD (base+23) [])
      (rows.getD (base+24) [])=true := by
    simpa only [prev,next23] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+24) lt24
  have edgeB' : edgeB width (base+24) (rows.getD (base+24) [])
      (rows.getD (base+25) [])=true := by
    simpa only [next24] using edgeB0
  have lo : lowCarryAt (rows.getD (base+24) [])
      (leftLow (base+24) (cut (base+24))) 5=0 := by
    change (norm ((rows.getD (base+24) []).take 5)
      (leftLow (base+24) (cut (base+24)))).2=0
    rw [q24]
    exact low_exit_zero _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+24) (rows.getD (base+24) [])
    (rows.getD (base+25) []) edgeB'
  have value24 : (rows.getD (base+24) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q24
  have prevB : highDigitAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 4=0 := by
    rw [highDigitAt_eq _ _ 4 (by rw [ports.1]; exact width_lt width hw)]
    change ((rows.getD (base+24) []).getD 4 0+
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5)%10=0
    rw [value24,cut24]
  have nextCut : highCarryAt (rows.getD (base+25) [])
      (scalarCarry ((base+24+1)%240)) (5-1)=1 := by
    simpa only [next24] using cut25
  exact MovingColumnTrap.moving_no_trap width (base+24)
    (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    5 (by decide) hw lo cut24 nextCut prevB

theorem caps_phase21_951378_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q21 : (rows.getD (base+21) []).take 5=[9,5,13,7,8])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1) :
    False := by
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 5 := aa
  have aone : a.val=1 := acut.trans cut21
  have q22 : (rows.getD (base+22) []).take 5=row22 := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) a.val).take 5 at e21
    simpa only [q21,aone,row22] using e21
  obtain ⟨f,fa,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 5 := fa
  have q23 : (rows.getD (base+23) []).take 5=row23 f := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) f.val).take 5 at e22
    simpa only [q22,row23] using e22
  obtain ⟨g,ga,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 5 := ga
  have q24 : (rows.getD (base+24) []).take 5=row24 f g := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at e23
    simpa only [q23,row24] using e23
  obtain ⟨h,ha,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 5 := ha
  have q25 : (rows.getD (base+25) []).take 4=row25 f g h := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at e24
    simpa only [q24,row25] using e24
  have q25literal : (rows.getD (base+25) []).take 4=
      [8,12,14,(row25 f g h).getD 3 0] := q25.trans (row25_shape f g h)
  have q25three : (rows.getD (base+25) []).take 3=[8,12,14] := by
    have cropped := congrArg (List.take 3) q25literal
    simpa only [List.take_take] using cropped
  have inherited := Terminal25OtherFourth.caps_phase25_fourteen_profile
    width rows hc base hb (width_four width hw) q25three
  have pairs0 := profile_pairs _ _ _ _ _ _ _ _ _ inherited
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let j : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4,
      Nat.lt_succ_of_le (ports25.2.2.2.2.1 4)⟩
  have jcut : j.val=highCarryAt (rows.getD (base+25) [])
      (scalarCarry (base+25)) 4 := rfl
  have value25 : (rows.getD (base+25) []).getD 3 0=(row25 f g h).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q25
  have pairs : FourthPairs ((row25 f g h).getD 3 0) j.val := by
    rw [value25] at pairs0
    rw [jcut]
    exact pairs0
  obtain ⟨_gzero,hone,jone,q24fixed,_q25fixed⟩ := certificate f g h j pairs
  have cut24 : highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 5=1 := hcut.symm.trans hone
  have cut25 : highCarryAt (rows.getD (base+25) [])
      (scalarCarry (base+25)) 4=1 := jcut.symm.trans jone
  exact caps_phase24_1431859_one_excluded width rows hc base hb hw
    (q24.trans q24fixed) cut24 cut25

theorem caps_low11_high13_eleven_phase21_eight_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (value21 : (rows.getD (base+21) []).getD 4 0=8) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have hw5 := width_five width hw6
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have bound : highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 5≤1 := ports21.2.2.2.2.1 5
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports21.1]; exact width_lt width hw5)
  rw [value21] at rec21
  have cut4 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=0 :=
    eight_carry_zero _ _ bound rec21
  have profile := Terminal17ElevenReturn.caps_low11_high13_eleven_return_closed
    width rows hc base hb k11 hentry h13one hv
  have q21four : (rows.getD (base+21) []).take 4=[9,5,13,7] := by
    rcases profile.reduced with p | p
    · exact p.2.2.2.1
    · exact False.elim (Nat.zero_ne_one (cut4.symm.trans p.2.1))
  have q21five : (rows.getD (base+21) []).take 5=[9,5,13,7,8] := by
    calc
      _ = (rows.getD (base+21) []).take 4 ++ [(rows.getD (base+21) []).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports21.1]; exact width_lt width hw5)
      _ = [9,5,13,7,8] := by rw [q21four,value21]; rfl
  rcases bit_cases _ bound with zero | one
  · exact zero
  · exact False.elim (caps_phase21_951378_one_excluded
      width rows hc base hb hw5 q21five one)

#print axioms caps_phase24_1431859_one_excluded
#print axioms caps_phase21_951378_one_excluded
#print axioms caps_low11_high13_eleven_phase21_eight_cut_zero
end W20ScalarT240.Terminal21SevenEight
