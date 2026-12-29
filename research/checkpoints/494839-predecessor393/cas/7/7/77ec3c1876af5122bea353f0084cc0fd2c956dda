import P196.W20ScalarT240.Terminal17ElevenThreeAlgebra
import P196.W20ScalarT240.Terminal17ElevenReturnProfile
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal17ElevenThree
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
    (hs : s≤21) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+20)-1=base+19 ∧ (base+19+1)%240=base+20 ∧
    (base+20+1)%240=base+21 ∧ base+19<240 ∧ base+20<240 ∧
    clock ((base+20)-1)=0 ∧ advance ((base+20)-1)≠1 ∧
    clock (base+20)=1 ∧ advance (base+20)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem width_lt (width : Nat) (hw : 6≤width) : 5<width := by omega
private theorem width_lt_four (width : Nat) (hw : 6≤width) : 4<width := by omega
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

private theorem low_exit_one (l : Nat) (hl : l≤1) :
    (norm [12,15,9,3,13,9] l).2=1 := by
  rcases bit_cases l hl with rfl | rfl <;> rfl

theorem caps_phase20_121593139_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q20 : (rows.getD (base+20) []).take 6=[12,15,9,3,13,9])
    (cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0) :
    False := by
  obtain ⟨prev,next19,next20,lt19,lt20,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+19) lt19
  have edgeA : edgeB width ((base+20)-1) (rows.getD (base+19) [])
      (rows.getD (base+20) [])=true := by
    simpa only [prev,next19] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+20) lt20
  have edgeB' : edgeB width (base+20) (rows.getD (base+20) [])
      (rows.getD (base+21) [])=true := by
    simpa only [next20] using edgeB0
  have lo : lowCarryAt (rows.getD (base+20) [])
      (leftLow (base+20) (cut (base+20))) 6=1 := by
    change (norm ((rows.getD (base+20) []).take 6)
      (leftLow (base+20) (cut (base+20)))).2=1
    rw [q20]
    exact low_exit_one _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+20) (rows.getD (base+20) [])
    (rows.getD (base+21) []) edgeB'
  have value20 : (rows.getD (base+20) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q20
  have prevB : highDigitAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 (by rw [ports.1]; exact width_lt width hw)]
    change ((rows.getD (base+20) []).getD 5 0+
      highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6)%10=9
    rw [value20,cut20]
  have nextCut : highCarryAt (rows.getD (base+21) [])
      (scalarCarry ((base+20+1)%240)) (6-1)=0 := by
    simpa only [next20] using cut21
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    6 (by decide) hw lo cut20 nextCut prevB

theorem caps_phase20_thirteen_phase21_three_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q20 : (rows.getD (base+20) []).take 5=[12,15,9,3,13])
    (value21 : (rows.getD (base+21) []).getD 4 0=3)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0) :
    False := by
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  let z : Nat := (rows.getD (base+20) []).getD 5 0
  have q20six : (rows.getD (base+20) []).take 6=[12,15,9,3,13,z] := by
    calc
      _ = (rows.getD (base+20) []).take 5 ++ [z] :=
        take_succ_getD _ 5 (by rw [ports20.1]; exact width_lt width hw)
      _ = [12,15,9,3,13,z] := by rw [q20]; rfl
  have zb : z≤18 := ports20.2.2.1 z (List.mem_of_mem_take (by rw [q20six]; simp))
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6 := da
  have q21 : (rows.getD (base+21) []).take 5=row21 Z d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at e20
    simpa only [q20six,row21] using e20
  have output : (row21 Z d).getD 4 0=3 :=
    (take_value _ _ 5 4 (by decide) q21).symm.trans value21
  have fixed := certificate Z d output
  have z9 : z=9 := fixed.1
  have q20literal : (rows.getD (base+20) []).take 6=[12,15,9,3,13,9] := by
    simpa only [z9] using q20six
  have cut20 : highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6=0 := dcut.symm.trans fixed.2
  exact caps_phase20_121593139_zero_excluded width rows hc base hb hw
    q20literal cut20 cut21

theorem caps_low11_high13_eleven_phase21_three_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (value21 : (rows.getD (base+21) []).getD 4 0=3) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1 := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have bound : highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 5≤1 := ports21.2.2.2.2.1 5
  rcases bit_cases _ bound with zero | one
  · have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
        ((rows.getD (base+21) []).getD 4 0+
          highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
      highCarryAt_eq _ _ 4 (by rw [ports21.1]; exact width_lt_four width hw)
    rw [value21,zero] at rec21
    have cut4 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=0 := rec21
    have prior := Terminal17ElevenReturn.caps_low11_high13_eleven_return_profile
      width rows hc base hb k11 hentry h13one hv
    have up := prior.upstream
    unfold Terminal17ElevenHighFifth.ActualProfile at up
    rw [hv,prior.cut17,cut4] at up
    have q20 : (rows.getD (base+20) []).take 5=[12,15,9,3,13] :=
      profile_twenty_of_zero _ _ _ _ _ _ _ up
    exact False.elim (caps_phase20_thirteen_phase21_three_zero_excluded
      width rows hc base hb hw q20 value21 zero)
  · exact one

#print axioms caps_phase20_121593139_zero_excluded
#print axioms caps_phase20_thirteen_phase21_three_zero_excluded
#print axioms caps_low11_high13_eleven_phase21_three_cut_one
end W20ScalarT240.Terminal17ElevenThree
