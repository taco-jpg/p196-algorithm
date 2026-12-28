import P196.W20ScalarT240.Terminal76TwoFourth
import P196.W20ScalarT240.Terminal73ThirdReturnActual
import P196.W20ScalarT240.Terminal73MiddleThird
import P196.W20ScalarT240.Terminal73IncomingTrap

/-! Necessary fourth-column profiles of the same actual phase73 third16.
The low-inlet return is attached to physical columns; the upper incoming
boundary is excluded by the already established persistent trap. -/
namespace W20ScalarT240.Terminal73SixteenBoundary
open ColumnNormalization Terminal73ThirdReturn Terminal76TwoFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem run_sixteen_fourth_equations
    (base width : Nat) (A B C D : List Nat)
    (s : Nat → Terminal73WholeSuffix.State)
    (hr : Terminal73WholeSuffix.Run base width A B C D s)
    (hw : 4 ≤ width) (hz : A.getD 2 0=16) (hwc : (s 3).hiC=1) :
    (s 3).hiA ≤ 1 ∧ (s 4).hiA ≤ 1 ∧ (s 4).hiB ≤ 1 ∧ (s 4).hiC ≤ 1 ∧
    (s 3).hiA=(A.getD 3 0+(s 4).hiA)/10 ∧
    B.getD 3 0=(A.getD 3 0+1)%10+(A.getD 3 0+(s 4).hiA)%10 ∧
    C.getD 3 0=(B.getD 3 0+1)%10+
      (13+(s 3).hiA+(B.getD 3 0+(s 4).hiB)/10)%10 ∧
    (C.getD 3 0+(s 4).hiC)/10=1 ∧
    D.getD 3 0=(C.getD 3 0+1)%10+(C.getD 3 0+(s 4).hiC)%10 := by
  have third := run_third_equations base width A B C D s hr
  rcases third with ⟨hu,hv,_hwc,eqB,eqC,_head,_dt⟩
  have b2 : B.getD 2 0=13+(s 3).hiA := by omega
  have c2 : C.getD 2 0=10+(s 3).hiA := by omega
  rcases hr with ⟨_hw,_lenA,_lenB,_lenC,_lenD,_prefixes,
    _tails,_initial,_terminal,_bounded,columns⟩
  have normalizedColumn2 : Terminal73WholeSuffix.Column (s 2) (s 3)
      (A.getD 2 0) (B.getD 2 0) (C.getD 2 0) (D.getD 2 0) :=
    columns 2 (by omega)
  rcases normalizedColumn2 with
    ⟨bound2,_bound3,_a2,_b2,_c2,_d2,
      la2,_ha2,_ab2,lb2,_hb2,_bc2,lc2,_hc2,_cd2,_ld2,_hd2,prev3⟩
  have normalizedColumn3 : Terminal73WholeSuffix.Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 3 0) (D.getD 3 0) :=
    columns 3 (by omega)
  rcases normalizedColumn3 with
    ⟨_bound3',bound4,_a3,_b3,_c3,_d3,
      _la3,ha3,ab3,_lb3,hb3,bc3,_lc3,hc3,cd3,_ld3,_hd3,_prev4⟩
  have la2b : (s 2).loA ≤ 1 := bound2.1
  have lb2b : (s 2).loB ≤ 1 := bound2.2.2.1
  have lc2b : (s 2).loC ≤ 1 := bound2.2.2.2.2.1
  have ha4b : (s 4).hiA ≤ 1 := bound4.2.1
  have hb4b : (s 4).hiB ≤ 1 := bound4.2.2.2.1
  have hc4b : (s 4).hiC ≤ 1 := bound4.2.2.2.2.2.1
  have lowA3 : (s 3).loA=1 := by omega
  have lowB3 : (s 3).loB=1 := by omega
  have lowC3 : (s 3).loC=1 := by omega
  rw [lowA3] at ab3
  rw [lowB3,prev3,b2,hb3] at bc3
  rw [lowC3] at cd3
  exact ⟨hu,ha4b,hb4b,hc4b,ha3,ab3,bc3,by omega,cd3⟩

theorem caps_sixteen_low_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5 ≤ width)
    (hz : (rows.getD (b+73) []).getD 2 0=16)
    (hu : highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 3=0) :
    (rows.getD (b+73) []).getD 3 0=8 ∧
    highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 4=1 ∧
    highCarryAt (rows.getD (b+75) []) (scalarCarry (b+75)) 4=1 ∧
    (rows.getD (b+76) []).getD 3 0=8 ∧
    (rows.getD ((b+80)%240) []).take 3=[17,12,9] := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := Terminal73WholeSuffix.actualState b A B C D
  have hr : Terminal73WholeSuffix.Run b width A B C D s :=
    Terminal73WholeSuffix.caps_run width rows hc b hb (by omega)
  have prof := (caps_profiles width rows hc b hb (by omega)).2.2.2.2.2 hz
  have hwc : (s 3).hiC=1 := prof.1
  have pt : D.getD 2 0=2+2*(s 3).hiA := prof.2
  have hi3 : (s 3).hiA=0 := hu
  have third : D.getD 2 0=2 := by omega
  have ret := caps_phase76_two_fourth_profile width rows hc b hb (by omega) third
  have band := Terminal73MiddleThird.caps_middle_fourth_band
    width rows hc b hb hw (by omega) (by omega)
  have bandlo := band.1
  have bandhi := band.2
  have ylo : 7 ≤ A.getD 3 0 := by
    change (rows.getD (b+73) []).getD 2 0-9 ≤ A.getD 3 0 at bandlo
    omega
  have yhi : A.getD 3 0 ≤ 18 := by
    change A.getD 3 0 ≤ (rows.getD (b+73) []).getD 2 0+2 at bandhi
    omega
  have equations := run_sixteen_fourth_equations b width A B C D s hr (by omega) hz hwc
  rcases equations with ⟨_ub,hbnd,kbnd,vbnd,ha,hd,he,hh,hf⟩
  rw [hi3] at he
  have forced := sixteen_low_fourth (A.getD 3 0) (B.getD 3 0)
    (C.getD 3 0) (D.getD 3 0) (s 4).hiA (s 4).hiB (s 4).hiC
    ylo yhi hbnd kbnd vbnd (by omega) hd (by simpa only [Nat.add_zero] using he)
    hh hf ret.1
  exact ⟨forced.1,forced.2.1,forced.2.2.1,forced.2.2.2.2.2,ret.2.2.2.2.2.2⟩

/-- The maximal incoming fourth18 forces the same persistent trap unless
the original row73 high carry at cut4 is0. -/
theorem incoming_run_sixteen_eighteen
    (base width : Nat) (A B C : List Nat)
    (s : Nat → Terminal73WholeIncoming.State)
    (hr : Terminal73WholeIncoming.Run base width A B C s)
    (hw : 5 ≤ width) (hz : C.getD 2 0=16) (hy : C.getD 3 0=18) :
    (s 5).hiC=0 := by
  have adjacent := Terminal73MiddleThird.incoming_run_middle_adjacent
    base width A B C s hr hw (by omega) (by omega)
  have predecessor := adjacent.1
  rcases hr with ⟨_hw,_lenA,_lenB,_lenC,_prefixes,_initial,
    _terminal,bounded,_first,columns⟩
  have normalizedIncoming3 : Terminal73WholeIncoming.Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 2 0) :=
    columns 3 (by decide) (by omega)
  rcases normalizedIncoming3 with
    ⟨bound3,bound4,_a3,_b3,_c2,_la3,_ha3,_ab3,
      lb3,_hb3,_bc3,_lc3,_hc3,prev4⟩
  have normalizedIncoming4 : Terminal73WholeIncoming.Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 3 0) :=
    columns 4 (by decide) (by omega)
  rcases normalizedIncoming4 with
    ⟨_bound4,bound5,_a4,b4bound,_c3,_la4,_ha4,_ab4,
      lb4,hb4,bc4,_lc4,_hc4,prev5⟩
  have lowB3 : (s 3).loB ≤ 1 := bound3.2.2.1
  have highB4 : (s 4).hiB ≤ 1 := bound4.2.2.2.1
  have highB5 : (s 5).hiB ≤ 1 := bound5.2.2.2.1
  have highC5 : (s 5).hiC ≤ 1 := bound5.2.2.2.2.2.1
  have b3 : B.getD 3 0=8 := by
    rcases predecessor with h8 | h17 <;> omega
  have inletB4 : (s 4).hiB=1 := by omega
  have lowB4 : (s 4).loB=0 := by omega
  have b4 : B.getD 4 0=9 := by omega
  have lowB5 : (s 5).loB=0 := by omega
  have inletB5 : (s 5).hiB=1 := by omega
  have delayed5 : (s 5).prevB=0 := by omega
  have noTrap : (s 5).hiC ≠ 1 := by
    intro hbad
    apply Terminal73IncomingTrap.run_no_trap base width A B C s
      ⟨_hw,_lenA,_lenB,_lenC,_prefixes,_initial,
        _terminal,bounded,_first,columns⟩ 5 (by decide) (by omega)
    exact ⟨lowB5,inletB5,hbad,delayed5⟩
  omega

theorem caps_sixteen_eighteen_inlet
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5 ≤ width)
    (hz : (rows.getD (b+73) []).getD 2 0=16)
    (hy : (rows.getD (b+73) []).getD 3 0=18) :
    highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 4=0 := by
  exact incoming_run_sixteen_eighteen b width
    (rows.getD (b+71) []) (rows.getD (b+72) []) (rows.getD (b+73) [])
    (Terminal73WholeIncoming.actualState b
      (rows.getD (b+71) []) (rows.getD (b+72) []) (rows.getD (b+73) []))
    (Terminal73WholeIncoming.caps_run width rows hc b hb (by omega)) hw hz hy

#print axioms run_sixteen_fourth_equations
#print axioms caps_sixteen_low_profile
#print axioms incoming_run_sixteen_eighteen
#print axioms caps_sixteen_eighteen_inlet
end W20ScalarT240.Terminal73SixteenBoundary
