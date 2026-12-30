import P196.W20ScalarT240.Terminal17SixteenSeventhAlgebra
import P196.W20ScalarT240.Terminal17SixteenSixteenActual
import P196.W20ScalarT240.Terminal21EightFourteenSixth

namespace W20ScalarT240.Terminal17SixteenSeventh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).length=width :=
  (edge_ports width t _ _ (actual_edge width rows hc t ht)).1

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => x::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem quotient_at_six (q p : List Nat) (s c r : Nat)
    (hn : 6<q.length) (hq : q.take 7=p)
    (cut7 : highCarryAt q s 7=c) (cut6 : highCarryAt q s 6=r) :
    (p.getD 6 0+c)/10=r := by
  have value := take_value q p 7 6 (by decide) hq
  have recurrence : highCarryAt q s 6=(q.getD 6 0+highCarryAt q s 7)/10 :=
    highCarryAt_eq q s 6 hn
  rw [value,cut7,cut6] at recurrence
  exact recurrence.symm

def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal17SixteenSixteen.ActualProfile rows base ∧
  Terminal21EightFourteenSixth.ActualProfile rows base ∧
  ∃ z : Fin 19, ∃ a b c d : Fin 2,
    z.val=(rows.getD (base+17) []).getD 6 0 ∧
    a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 ∧
    b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7 ∧
    c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7 ∧
    d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7 ∧
    (rows.getD (base+17) []).take 7=[10,7,6,8,16,16,z.val] ∧
    (rows.getD (base+18) []).take 7=row18 z a ∧
    (rows.getD (base+19) []).take 7=row19 z a b ∧
    (rows.getD (base+20) []).take 7=row20 z a b c ∧
    (rows.getD (base+21) []).take 6=row21 z a b c d ∧
    Profile (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)
      z.val a.val b.val c.val d.val
      ((rows.getD (base+18) []).take 7) ((rows.getD (base+19) []).take 7)
      ((rows.getD (base+20) []).take 7) ((rows.getD (base+21) []).take 6)

theorem caps_phase17_sixteen_sixteen_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16]) :
    ActualProfile rows base := by
  have hw6 : 6≤width := Nat.le_trans (by decide) hw
  have prior := Terminal17SixteenSixteen.caps_phase17_sixteen_sixteen_profile
    width rows hc base hb hw6 q17six
  have prior_retained : Terminal17SixteenSixteen.ActualProfile rows base := prior
  have q21five : (rows.getD (base+21) []).take 5=[9,5,13,8,14] :=
    prior.1.2.2.2.2.2.2.1
  have late := Terminal21EightFourteenSixth.caps_phase21_eight_fourteen_sixth_profile
    width rows hc base hb hw6 q21five
  have late_retained : Terminal21EightFourteenSixth.ActualProfile rows base := late
  obtain ⟨w,_a6,_b6,_c6,_d6,wval,_ac6,_bc6,_cc6,_dc6,
    _q21six,_q22six,_q23six,_q24six,_q25five,lower⟩ := late.2
  have lower21 : 16≤(rows.getD (base+21) []).getD 5 0 := by
    simpa only [wval] using lower
  obtain ⟨r,s,t,u,rcut,_scut,tcut,ucut,route⟩ := prior.2
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let z0 := (rows.getD (base+17) []).getD 6 0
  have q17seven : (rows.getD (base+17) []).take 7=[10,7,6,8,16,16,z0] := by
    rw [take_succ_getD _ 6
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw),q17six]
    rfl
  have zb : z0≤18 :=
    ports17.2.2.1 z0 (List.mem_of_mem_take (by rw [q17seven]; simp))
  let Z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : Z.val=(rows.getD (base+17) []).getD 6 0 := rfl
  have q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,16,16,Z.val] := q17seven
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 7 := aa
  have q18 : (rows.getD (base+18) []).take 7=row18 Z a := by
    change (rows.getD (base+18) []).take 7=
      (step 17 ((rows.getD (base+17) []).take 7) a.val).take 7 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 7 := ba
  have q19 : (rows.getD (base+19) []).take 7=row19 Z a b := by
    change (rows.getD (base+19) []).take 7=
      (step 18 ((rows.getD (base+18) []).take 7) b.val).take 7 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 7 := ca
  have q20 : (rows.getD (base+20) []).take 7=row20 Z a b c := by
    change (rows.getD (base+20) []).take 7=
      (step 19 ((rows.getD (base+19) []).take 7) c.val).take 7 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 7 := da
  have q21 : (rows.getD (base+21) []).take 6=row21 Z a b c d := by
    change (rows.getD (base+21) []).take 6=
      (step 20 ((rows.getD (base+20) []).take 7) d.val).take 6 at e20
    simpa only [q20,row21] using e20
  have gate17 : (Z.val+a.val)/10=r.val :=
    quotient_at_six _ [10,7,6,8,16,16,Z.val] _ _ _
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      q17 acut.symm rcut.symm
  have gate19 : ((row19 Z a b).getD 6 0+c.val)/10=t.val :=
    quotient_at_six _ (row19 Z a b) _ _ _
      (by rw [row_length width rows hc (base+19) (phase_lt base 19 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      q19 ccut.symm tcut.symm
  have gate20 : ((row20 Z a b c).getD 6 0+d.val)/10=u.val :=
    quotient_at_six _ (row20 Z a b c) _ _ _
      (by rw [row_length width rows hc (base+20) (phase_lt base 20 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      q20 dcut.symm ucut.symm
  have value21 : (rows.getD (base+21) []).getD 5 0=(row21 Z a b c d).getD 5 0 :=
    take_value _ (row21 Z a b c d) 6 5 (by decide) q21
  have selected : Profile r.val Z.val a.val b.val c.val d.val
      (row18 Z a) (row19 Z a b) (row20 Z a b c) (row21 Z a b c d) := by
    rcases route with lo | hi
    · rw [lo.1]
      exact low_certificate Z a b c d (gate17.trans lo.1) (gate19.trans lo.2.1)
        (by simpa only [value21] using lower21)
    · rw [hi.1]
      exact high_certificate Z a b c d (gate17.trans hi.1) (gate19.trans hi.2.1)
        (gate20.trans hi.2.2.1) (by simpa only [value21] using lower21)
  refine ⟨prior_retained,late_retained,Z,a,b,c,d,zval,acut,bcut,ccut,dcut,
    q17,q18,q19,q20,q21,?_⟩
  simpa only [rcut,q18,q19,q20,q21] using selected

theorem caps_phase17_sixteen_sixteen_seventh_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16]) :
    PairCover ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) := by
  have result := caps_phase17_sixteen_sixteen_seventh_profile
    width rows hc base hb hw q17six
  obtain ⟨z,a,b,c,d,zval,acut,_bcut,_ccut,_dcut,_q17,_q18,_q19,_q20,_q21,selected⟩ :=
    result.2.2
  have cover := profile_seventh_cover _ _ _ _ _ _ _ _ _ _ selected
  simpa only [zval,acut] using cover

theorem caps_low11_phase13_seven_eleven_high_seventh_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    Terminal13SevenElevenHighSeventh.ActualProfile rows base ∧
    ActualProfile rows base := by
  have early := Terminal17SixteenSixteen.caps_low11_phase13_seven_eleven_high_late_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  have q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16] := by
    obtain ⟨_b,_d,_a7,_b7,_b6,_c7,_d7,_q13,_q14,_q15,_q16,q17⟩ := early.1.2
    exact q17
  have hw := Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
    width rows hc base hb k11 hentry hfifth
  exact ⟨early.1,caps_phase17_sixteen_sixteen_seventh_profile
    width rows hc base hb hw q17⟩

#print axioms caps_phase17_sixteen_sixteen_seventh_profile
#print axioms caps_phase17_sixteen_sixteen_seventh_cover
#print axioms caps_low11_phase13_seven_eleven_high_seventh_late_profile
end W20ScalarT240.Terminal17SixteenSeventh
