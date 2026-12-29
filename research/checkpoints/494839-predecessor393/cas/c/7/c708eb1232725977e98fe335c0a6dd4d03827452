import P196.W20ScalarT240.Terminal13SevenElevenTwelveNinthAlgebra
import P196.W20ScalarT240.Terminal13SevenElevenEighthActual
import P196.W20ScalarT240.Terminal13LowSevenNine

namespace W20ScalarT240.Terminal13SevenElevenTwelveNinth
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤20) : base+t<240 := by omega

private theorem predecessor18 (base : Nat) : base+18-1=base+17 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤19) :
    edgeB width (base+t) (rows.getD (base+t) [])
      (rows.getD (base+(t+1)) [])=true := by
  have h := actual_edge width rows hc (base+t) (phase_lt base t hb (by omega))
  simpa only [Nat.add_assoc,Nat.mod_eq_of_lt (phase_lt base (t+1) hb (by omega))] using h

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

private theorem prefix_width (q p : List Nat) (width n : Nat)
    (hlen : q.length=width) (plen : p.length=n) (hq : q.take n=p) : n≤width := by
  have lengths := congrArg List.length hq
  rw [List.length_take,hlen,plen] at lengths
  omega

private theorem quotient_at (q p : List Nat) (s n i c r : Nat)
    (hi : i<n) (hn : i<q.length) (hq : q.take n=p)
    (hnext : highCarryAt q s (i+1)=c) (hhere : highCarryAt q s i=r) :
    (p.getD i 0+c)/10=r := by
  have value := take_value q p n i hi hq
  have recurrence : highCarryAt q s i=(q.getD i 0+highCarryAt q s (i+1))/10 :=
    highCarryAt_eq q s i hn
  rw [value,hnext,hhere] at recurrence
  exact recurrence.symm

private theorem nine_forces_one (a : Fin 2) (h : (9+a.val)/10=1) : a.val=1 := by
  have bound : a.val≤1 := Nat.le_of_lt_succ a.isLt
  omega

private theorem eight_forces_both (b c : Fin 2)
    (h : (8+b.val+c.val)/10=1) : b.val=1 ∧ c.val=1 := by
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  omega

/-- The phase18 high dead end uses the original phase17/18/19 rows,
including the nonadvancing phase19 cut8 and the shared phase17 endpoint. -/
theorem caps_phase17_sixteen_eight_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+17) []).take 8=[10,7,6,8,16,16,8,9]) : False := by
  have edge17 := caps_edge width rows hc base 17 hb (by decide)
  have edge18 := caps_edge width rows hc base 18 hb (by decide)
  have ports17 := edge_ports width (base+17) _ _ edge17
  have ports18 := edge_ports width (base+18) _ _ edge18
  have ports19 := edge_ports width (base+19) _ _
    (caps_edge width rows hc base 19 hb (by decide))
  have hw8 : 8≤width :=
    prefix_width _ [10,7,6,8,16,16,8,9] width 8 ports17.1 rfl hentry
  have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,16,16] := by
    have crop := congrArg (fun p : List Nat => p.take 6) hentry
    simpa only [List.take_take] using crop
  have prior := Terminal17SixteenSeventh.caps_phase17_sixteen_sixteen_seventh_profile
    width rows hc base hb (Nat.le_trans (by decide : 7≤8) hw8) q17six
  obtain ⟨z,a7,b7,c7,d7,zval,acut7,_bcut7,ccut7,_dcut7,
    _q17seven,_q18seven,_q19seven,_q20seven,_q21six,selected⟩ := prior.2.2
  have zEight : z.val=8 := zval.trans
    (take_value _ [10,7,6,8,16,16,8,9] 8 6 (by decide) hentry)
  have eightPorts := seventh_eight_ports
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)
    a7.val b7.val c7.val d7.val _ _ _ _
    (by simpa only [zEight] using selected)
  have high17seven : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1 :=
    acut7.symm.trans eightPorts.1
  have high19seven : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1 :=
    ccut7.symm.trans eightPorts.2
  obtain ⟨a,aa,forward17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := aa
  have gate17 : (9+a.val)/10=1 :=
    quotient_at _ [10,7,6,8,16,16,8,9] _ 8 7 _ _ (by decide)
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
      hentry acut.symm high17seven
  have aOne := nine_forces_one a gate17
  have high17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1 :=
    acut.symm.trans aOne
  have q18 : (rows.getD (base+18) []).take 8=[1,15,12,17,13,13,18,9] := by
    change (rows.getD (base+18) []).take 8=
      (step 17 ((rows.getD (base+17) []).take 8) a.val).take 8 at forward17
    rw [hentry,aOne] at forward17
    exact forward17.trans step17_eight_nine
  obtain ⟨b,bb,forward18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 8 (by decide) hw8 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8 := bb
  have q19 : (rows.getD (base+19) []).take 8=[6,7,9,11,12,8,13,8+b.val] := by
    change (rows.getD (base+19) []).take 8=
      (step 18 ((rows.getD (base+18) []).take 8) b.val).take 8 at forward18
    rw [q18] at forward18
    exact forward18.trans (step18_eight_nine b)
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8,
    Nat.lt_succ_of_le (ports19.2.2.2.2.1 8)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8 := rfl
  have gate19 : (8+b.val+c.val)/10=1 :=
    quotient_at _ [6,7,9,11,12,8,13,8+b.val] _ 8 7 _ _ (by decide)
      (by rw [ports19.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
      q19 ccut.symm high19seven
  have both := eight_forces_both b c gate19
  have high18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=1 :=
    bcut.symm.trans both.1
  have high19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=1 :=
    ccut.symm.trans both.2
  have low17 : lowCarryAt (rows.getD (base+17) [])
      (leftLow (base+17) (cut (base+17))) 8=0 := by
    unfold lowCarryAt
    rw [hentry]
    rcases hb with rfl | rfl | rfl <;> decide
  have low18 : lowCarryAt (rows.getD (base+18) [])
      (leftLow (base+18) (cut (base+18))) 8=1 := by
    unfold lowCarryAt
    rw [q18]
    rcases hb with rfl | rfl | rfl <;> decide
  have value18 : (rows.getD (base+18) []).getD 7 0=9 :=
    take_value _ [1,15,12,17,13,13,18,9] 8 7 (by decide) q18
  have digit18 : highDigitAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7=0 := by
    rw [highDigitAt_eq _ _ 7
      (by rw [ports18.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)]
    change ((rows.getD (base+18) []).getD 7 0+
      highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8)%10=0
    rw [value18,high18]
  have prevIndex := predecessor18 base
  have nextIndex : (base+18+1)%240=base+19 := by
    simpa only [Nat.add_assoc] using Nat.mod_eq_of_lt (phase_lt base 19 hb (by decide))
  exact Terminal13LowSevenNine.shifted_no_high_dead_end width (base+18)
    (rows.getD (base+17) []) (rows.getD (base+18) []) (rows.getD (base+19) [])
    (by simpa only [prevIndex] using edge17) edge18
    (by rw [prevIndex]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rw [prevIndex]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    8 (by decide) hw8 (by simpa only [prevIndex] using low17)
    (by simpa only [prevIndex] using high17) low18 high18
    (by simpa only [nextIndex] using high19) digit18

def ActualProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal13SevenElevenEighth.ActualProfile rows base k11 ∧
  ∃ z : Fin 19, ∃ a b c d e : Fin 2,
    z.val=(rows.getD (base+13) []).getD 8 0 ∧
    a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9 ∧
    c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 ∧
    e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 ∧
    (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,12,z.val] ∧
    (rows.getD (base+14) []).take 9=row14 z.val a ∧
    (rows.getD (base+15) []).take 9=row15 z.val a b ∧
    (rows.getD (base+16) []).take 9=row16 z.val a b c ∧
    (rows.getD (base+17) []).take 8=row17 z.val a b c d ∧
    Profile z.val a.val b.val c.val d.val e.val
      ((rows.getD (base+14) []).take 9) ((rows.getD (base+15) []).take 9)
      ((rows.getD (base+16) []).take 9) ((rows.getD (base+17) []).take 8)

theorem caps_low11_phase13_seven_eleven_twelve_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12) :
    9≤width ∧ ActualProfile rows base k11 := by
  obtain ⟨hw9,prior⟩ :=
    Terminal13SevenElevenEighth.caps_low11_phase13_seven_eleven_high_eighth_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut
  have retained : Terminal13SevenElevenEighth.ActualProfile rows base k11 := prior
  obtain ⟨x,a8,b8,c8,d8,e7,xval,acut8,_bcut8,ccut8,_dcut8,ecut7,
    q13eight,_q14eight,_q15eight,_q16eight,_q17seven,selected⟩ := prior.2.2
  have xTwelve : x.val=12 := xval.trans heighth
  have oldPorts := prior_twelve_ports _ _ _ _ _ _ _ _ _ _ selected xTwelve
  have high13eight : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=0 :=
    acut8.symm.trans oldPorts.1
  have high15eight : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=0 :=
    ccut8.symm.trans oldPorts.2.1
  have high17seven : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1 :=
    ecut7.symm.trans oldPorts.2.2
  have q13eight' : (rows.getD (base+13) []).take 8=[8,6,6,8,7,11,9,12] := by
    simpa only [xTwelve] using q13eight
  have ports13 := edge_ports width (base+13) _ _
    (caps_edge width rows hc base 13 hb (by decide))
  have ports15 := edge_ports width (base+15) _ _
    (caps_edge width rows hc base 15 hb (by decide))
  have ports17 := edge_ports width (base+17) _ _
    (caps_edge width rows hc base 17 hb (by decide))
  let z0 := (rows.getD (base+13) []).getD 8 0
  have q13nine : (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,12,z0] := by
    rw [take_succ_getD _ 8
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9),q13eight']
    rfl
  have zbound : z0≤18 :=
    ports13.2.2.1 z0 (List.mem_of_mem_take (by rw [q13nine]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zbound⟩
  have zval : z.val=(rows.getD (base+13) []).getD 8 0 := rfl
  have q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,12,z.val] := q13nine
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 := aa
  have q14 : (rows.getD (base+14) []).take 9=row14 z.val a := by
    change (rows.getD (base+14) []).take 9=
      (step 13 ((rows.getD (base+13) []).take 9) a.val).take 9 at forward13
    simpa only [q13,row14] using forward13
  obtain ⟨b,bb,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9 := bb
  have q15 : (rows.getD (base+15) []).take 9=row15 z.val a b := by
    change (rows.getD (base+15) []).take 9=
      (step 14 ((rows.getD (base+14) []).take 9) b.val).take 9 at forward14
    simpa only [q14,row15] using forward14
  obtain ⟨c,cc,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9 := cc
  have q16 : (rows.getD (base+16) []).take 9=row16 z.val a b c := by
    change (rows.getD (base+16) []).take 9=
      (step 15 ((rows.getD (base+15) []).take 9) c.val).take 9 at forward15
    simpa only [q15,row16] using forward15
  obtain ⟨d,dd,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 := dd
  have q17 : (rows.getD (base+17) []).take 8=row17 z.val a b c d := by
    change (rows.getD (base+17) []).take 8=
      (step 16 ((rows.getD (base+16) []).take 9) d.val).take 8 at forward16
    simpa only [q16,row17] using forward16
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 8)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := rfl
  have gate13 : (z.val+a.val)/10=0 :=
    quotient_at _ [8,6,6,8,7,11,9,12,z.val] _ 9 8 _ _ (by decide)
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
      q13 acut.symm high13eight
  have gate15 : ((row15 z.val a b).getD 8 0+c.val)/10=0 :=
    quotient_at _ (row15 z.val a b) _ 9 8 _ _ (by decide)
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
      q15 ccut.symm high15eight
  have gate17 : ((row17 z.val a b c d).getD 7 0+e.val)/10=1 :=
    quotient_at _ (row17 z.val a b c d) _ 8 7 _ _ (by decide)
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 7<9) hw9)
      q17 ecut.symm high17seven
  have profile := certificate z.val a b c d e gate13 gate15 gate17
  have actualProfile : Profile z.val a.val b.val c.val d.val e.val
      ((rows.getD (base+14) []).take 9) ((rows.getD (base+15) []).take 9)
      ((rows.getD (base+16) []).take 9) ((rows.getD (base+17) []).take 8) := by
    simpa only [q14,q15,q16,q17] using profile
  exact ⟨hw9,retained,z,a,b,c,d,e,zval,acut,bcut,ccut,dcut,ecut,
    q13,q14,q15,q16,q17,actualProfile⟩

theorem caps_low11_phase13_seven_eleven_twelve_ninth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12) :
    9≤width ∧ ActualProfile rows base k11 ∧
    ReducedProfile ((rows.getD (base+13) []).getD 8 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)
      ((rows.getD (base+14) []).take 9) ((rows.getD (base+15) []).take 9)
      ((rows.getD (base+16) []).take 9) ((rows.getD (base+17) []).take 8) := by
  obtain ⟨hw,prior⟩ := caps_low11_phase13_seven_eleven_twelve_ninth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have retained : ActualProfile rows base k11 := prior
  obtain ⟨z,a,b,c,d,e,zval,acut,_bcut,ccut,_dcut,_ecut,
    _q13,_q14,_q15,_q16,_q17,selected⟩ := prior.2
  have excluded : (rows.getD (base+17) []).take 8≠[10,7,6,8,16,16,8,9] := by
    intro impossible
    exact caps_phase17_sixteen_eight_nine_excluded width rows hc base hb impossible
  have reduced := profile_reduce _ _ _ _ _ _ _ _ _ _ selected excluded
  refine ⟨hw,retained,?_⟩
  simpa only [zval,acut,ccut] using reduced

theorem caps_low11_phase13_seven_eleven_twelve_ninth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12) :
    (((rows.getD (base+13) []).getD 8 0=1 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1) ∨
     ((rows.getD (base+13) []).getD 8 0=6 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=0)) := by
  have result := caps_low11_phase13_seven_eleven_twelve_ninth_refined
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  exact reduced_pairs _ _ _ _ _ _ _ result.2.2

#print axioms caps_phase17_sixteen_eight_nine_excluded
#print axioms caps_low11_phase13_seven_eleven_twelve_ninth_profile
#print axioms caps_low11_phase13_seven_eleven_twelve_ninth_refined
#print axioms caps_low11_phase13_seven_eleven_twelve_ninth_cover
end W20ScalarT240.Terminal13SevenElevenTwelveNinth
