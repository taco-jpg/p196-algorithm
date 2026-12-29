import P196.W20ScalarT240.Terminal21EightReturnCarryAlgebra
import P196.W20ScalarT240.Terminal29NineFifthActual

namespace W20ScalarT240.Terminal21EightReturnCarry
open ColumnNormalization Terminal76Boundary ActualPrefixForward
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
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

private theorem carry_one_of_ten (v h r : Nat)
    (hv : 10≤v) (hr : r≤1) (eqn : r=(v+h)/10) : r=1 := by
  omega

private theorem zero_from_five (y z : Nat)
    (value : y=5+z) (five : y=5) : z=0 := by
  omega

structure CarryProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+21) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,x.val]
  q22 : (rows.getD (base+22) []).take 8=row22 x a
  q23 : (rows.getD (base+23) []).take 8=row23 x a b
  q24 : (rows.getD (base+24) []).take 8=row24 x a b c
  q25 : (rows.getD (base+25) []).take 7=row25 x a b c d
  selected : FiveSelection x.val a.val c.val
    ((rows.getD (base+23) []).getD 7 0) ((rows.getD (base+25) []).getD 6 0)
  low21seven : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=0
  low23seven : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0
  high25six : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1

theorem caps_phase21_eight_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (hentry : (rows.getD (base+21) []).take 7=[9,5,13,8,14,16,8])
    (hsix : (rows.getD (base+25) []).getD 5 0=5) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, CarryProfile rows base x a b c d e := by
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let x0 := (rows.getD (base+21) []).getD 7 0
  have raw21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,x0] := by
    rw [take_succ_getD _ 7
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8),hentry]
    rfl
  have xb : x0≤18 := ports21.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw21]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+21) []).getD 7 0 := rfl
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,x.val] := raw21
  obtain ⟨a,aa,forward21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8 := aa
  have q22 : (rows.getD (base+22) []).take 8=row22 x a := by
    change (rows.getD (base+22) []).take 8=
      (step 21 ((rows.getD (base+21) []).take 8) a.val).take 8 at forward21
    simpa only [q21,row22] using forward21
  obtain ⟨b,bb,forward22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 8 (by decide) hw8 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8 := bb
  have q23 : (rows.getD (base+23) []).take 8=row23 x a b := by
    change (rows.getD (base+23) []).take 8=
      (step 22 ((rows.getD (base+22) []).take 8) b.val).take 8 at forward22
    simpa only [q22,row23] using forward22
  obtain ⟨c,cc,forward23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 8 (by decide) hw8 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := cc
  have q24 : (rows.getD (base+24) []).take 8=row24 x a b c := by
    change (rows.getD (base+24) []).take 8=
      (step 23 ((rows.getD (base+23) []).take 8) c.val).take 8 at forward23
    simpa only [q23,row24] using forward23
  obtain ⟨d,dd,forward24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 8 (by decide) hw8 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8 := dd
  have q25 : (rows.getD (base+25) []).take 7=row25 x a b c d := by
    change (rows.getD (base+25) []).take 7=
      (step 24 ((rows.getD (base+24) []).take 8) d.val).take 7 at forward24
    simpa only [q24,row25] using forward24
  have sixout : (row25 x a b c d).getD 5 0=5 :=
    (take_value _ _ 7 5 (by decide) q25).symm.trans hsix
  have scalar := five_selection x a b c d sixout
  have value23 := take_value _ _ 8 7 (by decide) q23
  have value25 := take_value _ _ 7 6 (by decide) q25
  have selected : FiveSelection x.val a.val c.val
      ((rows.getD (base+23) []).getD 7 0) ((rows.getD (base+25) []).getD 6 0) := by
    rw [value23,value25]
    exact scalar
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 7)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7 := rfl
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=
      (x.val+a.val)/10 := by
    simpa only [xval,acut] using
      highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21)) 7
        (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
  have low21seven : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=0 :=
    rec21.trans selected.1
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=
      ((rows.getD (base+23) []).getD 7 0+c.val)/10 := by
    simpa only [ccut] using
      highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 7
        (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
  have low23seven : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0 :=
    rec23.trans selected.2.1
  have rec25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=
      ((rows.getD (base+25) []).getD 6 0+e.val)/10 := by
    simpa only [ecut] using
      highCarryAt_eq (rows.getD (base+25) []) (scalarCarry (base+25)) 6
        (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
  have lower : 10≤(rows.getD (base+25) []).getD 6 0 := selected.2.2.2.1
  have bound := ports25.2.2.2.2.1 6
  have high25six : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 :=
    carry_one_of_ten _ e.val _ lower bound rec25
  exact ⟨x,a,b,c,d,e,{
    xval := xval,acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,ecut := ecut,
    q21 := q21,q22 := q22,q23 := q23,q24 := q24,q25 := q25,
    selected := selected,low21seven := low21seven,low23seven := low23seven,high25six := high25six }⟩

private theorem five_profile_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (k11 : Fin 2)
    (prior : Terminal17EightTenNinthReturn.OriginalProfile rows base k11)
    (hsix : (rows.getD (base+25) []).getD 5 0=5) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, CarryProfile rows base x a b c d e := by
  obtain ⟨n,A,B,C,D,E,F,G,H,returned⟩ := prior.2
  have entry21 : (rows.getD (base+21) []).take 7=[9,5,13,8,14,16,8] := by
    rcases returned.selected with eight | nine
    · simpa only [List.take_take] using eight.1
    · have zero25 : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] := by
        simpa only [List.take_take] using nine.2
      have value := take_value _ _ 6 5 (by decide) zero25
      change (rows.getD (base+25) []).getD 5 0=0 at value
      exact False.elim ((by decide : (0 : Nat)≠5) (value.symm.trans hsix))
  exact caps_phase21_eight_five_profile width rows hc base hb hw8 entry21 hsix

structure MiddleCarryProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 3) (a b c d : Fin 2) : Prop where
  prior : Terminal29NineFifth.MiddleProfile rows base z a b c d
  high25six : a.val=1
  selected : ReducedMiddleSelection z.val c.val ((rows.getD (base+29) []).getD 4 0)

structure OriginalCarryProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal29NineFifth.OriginalProfile rows base k11
  five_carry : (rows.getD (base+25) []).getD 5 0=5 →
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, CarryProfile rows base x a b c d e
  middle : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨
    ∃ z : Fin 3, ∃ a b c d : Fin 2, MiddleCarryProfile rows base z a b c d

theorem caps_low11_phase13_twelve_six_carry_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ OriginalCarryProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal29NineFifth.caps_low11_phase13_twelve_six_one_middle_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have five_carry : (rows.getD (base+25) []).getD 5 0=5 →
      ∃ x : Fin 19, ∃ a b c d e : Fin 2, CarryProfile rows base x a b c d e :=
    fun hs => five_profile_of_return width rows hc base hb
      (Nat.le_trans (by decide : 8≤11) hw) k11 prior.1 hs
  refine ⟨hw,{prior := prior,five_carry := five_carry,middle := ?_}⟩
  rcases prior.2 with zero | middle
  · exact Or.inl zero
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have five_high : z.val=0 → a.val=1 := by
      intro hz
      have value := take_value _ _ 6 5 (by decide) p.q25
      change (rows.getD (base+25) []).getD 5 0=5+z.val at value
      rw [hz,Nat.add_zero] at value
      obtain ⟨x,A,B,C,D,E,carried⟩ := five_carry value
      exact p.acut.trans carried.high25six
    have reduced := remove_zero_inlet z.val a.val c.val _ p.selected five_high
    exact Or.inr ⟨z,a,b,c,d,{prior := p,high25six := reduced.1,selected := reduced.2}⟩

theorem caps_low11_phase13_twelve_six_five_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=5) :
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 ∧
    (rows.getD (base+29) []).getD 4 0=9 ∧
    (rows.getD (base+33) []).take 4=[10,1,1,10] := by
  obtain ⟨_hw,profile⟩ := caps_low11_phase13_twelve_six_carry_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  rcases profile.middle with zero | middle
  · have value := take_value _ _ 6 5 (by decide) zero
    change (rows.getD (base+25) []).getD 5 0=0 at value
    exact False.elim ((by decide : (0 : Nat)≠5) (value.symm.trans hsix25))
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have value := take_value _ _ 6 5 (by decide) p.prior.q25
    change (rows.getD (base+25) []).getD 5 0=5+z.val at value
    have hz : z.val=0 := zero_from_five _ _ value hsix25
    have chosen := reduced_zero z.val c.val _ p.selected hz
    have low := p.prior.low_branch (Or.inr chosen.2)
    exact ⟨p.prior.acut.symm.trans p.high25six,p.prior.ccut.symm.trans chosen.1,chosen.2,low.2.2.2⟩

#print axioms caps_phase21_eight_five_profile
#print axioms caps_low11_phase13_twelve_six_carry_profile
#print axioms caps_low11_phase13_twelve_six_five_ports
end W20ScalarT240.Terminal21EightReturnCarry
