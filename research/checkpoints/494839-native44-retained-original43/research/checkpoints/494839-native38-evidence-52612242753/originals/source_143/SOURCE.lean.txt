import P196.W20ScalarT240.Terminal33SevenTwelveEightSmallFifthAlgebra
import P196.W20ScalarT240.Terminal29ThirteenSixteenFifthActual

namespace W20ScalarT240.Terminal33SevenTwelveEightSmallFifth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤37) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : ∃ x : Fin 10, ∃ A B C D : Fin 2,
    Terminal29ThirteenSixteenFifth.FourthProfile rows base x A B C D
  width_five : 5≤width
  zval : z.val=(rows.getD (base+33) []).getD 4 0
  small : z.val=2 ∨ z.val=3 ∨ z.val=4
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 5
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5
  ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4
  q33 : (rows.getD (base+33) []).take 5=[10,7,12,8,z.val]
  q34 : (rows.getD (base+34) []).take 5=row34 z.val a.val
  q35 : (rows.getD (base+35) []).take 5=row35 z.val a.val b.val
  q36 : (rows.getD (base+36) []).take 5=row36 z.val a.val b.val c.val
  q37 : (rows.getD (base+37) []).take 4=row37 z.val a.val b.val c.val d.val
  cut37three : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0
  gate37 : ((row37 z.val a.val b.val c.val d.val).getD 3 0+e.val)/10=0
  selected : Selection z.val a.val c.val e.val
    ((rows.getD (base+37) []).getD 2 0)
    ((rows.getD (base+37) []).getD 3 0)

theorem caps_phase33_seven_twelve_eight_small_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Fin 19) (small : z.val=2 ∨ z.val=3 ∨ z.val=4)
    (entry : (rows.getD (base+33) []).take 5=[10,7,12,8,z.val]) :
    ∃ a b c d e : Fin 2, ActualProfile width rows base z a b c d e := by
  have p33:=edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have hw : 5≤width := by
    have len:=congrArg List.length entry
    rw [List.length_take,p33.1] at len
    change min 5 width=5 at len
    omega
  have first3 : (rows.getD (base+33) []).take 3=[10,7,12] := by
    have h:=congrArg (fun q : List Nat => q.take 3) entry
    simpa only [List.take_take,show min 3 5=3 by decide] using h
  have fourth33 : (rows.getD (base+33) []).getD 3 0=8 :=
    take_value _ _ 5 3 (by decide) entry
  have zval : z.val=(rows.getD (base+33) []).getD 4 0 :=
    (take_value _ _ 5 4 (by decide) entry).symm
  obtain ⟨oldX,oldA,oldB,oldC,oldD,prior⟩:=
    Terminal29ThirteenSixteenFifth.caps_phase33_seven_twelve_large_fourth_profile
      width rows hc base hb first3 (by omega)
  have oldXeight : oldX.val=8 := prior.xval.trans fourth33
  have third37 : (rows.getD (base+37) []).getD 2 0=8 ∨
      (rows.getD (base+37) []).getD 2 0=9 := by
    have h:=prior.selected
    unfold Terminal29ThirteenSixteenFifth.FourRefined at h
    omega
  obtain ⟨u,x,A,B,C,D,v,w,future⟩:=prior.future37
  have uzero : u.val=0 := future.ucut.trans prior.cut37_two
  have xcases : x.val=8 ∨ x.val=9 := by
    simpa only [future.xval] using third37
  have Azero:=profile_eight_nine_cut_zero u.val x.val A.val B.val C.val v.val w.val
    _ _ _ _ future.reduced uzero xcases
  have cut37three : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0 :=
    future.acut.symm.trans Azero
  obtain ⟨a,ad,e33⟩:=caps_forward_prefix width rows hc base hb
    33 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5 := ad
  have q34 : (rows.getD (base+34) []).take 5=row34 z.val a.val := by
    change (rows.getD (base+34) []).take 5=
      (step 33 ((rows.getD (base+33) []).take 5) a.val).take 5 at e33
    simpa only [entry,row34] using e33
  obtain ⟨b,bd,e34⟩:=caps_forward_prefix width rows hc base hb
    34 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 5 := bd
  have q35 : (rows.getD (base+35) []).take 5=row35 z.val a.val b.val := by
    change (rows.getD (base+35) []).take 5=
      (step 34 ((rows.getD (base+34) []).take 5) b.val).take 5 at e34
    simpa only [q34,row35] using e34
  obtain ⟨c,cd,e35⟩:=caps_forward_prefix width rows hc base hb
    35 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5 := cd
  have q36 : (rows.getD (base+36) []).take 5=row36 z.val a.val b.val c.val := by
    change (rows.getD (base+36) []).take 5=
      (step 35 ((rows.getD (base+35) []).take 5) c.val).take 5 at e35
    simpa only [q35,row36] using e35
  obtain ⟨d,dd,e36⟩:=caps_forward_prefix width rows hc base hb
    36 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5 := dd
  have q37 : (rows.getD (base+37) []).take 4=row37 z.val a.val b.val c.val d.val := by
    change (rows.getD (base+37) []).take 4=
      (step 36 ((rows.getD (base+36) []).take 5) d.val).take 4 at e36
    simpa only [q36,row37] using e36
  have p37:=edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4,
    Nat.lt_succ_of_le (p37.2.2.2.2.1 4)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4 := rfl
  have rec37:=highCarryAt_eq (rows.getD (base+37) []) (scalarCarry (base+37)) 3
    (by rw [p37.1]; omega)
  have gate37 : ((row37 z.val a.val b.val c.val d.val).getD 3 0+e.val)/10=0 := by
    rw [take_value _ _ 4 3 (by decide) q37,←ecut] at rec37
    exact rec37.symm.trans cut37three
  have selected : Selection z.val a.val c.val e.val
      ((rows.getD (base+37) []).getD 2 0)
      ((rows.getD (base+37) []).getD 3 0) := by
    rw [take_value _ _ 4 2 (by decide) q37,take_value _ _ 4 3 (by decide) q37]
    exact certificate z a b c d e small gate37
  exact ⟨a,b,c,d,e,{
    prior:=⟨oldX,oldA,oldB,oldC,oldD,prior⟩
    width_five:=hw,zval:=zval,small:=small,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,ecut:=ecut
    q33:=entry,q34:=q34,q35:=q35,q36:=q36,q37:=q37
    cut37three:=cut37three,gate37:=gate37,selected:=selected }⟩

theorem caps_phase33_seven_twelve_eight_small_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Fin 19) (small : z.val=2 ∨ z.val=3 ∨ z.val=4)
    (entry : (rows.getD (base+33) []).take 5=[10,7,12,8,z.val]) :
    z.val=3 ∧ (rows.getD (base+37) []).getD 2 0=9 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0 ∧
    ((rows.getD (base+37) []).getD 3 0=7 ∨
      (rows.getD (base+37) []).getD 3 0=8 ∨
      (rows.getD (base+37) []).getD 3 0=9) := by
  obtain ⟨a,b,c,d,e,p⟩:=caps_phase33_seven_twelve_eight_small_fifth_profile
    width rows hc base hb z small entry
  have values:=selection_values z.val a.val c.val e.val
    ((rows.getD (base+37) []).getD 2 0) ((rows.getD (base+37) []).getD 3 0)
    (Nat.le_of_lt_succ c.isLt) p.selected
  exact ⟨values.1,values.2.1,p.cut37three,values.2.2⟩

#print axioms caps_phase33_seven_twelve_eight_small_fifth_profile
#print axioms caps_phase33_seven_twelve_eight_small_fifth_values
end W20ScalarT240.Terminal33SevenTwelveEightSmallFifth
