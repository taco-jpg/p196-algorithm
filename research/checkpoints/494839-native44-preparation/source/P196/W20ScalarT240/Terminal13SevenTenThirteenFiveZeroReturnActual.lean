import P196.W20ScalarT240.Terminal13SevenTenThirteenFiveZeroReturnAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenFiveTenthActual
import P196.W20ScalarT240.Terminal33SevenTwelveEightSmallFifthActual

namespace W20ScalarT240.Terminal13SevenTenThirteenFiveZeroReturn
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

structure ZeroProfile (rows : List (List Nat)) (base : Nat) (a b c d : Fin 2) : Prop where
  q21 : (rows.getD (base+21) []).take 9=[9,5,13,7,8,6,7,5,0]
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9
  azero : a.val=0
  q22 : (rows.getD (base+22) []).take 9=zero22
  q23 : (rows.getD (base+23) []).take 9=zero23 b.val
  q24 : (rows.getD (base+24) []).take 9=zero24 b.val c.val
  q25 : (rows.getD (base+25) []).take 8=zero25 b.val c.val d.val
  literal25 : (rows.getD (base+25) []).take 8=[8,12,14,13,9,9,11,5+c.val]

theorem caps_phase21_five_zero_ninth_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (entry : (rows.getD (base+21) []).take 9=[9,5,13,7,8,6,7,5,0])
    (cut_source : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0) :
    ∃ a b c d : Fin 2, ZeroProfile rows base a b c d := by
  obtain ⟨a,ad,e21⟩:=caps_forward_prefix width rows hc base hb
    21 (by decide) 9 (by decide) hw 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9 := ad
  have azero : a.val=0 := acut.trans cut_source
  have q22 : (rows.getD (base+22) []).take 9=zero22 := by
    change (rows.getD (base+22) []).take 9=
      (step 21 ((rows.getD (base+21) []).take 9) a.val).take 9 at e21
    simpa only [entry,azero,zero22] using e21
  obtain ⟨b,bd,e22⟩:=caps_forward_prefix width rows hc base hb
    22 (by decide) 9 (by decide) hw 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9 := bd
  have q23 : (rows.getD (base+23) []).take 9=zero23 b.val := by
    change (rows.getD (base+23) []).take 9=
      (step 22 ((rows.getD (base+22) []).take 9) b.val).take 9 at e22
    simpa only [q22,zero23] using e22
  obtain ⟨c,cd,e23⟩:=caps_forward_prefix width rows hc base hb
    23 (by decide) 9 (by decide) hw 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9 := cd
  have q24 : (rows.getD (base+24) []).take 9=zero24 b.val c.val := by
    change (rows.getD (base+24) []).take 9=
      (step 23 ((rows.getD (base+23) []).take 9) c.val).take 9 at e23
    simpa only [q23,zero24] using e23
  obtain ⟨d,dd,e24⟩:=caps_forward_prefix width rows hc base hb
    24 (by decide) 9 (by decide) hw 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9 := dd
  have q25 : (rows.getD (base+25) []).take 8=zero25 b.val c.val d.val := by
    change (rows.getD (base+25) []).take 8=
      (step 24 ((rows.getD (base+24) []).take 9) d.val).take 8 at e24
    simpa only [q24,zero25] using e24
  have literal25 : (rows.getD (base+25) []).take 8=[8,12,14,13,9,9,11,5+c.val] :=
    q25.trans (zero_trace b c d)
  exact ⟨a,b,c,d,{
    q21:=entry,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,azero:=azero
    q22:=q22,q23:=q23,q24:=q24,q25:=q25,literal25:=literal25 }⟩

structure TailProfile (rows : List (List Nat)) (base : Nat) (i a b c d : Fin 2) : Prop where
  q25 : (rows.getD (base+25) []).take 8=[8,12,14,13,9,9,11,5+i.val]
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 8
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8
  q26 : (rows.getD (base+26) []).take 8=tail26 i.val a.val
  q27 : (rows.getD (base+27) []).take 8=tail27 i.val a.val b.val
  q28 : (rows.getD (base+28) []).take 8=tail28 i.val a.val b.val c.val
  q29 : (rows.getD (base+29) []).take 7=tail29 i.val a.val b.val c.val d.val
  literal29 : (rows.getD (base+29) []).take 7=[17,11,13,16,7,6,7+4*i.val+2*a.val+c.val]

theorem caps_phase25_eleven_small_eighth_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (i : Fin 2)
    (entry : (rows.getD (base+25) []).take 8=[8,12,14,13,9,9,11,5+i.val]) :
    ∃ a b c d : Fin 2, TailProfile rows base i a b c d := by
  obtain ⟨a,ad,e25⟩:=caps_forward_prefix width rows hc base hb
    25 (by decide) 8 (by decide) hw 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8 := ad
  have q26 : (rows.getD (base+26) []).take 8=tail26 i.val a.val := by
    change (rows.getD (base+26) []).take 8=
      (step 25 ((rows.getD (base+25) []).take 8) a.val).take 8 at e25
    simpa only [entry,tail26] using e25
  obtain ⟨b,bd,e26⟩:=caps_forward_prefix width rows hc base hb
    26 (by decide) 8 (by decide) hw 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 8 := bd
  have q27 : (rows.getD (base+27) []).take 8=tail27 i.val a.val b.val := by
    change (rows.getD (base+27) []).take 8=
      (step 26 ((rows.getD (base+26) []).take 8) b.val).take 8 at e26
    simpa only [q26,tail27] using e26
  obtain ⟨c,cd,e27⟩:=caps_forward_prefix width rows hc base hb
    27 (by decide) 8 (by decide) hw 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8 := cd
  have q28 : (rows.getD (base+28) []).take 8=tail28 i.val a.val b.val c.val := by
    change (rows.getD (base+28) []).take 8=
      (step 27 ((rows.getD (base+27) []).take 8) c.val).take 8 at e27
    simpa only [q27,tail28] using e27
  obtain ⟨d,dd,e28⟩:=caps_forward_prefix width rows hc base hb
    28 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8 := dd
  have q29 : (rows.getD (base+29) []).take 7=tail29 i.val a.val b.val c.val d.val := by
    change (rows.getD (base+29) []).take 7=
      (step 28 ((rows.getD (base+28) []).take 8) d.val).take 7 at e28
    simpa only [q28,tail29] using e28
  have literal29 : (rows.getD (base+29) []).take 7=[17,11,13,16,7,6,7+4*i.val+2*a.val+c.val] :=
    q29.trans (tail_trace i a b c d)
  exact ⟨a,b,c,d,{
    q25:=entry,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut
    q26:=q26,q27:=q27,q28:=q28,q29:=q29,literal29:=literal29 }⟩

structure BridgeProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e : Fin 2) : Prop where
  prior : Terminal29ThirteenSixteenFifth.RefinedProfile rows base
  q29 : (rows.getD (base+29) []).take 6=[17,11,13,16,7,6]
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6
  ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5
  q30 : (rows.getD (base+30) []).take 6=bridge30 a.val
  q31 : (rows.getD (base+31) []).take 6=bridge31 a.val b.val
  q32 : (rows.getD (base+32) []).take 6=bridge32 a.val b.val c.val
  q33 : (rows.getD (base+33) []).take 5=bridge33 a.val b.val c.val d.val
  cut33four : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0
  gate33 : ((bridge33 a.val b.val c.val d.val).getD 4 0+e.val)/10=0
  selected : 1≤a.val+c.val ∧
    bridge33 a.val b.val c.val d.val=[10,7,12,8,1+2*a.val+c.val] ∧
    ((bridge31 a.val b.val).getD 5 0+c.val)/10=1 ∧
    ((bridge32 a.val b.val c.val).getD 5 0+d.val)/10=0
  future : ∃ z : Fin 19, ∃ A B C D E : Fin 2,
    Terminal33SevenTwelveEightSmallFifth.ActualProfile width rows base z A B C D E ∧ e.val=A.val
  a_one : a.val=1
  c_zero : c.val=0
  literal33 : (rows.getD (base+33) []).take 5=[10,7,12,8,3]
  third37 : (rows.getD (base+37) []).getD 2 0=9
  cut37three : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0

theorem caps_phase29_six_small_bridge_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry : (rows.getD (base+29) []).take 6=[17,11,13,16,7,6]) :
    ∃ a b c d e : Fin 2, BridgeProfile width rows base a b c d e := by
  have first4 : (rows.getD (base+29) []).take 4=[17,11,13,16] := by
    have h:=congrArg (fun q : List Nat => q.take 4) entry
    simpa only [List.take_take,show min 4 6=4 by decide] using h
  have fifth29 : (rows.getD (base+29) []).getD 4 0=7 :=
    take_value _ _ 6 4 (by decide) entry
  have prior:=Terminal29ThirteenSixteenFifth.caps_phase29_thirteen_sixteen_fifth_profile
    width rows hc base hb first4
  have incoming:=prior.incoming_selected
  rw [fifth29] at incoming
  have cut33four : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0 :=
    old_seven_cut_zero _ _ _ _ _ _ incoming prior.outgoing_selected
  obtain ⟨a,ad,e29⟩:=caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6 := ad
  have q30 : (rows.getD (base+30) []).take 6=bridge30 a.val := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) a.val).take 6 at e29
    simpa only [entry,bridge30] using e29
  obtain ⟨b,bd,e30⟩:=caps_forward_prefix width rows hc base hb
    30 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6 := bd
  have q31 : (rows.getD (base+31) []).take 6=bridge31 a.val b.val := by
    change (rows.getD (base+31) []).take 6=
      (step 30 ((rows.getD (base+30) []).take 6) b.val).take 6 at e30
    simpa only [q30,bridge31] using e30
  obtain ⟨c,cd,e31⟩:=caps_forward_prefix width rows hc base hb
    31 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6 := cd
  have q32 : (rows.getD (base+32) []).take 6=bridge32 a.val b.val c.val := by
    change (rows.getD (base+32) []).take 6=
      (step 31 ((rows.getD (base+31) []).take 6) c.val).take 6 at e31
    simpa only [q31,bridge32] using e31
  obtain ⟨d,dd,e32⟩:=caps_forward_prefix width rows hc base hb
    32 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6 := dd
  have q33 : (rows.getD (base+33) []).take 5=bridge33 a.val b.val c.val d.val := by
    change (rows.getD (base+33) []).take 5=
      (step 32 ((rows.getD (base+32) []).take 6) d.val).take 5 at e32
    simpa only [q32,bridge33] using e32
  have p33:=edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5,
    Nat.lt_succ_of_le (p33.2.2.2.2.1 5)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5 := rfl
  have rec33:=highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 4
    (by rw [p33.1]; omega)
  have gate33 : ((bridge33 a.val b.val c.val d.val).getD 4 0+e.val)/10=0 := by
    rw [take_value _ _ 5 4 (by decide) q33,←ecut] at rec33
    exact rec33.symm.trans cut33four
  have selected:=bridge_certificate a b c d e gate33
  have literal33 : (rows.getD (base+33) []).take 5=[10,7,12,8,1+2*a.val+c.val] :=
    q33.trans selected.2.1
  have ab:=a.isLt
  have cb:=c.isLt
  have bound : 1+2*a.val+c.val<19 := by omega
  let z : Fin 19 := ⟨1+2*a.val+c.val,bound⟩
  have zval : z.val=1+2*a.val+c.val := rfl
  have small : z.val=2 ∨ z.val=3 ∨ z.val=4 := by
    rw [zval]
    have lower:=selected.1
    omega
  have entry33 : (rows.getD (base+33) []).take 5=[10,7,12,8,z.val] := by
    simpa only [zval] using literal33
  obtain ⟨A,B,C,D,E,future⟩:=
    Terminal33SevenTwelveEightSmallFifth.caps_phase33_seven_twelve_eight_small_fifth_profile
      width rows hc base hb z small entry33
  have zthree : 1+2*a.val+c.val=3 := by
    have h:=future.selected.1
    change 1+2*a.val+c.val=3 at h
    exact h
  have a_one : a.val=1 := by omega
  have c_zero : c.val=0 := by omega
  have q33three : (rows.getD (base+33) []).take 5=[10,7,12,8,3] := by
    simpa only [a_one,c_zero] using literal33
  exact ⟨a,b,c,d,e,{
    prior:=prior,q29:=entry,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,ecut:=ecut
    q30:=q30,q31:=q31,q32:=q32,q33:=q33,cut33four:=cut33four,gate33:=gate33,selected:=selected
    future:=⟨z,A,B,C,D,E,future,ecut.trans future.acut.symm⟩
    a_one:=a_one,c_zero:=c_zero,literal33:=q33three
    third37:=future.selected.2.1,cut37three:=future.cut37three }⟩

structure ExceptionalReturnProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ x : Fin 19, ∃ a b c d : Fin 2,
    Terminal13SevenTenThirteenFiveTenth.ExceptionalProfile width rows base x a b c d
  joint : ∃ a21 b21 c21 d21 : Fin 2, ZeroProfile rows base a21 b21 c21 d21 ∧
    ∃ a25 b25 c25 d25 : Fin 2, TailProfile rows base c21 a25 b25 c25 d25 ∧
    ∃ a29 b29 c29 d29 e33 : Fin 2, BridgeProfile width rows base a29 b29 c29 d29 e33
  width_eleven : 11≤width
  q25 : (rows.getD (base+25) []).take 8=
    [8,12,14,13,9,9,11,5+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9]
  q29 : (rows.getD (base+29) []).take 7=
    [17,11,13,16,7,6,
      7+4*highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9+
        2*highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8+
        highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8]
  q33 : (rows.getD (base+33) []).take 5=[10,7,12,8,3]
  cut29six : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1
  cut31six : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6=0
  one_inlet : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1 ∨
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1
  third37 : (rows.getD (base+37) []).getD 2 0=9
  cut37three : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenFiveTenth.OriginalProfile width rows base k11
  exceptional : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ((rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) →
    ExceptionalReturnProfile width rows base

theorem caps_low11_phase13_seven_ten_thirteen_five_zero_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenFiveTenth.caps_low11_phase13_seven_ten_thirteen_five_tenth_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,exceptional:=?_ }
  intro fifth25 cut25 large
  obtain ⟨x,A,B,C,D,old⟩:=(prior.nine_high fifth25 cut25).exceptional large
  have hw : 11≤width := old.prior.prior.width_eleven
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have entry21 : (rows.getD (base+21) []).take 9=[9,5,13,7,8,6,7,5,0] := by
    calc
      _ = (rows.getD (base+21) []).take 8 ++ [(rows.getD (base+21) []).getD 8 0] :=
        take_succ_getD _ 8 (by rw [p21.1]; omega)
      _ = [9,5,13,7,8,6,7,5] ++ [0] := by rw [old.prior.prior.q21,old.ninth21]
      _ = _ := rfl
  obtain ⟨a21,b21,c21,d21,zero⟩:=caps_phase21_five_zero_ninth_return_profile
    width rows hc base hb (by omega) entry21 old.cut21nine
  obtain ⟨a25,b25,c25,d25,tail⟩:=caps_phase25_eleven_small_eighth_return_profile
    width rows hc base hb (by omega) c21 zero.literal25
  have entry29 : (rows.getD (base+29) []).take 6=[17,11,13,16,7,6] := by
    have h:=congrArg (fun q : List Nat => q.take 6) tail.literal29
    simpa only [List.take_take,show min 6 7=6 by decide] using h
  obtain ⟨a29,b29,c29,d29,e33,bridge⟩:=caps_phase29_six_small_bridge_profile
    width rows hc base hb (by omega) entry29
  have q25 : (rows.getD (base+25) []).take 8=
      [8,12,14,13,9,9,11,5+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9] := by
    simpa only [zero.ccut] using zero.literal25
  have q29 : (rows.getD (base+29) []).take 7=
      [17,11,13,16,7,6,
        7+4*highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9+
          2*highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8+
          highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8] := by
    simpa only [zero.ccut,tail.acut,tail.ccut] using tail.literal29
  have cut29six : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1 :=
    bridge.acut.symm.trans bridge.a_one
  have p29:=edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have rec29:=highCarryAt_eq (rows.getD (base+29) []) (scalarCarry (base+29)) 6
    (by rw [p29.1]; omega)
  have bound29:=p29.2.2.2.2.1 7
  rw [cut29six,take_value _ _ 7 6 (by decide) tail.literal29] at rec29
  have lower : 9≤7+4*c21.val+2*a25.val+c25.val := by omega
  have cb:=c21.isLt
  have ab:=a25.isLt
  have gb:=c25.isLt
  have either : c21.val=1 ∨ a25.val=1 := by omega
  have one_inlet : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1 ∨
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1 := by
    simpa only [zero.ccut,tail.acut] using either
  exact {
    prior:=⟨x,A,B,C,D,old⟩
    joint:=⟨a21,b21,c21,d21,zero,a25,b25,c25,d25,tail,a29,b29,c29,d29,e33,bridge⟩
    width_eleven:=hw,q25:=q25,q29:=q29,q33:=bridge.literal33
    cut29six:=cut29six,cut31six:=bridge.ccut.symm.trans bridge.c_zero
    one_inlet:=one_inlet,third37:=bridge.third37,cut37three:=bridge.cut37three }

theorem caps_low11_phase13_seven_ten_thirteen_five_zero_return_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1)
    (large : (rows.getD (base+17) []).getD 9 0=4 ∨ (rows.getD (base+17) []).getD 9 0=9) :
    11≤width ∧
    (rows.getD (base+33) []).take 5=[10,7,12,8,3] ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6=0 ∧
    (rows.getD (base+37) []).getD 2 0=9 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0 := by
  have p:=(caps_low11_phase13_seven_ten_thirteen_five_zero_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).exceptional fifth25 cut25 large
  exact ⟨p.width_eleven,p.q33,p.cut29six,p.cut31six,p.third37,p.cut37three⟩

#print axioms caps_phase21_five_zero_ninth_return_profile
#print axioms caps_phase25_eleven_small_eighth_return_profile
#print axioms caps_phase29_six_small_bridge_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_five_zero_return_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_five_zero_return_ports
end W20ScalarT240.Terminal13SevenTenThirteenFiveZeroReturn
