import P196.W20ScalarT240.Terminal25ZeroSeventhAlgebra
import P196.W20ScalarT240.Terminal29ZeroSixthFutureActual
import P196.W20ScalarT240.Terminal13TwelveSixReturnResidualActual

namespace W20ScalarT240.Terminal25ZeroSeventh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : ∃ A : Fin 2, ∃ y : Fin 19, ∃ B C D E : Fin 2,
    Terminal29ZeroSixthFuture.ActualProfile rows base A y e B C D E
  xval : x.val=(rows.getD (base+25) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6
  q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,0,0,x.val]
  q26 : (rows.getD (base+26) []).take 7=row26 x a
  q27 : (rows.getD (base+27) []).take 7=row27 x a b
  q28 : (rows.getD (base+28) []).take 7=row28 x a b c
  q29 : (rows.getD (base+29) []).take 6=row29 x a b c d
  source : SourcePort x.val a.val

theorem caps_phase25_zero_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e := by
  have hw6 : 6≤width := by omega
  obtain ⟨A,y,e,B,C,D,E,prior⟩ :=
    Terminal29ZeroSixthFuture.caps_phase25_zero_zero_sixth_profile
      width rows hc base hb hw6 entry
  obtain ⟨j,a33,b34,c35,d36,e37,fourth⟩ := prior.prior
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc _ (by omega))
  let x := (rows.getD (base+25) []).getD 6 0
  have q25raw : (rows.getD (base+25) []).take 7=[8,12,10,1,0,0,x] := by
    rw [take_succ_getD _ 6 (by rw [ports25.1]; omega),entry]
    rfl
  have xb : x≤18 := ports25.2.2.1 x (List.mem_of_mem_take (by rw [q25raw]; simp))
  let X : Fin 19 := ⟨x,by omega⟩
  have q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,0,0,X.val] := q25raw
  obtain ⟨a,acut,out25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 7 (by decide) hw7 7 (by decide)
  have q26 : (rows.getD (base+26) []).take 7=row26 X a := by
    change (rows.getD (base+26) []).take 7=
      (step 25 ((rows.getD (base+25) []).take 7) a.val).take 7 at out25
    simpa only [q25,row26] using out25
  obtain ⟨b,bcut,out26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 7 (by decide) hw7 7 (by decide)
  have q27 : (rows.getD (base+27) []).take 7=row27 X a b := by
    change (rows.getD (base+27) []).take 7=
      (step 26 ((rows.getD (base+26) []).take 7) b.val).take 7 at out26
    simpa only [q26,row27] using out26
  obtain ⟨c,ccut,out27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 7 (by decide) hw7 7 (by decide)
  have q28 : (rows.getD (base+28) []).take 7=row28 X a b c := by
    change (rows.getD (base+28) []).take 7=
      (step 27 ((rows.getD (base+27) []).take 7) c.val).take 7 at out27
    simpa only [q27,row28] using out27
  obtain ⟨d,dcut,out28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) hw7 6 (by decide)
  have q29 : (rows.getD (base+29) []).take 6=row29 X a b c d := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d.val).take 6 at out28
    simpa only [q28,row29] using out28
  have rec25 := actual_cut width rows hc (base+25) (by omega) 6 hw7 _ q25 a acut
  have sameA : A.val=(X.val+a.val)/10 := prior.Acut.trans rec25
  have rec27 := actual_cut width rows hc (base+27) (by omega) 6 hw7 _ q27 c ccut
  have gate27 : ((row27 X a b).getD 6 0+c.val)/10=0 :=
    rec27.symm.trans fourth.cut27zero
  have same29 : row29 X a b c d=[17,11,12,14,6+2*A.val,y.val] :=
    q29.symm.trans prior.q29
  have gate29 : (row29 X a b c d).take 5=[17,11,12,14,6+2*((X.val+a.val)/10)] := by
    rw [same29,sameA]
    rfl
  have sameY : (row29 X a b c d).getD 5 0=y.val :=
    congrArg (fun q : List Nat => q.getD 5 0) same29
  have input : Terminal29ZeroSixthFuture.InputPort ((X.val+a.val)/10)
      ((row29 X a b c d).getD 5 0) e.val := by
    simpa only [sameA,←sameY] using prior.input
  have checked := certificate X a b c d e gate27 gate29 input
  exact ⟨X,a,b,c,d,e,{
    prior := ⟨A,y,B,C,D,E,prior⟩
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := prior.acut
    q25 := q25
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    source := checked }⟩

theorem caps_phase25_zero_seventh_exclusions
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    (rows.getD (base+25) []).getD 6 0≠10 ∧
    (rows.getD (base+25) []).getD 6 0≠12 ∧
    (rows.getD (base+25) []).getD 6 0≠14 ∧
    (rows.getD (base+25) []).getD 6 0≠17 := by
  obtain ⟨x,a,b,c,d,e,p⟩ := caps_phase25_zero_seventh_profile width rows hc base hb hw7 entry
  have excluded := source_exclusions _ _ p.source
  simpa only [p.xval] using excluded

theorem caps_original_zero_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (zero25 : (rows.getD (base+25) []).getD 5 0=0) :
    11≤width ∧ Terminal13TwelveSixReturnResidual.ActualProfile rows base k11 ∧
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e := by
  obtain ⟨hw,original,alternatives⟩ :=
    Terminal13TwelveSixReturnResidual.caps_original_zero_or_seven
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] := by
    rcases alternatives with zero | seven
    · exact zero
    · have value := take_value _ _ 6 5 (by decide) seven.1
      change (rows.getD (base+25) []).getD 5 0=7 at value
      omega
  exact ⟨hw,original,caps_phase25_zero_seventh_profile width rows hc base hb (by omega) entry⟩

theorem caps_original_zero_seventh_exclusions
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (zero25 : (rows.getD (base+25) []).getD 5 0=0) :
    (rows.getD (base+25) []).getD 6 0≠10 ∧
    (rows.getD (base+25) []).getD 6 0≠12 ∧
    (rows.getD (base+25) []).getD 6 0≠14 ∧
    (rows.getD (base+25) []).getD 6 0≠17 := by
  obtain ⟨hw,original,x,a,b,c,d,e,p⟩ := caps_original_zero_seventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth zero25
  have excluded := source_exclusions _ _ p.source
  simpa only [p.xval] using excluded

#print axioms caps_phase25_zero_seventh_profile
#print axioms caps_phase25_zero_seventh_exclusions
#print axioms caps_original_zero_seventh_profile
#print axioms caps_original_zero_seventh_exclusions
end W20ScalarT240.Terminal25ZeroSeventh
