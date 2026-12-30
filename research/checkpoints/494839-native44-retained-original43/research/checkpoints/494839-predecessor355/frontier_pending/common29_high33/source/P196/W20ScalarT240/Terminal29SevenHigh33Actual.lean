import P196.W20ScalarT240.Terminal29SevenHigh33Algebra
import P196.W20ScalarT240.Terminal33NineEightFutureActual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal29SevenHigh33
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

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

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm


private theorem caps_extend (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240)
    (n : Nat) (hn : n<width) (p : List Nat)
    (entry : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have extended : (rows.getD t []).take (n+1)=p ++ [(rows.getD t []).getD n 0] := by
    rw [take_succ_getD _ n (by rw [ports.1]; exact hn),entry]
  have bound : (rows.getD t []).getD n 0≤18 := ports.2.2.1 _
    (List.mem_of_mem_take (by rw [extended]; simp))
  let x : Fin 19 := ⟨(rows.getD t []).getD n 0,Nat.lt_succ_of_le bound⟩
  exact ⟨x,rfl,extended⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+29) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 8
  ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7
  q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,x.val]
  q30 : (rows.getD (base+30) []).take 8=row30 x a
  q31 : (rows.getD (base+31) []).take 8=row31 x a b
  q32 : (rows.getD (base+32) []).take 8=row32 x a b c
  q33 : (rows.getD (base+33) []).take 7=row33 x a b c d
  lower31 : 6≤(rows.getD (base+31) []).getD 7 0
  upper31 : (rows.getD (base+31) []).getD 7 0≤9
  lower33 : 11≤(rows.getD (base+33) []).getD 6 0
  upper33 : (rows.getD (base+33) []).getD 6 0≤17
  cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6=1

theorem caps_phase29_seven_high33_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry29 : (rows.getD (base+29) []).take 7=[17,11,12,9,8,15,7])
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7=1)
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7=0) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e := by
  obtain ⟨x,xval,extended⟩ := caps_extend width rows hc (base+29)
    (phase_lt base 29 hb (by decide)) 7
    (Nat.lt_of_lt_of_le (by decide : 7<8) hw8) _ entry29
  have q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,x.val] := extended
  obtain ⟨a,aa,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8 := aa
  have q30 : (rows.getD (base+30) []).take 8=row30 x a := by
    change (rows.getD (base+30) []).take 8=
      (step 29 ((rows.getD (base+29) []).take 8) a.val).take 8 at forward29
    change (rows.getD (base+30) []).take 8=(step 29 ([17,11,12,9,8,15,7,x.val]) a.val).take 8
    simpa only [q29] using forward29
  obtain ⟨b,bb,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 8 (by decide) hw8 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8 := bb
  have q31 : (rows.getD (base+31) []).take 8=row31 x a b := by
    change (rows.getD (base+31) []).take 8=
      (step 30 ((rows.getD (base+30) []).take 8) b.val).take 8 at forward30
    change (rows.getD (base+31) []).take 8=(step 30 (row30 x a) b.val).take 8
    simpa only [q30] using forward30
  obtain ⟨c,cc,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 8 (by decide) hw8 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8 := cc
  have q32 : (rows.getD (base+32) []).take 8=row32 x a b c := by
    change (rows.getD (base+32) []).take 8=
      (step 31 ((rows.getD (base+31) []).take 8) c.val).take 8 at forward31
    change (rows.getD (base+32) []).take 8=(step 31 (row31 x a b) c.val).take 8
    simpa only [q31] using forward31
  obtain ⟨d,dd,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 8 (by decide) hw8 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 8 := dd
  have q33 : (rows.getD (base+33) []).take 7=row33 x a b c d := by
    change (rows.getD (base+33) []).take 7=
      (step 32 ((rows.getD (base+32) []).take 8) d.val).take 7 at forward32
    change (rows.getD (base+33) []).take 7=(step 32 (row32 x a b c) d.val).take 7
    simpa only [q32] using forward32
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 7)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7 := rfl
  have gate29 := actual_gate width rows hc (base+29) 7
    (phase_lt base 29 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 7<8) hw8) x.val a.val 1
    xval.symm acut.symm cut29
  have value31 := take_value _ _ 8 7 (by decide) q31
  have gate31 := actual_gate width rows hc (base+31) 7
    (phase_lt base 31 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    ((row31 x a b).getD 7 0) c.val 0 value31 ccut.symm cut31
  have selected := certificate x a b c d gate29 gate31
  have value33 := take_value _ _ 7 6 (by decide) q33
  have lower31 : 6≤(rows.getD (base+31) []).getD 7 0 := by
    simpa only [value31] using selected.1
  have upper31 : (rows.getD (base+31) []).getD 7 0≤9 := by
    simpa only [value31] using selected.2.1
  have lower33 : 11≤(rows.getD (base+33) []).getD 6 0 := by
    simpa only [value33] using selected.2.2.1
  have upper33 : (rows.getD (base+33) []).getD 6 0≤17 := by
    simpa only [value33] using selected.2.2.2
  have recurrence33 := actual_gate width rows hc (base+33) 6
    (phase_lt base 33 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
    ((rows.getD (base+33) []).getD 6 0) e.val
    (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6)
    rfl ecut.symm rfl
  have cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6=1 :=
    carry_one _ e.val _ lower33 (ports33.2.2.2.2.1 6) recurrence33
  exact ⟨x,a,b,c,d,e,{
    xval := xval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q29 := q29
    q30 := q30
    q31 := q31
    q32 := q32
    q33 := q33
    lower31 := lower31
    upper31 := upper31
    lower33 := lower33
    upper33 := upper33
    cut33 := cut33 }⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal33NineEightFuture.OriginalProfile rows base k11
  extension : ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e
  high : ∃ b c d e f g h j : Fin 2,
    Terminal33NineEightFuture.Transport rows base 1 b c d e f g h j
  lower33 : 11≤(rows.getD (base+33) []).getD 6 0
  upper33 : (rows.getD (base+33) []).getD 6 0≤17
  cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6=1

theorem caps_original_high33_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal33NineEightFuture.caps_original_nine_eight_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨x,a,b,c,d,e,extension⟩ := caps_phase29_seven_high33_profile
    width rows hc base hb (Nat.le_trans (by decide : 8≤12) hw)
    prior.prior.q29 prior.prior.cut29 prior.prior.cut31
  obtain ⟨A,B,C,D,E,F,G,H,J,transport⟩ := prior.future.transport
  have Aone : A=(1 : Fin 2) := Fin.ext (transport.acut.trans extension.cut33)
  subst A
  exact ⟨hw,{
    prior := prior
    extension := ⟨x,a,b,c,d,e,extension⟩
    high := ⟨B,C,D,E,F,G,H,J,transport⟩
    lower33 := extension.lower33
    upper33 := extension.upper33
    cut33 := extension.cut33 }⟩

theorem caps_original_high33_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6=1 ∧
    11≤(rows.getD (base+33) []).getD 6 0 ∧
    (rows.getD (base+33) []).getD 6 0≤17 := by
  obtain ⟨hw,p⟩ := caps_original_high33_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  exact ⟨hw,p.cut33,p.lower33,p.upper33⟩

#print axioms caps_phase29_seven_high33_profile
#print axioms caps_original_high33_profile
#print axioms caps_original_high33_ports
end W20ScalarT240.Terminal29SevenHigh33
