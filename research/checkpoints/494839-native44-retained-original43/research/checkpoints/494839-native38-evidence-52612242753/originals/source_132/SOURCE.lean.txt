import P196.W20ScalarT240.Terminal29ThirteenSixteenFifthAlgebra
import P196.W20ScalarT240.Terminal29ThirteenSixteenRefinedActual
import P196.W20ScalarT240.Terminal37TripleFutureActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal29ThirteenSixteenFifth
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

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut)
    (hvalue : q.getD i 0=value) : (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at h
  exact h.symm

private theorem phases_thirty_four (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+34)-1=base+33 ∧
    ((base+33)+1)%240=base+34 ∧ ((base+34)+1)%240=base+35 ∧
    clock ((base+34)-1)=0 ∧ advance ((base+34)-1)≠1 ∧
    clock (base+34)=1 ∧ advance (base+34)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem low_thirty_four (l : Nat) (hl : l≤1) :
    (norm [1,16,4,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem caps_phase34_four_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+34) []).take 4=[1,16,4,9])
    (cut34 : highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4=1)
    (cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=1) :
    False := by
  have hw : 4≤width := Nat.le_trans (by decide) (caps_width_five width rows hc)
  rcases phases_thirty_four base hb with ⟨prev,next33,next34,cl33,ad33,cl34,ad34⟩
  have ea:=actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide))
  have eb:=actual_edge width rows hc (base+34) (phase_lt base 34 hb (by decide))
  rw [next33] at ea
  rw [next34] at eb
  have ea' : edgeB width ((base+34)-1) (rows.getD (base+33) []) (rows.getD (base+34) [])=true := by
    simpa only [prev] using ea
  have pb:=edge_ports width (base+34) _ _ eb
  have low : lowCarryAt (rows.getD (base+34) []) (leftLow (base+34) (cut (base+34))) 4=0 := by
    change (norm ((rows.getD (base+34) []).take 4) _).2=0
    rw [entry]
    exact low_thirty_four _ (leftLow_le_one _ _)
  have value : (rows.getD (base+34) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) entry
  have previous : highDigitAt (rows.getD (base+34) []) (scalarCarry (base+34)) 3=0 := by
    calc
      _ = (9+1)%10 := by
        rw [highDigitAt_eq _ _ 3 (by rw [pb.1]; omega),value,cut34]
      _ = 0 := rfl
  exact ShiftedColumnTrap.shifted_no_trap width (base+34)
    (rows.getD (base+33) []) (rows.getD (base+34) []) (rows.getD (base+35) [])
    ea' eb cl33 ad33 cl34 ad34 4 (by decide) hw low cut34
    (by simpa only [next34] using cut35) previous

structure IncomingProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 10) (a b c d : Fin 2) : Prop where
  prior : Terminal29ThirteenSixteenRefined.SixteenProfile rows base
  yval : y.val=(rows.getD (base+29) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5
  q29 : (rows.getD (base+29) []).take 5=[17,11,13,16,y.val]
  q30 : (rows.getD (base+30) []).take 5=incoming30 y.val a.val
  q31 : (rows.getD (base+31) []).take 5=incoming31 y.val a.val b.val
  q32 : (rows.getD (base+32) []).take 5=incoming32 y.val a.val b.val c.val
  q33 : (rows.getD (base+33) []).take 4=incoming33 y.val a.val b.val c.val d.val
  source_gate : (y.val+a.val)/10=0
  middle_gate : ((incoming31 y.val a.val b.val).getD 4 0+c.val)/10=1
  lower : 6≤(rows.getD (base+33) []).getD 3 0
  selected : (rows.getD (base+33) []).getD 3 0∈[6,7,8] →
    IncomingCases y.val a.val c.val ((rows.getD (base+33) []).getD 3 0)

private theorem incoming_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal29ThirteenSixteenRefined.SixteenProfile rows base) :
    ∃ y : Fin 10, ∃ a b c d : Fin 2, IncomingProfile rows base y a b c d := by
  have hw:=caps_width_five width rows hc
  have p29:=edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have p31:=edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  let y := (rows.getD (base+29) []).getD 4 0
  have q29raw : (rows.getD (base+29) []).take 5=[17,11,13,16,y] := by
    calc
      _ = (rows.getD (base+29) []).take 4 ++ [y] :=
        take_succ_getD _ 4 (by rw [p29.1]; omega)
      _ = [17,11,13,16,y] := congrArg (fun q : List Nat => q ++ [y]) prior.q29
  obtain ⟨a,aa,e29⟩:=caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5 := aa
  have gate29raw : (y+a.val)/10=0 :=
    carry_gate _ _ 4 0 a.val y (by rw [p29.1]; omega) prior.cut29 acut.symm rfl
  have ysmall : y<10 := by omega
  let Y : Fin 10 := ⟨y,ysmall⟩
  have yval : Y.val=(rows.getD (base+29) []).getD 4 0 := rfl
  have q29 : (rows.getD (base+29) []).take 5=[17,11,13,16,Y.val] := q29raw
  have q30 : (rows.getD (base+30) []).take 5=incoming30 Y.val a.val := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) a.val).take 5 at e29
    simpa only [q29,incoming30] using e29
  obtain ⟨b,bb,e30⟩:=caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5 := bb
  have q31 : (rows.getD (base+31) []).take 5=incoming31 Y.val a.val b.val := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) b.val).take 5 at e30
    simpa only [q30,incoming31] using e30
  obtain ⟨c,cc,e31⟩:=caps_forward_prefix width rows hc base hb
    31 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5 := cc
  have q32 : (rows.getD (base+32) []).take 5=incoming32 Y.val a.val b.val c.val := by
    change (rows.getD (base+32) []).take 5=
      (step 31 ((rows.getD (base+31) []).take 5) c.val).take 5 at e31
    simpa only [q31,incoming32] using e31
  obtain ⟨d,dd,e32⟩:=caps_forward_prefix width rows hc base hb
    32 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5 := dd
  have q33 : (rows.getD (base+33) []).take 4=incoming33 Y.val a.val b.val c.val d.val := by
    change (rows.getD (base+33) []).take 4=
      (step 32 ((rows.getD (base+32) []).take 5) d.val).take 4 at e32
    simpa only [q32,incoming33] using e32
  have gate29 : (Y.val+a.val)/10=0 := gate29raw
  have gate31 : ((incoming31 Y.val a.val b.val).getD 4 0+c.val)/10=1 :=
    carry_gate _ _ 4 1 c.val _ (by rw [p31.1]; omega) prior.cut31 ccut.symm
      (take_value _ _ 5 4 (by decide) q31)
  have cert:=incoming_certificate Y a b c d gate29 gate31
  have value33 := take_value _ _ 4 3 (by decide) q33
  have lower : 6≤(rows.getD (base+33) []).getD 3 0 := by
    rw [value33]
    exact cert.1
  have selected : (rows.getD (base+33) []).getD 3 0∈[6,7,8] →
      IncomingCases Y.val a.val c.val ((rows.getD (base+33) []).getD 3 0) := by
    rw [value33]
    exact cert.2
  exact ⟨Y,a,b,c,d,{
    prior:=prior, yval:=yval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut
    q29:=q29, q30:=q30, q31:=q31, q32:=q32, q33:=q33
    source_gate:=gate29, middle_gate:=gate31, lower:=lower, selected:=selected }⟩

structure FourthProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 10) (a b c d : Fin 2) : Prop where
  prior33 : ∃ U V : Fin 2, ∃ z : Fin 19, ∃ A B C D H : Fin 2,
    Terminal33TripleFuture.ActualProfile rows base U V z A B C D H
  future37 : ∃ U : Fin 2, ∃ z : Fin 19, ∃ A B C D V W : Fin 2,
    Terminal37TripleFuture.ActualProfile rows base U z A B C D V W
  xval : x.val=(rows.getD (base+33) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4
  q33 : (rows.getD (base+33) []).take 4=[10,7,12,x.val]
  q34 : (rows.getD (base+34) []).take 4=row34 x.val a.val
  q35 : (rows.getD (base+35) []).take 4=row35 x.val a.val b.val
  q36 : (rows.getD (base+36) []).take 4=row36 x.val a.val b.val c.val
  q37 : (rows.getD (base+37) []).take 3=row37 x.val a.val b.val c.val d.val
  cut33_three : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=0
  cut35_three : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=1
  cut37_two : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=0
  source_gate : (x.val+a.val)/10=0
  middle_gate : ((row35 x.val a.val b.val).getD 3 0+c.val)/10=1
  last_cover : Terminal37TripleFuture.ThirdCover 0
    ((row37 x.val a.val b.val c.val d.val).getD 2 0)
  selected : FourRefined x.val a.val c.val
    ((rows.getD (base+37) []).getD 2 0)

theorem caps_phase33_seven_twelve_large_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 3=[10,7,12])
    (lower : 6≤(rows.getD (base+33) []).getD 3 0) :
    ∃ x : Fin 10, ∃ a b c d : Fin 2, FourthProfile rows base x a b c d := by
  have hw : 4≤width := Nat.le_trans (by decide) (caps_width_five width rows hc)
  obtain ⟨U,V,z,A,B,C,D,H,old⟩:=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have sec : (rows.getD (base+33) []).getD 1 0=7 :=
    take_value _ _ 3 1 (by decide) entry
  have sec_old : (rows.getD (base+33) []).getD 1 0=1+4*U.val+2*V.val :=
    take_value _ _ 3 1 (by decide) old.q33
  have Ub:=U.isLt
  have Vb:=V.isLt
  have UV : U.val=1 ∧ V.val=1 := by omega
  have zz : z.val=12 := old.xval.trans (take_value _ _ 3 2 (by decide) entry)
  have old_tail : Terminal33TripleFuture.TailProfile 1 1 12 A.val C.val H.val
      ((rows.getD (base+35) []).take 3) ((rows.getD (base+36) []).take 3)
      ((rows.getD (base+37) []).take 2) := by
    simpa only [UV.1,UV.2,zz] using old.reduced.2.2
  have ports:=old_twelve_ports _ _ _ _ _ _ old_tail
  have hold33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=0 :=
    old.acut.symm.trans ports.1
  have hold35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=1 :=
    old.ccut.symm.trans ports.2.1
  have hold37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=0 :=
    old.hcut.symm.trans ports.2.2
  have p33:=edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have p35:=edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  let x := (rows.getD (base+33) []).getD 3 0
  have q33raw : (rows.getD (base+33) []).take 4=[10,7,12,x] := by
    calc
      _ = (rows.getD (base+33) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [p33.1]; omega)
      _ = [10,7,12,x] := congrArg (fun q : List Nat => q ++ [x]) entry
  obtain ⟨a,aa,e33⟩:=caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := aa
  have gate33raw : (x+a.val)/10=0 :=
    carry_gate _ _ 3 0 a.val x (by rw [p33.1]; omega) hold33 acut.symm rfl
  have xsmall : x<10 := by omega
  let X : Fin 10 := ⟨x,xsmall⟩
  have xval : X.val=(rows.getD (base+33) []).getD 3 0 := rfl
  have lowerX : 6≤X.val := lower
  have q33 : (rows.getD (base+33) []).take 4=[10,7,12,X.val] := q33raw
  have q34 : (rows.getD (base+34) []).take 4=row34 X.val a.val := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at e33
    simpa only [q33,row34] using e33
  obtain ⟨b,bb,e34⟩:=caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4 := bb
  have q35 : (rows.getD (base+35) []).take 4=row35 X.val a.val b.val := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at e34
    simpa only [q34,row35] using e34
  obtain ⟨c,cc,e35⟩:=caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4 := cc
  have q36 : (rows.getD (base+36) []).take 4=row36 X.val a.val b.val c.val := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at e35
    simpa only [q35,row36] using e35
  obtain ⟨d,dd,e36⟩:=caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4 := dd
  have q37 : (rows.getD (base+37) []).take 3=row37 X.val a.val b.val c.val d.val := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at e36
    simpa only [q36,row37] using e36
  have gate33 : (X.val+a.val)/10=0 := gate33raw
  have gate35 : ((row35 X.val a.val b.val).getD 3 0+c.val)/10=1 :=
    carry_gate _ _ 3 1 c.val _ (by rw [p35.1]; omega) hold35 ccut.symm
      (take_value _ _ 4 3 (by decide) q35)
  obtain ⟨U37,z37,A37,B37,C37,D37,V41,W43,future⟩:=
    Terminal37TripleFuture.caps_phase37_triple_profile width rows hc base hb
  have U37zero : U37.val=0 := future.ucut.trans hold37
  have cover:=Terminal37TripleFuture.profile_cover
    U37.val z37.val A37.val B37.val C37.val V41.val W43.val _ _ _ _ future.reduced
  have value37:=take_value _ _ 3 2 (by decide) q37
  have last_cover : Terminal37TripleFuture.ThirdCover 0
      ((row37 X.val a.val b.val c.val d.val).getD 2 0) := by
    simpa only [U37zero,future.xval,value37] using cover
  have raw:=four_certificate X a b c d lowerX gate33 gate35 last_cover
  have selected_step : FourRefined X.val a.val c.val
      ((row37 X.val a.val b.val c.val d.val).getD 2 0) := by
    rcases raw with h | h | h | h | bad
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · obtain ⟨xx,aa,bb,cc,_⟩:=bad
      have q34bad : (rows.getD (base+34) []).take 4=[1,16,4,9] := by
        calc
          _ = row34 X.val a.val := q34
          _ = row34 9 0 := by rw [xx,aa]
          _ = [1,16,4,9] := four_nine_row
      exact False.elim (caps_phase34_four_nine_high_excluded width rows hc base hb
        q34bad (bcut.symm.trans bb) (ccut.symm.trans cc))
  have selected : FourRefined X.val a.val c.val ((rows.getD (base+37) []).getD 2 0) := by
    rw [value37]
    exact selected_step
  exact ⟨X,a,b,c,d,{
    prior33:=⟨U,V,z,A,B,C,D,H,old⟩
    future37:=⟨U37,z37,A37,B37,C37,D37,V41,W43,future⟩
    xval:=xval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut
    q33:=q33, q34:=q34, q35:=q35, q36:=q36, q37:=q37
    cut33_three:=hold33, cut35_three:=hold35, cut37_two:=hold37
    source_gate:=gate33, middle_gate:=gate35, last_cover:=last_cover, selected:=selected }⟩

structure RefinedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  incoming : ∃ y : Fin 10, ∃ a b c d : Fin 2, IncomingProfile rows base y a b c d
  outgoing : ∃ x : Fin 10, ∃ a b c d : Fin 2, FourthProfile rows base x a b c d
  fifth29 : (rows.getD (base+29) []).getD 4 0=2 ∨
    (rows.getD (base+29) []).getD 4 0=6 ∨ (rows.getD (base+29) []).getD 4 0=7
  fourth33 : (rows.getD (base+33) []).getD 3 0=6 ∨
    (rows.getD (base+33) []).getD 3 0=7 ∨ (rows.getD (base+33) []).getD 3 0=8
  incoming_selected : IncomingCases
    ((rows.getD (base+29) []).getD 4 0)
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5)
    (highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5)
    ((rows.getD (base+33) []).getD 3 0)
  outgoing_selected : FourRefined
    ((rows.getD (base+33) []).getD 3 0)
    (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4)
    (highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4)
    ((rows.getD (base+37) []).getD 2 0)

private theorem refined_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal29ThirteenSixteenRefined.SixteenProfile rows base) :
    RefinedProfile rows base := by
  obtain ⟨y,A,B,C,D,inc⟩:=incoming_actual width rows hc base hb prior
  obtain ⟨x,a,b,c,d,out⟩:=caps_phase33_seven_twelve_large_fourth_profile
    width rows hc base hb prior.q33 inc.lower
  have fourth33 : (rows.getD (base+33) []).getD 3 0=6 ∨
      (rows.getD (base+33) []).getD 3 0=7 ∨ (rows.getD (base+33) []).getD 3 0=8 := by
    simpa only [out.xval] using four_values _ _ _ _ out.selected
  have fourth_mem : (rows.getD (base+33) []).getD 3 0∈[6,7,8] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using fourth33
  have chosen:=inc.selected fourth_mem
  have fifth29 : (rows.getD (base+29) []).getD 4 0=2 ∨
      (rows.getD (base+29) []).getD 4 0=6 ∨ (rows.getD (base+29) []).getD 4 0=7 := by
    simpa only [inc.yval] using incoming_values _ _ _ _ chosen
  exact {
    incoming:=⟨y,A,B,C,D,inc⟩, outgoing:=⟨x,a,b,c,d,out⟩
    fifth29:=fifth29, fourth33:=fourth33
    incoming_selected:=by simpa only [inc.yval,inc.acut,inc.ccut] using chosen
    outgoing_selected:=by simpa only [out.xval,out.acut,out.ccut] using out.selected }

theorem caps_phase29_thirteen_sixteen_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+29) []).take 4=[17,11,13,16]) :
    RefinedProfile rows base := by
  exact refined_actual width rows hc base hb
    (Terminal29ThirteenSixteenRefined.caps_phase29_thirteen_sixteen_profile width rows hc base hb entry)

theorem caps_phase29_thirteen_sixteen_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+29) []).take 4=[17,11,13,16]) :
    ((rows.getD (base+29) []).getD 4 0=2 ∨
      (rows.getD (base+29) []).getD 4 0=6 ∨ (rows.getD (base+29) []).getD 4 0=7) ∧
    ((rows.getD (base+33) []).getD 3 0=6 ∨
      (rows.getD (base+33) []).getD 3 0=7 ∨ (rows.getD (base+33) []).getD 3 0=8) := by
  have p:=caps_phase29_thirteen_sixteen_fifth_profile width rows hc base hb entry
  exact ⟨p.fifth29,p.fourth33⟩

structure TailProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  later : RefinedProfile rows base
  zval : z.val=(rows.getD (base+25) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6
  q25 : (rows.getD (base+25) []).take 6=[8,12,14,13,9,z.val]
  q26 : (rows.getD (base+26) []).take 6=tail26 z.val a.val
  q27 : (rows.getD (base+27) []).take 6=tail27 z.val a.val b.val
  q28 : (rows.getD (base+28) []).take 6=tail28 z.val a.val b.val c.val
  q29 : (rows.getD (base+29) []).take 5=tail29 z.val a.val b.val c.val d.val
  source_gate : (z.val+a.val)/10=1
  middle_gate : ((tail27 z.val a.val b.val).getD 5 0+c.val)/10=0
  selected : TailCases z.val a.val c.val d.val ((rows.getD (base+29) []).getD 4 0)

private theorem tail_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry25 : (rows.getD (base+25) []).take 5=[8,12,14,13,9])
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1)
    (cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=0)
    (later : RefinedProfile rows base) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, TailProfile rows base z a b c d := by
  have p25:=edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have p27:=edge_ports width (base+27) _ _
    (actual_edge width rows hc (base+27) (phase_lt base 27 hb (by decide)))
  let z := (rows.getD (base+25) []).getD 5 0
  have q25raw : (rows.getD (base+25) []).take 6=[8,12,14,13,9,z] := by
    calc
      _ = (rows.getD (base+25) []).take 5 ++ [z] :=
        take_succ_getD _ 5 (by rw [p25.1]; omega)
      _ = [8,12,14,13,9,z] := congrArg (fun q : List Nat => q ++ [z]) entry25
  have zb : z≤18 := p25.2.2.1 z (List.mem_of_mem_take (by rw [q25raw]; simp))
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  have zval : Z.val=(rows.getD (base+25) []).getD 5 0 := rfl
  have q25 : (rows.getD (base+25) []).take 6=[8,12,14,13,9,Z.val] := q25raw
  obtain ⟨a,aa,e25⟩:=caps_forward_prefix width rows hc base hb
    25 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 := aa
  have q26 : (rows.getD (base+26) []).take 6=tail26 Z.val a.val := by
    change (rows.getD (base+26) []).take 6=
      (step 25 ((rows.getD (base+25) []).take 6) a.val).take 6 at e25
    simpa only [q25,tail26] using e25
  obtain ⟨b,bb,e26⟩:=caps_forward_prefix width rows hc base hb
    26 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6 := bb
  have q27 : (rows.getD (base+27) []).take 6=tail27 Z.val a.val b.val := by
    change (rows.getD (base+27) []).take 6=
      (step 26 ((rows.getD (base+26) []).take 6) b.val).take 6 at e26
    simpa only [q26,tail27] using e26
  obtain ⟨c,cc,e27⟩:=caps_forward_prefix width rows hc base hb
    27 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6 := cc
  have q28 : (rows.getD (base+28) []).take 6=tail28 Z.val a.val b.val c.val := by
    change (rows.getD (base+28) []).take 6=
      (step 27 ((rows.getD (base+27) []).take 6) c.val).take 6 at e27
    simpa only [q27,tail28] using e27
  obtain ⟨d,dd,e28⟩:=caps_forward_prefix width rows hc base hb
    28 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6 := dd
  have q29 : (rows.getD (base+29) []).take 5=tail29 Z.val a.val b.val c.val d.val := by
    change (rows.getD (base+29) []).take 5=
      (step 28 ((rows.getD (base+28) []).take 6) d.val).take 5 at e28
    simpa only [q28,tail29] using e28
  have gate25 : (Z.val+a.val)/10=1 :=
    carry_gate _ _ 5 1 a.val Z.val (by rw [p25.1]; omega) cut25 acut.symm zval.symm
  have gate27 : ((tail27 Z.val a.val b.val).getD 5 0+c.val)/10=0 :=
    carry_gate _ _ 5 0 c.val _ (by rw [p27.1]; omega) cut27 ccut.symm
      (take_value _ _ 6 5 (by decide) q27)
  have value29:=take_value _ _ 5 4 (by decide) q29
  have actual_mem : (rows.getD (base+29) []).getD 4 0∈[2,6,7] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using later.fifth29
  have image_mem : (tail29 Z.val a.val b.val c.val d.val).getD 4 0∈[2,6,7] := by
    rw [←value29]
    exact actual_mem
  have selected : TailCases Z.val a.val c.val d.val ((rows.getD (base+29) []).getD 4 0) := by
    rw [value29]
    exact tail_certificate Z a b c d gate25 gate27 image_mem
  exact ⟨Z,a,b,c,d,{
    later:=later, zval:=zval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut
    q25:=q25, q26:=q26, q27:=q27, q28:=q28, q29:=q29
    source_gate:=gate25, middle_gate:=gate27, selected:=selected }⟩

private theorem original_nine_high_ports (s p a b c : Nat) (q29 : List Nat)
    (selected : Terminal13SevenTenThirteenSeventeenFuture.Refined s p a b c q29)
    (hs : s=9) (ha : a=1) : c=0 := by
  rcases selected with h | h | h | h
  · have bad:=h.2.2.1
    omega
  · exact h.2.2.2.1
  · have bad:=h.1
    omega
  · have bad:=h.1
    omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal29ThirteenSixteenRefined.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ∃ z : Fin 19, ∃ a b c d : Fin 2, TailProfile rows base z a b c d

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal29ThirteenSixteenRefined.caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  have hw : 6≤width := Nat.le_trans (by decide) prior.prior.width_ten
  have fixed:=prior.nine_high fifth25 cut25
  have later:=refined_actual width rows hc base hb fixed
  obtain ⟨g,i,z,p,a,b,c,d,future⟩:=prior.prior.future
  have source : (rows.getD (base+25) []).getD 4 0=
      Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val :=
    take_value _ _ 5 4 (by decide) future.retained.q25
  have ss : Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val=9 :=
    source.symm.trans fifth25
  have aa : a.val=1 := future.retained.acut.trans cut25
  have cc : c.val=0 := original_nine_high_ports _ _ _ _ _ _ future.refined ss aa
  have entry25 : (rows.getD (base+25) []).take 5=[8,12,14,13,9] := by
    simpa only [ss] using future.retained.q25
  have cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=0 :=
    future.retained.zcut.symm.trans cc
  exact tail_actual width rows hc base hb hw entry25 cut25 cut27 later

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_sixth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1) :
    10≤width ∧
    (((rows.getD (base+25) []).getD 5 0=9 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) ∨
     ((rows.getD (base+25) []).getD 5 0=11 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) ∨
     ((rows.getD (base+25) []).getD 5 0=16 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=0)) ∧
    ((rows.getD (base+29) []).getD 4 0=6 ∨ (rows.getD (base+29) []).getD 4 0=7) ∧
    ((rows.getD (base+33) []).getD 3 0=6 ∨
      (rows.getD (base+33) []).getD 3 0=7 ∨ (rows.getD (base+33) []).getD 3 0=8) := by
  have p:=caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_sixth_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨z,a,b,c,d,q⟩:=p.nine_high fifth25 cut25
  have source_ports : (z.val=9 ∧ a.val=1) ∨
      (z.val=11 ∧ a.val=1) ∨ (z.val=16 ∧ a.val=0) := by
    rcases q.selected with h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · rcases h.1 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have actual_ports :
      ((rows.getD (base+25) []).getD 5 0=9 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) ∨
      ((rows.getD (base+25) []).getD 5 0=11 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) ∨
      ((rows.getD (base+25) []).getD 5 0=16 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=0) := by
    simpa only [q.zval,q.acut] using source_ports
  have values:=tail_values _ _ _ _ _ (Nat.le_of_lt_succ d.isLt) q.selected
  exact ⟨p.prior.prior.width_ten,actual_ports,values.2,q.later.fourth33⟩

#print axioms caps_phase34_four_nine_high_excluded
#print axioms caps_phase33_seven_twelve_large_fourth_profile
#print axioms caps_phase29_thirteen_sixteen_fifth_profile
#print axioms caps_phase29_thirteen_sixteen_fifth_values
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_sixth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_sixth_ports
end W20ScalarT240.Terminal29ThirteenSixteenFifth
