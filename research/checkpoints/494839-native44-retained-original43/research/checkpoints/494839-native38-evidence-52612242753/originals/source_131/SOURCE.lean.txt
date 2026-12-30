import P196.W20ScalarT240.Terminal29ThirteenSixteenRefinedAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenSeventeenFutureActual
import P196.W20ScalarT240.Terminal37HighThird
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal29ThirteenSixteenRefined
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

structure ThirteenProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ U V : Fin 2, ∃ z : Fin 19, ∃ A B C D H : Fin 2,
    Terminal33TripleFuture.ActualProfile rows base U V z A B C D H
  xval : x.val=(rows.getD (base+33) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4
  q33 : (rows.getD (base+33) []).take 4=[10,7,13,x.val]
  q34 : (rows.getD (base+34) []).take 4=row34 x.val a.val
  q35 : (rows.getD (base+35) []).take 4=row35 x.val a.val b.val
  q36 : (rows.getD (base+36) []).take 4=row36 x.val a.val b.val c.val
  q37 : (rows.getD (base+37) []).take 3=row37 x.val a.val b.val c.val d.val
  source_gate : (x.val+a.val)/10=0
  middle_gate : ((row35 x.val a.val b.val).getD 3 0+c.val)/10=1
  last_value : (row37 x.val a.val b.val c.val d.val).getD 2 0=13
  selected : ((x.val=2 ∧ a.val=1) ∨ (x.val=7 ∧ a.val=0)) ∧ c.val=1 ∧
    row35 x.val a.val b.val=[6,8,13,12] ∧
    row36 x.val a.val b.val c.val=[13,17,7,6] ∧
    row37 x.val a.val b.val c.val d.val=[12,15,13]

theorem caps_phase33_seven_thirteen_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 3=[10,7,13]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ThirteenProfile rows base x a b c d := by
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
  have zz : z.val=13 := old.xval.trans (take_value _ _ 3 2 (by decide) entry)
  have prior_tail : Terminal33TripleFuture.TailProfile 1 1 13 A.val C.val H.val
      ((rows.getD (base+35) []).take 3) ((rows.getD (base+36) []).take 3)
      ((rows.getD (base+37) []).take 2) := by
    simpa only [UV.1,UV.2,zz] using old.reduced.2.2
  have old_ports:=old_thirteen_ports _ _ _ _ _ _ prior_tail
  have hold33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=0 :=
    old.acut.symm.trans old_ports.1
  have hold35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=1 :=
    old.ccut.symm.trans old_ports.2.1
  have hold37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=1 :=
    old.hcut.symm.trans old_ports.2.2
  have target:=Terminal37HighThird.caps_phase37_high_third_thirteen width rows hc base hb hold37
  have p33:=edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have p35:=edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  let x := (rows.getD (base+33) []).getD 3 0
  have q33raw : (rows.getD (base+33) []).take 4=[10,7,13,x] := by
    calc
      _ = (rows.getD (base+33) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [p33.1]; omega)
      _ = [10,7,13,x] := congrArg (fun q : List Nat => q ++ [x]) entry
  have xb : x≤18 := p33.2.2.1 x (List.mem_of_mem_take (by rw [q33raw]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have xval : X.val=(rows.getD (base+33) []).getD 3 0 := rfl
  have q33 : (rows.getD (base+33) []).take 4=[10,7,13,X.val] := q33raw
  obtain ⟨a,aa,e33⟩:=caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := aa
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
  have gate33 : (X.val+a.val)/10=0 :=
    carry_gate _ _ 3 0 a.val X.val (by rw [p33.1]; omega) hold33 acut.symm xval.symm
  have gate35 : ((row35 X.val a.val b.val).getD 3 0+c.val)/10=1 :=
    carry_gate _ _ 3 1 c.val _ (by rw [p35.1]; omega) hold35 ccut.symm
      (take_value _ _ 4 3 (by decide) q35)
  have last_value : (row37 X.val a.val b.val c.val d.val).getD 2 0=13 :=
    (take_value _ _ 3 2 (by decide) q37).symm.trans target
  refine ⟨X,a,b,c,d,?_⟩
  exact { prior:=⟨U,V,z,A,B,C,D,H,old⟩
          xval:=xval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut
          q33:=q33, q34:=q34, q35:=q35, q36:=q36, q37:=q37
          source_gate:=gate33, middle_gate:=gate35, last_value:=last_value
          selected:=four_certificate X a b c d gate33 gate35 last_value }

theorem caps_phase33_seven_thirteen_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 3=[10,7,13]) :
    ((rows.getD (base+33) []).getD 3 0=2 ∧
      highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=1) ∨
    ((rows.getD (base+33) []).getD 3 0=7 ∧
      highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0) := by
  obtain ⟨x,a,b,c,d,p⟩:=caps_phase33_seven_thirteen_fourth_profile width rows hc base hb entry
  simpa only [p.xval,p.acut] using p.selected.1


structure Low31Profile (rows : List (List Nat)) (base : Nat)
    (v : Fin 19) (c d : Fin 2) : Prop where
  vval : v.val=(rows.getD (base+31) []).getD 4 0
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5
  q31 : (rows.getD (base+31) []).take 5=[8,10,12,13,v.val]
  q32 : (rows.getD (base+32) []).take 5=low32 v.val c.val
  q33 : (rows.getD (base+33) []).take 4=low33 v.val c.val d.val
  gate : (v.val+c.val)/10=0
  lower : 8≤(rows.getD (base+33) []).getD 3 0

theorem caps_phase31_twelve_thirteen_low_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+31) []).take 4=[8,10,12,13])
    (hold : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=0) :
    ∃ v : Fin 19, ∃ c d : Fin 2, Low31Profile rows base v c d := by
  have hw:=caps_width_five width rows hc
  have p31:=edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  let v := (rows.getD (base+31) []).getD 4 0
  have q31raw : (rows.getD (base+31) []).take 5=[8,10,12,13,v] := by
    calc
      _ = (rows.getD (base+31) []).take 4 ++ [v] :=
        take_succ_getD _ 4 (by rw [p31.1]; omega)
      _ = [8,10,12,13,v] := congrArg (fun q : List Nat => q ++ [v]) entry
  have vb : v≤18 := p31.2.2.1 v (List.mem_of_mem_take (by rw [q31raw]; simp))
  let V : Fin 19 := ⟨v,Nat.lt_succ_of_le vb⟩
  have vval : V.val=(rows.getD (base+31) []).getD 4 0 := rfl
  have q31 : (rows.getD (base+31) []).take 5=[8,10,12,13,V.val] := q31raw
  obtain ⟨c,cc,e31⟩:=caps_forward_prefix width rows hc base hb
    31 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5 := cc
  have q32 : (rows.getD (base+32) []).take 5=low32 V.val c.val := by
    change (rows.getD (base+32) []).take 5=
      (step 31 ((rows.getD (base+31) []).take 5) c.val).take 5 at e31
    simpa only [q31,low32] using e31
  obtain ⟨d,dd,e32⟩:=caps_forward_prefix width rows hc base hb
    32 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5 := dd
  have q33 : (rows.getD (base+33) []).take 4=low33 V.val c.val d.val := by
    change (rows.getD (base+33) []).take 4=
      (step 32 ((rows.getD (base+32) []).take 5) d.val).take 4 at e32
    simpa only [q32,low33] using e32
  have gate : (V.val+c.val)/10=0 :=
    carry_gate _ _ 4 0 c.val V.val (by rw [p31.1]; omega) hold ccut.symm vval.symm
  have lower : 8≤(rows.getD (base+33) []).getD 3 0 := by
    have h:=low_certificate V c d gate
    rw [←take_value _ _ 4 3 (by decide) q33] at h
    exact h
  exact ⟨V,c,d,{
    vval:=vval, ccut:=ccut, dcut:=dcut
    q31:=q31, q32:=q32, q33:=q33, gate:=gate, lower:=lower }⟩

theorem caps_phase31_twelve_thirteen_low_fourth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+31) []).take 4=[8,10,12,13])
    (hold : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=0) :
    8≤(rows.getD (base+33) []).getD 3 0 := by
  obtain ⟨v,c,d,p⟩:=caps_phase31_twelve_thirteen_low_fourth_profile width rows hc base hb entry hold
  exact p.lower

structure SixteenProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior29 : ∃ i : Fin 2, ∃ x : Fin 19, ∃ a b c d u v : Fin 2,
    Terminal29Fourth.ActualProfile rows base i x a b c d u v
  prior33 : ∃ U V : Fin 2, ∃ z : Fin 19, ∃ A B C D H : Fin 2,
    Terminal33TripleFuture.ActualProfile rows base U V z A B C D H
  q29 : (rows.getD (base+29) []).take 4=[17,11,13,16]
  q33 : (rows.getD (base+33) []).take 3=[10,7,12]
  cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4=0
  cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=1

theorem caps_phase29_thirteen_sixteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+29) []).take 4=[17,11,13,16]) :
    SixteenProfile rows base := by
  obtain ⟨i,x,a,b,c,d,u,v,old⟩:=
    Terminal29Fourth.caps_phase29_fourth_profile width rows hc base hb
  have actual_third : (rows.getD (base+29) []).getD 2 0=13 :=
    take_value _ _ 4 2 (by decide) entry
  have old_third : (rows.getD (base+29) []).getD 2 0=12+i.val :=
    take_value _ _ 4 2 (by decide) old.q29
  have iv : i.val=1 := by omega
  have xv : x.val=16 := old.xval.trans (take_value _ _ 4 3 (by decide) entry)
  have hi : i=1 := Fin.ext iv
  have hx : x=16 := Fin.ext xv
  subst i
  subst x
  have uu : u.val=1 := old.reduced.1
  have vv : v.val=1 := by
    have equation:=old.reduced.2.1
    change v.val=(16+a.val)/10 at equation
    have bound:=a.isLt
    omega
  have cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=1 :=
    old.ucut.symm.trans uu
  have cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1 :=
    old.vcut.symm.trans vv
  obtain ⟨U,V,z,A,B,C,D,H,full⟩:=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have U1 : U.val=1 := full.ucut.trans cut33
  have V1 : V.val=1 := full.vcut.trans cut35
  have image : (rows.getD (base+33) []).getD 2 0=
      (Terminal29Fourth.row33 1 16 a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) old.q33
  have image_z : z.val=(Terminal29Fourth.row33 1 16 a b c d).getD 2 0 :=
    full.xval.trans image
  have cover : Terminal33TripleFuture.ThirdCover 1 1
      ((Terminal29Fourth.row33 1 16 a b c d).getD 2 0) := by
    simpa only [U1,V1,image_z] using full.reduced.1
  rcases sixteen_ports a b c d cover with good | bad
  · obtain ⟨z12,a0,c1⟩:=good
    have zz : z.val=12 := image_z.trans z12
    have q33 : (rows.getD (base+33) []).take 3=[10,7,12] := by
      simpa only [U1,V1,zz] using full.q33
    exact { prior29:=⟨1,16,a,b,c,d,u,v,old⟩
            prior33:=⟨U,V,z,A,B,C,D,H,full⟩
            q29:=entry, q33:=q33
            cut29:=old.acut.symm.trans a0, cut31:=old.ccut.symm.trans c1 }
  · obtain ⟨z13,a1,c0⟩:=bad
    have aa : a=1 := Fin.ext a1
    have q31 : (rows.getD (base+31) []).take 4=[8,10,12,13] := by
      calc
        _ = Terminal29Fourth.row31 1 16 a b := old.q31
        _ = Terminal29Fourth.row31 1 16 1 b := by rw [aa]
        _ = [8,10,12,13] := sixteen_rows b
    have low31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=0 :=
      old.ccut.symm.trans c0
    have lower:=caps_phase31_twelve_thirteen_low_fourth_lower width rows hc base hb q31 low31
    have zz : z.val=13 := image_z.trans z13
    have q33 : (rows.getD (base+33) []).take 3=[10,7,13] := by
      simpa only [U1,V1,zz] using full.q33
    rcases caps_phase33_seven_thirteen_fourth_values width rows hc base hb q33 with small | small
    · have impossible : 8≤(2 : Nat) := by simpa only [small.1] using lower
      exact False.elim ((by decide : ¬8≤(2 : Nat)) impossible)
    · have impossible : 8≤(7 : Nat) := by simpa only [small.1] using lower
      exact False.elim ((by decide : ¬8≤(7 : Nat)) impossible)

theorem caps_phase29_thirteen_sixteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+29) []).take 4=[17,11,13,16]) :
    (rows.getD (base+33) []).take 3=[10,7,12] ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4=0 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=1 := by
  have p:=caps_phase29_thirteen_sixteen_profile width rows hc base hb entry
  exact ⟨p.q33,p.cut29,p.cut31⟩

private theorem refined_nine_high (s p a b c : Nat) (q29 : List Nat)
    (selected : Terminal13SevenTenThirteenSeventeenFuture.Refined s p a b c q29)
    (hs : s=9) (ha : a=1) : q29=[17,11,13,16] := by
  rcases selected with h | h | h | h
  · have bad:=h.2.2.1
    omega
  · exact h.2.2.2.2
  · have bad:=h.1
    omega
  · have bad:=h.1
    omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenSeventeenFuture.ActualProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    SixteenProfile rows base

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenSeventeenFuture.caps_low11_phase13_seven_ten_thirteen_seventeen_future_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  obtain ⟨g,i,z,p,a,b,c,d,future⟩:=prior.future
  have source : (rows.getD (base+25) []).getD 4 0=
      Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val :=
    take_value _ _ 5 4 (by decide) future.retained.q25
  have ss : Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val=9 :=
    source.symm.trans fifth25
  have aa : a.val=1 := future.retained.acut.trans cut25
  have entry29 : (rows.getD (base+29) []).take 4=[17,11,13,16] :=
    refined_nine_high _ _ _ _ _ _ future.refined ss aa
  exact caps_phase29_thirteen_sixteen_profile width rows hc base hb entry29

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_ports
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
    (rows.getD (base+33) []).take 3=[10,7,12] ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4=0 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=1 := by
  have p:=caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have q:=p.nine_high fifth25 cut25
  exact ⟨p.prior.width_ten,q.q33,q.cut29,q.cut31⟩

#print axioms caps_phase33_seven_thirteen_fourth_profile
#print axioms caps_phase33_seven_thirteen_fourth_values
#print axioms caps_phase31_twelve_thirteen_low_fourth_lower
#print axioms caps_phase29_thirteen_sixteen_profile
#print axioms caps_phase29_thirteen_sixteen_ports
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_ports
end W20ScalarT240.Terminal29ThirteenSixteenRefined
