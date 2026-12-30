import P196.W20ScalarT240.Terminal29NineFifthAlgebra
import P196.W20ScalarT240.Terminal29FourthActual
import P196.W20ScalarT240.Terminal37HighThird
import P196.W20ScalarT240.Terminal17EightTenNinthReturnActual

namespace W20ScalarT240.Terminal29NineFifth
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤37) : base+s<240 := by omega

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

private theorem prefix_width (q p : List Nat) (width n : Nat)
    (hlen : q.length=width) (hp : q.take n=p) (plen : p.length=n) : n≤width := by
  have lengths := congrArg List.length hp
  rw [List.length_take,hlen,plen] at lengths
  omega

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

private theorem zero_quotient_bound (p a : Nat) (gate : (p+a)/10=0) : p<10 := by
  omega

private theorem second_zero (u v : Nat) (same : 1+4*u+2*v=1) : u=0 ∧ v=0 := by
  omega

private theorem offset_zero (i : Nat) (same : 12+i=12) : i=0 := by omega

private theorem one_bit_cases (k : Fin 2) (n : Nat) (value : n=1+k.val) : n=1 ∨ n=2 := by
  have kb : k.val≤1 := Nat.le_of_lt_succ k.isLt
  omega

def Retained29 (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ i : Fin 2, ∃ x : Fin 19, ∃ a b c d u v : Fin 2,
    Terminal29Fourth.ActualProfile rows base i x a b c d u v

def Retained33 (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ u v : Fin 2, ∃ x : Fin 19, ∃ a b c d h : Fin 2,
    Terminal33TripleFuture.ActualProfile rows base u v x a b c d h

private theorem actual_one_two_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 2)
    (entry : (rows.getD (base+33) []).take 3=[10,1,1+i.val]) :
    Retained33 rows base ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=0 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=i.val := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have retained : Retained33 rows base := ⟨u,v,x,a,b,c,d,h,p⟩
  have same := p.q33.symm.trans entry
  have second := congrArg (fun q : List Nat => q.getD 1 0) same
  change 1+4*u.val+2*v.val=1 at second
  obtain ⟨uz,vz⟩ := second_zero u.val v.val second
  have third := congrArg (fun q : List Nat => q.getD 2 0) same
  change x.val=1+i.val at third
  have profile : Terminal33TripleFuture.Profile 0 0 (1+i.val) a.val c.val h.val
      ((rows.getD (base+34) []).take 3) ((rows.getD (base+35) []).take 3)
      ((rows.getD (base+36) []).take 3) ((rows.getD (base+37) []).take 2) := by
    simpa only [uz,vz,third] using p.reduced
  obtain ⟨ao,cz,hh⟩ := one_two_ports i a.val c.val h.val _ _ _ _ profile
  exact ⟨retained,p.acut.symm.trans ao,p.ccut.symm.trans cz,p.hcut.symm.trans hh⟩

theorem caps_phase33_one_two_small_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i j : Fin 2)
    (allowed : i.val=0 → j.val=0)
    (entry : (rows.getD (base+33) []).take 4=[10,1,1+i.val,9+j.val]) : False := by
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have hw4 : 4≤width := prefix_width _ _ width 4 ports33.1 entry rfl
  have small33 : (rows.getD (base+33) []).take 3=[10,1,1+i.val] := by
    have crop := congrArg (List.take 3) entry
    simpa only [List.take_take] using crop
  obtain ⟨_prior,cut33,cut35,cut37⟩ := actual_one_two_ports width rows hc base hb i small33
  obtain ⟨a,aa,forward33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) hw4 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := aa
  have q34 : (rows.getD (base+34) []).take 4=small34 i j a := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at forward33
    simpa only [entry,small34] using forward33
  obtain ⟨b,bb,forward34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) hw4 4 (by decide)
  have q35 : (rows.getD (base+35) []).take 4=small35 i j a b := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at forward34
    simpa only [q34,small35] using forward34
  obtain ⟨c,cc,forward35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) hw4 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4 := cc
  have q36 : (rows.getD (base+36) []).take 4=small36 i j a b c := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at forward35
    simpa only [q35,small36] using forward35
  obtain ⟨d,dd,forward36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) hw4 3 (by decide)
  have q37 : (rows.getD (base+37) []).take 3=small37 i j a b c d := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at forward36
    simpa only [q36,small37] using forward36
  have gate33 : (9+j.val+a.val)/10=1 :=
    actual_gate width rows hc (base+33) 3 (phase_lt base 33 hb (by decide))
      (Nat.lt_of_lt_of_le (by decide : 3<4) hw4) (9+j.val) a.val 1
      (take_value _ _ 4 3 (by decide) entry) acut.symm cut33
  have gate35 : ((small35 i j a b).getD 3 0+c.val)/10=0 :=
    actual_gate width rows hc (base+35) 3 (phase_lt base 35 hb (by decide))
      (Nat.lt_of_lt_of_le (by decide : 3<4) hw4) _ c.val 0
      (take_value _ _ 4 3 (by decide) q35) ccut.symm cut35
  have late : i.val=1 → (small37 i j a b c d).getD 2 0=13 := by
    intro hi
    have high37 := cut37.trans hi
    have thirteen := Terminal37HighThird.caps_phase37_high_third_thirteen width rows hc base hb high37
    exact (take_value _ _ 3 2 (by decide) q37).symm.trans thirteen
  exact small_excluded i j a b c d allowed gate33 gate35 late

structure LowerProfile (rows : List (List Nat)) (base : Nat) (b : Fin 2) : Prop where
  prior29 : Retained29 rows base
  prior33 : Retained33 rows base
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 4
  low29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4=0
  balance : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 4+
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=1
  q33 : (rows.getD (base+33) []).take 3=[10,1,1+b.val]
  high33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1
  low35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=0
  late37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=b.val

theorem caps_phase29_nine_lower_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+29) []).take 4=[17,11,12,9]) :
    ∃ b : Fin 2, LowerProfile rows base b := by
  obtain ⟨i,x,a,b,c,d,u,v,p⟩ := Terminal29Fourth.caps_phase29_fourth_profile width rows hc base hb
  have retained : Retained29 rows base := ⟨i,x,a,b,c,d,u,v,p⟩
  have same := p.q29.symm.trans entry
  have third := congrArg (fun q : List Nat => q.getD 2 0) same
  change 12+i.val=12 at third
  have iz : i.val=0 := offset_zero i.val third
  have ie : i=(0 : Fin 2) := Fin.ext iz
  have fourth := congrArg (fun q : List Nat => q.getD 3 0) same
  change x.val=9 at fourth
  have xe : x=(9 : Fin 19) := Fin.ext fourth
  have uz : u.val=0 := p.reduced.1.trans iz
  have vz : v.val=(9+a.val)/10 := by simpa only [fourth] using p.reduced.2.1
  have gate31 := p.gate31
  rw [ie,xe] at gate31
  have q33 := p.q33
  rw [ie,xe] at q33
  have value33 : (rows.getD (base+33) []).getD 2 0=
      (Terminal29Fourth.row33 0 9 a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q33
  have cover := Terminal33TripleFuture.caps_phase33_third_cover width rows hc base hb
  rw [←p.ucut,←p.vcut,uz,vz,value33] at cover
  obtain ⟨az,balance,fixed33⟩ := four_ports a b c d gate31 cover
  have actual33 : (rows.getD (base+33) []).take 3=[10,1,1+b.val] := q33.trans fixed33
  obtain ⟨prior33,high33,low35,late37⟩ := actual_one_two_ports width rows hc base hb b actual33
  refine ⟨b,retained,prior33,p.bcut,p.acut.symm.trans az,?_,actual33,high33,low35,late37⟩
  simpa only [p.bcut,p.ccut] using balance

structure ActualProfile (rows : List (List Nat)) (base p : Nat)
    (a b c d e : Fin 2) : Prop where
  lower : ∃ k : Fin 2, LowerProfile rows base k
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5
  ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4
  q29 : (rows.getD (base+29) []).take 5=[17,11,12,9,p]
  q30 : (rows.getD (base+30) []).take 5=row30 p a
  q31 : (rows.getD (base+31) []).take 5=row31 p a b
  q32 : (rows.getD (base+32) []).take 5=row32 p a b c
  q33 : (rows.getD (base+33) []).take 4=row33 p a b c d
  selected : FifthSelection p a.val b.val c.val
    ((rows.getD (base+30) []).take 5) ((rows.getD (base+31) []).take 5)
    ((rows.getD (base+32) []).take 5) ((rows.getD (base+33) []).take 4)
  fifth : p=4 ∨ p=8 ∨ p=9
  high31 : c.val=1
  low_branch : p=4 ∨ p=9 →
    a.val=0 ∧ b.val=0 ∧ c.val=1 ∧ (rows.getD (base+33) []).take 4=[10,1,1,10]
  high_branch : p=8 →
    a.val=1 ∧ c.val=1 ∧ (rows.getD (base+33) []).take 4=[10,1,2,11]

theorem caps_phase29_nine_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (p : Nat)
    (entry : (rows.getD (base+29) []).take 5=[17,11,12,9,p]) :
    5≤width ∧ ∃ a b c d e : Fin 2, ActualProfile rows base p a b c d e := by
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have hw5 : 5≤width := prefix_width _ _ width 5 ports29.1 entry rfl
  have small29 : (rows.getD (base+29) []).take 4=[17,11,12,9] := by
    have crop := congrArg (List.take 4) entry
    simpa only [List.take_take] using crop
  obtain ⟨k,lower⟩ := caps_phase29_nine_lower_profile width rows hc base hb small29
  obtain ⟨a,aa,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) hw5 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5 := aa
  have q30 : (rows.getD (base+30) []).take 5=row30 p a := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) a.val).take 5 at forward29
    simpa only [entry,row30] using forward29
  obtain ⟨b,bb,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) hw5 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5 := bb
  have q31 : (rows.getD (base+31) []).take 5=row31 p a b := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) b.val).take 5 at forward30
    simpa only [q30,row31] using forward30
  obtain ⟨c,cc,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 5 (by decide) hw5 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5 := cc
  have q32 : (rows.getD (base+32) []).take 5=row32 p a b c := by
    change (rows.getD (base+32) []).take 5=
      (step 31 ((rows.getD (base+31) []).take 5) c.val).take 5 at forward31
    simpa only [q31,row32] using forward31
  obtain ⟨d,dd,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 5 (by decide) hw5 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5 := dd
  have q33 : (rows.getD (base+33) []).take 4=row33 p a b c d := by
    change (rows.getD (base+33) []).take 4=
      (step 32 ((rows.getD (base+32) []).take 5) d.val).take 4 at forward32
    simpa only [q32,row33] using forward32
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 4)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := rfl
  have gate29 : (p+a.val)/10=0 :=
    actual_gate width rows hc (base+29) 4 (phase_lt base 29 hb (by decide))
      (Nat.lt_of_lt_of_le (by decide : 4<5) hw5) p a.val 0
      (take_value _ [17,11,12,9,p] 5 4 (by decide) entry) acut.symm lower.low29
  let P : Fin 10 := ⟨p,zero_quotient_bound p a.val gate29⟩
  have third33 : (row33 p a b c d).getD 2 0=1 ∨ (row33 p a b c d).getD 2 0=2 := by
    have value := (take_value _ (row33 p a b c d) 4 2 (by decide) q33).symm.trans
      (take_value _ [10,1,1+k.val] 3 2 (by decide) lower.q33)
    change (row33 p a b c d).getD 2 0=1+k.val at value
    exact one_bit_cases k _ value
  have gate33 : ((row33 p a b c d).getD 3 0+e.val)/10=1 :=
    actual_gate width rows hc (base+33) 3 (phase_lt base 33 hb (by decide))
      (Nat.lt_of_lt_of_le (by decide : 3<5) hw5) _ e.val 1
      (take_value _ (row33 p a b c d) 4 3 (by decide) q33) ecut.symm lower.high33
  have selected : Candidate p a.val b.val c.val
      ((rows.getD (base+30) []).take 5) ((rows.getD (base+31) []).take 5)
      ((rows.getD (base+32) []).take 5) ((rows.getD (base+33) []).take 4) := by
    rw [q30,q31,q32,q33]
    exact fifth_certificate P a b c d e gate29 third33 gate33
  rcases selected with bad | bad | bad | good
  · exact False.elim (caps_phase33_one_two_small_fourth_excluded width rows hc base hb
      0 0 (fun _ => rfl) bad)
  · exact False.elim (caps_phase33_one_two_small_fourth_excluded width rows hc base hb
      1 0 (fun _ => rfl) bad)
  · exact False.elim (caps_phase33_one_two_small_fourth_excluded width rows hc base hb
      1 1 (by intro impossible; cases impossible) bad)
  · exact ⟨hw5,a,b,c,d,e,{
      lower := ⟨k,lower⟩
      acut := acut
      bcut := bcut
      ccut := ccut
      dcut := dcut
      ecut := ecut
      q29 := entry
      q30 := q30
      q31 := q31
      q32 := q32
      q33 := q33
      selected := good
      fifth := (fifth_values p a.val b.val c.val _ _ _ _ good).1
      high31 := (fifth_values p a.val b.val c.val _ _ _ _ good).2
      low_branch := fifth_low_branch p a.val b.val c.val _ _ _ _ good
      high_branch := fifth_high_branch p a.val b.val c.val _ _ _ _ good }⟩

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

structure MiddleProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 3) (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6
  q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5+z.val]
  q26 : (rows.getD (base+26) []).take 6=middle26 z a
  q27 : (rows.getD (base+27) []).take 6=middle27 z a b
  q28 : (rows.getD (base+28) []).take 6=middle28 z a b c
  q29 : (rows.getD (base+29) []).take 5=middle29 z a b c d
  later : ∃ p : Nat, ∃ e f g h k : Fin 2, ActualProfile rows base p e f g h k
  selected : MiddleSelection z.val a.val c.val ((rows.getD (base+29) []).getD 4 0)
  first29 : (rows.getD (base+29) []).take 4=[17,11,12,9]
  fifth29 : (rows.getD (base+29) []).getD 4 0=4 ∨
    (rows.getD (base+29) []).getD 4 0=8 ∨ (rows.getD (base+29) []).getD 4 0=9
  high31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5=1
  low_branch : (rows.getD (base+29) []).getD 4 0=4 ∨
      (rows.getD (base+29) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0 ∧
    highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0 ∧
    (rows.getD (base+33) []).take 4=[10,1,1,10]
  high_branch : (rows.getD (base+29) []).getD 4 0=8 →
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1 ∧
    (rows.getD (base+33) []).take 4=[10,1,2,11] ∧
    ((z.val=0 ∧ a.val=0 ∧ c.val=1) ∨ (z.val=2 ∧ a.val=1 ∧ c.val=0))

theorem caps_phase25_one_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z : Fin 3)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5+z.val]) :
    6≤width ∧ ∃ a b c d : Fin 2, MiddleProfile rows base z a b c d := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have hw6 : 6≤width := prefix_width _ _ width 6 ports25.1 entry rfl
  obtain ⟨a,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 6 (by decide) hw6 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 := aa
  have q26 : (rows.getD (base+26) []).take 6=middle26 z a := by
    change (rows.getD (base+26) []).take 6=
      (step 25 ((rows.getD (base+25) []).take 6) a.val).take 6 at forward25
    simpa only [entry,middle26] using forward25
  obtain ⟨b,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 6 (by decide) hw6 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6 := bb
  have q27 : (rows.getD (base+27) []).take 6=middle27 z a b := by
    change (rows.getD (base+27) []).take 6=
      (step 26 ((rows.getD (base+26) []).take 6) b.val).take 6 at forward26
    simpa only [q26,middle27] using forward26
  obtain ⟨c,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 6 (by decide) hw6 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6 := cc
  have q28 : (rows.getD (base+28) []).take 6=middle28 z a b c := by
    change (rows.getD (base+28) []).take 6=
      (step 27 ((rows.getD (base+27) []).take 6) c.val).take 6 at forward27
    simpa only [q27,middle28] using forward27
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 6 (by decide) hw6 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6 := dd
  have q29 : (rows.getD (base+29) []).take 5=middle29 z a b c d := by
    change (rows.getD (base+29) []).take 5=
      (step 28 ((rows.getD (base+28) []).take 6) d.val).take 5 at forward28
    simpa only [q28,middle29] using forward28
  have first29 : (rows.getD (base+29) []).take 4=[17,11,12,9] := by
    have crop := congrArg (List.take 4) q29
    have trim : (rows.getD (base+29) []).take 4=(middle29 z a b c d).take 4 := by
      simpa only [List.take_take] using crop
    exact trim.trans (middle_four z a b c d)
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  let p := (rows.getD (base+29) []).getD 4 0
  have source29 : (rows.getD (base+29) []).take 5=[17,11,12,9,p] := by
    rw [take_succ_getD _ 4
      (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw6),first29]
    rfl
  obtain ⟨_hw5,e,f,g,h,k,later⟩ := caps_phase29_nine_fifth_profile width rows hc base hb p source29
  have value29 : p=(middle29 z a b c d).getD 4 0 :=
    take_value _ (middle29 z a b c d) 5 4 (by decide) q29
  have fifth29 : (middle29 z a b c d).getD 4 0=4 ∨
      (middle29 z a b c d).getD 4 0=8 ∨ (middle29 z a b c d).getD 4 0=9 := by
    rcases later.fifth with h4 | h8 | h9
    · exact Or.inl (value29.symm.trans h4)
    · exact Or.inr (Or.inl (value29.symm.trans h8))
    · exact Or.inr (Or.inr (value29.symm.trans h9))
  have selected : MiddleSelection z.val a.val c.val p := by
    rw [value29]
    exact middle_select z a b c d fifth29
  exact ⟨hw6,a,b,c,d,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q25 := entry
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    later := ⟨p,e,f,g,h,k,later⟩
    selected := selected
    first29 := first29
    fifth29 := later.fifth
    high31 := later.ccut.symm.trans later.high31
    low_branch := by
      intro low
      have local_low : p=4 ∨ p=9 := low
      have ports := later.low_branch local_low
      exact ⟨acut.symm.trans (middle_low_high z.val a.val c.val p selected local_low),
        later.acut.symm.trans ports.1,later.bcut.symm.trans ports.2.1,ports.2.2.2⟩
    high_branch := by
      intro high
      have local_high : p=8 := high
      have ports := later.high_branch local_high
      exact ⟨later.acut.symm.trans ports.1,ports.2.2,
        middle_eight_cases z.val a.val c.val p selected local_high⟩ }⟩

def OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal17EightTenNinthReturn.OriginalProfile rows base k11 ∧
  ((rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨
    ∃ z : Fin 3, ∃ a b c d : Fin 2, MiddleProfile rows base z a b c d)

theorem caps_low11_phase13_twelve_six_one_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal17EightTenNinthReturn.caps_low11_phase13_twelve_six_return_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have retained : Terminal17EightTenNinthReturn.OriginalProfile rows base k11 := prior
  obtain ⟨_n,_a,_b,_c,_d,_e,_f,_g,_h,returned⟩ := prior.2
  rcases returned.reduced with zero | five | six | seven
  · exact ⟨hw,retained,Or.inl zero⟩
  · obtain ⟨_hw6,a,b,c,d,p⟩ := caps_phase25_one_middle_profile width rows hc base hb 0 five
    exact ⟨hw,retained,Or.inr ⟨0,a,b,c,d,p⟩⟩
  · obtain ⟨_hw6,a,b,c,d,p⟩ := caps_phase25_one_middle_profile width rows hc base hb 1 six
    exact ⟨hw,retained,Or.inr ⟨1,a,b,c,d,p⟩⟩
  · obtain ⟨_hw6,a,b,c,d,p⟩ := caps_phase25_one_middle_profile width rows hc base hb 2 seven
    exact ⟨hw,retained,Or.inr ⟨2,a,b,c,d,p⟩⟩

#print axioms caps_phase33_one_two_small_fourth_excluded
#print axioms caps_phase29_nine_lower_profile
#print axioms caps_phase29_nine_fifth_profile
#print axioms caps_phase25_one_middle_profile
#print axioms caps_low11_phase13_twelve_six_one_middle_profile
end W20ScalarT240.Terminal29NineFifth
