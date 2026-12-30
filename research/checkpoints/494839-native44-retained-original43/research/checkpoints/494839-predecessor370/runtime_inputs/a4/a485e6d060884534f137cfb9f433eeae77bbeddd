import P196.W20ScalarT240.Terminal49TripleFutureAlgebra
import P196.W20ScalarT240.Terminal45TripleFutureActual
import P196.W20ScalarT240.OuterSecond53
import P196.W20ScalarT240.Terminal25WidthBoundary

namespace W20ScalarT240.Terminal49TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤53) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem carry_gate (q : List Nat) (input i oldCut lastCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hlast : highCarryAt q input (i+1)=lastCut)
    (hvalue : q.getD i 0=value) : (value+lastCut)/10=oldCut := by
  have recurrence := highCarryAt_eq q input i hi
  rw [hold,hlast,hvalue] at recurrence
  exact recurrence.symm

private theorem second_subtract (y u v : Nat)
    (hy : y+5*u=6+2*v) : y=6+2*v-5*u := by omega

private theorem early_pair50 (y u v : Nat) (q50 q51 q52 q53 : List Nat)
    (hp : Terminal49PairFuture.Profile y u v q50 q51 q52 q53) :
    q50=[0,13+4*v-9*u] := by
  rcases hp.1 with ⟨rfl,_hy,h50⟩ | ⟨rfl,_hy,h50⟩
  · have value : 13+4*v-9=4+4*v := by omega
    simpa only [Nat.mul_one,value] using h50
  · simpa only [Nat.mul_zero,Nat.sub_zero] using h50

private theorem trace_second (y h : Nat)
    (ht : (y=10 ∧ h=0) ∨ (y=14 ∧ h=1)) : y=10+4*h := by
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

def LateTrace (rows : List (List Nat)) (base : Nat) : Prop :=
  highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 2=0 ∧
  (((rows.getD (base+53) []).getD 1 0=10 ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2=0) ∨
    ((rows.getD (base+53) []).getD 1 0=14 ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2=1)) ∧
  (rows.getD (base+55) []).take 2=[7,6] ∧
  (rows.getD (base+56) []).take 2=[14,12]

private theorem caps_late_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 2≤width) :
    LateTrace rows base := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, base=80*k.val := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have time53 : 53+80*k.val=base+53 := by omega
  have time55 : 55+80*k.val=base+55 := by omega
  have time56 : 56+80*k.val=base+56 := by omega
  simpa only [LateTrace,highCarryAt,time53,time55,time56] using
    OuterSecond53.caps_second_trace width rows hw hc k

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2) : Prop where
  ucut : u.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2
  vcut : v.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2
  xval : x.val=(rows.getD (base+49) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 3
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 3
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3
  hcut : h.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2
  q49 : (rows.getD (base+49) []).take 3=[10,6+2*v.val-5*u.val,x.val]
  q50 : (rows.getD (base+50) []).take 3=row50 u v x a
  q51 : (rows.getD (base+51) []).take 3=row51 u v x a b
  q52 : (rows.getD (base+52) []).take 3=row52 u v x a b c
  q53 : (rows.getD (base+53) []).take 2=row53 u v x a b c d
  gate49 : (x.val+a.val)/10=u.val
  gate51 : ((row51 u v x a b).getD 2 0+c.val)/10=v.val
  ordered : u.val=1 → v.val=1
  reduced : Profile u.val v.val x.val a.val b.val c.val h.val
    ((rows.getD (base+50) []).take 3) ((rows.getD (base+51) []).take 3)
    ((rows.getD (base+52) []).take 3) ((rows.getD (base+53) []).take 2)
  early : ∃ y49 : Fin 19, ∃ b49 d49 : Fin 2,
    Terminal49PairFuture.ActualProfile rows base y49 u b49 v d49
  late : LateTrace rows base

theorem caps_phase49_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u v : Fin 2, ∃ x : Fin 19, ∃ a b c d h : Fin 2,
      ActualProfile rows base u v x a b c d h := by
  have hw : 3≤width := Nat.le_trans (by decide)
    (Terminal25WidthBoundary.caps_width_four width rows hc)
  obtain ⟨y49,u,b49,v,d49,early⟩ :=
    Terminal49PairFuture.caps_phase49_pair_profile width rows hc base hb
  have ordered : u.val=1 → v.val=1 := by
    intro hu
    exact early.ccut.trans
      (Terminal45TripleFuture.caps_phase49_one_forces_phase47_phase51_one
        width rows hc base hb (early.acut.symm.trans hu)).2
  have yformula := second_subtract y49.val u.val v.val
    (Terminal49PairFuture.profile_formula y49.val u.val v.val _ _ _ _ early.reduced)
  have pair49 : (rows.getD (base+49) []).take 2=[10,6+2*v.val-5*u.val] := by
    rw [early.q49,yformula]
  have pair50 := early_pair50 y49.val u.val v.val _ _ _ _ early.reduced
  have pair51 := early.reduced.2.1
  have pair52 := early.reduced.2.2.1
  have one53 := early.reduced.2.2.2
  have late := caps_late_trace width rows hc base hb
    (Nat.le_trans (by decide) hw)
  have hbound : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2<2 := by
    rcases late.2.1 with ⟨_hy,hzero⟩ | ⟨_hy,hone⟩
    · rw [hzero]
      decide
    · rw [hone]
      decide
  let h : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 2,hbound⟩
  have second53 : (rows.getD (base+53) []).getD 1 0=10+4*h.val :=
    trace_second _ _ late.2.1

  have ports49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc (base+49) (phase_lt base 49 hb (by decide)))
  have ports51 := edge_ports width (base+51) _ _
    (actual_edge width rows hc (base+51) (phase_lt base 51 hb (by decide)))
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have pair53 : (rows.getD (base+53) []).take 2=[12,10+4*h.val] := by
    have extended := take_succ_getD (rows.getD (base+53) []) 1
      (by rw [ports53.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
    rw [one53,second53] at extended
    exact extended
  let x := (rows.getD (base+49) []).getD 2 0
  have q49raw : (rows.getD (base+49) []).take 3=[10,6+2*v.val-5*u.val,x] := by
    calc
      _ = (rows.getD (base+49) []).take 2 ++ [x] :=
        take_succ_getD _ 2 (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [10,6+2*v.val-5*u.val,x] := congrArg (fun q : List Nat => q ++ [x]) pair49
  have xb : x≤18 := ports49.2.2.1 x (List.mem_of_mem_take (by rw [q49raw]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have q49 : (rows.getD (base+49) []).take 3=[10,6+2*v.val-5*u.val,X.val] := q49raw

  obtain ⟨a,araw,e49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 3 := araw
  have q50 : (rows.getD (base+50) []).take 3=row50 u v X a := by
    change (rows.getD (base+50) []).take 3=
      (step 49 ((rows.getD (base+49) []).take 3) a.val).take 3 at e49
    rw [q49] at e49
    exact e49
  obtain ⟨b,braw,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 3 (by decide) hw 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 3 := braw
  have q51 : (rows.getD (base+51) []).take 3=row51 u v X a b := by
    change (rows.getD (base+51) []).take 3=
      (step 50 ((rows.getD (base+50) []).take 3) b.val).take 3 at e50
    rw [q50] at e50
    exact e50
  obtain ⟨c,craw,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3 := craw
  have q52 : (rows.getD (base+52) []).take 3=row52 u v X a b c := by
    change (rows.getD (base+52) []).take 3=
      (step 51 ((rows.getD (base+51) []).take 3) c.val).take 3 at e51
    rw [q51] at e51
    exact e51
  obtain ⟨d,draw,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 3 (by decide) hw 2 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3 := draw
  have q53 : (rows.getD (base+53) []).take 2=row53 u v X a b c d := by
    change (rows.getD (base+53) []).take 2=
      (step 52 ((rows.getD (base+52) []).take 3) d.val).take 2 at e52
    rw [q52] at e52
    exact e52

  have gate49 : (X.val+a.val)/10=u.val :=
    carry_gate (rows.getD (base+49) []) (scalarCarry (base+49)) 2 u.val a.val X.val
      (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      early.acut.symm acut.symm rfl
  have gate51 : ((row51 u v X a b).getD 2 0+c.val)/10=v.val :=
    carry_gate (rows.getD (base+51) []) (scalarCarry (base+51)) 2 v.val c.val _
      (by rw [ports51.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      early.ccut.symm ccut.symm (take_value _ _ 3 2 (by decide) q51)
  have small50 : (row50 u v X a).take 2=[0,13+4*v.val-9*u.val] := by
    rw [←q50,List.take_take]; exact pair50
  have small51 : (row51 u v X a b).take 2=[6,4+4*v.val] := by
    rw [←q51,List.take_take]; exact pair51
  have small52 : (row52 u v X a b c).take 2=[13,8+9*v.val] := by
    rw [←q52,List.take_take]; exact pair52
  have last53 : row53 u v X a b c d=[12,10+4*h.val] :=
    q53.symm.trans pair53
  have checked := certificate u v X a b c d h ordered gate49 gate51
    small50 small51 small52 last53
  have reduced : Profile u.val v.val X.val a.val b.val c.val h.val
      ((rows.getD (base+50) []).take 3) ((rows.getD (base+51) []).take 3)
      ((rows.getD (base+52) []).take 3) ((rows.getD (base+53) []).take 2) := by
    rw [q50,q51,q52,q53]
    exact checked
  exact ⟨u,v,X,a,b,c,d,h,{
    ucut := early.acut, vcut := early.ccut, xval := rfl,
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut, hcut := rfl,
    q49 := q49, q50 := q50, q51 := q51, q52 := q52, q53 := q53,
    gate49 := gate49, gate51 := gate51, ordered := ordered, reduced := reduced,
    early := ⟨y49,b49,d49,early⟩, late := late }⟩

theorem caps_phase49_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdCover
      (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2)
      (highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2)
      ((rows.getD (base+49) []).getD 2 0) := by
  obtain ⟨u,v,x,a,b,c,d,h,info⟩ := caps_phase49_triple_profile width rows hc base hb
  simpa only [info.ucut,info.vcut,info.xval] using info.reduced.1

#print axioms caps_phase49_triple_profile
#print axioms caps_phase49_third_cover
end W20ScalarT240.Terminal49TripleFuture
