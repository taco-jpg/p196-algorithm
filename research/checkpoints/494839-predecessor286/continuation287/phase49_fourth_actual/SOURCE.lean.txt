import P196.W20ScalarT240.Terminal49FourthFutureAlgebra
import P196.W20ScalarT240.OuterJoint53To61
import P196.W20ScalarT240.Terminal25WidthBoundary

namespace W20ScalarT240.Terminal49FourthFuture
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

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
  simpa only [take_getD q n i hi] using value

private theorem nested_carry_gate (q : List Nat)
    (input i oldCut lastCut x y : Nat) (hi : i+1<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hlast : highCarryAt q input (i+2)=lastCut)
    (hx : q.getD i 0=x) (hy : q.getD (i+1) 0=y) :
    (x+(y+lastCut)/10)/10=oldCut := by
  have first : highCarryAt q input i=
      (q.getD i 0+highCarryAt q input (i+1))/10 :=
    highCarryAt_eq q input i (by omega)
  have second : highCarryAt q input (i+1)=
      (q.getD (i+1) 0+highCarryAt q input (i+2))/10 := by
    simpa only [Nat.add_assoc] using highCarryAt_eq q input (i+1) hi
  rw [hlast,hy] at second
  rw [hold,hx,second] at first
  exact first.symm

private theorem early_pair50 (y u v : Nat) (q50 q51 q52 q53 : List Nat)
    (hp : Terminal49PairFuture.Profile y u v q50 q51 q52 q53) :
    q50=[0,13+4*v-9*u] := by
  rcases hp.1 with ⟨rfl,_hy,h50⟩ | ⟨rfl,_hy,h50⟩
  · have value : 13+4*v-9=4+4*v := by omega
    simpa only [Nat.mul_one,value] using h50
  · simpa only [Nat.mul_zero,Nat.sub_zero] using h50

private theorem caps_joint53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width) :
    OuterJoint53To61.JointPair
      ((rows.getD (base+53) []).getD 1 0)
      ((rows.getD (base+53) []).getD 2 0) := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, base=80*k.val := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have time53 : 53+80*k.val=base+53 := by omega
  simpa only [time53] using OuterJoint53To61.caps_pair_domain width rows hw hc k

/-- The old regular triple profile is retained in full, including its own
actual cut3 witnesses and complete OuterSecond53 trace. The new cut4
witnesses below are distinct and remain tied to the SAME rows. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (u v : Fin 2) (x y : Fin 19) (a b c d : Fin 2) : Prop where
  ucut : u.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2
  vcut : v.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2
  xval : x.val=(rows.getD (base+49) []).getD 2 0
  yval : y.val=(rows.getD (base+49) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 4
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 4
  q49 : (rows.getD (base+49) []).take 4=[10,6+2*v.val-5*u.val,x.val,y.val]
  q50 : (rows.getD (base+50) []).take 4=row50 u v x y a
  q51 : (rows.getD (base+51) []).take 4=row51 u v x y a b
  q52 : (rows.getD (base+52) []).take 4=row52 u v x y a b c
  q53 : (rows.getD (base+53) []).take 3=row53 u v x y a b c d
  gate49 : (x.val+(y.val+a.val)/10)/10=u.val
  gate51 : ((row51 u v x y a b).getD 2 0+
    ((row51 u v x y a b).getD 3 0+c.val)/10)/10=v.val
  pair50 : (rows.getD (base+50) []).take 2=[0,13+4*v.val-9*u.val]
  pair51 : (rows.getD (base+51) []).take 2=[6,4+4*v.val]
  pair52 : (rows.getD (base+52) []).take 2=[13,8+9*v.val]
  joint53 : OuterJoint53To61.JointPair
    ((rows.getD (base+53) []).getD 1 0) ((rows.getD (base+53) []).getD 2 0)
  regular : Terminal49Four.RegularThirdCover u.val v.val x.val
  selected : FourthCover u.val v.val x.val y.val a.val
    ((rows.getD (base+53) []).getD 2 0)
  early : ∃ a3 b3 c3 d3 h : Fin 2,
    Terminal49TripleFuture.ActualProfile rows base u v x a3 b3 c3 d3 h

theorem caps_phase49_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u v : Fin 2, ∃ x y : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base u v x y a b c d := by
  have hw : 4≤width := Terminal25WidthBoundary.caps_width_four width rows hc
  obtain ⟨u,v,x,a3,b3,c3,d3,h,prior,regular⟩ :=
    Terminal49Four.caps_phase49_regular_profile width rows hc base hb
  obtain ⟨y49,b49,d49,early⟩ := prior.early
  have pair50 := early_pair50 y49.val u.val v.val _ _ _ _ early.reduced
  have pair51 := early.reduced.2.1
  have pair52 := early.reduced.2.2.1
  have joint53 := caps_joint53 width rows hc base hb (Nat.le_trans (by decide) hw)
  have ports49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc (base+49) (phase_lt base 49 hb (by decide)))
  have ports51 := edge_ports width (base+51) _ _
    (actual_edge width rows hc (base+51) (phase_lt base 51 hb (by decide)))
  let y := (rows.getD (base+49) []).getD 3 0
  have q49raw : (rows.getD (base+49) []).take 4=[10,6+2*v.val-5*u.val,x.val,y] := by
    calc
      _ = (rows.getD (base+49) []).take 3 ++ [y] :=
        take_succ_getD _ 3 (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [10,6+2*v.val-5*u.val,x.val,y] :=
        congrArg (fun q : List Nat => q ++ [y]) prior.q49
  have yb : y≤18 := ports49.2.2.1 y (List.mem_of_mem_take (by rw [q49raw]; simp))
  let Y : Fin 19 := ⟨y,Nat.lt_succ_of_le yb⟩
  have q49 : (rows.getD (base+49) []).take 4=[10,6+2*v.val-5*u.val,x.val,Y.val] := q49raw

  obtain ⟨a,araw,e49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4 := araw
  have q50 : (rows.getD (base+50) []).take 4=row50 u v x Y a := by
    change (rows.getD (base+50) []).take 4=
      (step 49 ((rows.getD (base+49) []).take 4) a.val).take 4 at e49
    rw [q49] at e49
    exact e49
  obtain ⟨b,braw,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 4 := braw
  have q51 : (rows.getD (base+51) []).take 4=row51 u v x Y a b := by
    change (rows.getD (base+51) []).take 4=
      (step 50 ((rows.getD (base+50) []).take 4) b.val).take 4 at e50
    rw [q50] at e50
    exact e50
  obtain ⟨c,craw,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4 := craw
  have q52 : (rows.getD (base+52) []).take 4=row52 u v x Y a b c := by
    change (rows.getD (base+52) []).take 4=
      (step 51 ((rows.getD (base+51) []).take 4) c.val).take 4 at e51
    rw [q51] at e51
    exact e51
  obtain ⟨d,draw,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 4 := draw
  have q53 : (rows.getD (base+53) []).take 3=row53 u v x Y a b c d := by
    change (rows.getD (base+53) []).take 3=
      (step 52 ((rows.getD (base+52) []).take 4) d.val).take 3 at e52
    rw [q52] at e52
    exact e52

  have gate49 : (x.val+(Y.val+a.val)/10)/10=u.val :=
    nested_carry_gate (rows.getD (base+49) []) (scalarCarry (base+49)) 2
      u.val a.val x.val Y.val
      (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      prior.ucut.symm acut.symm prior.xval.symm rfl
  have gate51 : ((row51 u v x Y a b).getD 2 0+
      ((row51 u v x Y a b).getD 3 0+c.val)/10)/10=v.val :=
    nested_carry_gate (rows.getD (base+51) []) (scalarCarry (base+51)) 2
      v.val c.val _ _
      (by rw [ports51.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      prior.vcut.symm ccut.symm
      (take_value _ _ 4 2 (by decide) q51) (take_value _ _ 4 3 (by decide) q51)
  have small50 : (row50 u v x Y a).take 2=[0,13+4*v.val-9*u.val] := by
    rw [←q50,List.take_take]
    exact pair50
  have small51 : (row51 u v x Y a b).take 2=[6,4+4*v.val] := by
    rw [←q51,List.take_take]
    exact pair51
  have small52 : (row52 u v x Y a b c).take 2=[13,8+9*v.val] := by
    rw [←q52,List.take_take]
    exact pair52
  have computedJoint : OuterJoint53To61.JointPair
      ((row53 u v x Y a b c d).getD 1 0)
      ((row53 u v x Y a b c d).getD 2 0) := by
    rw [←q53,take_getD _ 3 1 (by decide),take_getD _ 3 2 (by decide)]
    exact joint53
  have checked := certificate u v x Y a b c d regular
    gate49 gate51 small50 small51 small52 computedJoint
  have selected : FourthCover u.val v.val x.val Y.val a.val
      ((rows.getD (base+53) []).getD 2 0) := by
    rw [take_value _ _ 3 2 (by decide) q53]
    exact checked
  exact ⟨u,v,x,Y,a,b,c,d,{
    ucut := prior.ucut, vcut := prior.vcut, xval := prior.xval, yval := rfl,
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    q49 := q49, q50 := q50, q51 := q51, q52 := q52, q53 := q53,
    gate49 := gate49, gate51 := gate51, pair50 := pair50, pair51 := pair51,
    pair52 := pair52, joint53 := joint53, regular := regular, selected := selected,
    early := ⟨a3,b3,c3,d3,h,prior⟩ }⟩

theorem caps_phase49_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    FourthCover
      (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2)
      (highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2)
      ((rows.getD (base+49) []).getD 2 0)
      ((rows.getD (base+49) []).getD 3 0)
      (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4)
      ((rows.getD (base+53) []).getD 2 0) := by
  obtain ⟨u,v,x,y,a,b,c,d,info⟩ := caps_phase49_fourth_profile width rows hc base hb
  simpa only [info.ucut,info.vcut,info.xval,info.yval,info.acut] using info.selected

#print axioms caps_phase49_fourth_profile
#print axioms caps_phase49_fourth_cover
end W20ScalarT240.Terminal49FourthFuture
