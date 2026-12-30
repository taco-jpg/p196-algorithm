import P196.W20ScalarT240.Terminal11SixFourthAlgebra
import P196.W20ScalarT240.Terminal11SevenFutureActual
import P196.W20ScalarT240.Terminal17BackwardActual
import P196.W20ScalarT240.WidthFour

namespace W20ScalarT240.Terminal11SixFourth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (h : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have same : (q.take n).getD i 0=q.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]
  exact same.symm.trans (congrArg (fun r : List Nat => r.getD i 0) h)

private theorem extend_three (q : List Nat) (a b c : Nat)
    (hp : q.take 3=[a,b,c]) (hl : 4≤q.length) :
    q.take 4=[a,b,c,q.getD 3 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs =>
        cases zs with
        | nil => simp at hl
        | cons w ws => simp_all

def KnownFuture (rows : List (List Nat)) (base : Nat) : Prop :=
  highCarryAt (Q rows base 11) (scalarCarry (base+11)) 3=0 ∧
  highCarryAt (Q rows base 13) (scalarCarry (base+13)) 2=0 ∧
  highCarryAt (Q rows base 15) (scalarCarry (base+15)) 2=1 ∧
  (Q rows base 12).take 3=[3,14,12] ∧
  (Q rows base 13).take 2=[8,8] ∧
  (Q rows base 14).take 2=[17,16] ∧
  (Q rows base 15).take 2=[8,15] ∧
  (Q rows base 16).take 2=[17,11] ∧
  (Q rows base 17).take 1=[10]

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base w : Nat)
    (a b c d e f : Fin 2) : Prop where
  width_four : 4≤width
  entry : (Q rows base 11).take 4=[1,7,6,w]
  prior : KnownFuture rows base
  acut : a.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 4
  bcut : b.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 4
  ccut : c.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 3
  dcut : d.val=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 3
  ecut : e.val=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 3
  fcut : f.val=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 3
  gate11 : (w+a.val)/10=0
  gate13 : (y13 (x12 w a.val) b.val+c.val)/10=0
  gate15 : (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val+e.val)/10=1
  q12 : (Q rows base 12).take 4=[3,14,12,x12 w a.val]
  q13 : (Q rows base 13).take 3=[8,8,y13 (x12 w a.val) b.val]
  q14 : (Q rows base 14).take 3=[17,16,z14 (y13 (x12 w a.val) b.val) c.val]
  q15 : (Q rows base 15).take 3=[8,15,u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val]
  q16 : (Q rows base 16).take 3=[17,11,
    v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val]
  q17 : (Q rows base 17).take 2=[10,
    r17 (v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val) f.val]
  selected : Selection w a.val c.val
  late_port : LatePort (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val)
    e.val f.val
    (r17 (v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val) f.val)
  refined17 : ∃ n : Nat,
    (Q rows base 17).take 3=[10,
      r17 (v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val) f.val,n] ∧
    Terminal17Backward.RefinedTriple
      (r17 (v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val) f.val)
      n (highCarryAt (Q rows base 17) (scalarCarry (base+17)) 3) ∧
    Terminal17Backward.CommonFuture rows base

theorem profile_fourth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (entry : (Q rows base 11).take 4=[1,7,6,w]) :
    ∃ a b c d e f : Fin 2, ActualProfile width rows base w a b c d e f := by
  have hw4 := caps_width_four width rows hc
  have hw3 : 3≤width := by omega
  have entry3 : (Q rows base 11).take 3=[1,7,6] := by
    have h := congrArg (fun q : List Nat => q.take 3) entry
    simpa only [List.take_take] using h
  have prior : KnownFuture rows base :=
    (Terminal11SevenFuture.caps_phase11_17_third_six
      width rows hc base hb hw3 6 (by decide) entry3).2
  obtain ⟨a,acut,out11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 4 (by decide) hw4 4 (by decide)
  change a.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 4 at acut
  change (Q rows base 12).take 4=(step 11 ((Q rows base 11).take 4) a.val).take 4 at out11
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have len11 : (Q rows base 11).length=width :=
    (caps_head_data width rows hc (base+11) (by omega)).source_length
  have rec11 := highCarryAt_eq (Q rows base 11) (scalarCarry (base+11)) 3
    (by rw [len11]; omega)
  change highCarryAt (Q rows base 11) (scalarCarry (base+11)) 3=
    ((Q rows base 11).getD 3 0+highCarryAt (Q rows base 11) (scalarCarry (base+11)) 4)/10 at rec11
  rw [prior.1,take_value _ _ 4 3 (by decide) entry,←acut] at rec11
  have gate11 : (w+a.val)/10=0 := rec11.symm
  have xb : x12 w a.val≤18 := by unfold x12; omega
  have q12 : (Q rows base 12).take 4=[3,14,12,x12 w a.val] := by
    simpa only [entry,image11 w a.val gate11] using out11
  obtain ⟨b,bcut,out12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 4 (by decide) hw4 3 (by decide)
  change b.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 4 at bcut
  change (Q rows base 13).take 3=(step 12 ((Q rows base 12).take 4) b.val).take 3 at out12
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q13 : (Q rows base 13).take 3=[8,8,y13 (x12 w a.val) b.val] := by
    simpa only [q12,image12 (x12 w a.val) b.val xb bb] using out12
  obtain ⟨c,ccut,out13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 3 (by decide) hw3 3 (by decide)
  change c.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 3 at ccut
  change (Q rows base 14).take 3=(step 13 ((Q rows base 13).take 3) c.val).take 3 at out13
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have len13 : (Q rows base 13).length=width :=
    (caps_head_data width rows hc (base+13) (by omega)).source_length
  have rec13 := highCarryAt_eq (Q rows base 13) (scalarCarry (base+13)) 2
    (by rw [len13]; omega)
  change highCarryAt (Q rows base 13) (scalarCarry (base+13)) 2=
    ((Q rows base 13).getD 2 0+highCarryAt (Q rows base 13) (scalarCarry (base+13)) 3)/10 at rec13
  rw [prior.2.1,take_value _ _ 3 2 (by decide) q13,←ccut] at rec13
  have gate13 : (y13 (x12 w a.val) b.val+c.val)/10=0 := rec13.symm
  have zb : z14 (y13 (x12 w a.val) b.val) c.val≤18 := by unfold z14; omega
  have q14 : (Q rows base 14).take 3=[17,16,z14 (y13 (x12 w a.val) b.val) c.val] := by
    simpa only [q13,image13 (y13 (x12 w a.val) b.val) c.val gate13] using out13
  obtain ⟨d,dcut,out14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 3 (by decide) hw3 3 (by decide)
  change d.val=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 3 at dcut
  change (Q rows base 15).take 3=(step 14 ((Q rows base 14).take 3) d.val).take 3 at out14
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q15 : (Q rows base 15).take 3=[8,15,u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val] := by
    simpa only [q14,image14 (z14 (y13 (x12 w a.val) b.val) c.val) d.val zb db] using out14
  obtain ⟨e,ecut,out15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 3 (by decide) hw3 3 (by decide)
  change e.val=highCarryAt (Q rows base 15) (scalarCarry (base+15)) 3 at ecut
  change (Q rows base 16).take 3=(step 15 ((Q rows base 15).take 3) e.val).take 3 at out15
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have len15 : (Q rows base 15).length=width :=
    (caps_head_data width rows hc (base+15) (by omega)).source_length
  have rec15 := highCarryAt_eq (Q rows base 15) (scalarCarry (base+15)) 2
    (by rw [len15]; omega)
  change highCarryAt (Q rows base 15) (scalarCarry (base+15)) 2=
    ((Q rows base 15).getD 2 0+highCarryAt (Q rows base 15) (scalarCarry (base+15)) 3)/10 at rec15
  rw [prior.2.2.1,take_value _ _ 3 2 (by decide) q15,←ecut] at rec15
  have gate15 : (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val+e.val)/10=1 := rec15.symm
  have q16 : (Q rows base 16).take 3=[17,11,
      v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val] := by
    simpa only [q15,image15 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val)
      e.val gate15] using out15
  obtain ⟨f,fcut,out16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 3 (by decide) hw3 2 (by decide)
  change f.val=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 3 at fcut
  change (Q rows base 17).take 2=(step 16 ((Q rows base 16).take 3) f.val).take 2 at out16
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have vb : v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val≤18 := by
    unfold v16
    omega
  have q17 : (Q rows base 17).take 2=[10,
      r17 (v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val) f.val] := by
    simpa only [q16,image16
      (v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val)
      f.val vb fb] using out16
  obtain ⟨k,n,entry17,refined17,common17⟩ :=
    Terminal17Backward.caps_phase17_refined_triple width rows hc base hb
  let R := r17 (v16 (u15 (z14 (y13 (x12 w a.val) b.val) c.val) d.val) e.val) f.val
  have actualSecond : (Q rows base 17).getD 1 0=R :=
    take_value _ _ 2 1 (by decide) q17
  have otherSecond : (Q rows base 17).getD 1 0=k :=
    take_value _ _ 3 1 (by decide) entry17
  have kr : k=R := otherSecond.symm.trans actualSecond
  have values17 : R=2 ∨ R=7 := by
    have h := refined17
    unfold Terminal17Backward.RefinedTriple at h
    rcases h with ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inl (kr.symm.trans h)
    · exact Or.inr (kr.symm.trans h)
  have selected := Terminal11SixFourth.selected w a.val b.val c.val d.val e.val f.val
    ab bb cb db eb fb gate11 gate13 gate15 values17
  have retained17 : ∃ n : Nat, (Q rows base 17).take 3=[10,R,n] ∧
      Terminal17Backward.RefinedTriple R n
        (highCarryAt (Q rows base 17) (scalarCarry (base+17)) 3) ∧
      Terminal17Backward.CommonFuture rows base := by
    refine ⟨n,?_,?_,common17⟩
    · simpa only [kr] using entry17
    · simpa only [kr] using refined17
  exact ⟨a,b,c,d,e,f,{
    width_four := hw4
    entry := entry
    prior := prior
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gate11 := gate11
    gate13 := gate13
    gate15 := gate15
    q12 := q12
    q13 := q13
    q14 := q14
    q15 := q15
    q16 := q16
    q17 := q17
    selected := selected.1
    late_port := selected.2
    refined17 := retained17 }⟩

theorem caps_phase11_six_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 11).take 3=[1,7,6]) :
    ∃ w : Nat, ∃ a b c d e f : Fin 2,
      ActualProfile width rows base w a b c d e f := by
  have hw4 := caps_width_four width rows hc
  have len11 : (Q rows base 11).length=width :=
    (caps_head_data width rows hc (base+11) (by omega)).source_length
  let w := (Q rows base 11).getD 3 0
  have entry4 : (Q rows base 11).take 4=[1,7,6,w] :=
    extend_three _ 1 7 6 entry (by rw [len11]; exact hw4)
  obtain ⟨a,b,c,d,e,f,p⟩ := profile_fourth width rows hc base hb w entry4
  exact ⟨w,a,b,c,d,e,f,p⟩

theorem caps_phase11_six_fourth_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 11).take 3=[1,7,6]) :
    (Q rows base 11).getD 3 0≤7 := by
  obtain ⟨w,a,b,c,d,e,f,p⟩ := caps_phase11_six_fourth_profile width rows hc base hb entry
  have actual : (Q rows base 11).getD 3 0=w := take_value _ _ 4 3 (by decide) p.entry
  rw [actual]
  exact selected_values w a.val c.val p.selected

#print axioms profile_fourth
#print axioms caps_phase11_six_fourth_profile
#print axioms caps_phase11_six_fourth_bound
end W20ScalarT240.Terminal11SixFourth
