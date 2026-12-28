import P196.W20ScalarT240.Terminal76TwoFourthAlgebra
import P196.W20ScalarT240.Terminal76BoundaryActual
import P196.W20ScalarT240.ColumnNormalization

/-! Phase76 third2 fixes its fourth coefficient to8 or17 and the genuine
next-base triple to[17,12,9]. Every carry is the original omitted suffix. -/
namespace W20ScalarT240.Terminal76TwoFourth
open ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem step76_two_fourth (t c : Nat) (ht : t ≤ 18) (hc : c ≤ 1) :
    step 76 [1,2,2,t] c = [3,4,t%10+2+(t+c)/10] := by
  change [2+(1+(2+(2+(t+c)/10)/10)/10)%10,
    2+(2+(2+(t+c)/10)/10)%10, t%10+(2+(t+c)/10)%10] =
      [3,4,t%10+2+(t+c)/10]
  have hq : (t+c)/10 ≤ 1 := by omega
  have hfirst : 2+(1+(2+(2+(t+c)/10)/10)/10)%10=3 := by omega
  have hsecond : 2+(2+(2+(t+c)/10)/10)%10=4 := by omega
  have hthird : t%10+(2+(t+c)/10)%10=t%10+2+(t+c)/10 := by omega
  rw [hfirst,hsecond,hthird]

theorem step77_four_third (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    step 77 [3,4,x] c =
      [7,8+(x+c)/10,x%10+(x+c)%10] := by
  change [4+(3+(4+(x+c)/10)/10)%10,
    4+(4+(x+c)/10)%10,x%10+(x+c)%10] =
      [7,8+(x+c)/10,x%10+(x+c)%10]
  have hq : (x+c)/10 ≤ 1 := by omega
  have hfirst : 4+(3+(4+(x+c)/10)/10)%10=7 := by omega
  have hsecond : 4+(4+(x+c)/10)%10=8+(x+c)/10 := by omega
  rw [hfirst,hsecond]

theorem step78_nine_third (y c : Nat) (hy : y ≤ 18) (hc : c ≤ 1) :
    step 78 [7,9,y] c =
      [8,16+(y+c)/10,y%10+(9+(y+c)/10)%10] := by
  change [8,9+(7+(9+(y+c)/10)/10)%10,y%10+(9+(y+c)/10)%10] =
      [8,16+(y+c)/10,y%10+(9+(y+c)/10)%10]
  have hq : (y+c)/10 ≤ 1 := by omega
  have hsecond : 9+(7+(9+(y+c)/10)/10)%10=16+(y+c)/10 := by omega
  rw [hsecond]

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0 = q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

private theorem pair_second (q : List Nat) (a b : Nat)
    (h : q.take 2=[a,b]) : q.getD 1 0=b := by
  have hh : (q.take 2).getD 1 0=b :=
    congrArg (fun p : List Nat => p.getD 1 0) h
  rw [take_getD q 2 1 (by decide)] at hh
  exact hh

private theorem take4_of_pair (q : List Nat) (a b x t : Nat)
    (hlen : 4 ≤ q.length) (hp : q.take 2=[a,b])
    (hx : q.getD 2 0=x) (ht : q.getD 3 0=t) :
    q.take 4=[a,b,x,t] := by
  cases q with
  | nil => simp at hlen
  | cons u q =>
      cases q with
      | nil => simp at hlen
      | cons v q =>
          cases q with
          | nil => simp at hlen
          | cons w q =>
              cases q with
              | nil => simp at hlen
              | cons z q =>
                  have hu : u=a := congrArg (fun p : List Nat => p.getD 0 0) hp
                  have hv : v=b := congrArg (fun p : List Nat => p.getD 1 0) hp
                  have hw : w=x := hx
                  have hz : z=t := ht
                  change [u,v,w,z]=[a,b,x,t]
                  rw [hu,hv,hw,hz]

private theorem take3_of_pair (q : List Nat) (a b x : Nat)
    (hlen : 3 ≤ q.length) (hp : q.take 2=[a,b]) (hx : q.getD 2 0=x) :
    q.take 3=[a,b,x] := by
  cases q with
  | nil => simp at hlen
  | cons u q =>
      cases q with
      | nil => simp at hlen
      | cons v q =>
          cases q with
          | nil => simp at hlen
          | cons w q =>
              have hu : u=a := congrArg (fun p : List Nat => p.getD 0 0) hp
              have hv : v=b := congrArg (fun p : List Nat => p.getD 1 0) hp
              have hw : w=x := hx
              change [u,v,w]=[a,b,x]
              rw [hu,hv,hw]

theorem caps_phase77_four_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 3 ≤ width)
    (hp : (rows.getD (b+77) []).take 2=[3,4]) :
    (rows.getD (b+77) []).getD 2 0=10 ∧
    actualInlet rows b 77 3=0 ∧ actualInlet rows b 79 3=0 ∧
    (rows.getD (b+78) []).take 3=[7,9,0] ∧
    (rows.getD (b+79) []).take 3=[8,16,9] ∧
    (rows.getD ((b+80)%240) []).take 3=[17,12,9] := by
  let x := (rows.getD (b+77) []).getD 2 0
  let d := actualInlet rows b 77 3
  let e := actualInlet rows b 78 3
  let f := actualInlet rows b 79 3
  let y := x%10+(x+d)%10
  have len77 := (caps_head_data width rows hc (b+77) (by omega)).source_length
  have h77 : (rows.getD (b+77) []).take 3=[3,4,x] :=
    take3_of_pair _ 3 4 x (by omega) hp rfl
  have edge77 := caps_late_partial_edge width rows hc b hb
    77 (by decide) (by decide) 3 (by decide) hw
  have hs := edge77
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨_phase,_positive⟩,hsrc⟩,_dst⟩,_inlet⟩,_exit⟩,_raw⟩
  have xb : x ≤ 18 := by
    have hm : x ∈ (rows.getD (b+77) []).take 3 := by rw [h77]; simp
    exact of_decide_eq_true (List.all_eq_true.mp hsrc x hm)
  have he77 := caps_late_partial_edge width rows hc b hb
    77 (by decide) (by decide) 3 (by decide) (by omega)
  have hf77 := partial_edge_forward 77 _ _ d he77
  have h78raw : (rows.getD (b+78) []).take 3=[7,8+(x+d)/10,y] := by
    have h := hf77.2
    change (rows.getD (b+78) []).take 3 =
      step 77 ((rows.getD (b+77) []).take 3) d at h
    rw [h77,step77_four_third x d xb hf77.1] at h
    exact h
  have h78second : ((rows.getD (b+78) []).take 3).getD 1 0=8+(x+d)/10 :=
    congrArg (fun q : List Nat => q.getD 1 0) h78raw
  rw [take_getD _ 3 1 (by decide)] at h78second
  change (rows.getD (b+78) []).getD 1 0=8+(x+d)/10 at h78second
  have ret := caps_return_cover width rows hc b hb (by omega)
  have h77cut : (x+d)/10=1 := by
    rcases ret.2.2.1 with h | h | h | h
    · have hh := pair_second _ 7 4 h; omega
    · have hh := pair_second _ 7 9 h; omega
    · have hh := pair_second _ 7 13 h; omega
    · have hh := pair_second _ 7 18 h; omega
  have h78 : (rows.getD (b+78) []).take 3=[7,9,y] := by
    simpa only [h77cut] using h78raw
  have yb : y ≤ 18 := by dsimp only [y]; omega
  have he78 := caps_late_partial_edge width rows hc b hb
    78 (by decide) (by decide) 3 (by decide) (by omega)
  have hf78 := partial_edge_forward 78 _ _ e he78
  have h79raw : (rows.getD (b+79) []).take 3 =
      [8,16+(y+e)/10,y%10+(9+(y+e)/10)%10] := by
    have h := hf78.2
    change (rows.getD (b+79) []).take 3 =
      step 78 ((rows.getD (b+78) []).take 3) e at h
    rw [h78,step78_nine_third y e yb hf78.1] at h
    exact h
  have h79second : ((rows.getD (b+79) []).take 3).getD 1 0=16+(y+e)/10 :=
    congrArg (fun q : List Nat => q.getD 1 0) h79raw
  rw [take_getD _ 3 1 (by decide)] at h79second
  change (rows.getD (b+79) []).getD 1 0=16+(y+e)/10 at h79second
  have cuts : (y+e)/10=0 ∧
      highCarryAt (rows.getD (b+79) []) (scalarCarry (b+79)) 2=0 := by
    rcases ret.2.2.2 with h | h
    · have hh := pair_second _ 8 11 h.1; omega
    · have hh := pair_second _ 8 16 h.1
      exact ⟨by omega,h.2.1⟩
  have h79 : (rows.getD (b+79) []).take 3=[8,16,y%10+9] := by
    simpa only [cuts.1] using h79raw
  have h79third : ((rows.getD (b+79) []).take 3).getD 2 0=y%10+9 :=
    congrArg (fun q : List Nat => q.getD 2 0) h79
  rw [take_getD _ 3 2 (by decide)] at h79third
  change (rows.getD (b+79) []).getD 2 0=y%10+9 at h79third
  have len79 := (caps_head_data width rows hc (b+79) (by omega)).source_length
  have hcut := highCarryAt_eq (rows.getD (b+79) [])
    (scalarCarry (b+79)) 2 (by omega)
  have cut79 : (y%10+9+f)/10=0 := by
    change highCarryAt (rows.getD (b+79) []) (scalarCarry (b+79)) 2 =
      ((rows.getD (b+79) []).getD 2 0+f)/10 at hcut
    omega
  have forced := four_pair_return x y (y%10+9) d e f
    hf77.1 h77cut rfl cuts.1 rfl cut79
  rcases forced with ⟨xe,de,ye,_ze,fe⟩
  have he79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc b hb 3 (by decide) (by omega)
  have hf79 := partial_edge_forward 79 _ _ f he79
  have next : (rows.getD ((b+80)%240) []).take 3=[17,12,9] := by
    have h := hf79.2
    change (rows.getD ((b+80)%240) []).take 3 =
      step 79 ((rows.getD (b+79) []).take 3) f at h
    rw [h79,ye,fe] at h
    exact h
  exact ⟨xe,de,fe,by simpa only [ye] using h78,
    by simpa only [ye] using h79,next⟩

theorem caps_phase76_two_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 4 ≤ width)
    (hthird : (rows.getD (b+76) []).getD 2 0=2) :
    ((rows.getD (b+76) []).getD 3 0=8 ∨
      (rows.getD (b+76) []).getD 3 0=17) ∧
    actualInlet rows b 77 3=0 ∧ actualInlet rows b 79 3=0 ∧
    (rows.getD (b+77) []).take 3=[3,4,10] ∧
    (rows.getD (b+78) []).take 3=[7,9,0] ∧
    (rows.getD (b+79) []).take 3=[8,16,9] ∧
    (rows.getD ((b+80)%240) []).take 3=[17,12,9] := by
  let t := (rows.getD (b+76) []).getD 3 0
  let a := actualInlet rows b 76 4
  let d := actualInlet rows b 77 3
  let e := actualInlet rows b 78 3
  let f := actualInlet rows b 79 3
  let x := t%10+2+(t+a)/10
  let y := x%10+(x+d)%10
  have hp : (rows.getD (b+76) []).take 2=[1,2] := by
    simpa only [Terminal73TwoCell.live76, List.mem_singleton] using
      Terminal73TwoCell.caps_pair76 width rows hc b hb (by omega)
  have len76 := (caps_head_data width rows hc (b+76) (by omega)).source_length
  have hentry : (rows.getD (b+76) []).take 4=[1,2,2,t] :=
    take4_of_pair _ 1 2 2 t (by omega) hp hthird rfl
  have he76 := caps_late_partial_edge width rows hc b hb
    76 (by decide) (by decide) 4 (by decide) hw
  have hs := he76
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨_phase,_positive⟩,hsrc⟩,_dst⟩,_inlet⟩,_exit⟩,_raw⟩
  have tb : t ≤ 18 := by
    have hm : t ∈ (rows.getD (b+76) []).take 4 := by rw [hentry]; simp
    exact of_decide_eq_true (List.all_eq_true.mp hsrc t hm)
  have hf76 := partial_edge_forward 76 _ _ a he76
  have h77 : (rows.getD (b+77) []).take 3=[3,4,x] := by
    have h := hf76.2
    change (rows.getD (b+77) []).take 3 =
      step 76 ((rows.getD (b+76) []).take 4) a at h
    rw [hentry,step76_two_fourth t a tb hf76.1] at h
    exact h
  have pair77 : (rows.getD (b+77) []).take 2=[3,4] := by
    have h := congrArg (fun q : List Nat => q.take 2) h77
    simpa only [List.take_take, show min 2 3=2 by rfl] using h
  have prof := caps_phase77_four_profile width rows hc b hb (by omega) pair77
  have hx : ((rows.getD (b+77) []).take 3).getD 2 0=x :=
    congrArg (fun q : List Nat => q.getD 2 0) h77
  rw [take_getD _ 3 2 (by decide)] at hx
  change (rows.getD (b+77) []).getD 2 0=x at hx
  have xe : x=10 := by omega
  have ab : a ≤ 1 := hf76.1
  have tc : t=8 ∨ t=17 := by
    dsimp only [x] at xe
    have qt : t/10=0 ∨ t/10=1 := by omega
    have qta : (t+a)/10=0 ∨ (t+a)/10=1 := by omega
    rcases qt with qt | qt <;> rcases qta with qta | qta <;> omega
  exact ⟨tc,prof.2.1,prof.2.2.1,by simpa only [xe] using h77,
    prof.2.2.2.1,prof.2.2.2.2.1,prof.2.2.2.2.2⟩

theorem caps_phase76_two_eleven_next
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 4 ≤ width)
    (ht : (rows.getD (b+76) []).getD 2 0=2 ∨
      (rows.getD (b+76) []).getD 2 0=11) :
    (rows.getD ((b+80)%240) []).take 3=[17,12,9] := by
  let t := (rows.getD (b+76) []).getD 2 0
  let a := actualInlet rows b 76 3
  have hp : (rows.getD (b+76) []).take 2=[1,2] := by
    simpa only [Terminal73TwoCell.live76, List.mem_singleton] using
      Terminal73TwoCell.caps_pair76 width rows hc b hb (by omega)
  have len76 := (caps_head_data width rows hc (b+76) (by omega)).source_length
  have hentry : (rows.getD (b+76) []).take 3=[1,2,t] :=
    take3_of_pair _ 1 2 t (by omega) hp rfl
  have he := caps_late_partial_edge width rows hc b hb
    76 (by decide) (by decide) 3 (by decide) (by omega)
  have hf := partial_edge_forward 76 _ _ a he
  have ab : a ≤ 1 := hf.1
  have tv : t=2 ∨ t=11 := ht
  have tb : t ≤ 18 := by omega
  have second : t%10+2+(t+a)/10=4 := by omega
  have pair77 : (rows.getD (b+77) []).take 2=[3,4] := by
    have h := hf.2
    change (rows.getD (b+77) []).take 2 =
      step 76 ((rows.getD (b+76) []).take 3) a at h
    rw [hentry,step76 t a tb ab,second] at h
    exact h
  exact (caps_phase77_four_profile width rows hc b hb (by omega) pair77).2.2.2.2.2

#print axioms step76_two_fourth
#print axioms step77_four_third
#print axioms step78_nine_third
#print axioms caps_phase77_four_profile
#print axioms caps_phase76_two_fourth_profile
#print axioms caps_phase76_two_eleven_next
end W20ScalarT240.Terminal76TwoFourth
