import P196.W20ScalarT240.Terminal76ZeroFourthAlgebra
import P196.W20ScalarT240.Terminal76TwoFourth
import P196.W20ScalarT240.Terminal0ThirdCover

/-! Exact same-row return restrictions for phase76 third0. The two later
reverse carries are not identified, and the phase78 bit remains attached. -/
namespace W20ScalarT240.Terminal76ZeroFourth
open ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open ColumnNormalization Terminal76Boundary Terminal0ThirdCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem step76_zero_fourth (t c : Nat) (ht : t≤18) (hc : c≤1) :
    step 76 [1,2,0,t] c=[3,2,t%10+(t+c)/10] := by
  change [2+(1+(2+(0+(t+c)/10)/10)/10)%10,
    0+(2+(0+(t+c)/10)/10)%10,t%10+(0+(t+c)/10)%10]=
      [3,2,t%10+(t+c)/10]
  have q : (t+c)/10≤1 := by omega
  have h0 : 2+(1+(2+(0+(t+c)/10)/10)/10)%10=3 := by omega
  have h1 : 0+(2+(0+(t+c)/10)/10)%10=2 := by omega
  have h2 : t%10+(0+(t+c)/10)%10=t%10+(t+c)/10 := by omega
  rw [h0,h1,h2]

theorem step77_two_third (x c : Nat) (hx : x≤18) (hc : c≤1) :
    step 77 [3,2,x] c=[7,4+(x+c)/10,x%10+(x+c)%10] := by
  change [4+(3+(2+(x+c)/10)/10)%10,
    2+(2+(x+c)/10)%10,x%10+(x+c)%10]=
      [7,4+(x+c)/10,x%10+(x+c)%10]
  have q : (x+c)/10≤1 := by omega
  have h0 : 4+(3+(2+(x+c)/10)/10)%10=7 := by omega
  have h1 : 2+(2+(x+c)/10)%10=4+(x+c)/10 := by omega
  rw [h0,h1]

theorem step78_four_third (y c : Nat) (hy : y≤18) (hc : c≤1) :
    step 78 [7,4,y] c=[8,11,y%10+4+(y+c)/10] := by
  change [8,4+(7+(4+(y+c)/10)/10)%10,
    y%10+(4+(y+c)/10)%10]=[8,11,y%10+4+(y+c)/10]
  have q : (y+c)/10≤1 := by omega
  have h1 : 4+(7+(4+(y+c)/10)/10)%10=11 := by omega
  have h2 : y%10+(4+(y+c)/10)%10=y%10+4+(y+c)/10 := by omega
  rw [h1,h2]

theorem step79_eleven_third (z c : Nat) (hz : z≤18) (hc : c≤1) :
    step 79 [8,11,z] c=[17,2+(z+c)/10,(z+1)%10+(z+c)%10] := by
  change [8+(8+(11+(z+c)/10)/10)%10,
    1+(11+(z+c)/10)%10,(z+1)%10+(z+c)%10]=
      [17,2+(z+c)/10,(z+1)%10+(z+c)%10]
  have q : (z+c)/10≤1 := by omega
  have h0 : 8+(8+(11+(z+c)/10)/10)%10=17 := by omega
  have h1 : 1+(11+(z+c)/10)%10=2+(z+c)/10 := by omega
  rw [h0,h1]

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

theorem caps_phase77_two_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 3≤width)
    (hp : (rows.getD (b+77) []).take 2=[3,2])
    (hx : (rows.getD (b+77) []).getD 2 0≤10) :
    PairProfile ((rows.getD (b+77) []).getD 2 0)
      (actualInlet rows b 77 3) (actualInlet rows b 78 3)
      (actualInlet rows b 79 3) := by
  let x := (rows.getD (b+77) []).getD 2 0
  let d := actualInlet rows b 77 3
  let e := actualInlet rows b 78 3
  let f := actualInlet rows b 79 3
  let y := x%10+(x+d)%10
  let z := y%10+4+(y+e)/10
  let w := (z+1)%10+(z+f)%10
  have len77 := (caps_head_data width rows hc (b+77) (by omega)).source_length
  have h77 : (rows.getD (b+77) []).take 3=[3,2,x] :=
    take3_of_pair _ 3 2 x (by omega) hp rfl
  have he77 := caps_late_partial_edge width rows hc b hb
    77 (by decide) (by decide) 3 (by decide) hw
  have hf77 := partial_edge_forward 77 _ _ d he77
  have h78raw : (rows.getD (b+78) []).take 3=[7,4+(x+d)/10,y] := by
    have h := hf77.2
    change (rows.getD (b+78) []).take 3=
      step 77 ((rows.getD (b+77) []).take 3) d at h
    rw [h77,step77_two_third x d (by omega) hf77.1] at h
    exact h
  have sec78 : ((rows.getD (b+78) []).take 3).getD 1 0=4+(x+d)/10 :=
    congrArg (fun q : List Nat => q.getD 1 0) h78raw
  rw [take_getD _ 3 1 (by decide)] at sec78
  change (rows.getD (b+78) []).getD 1 0=4+(x+d)/10 at sec78
  have ret := caps_return_cover width rows hc b hb hw
  have cut77 : (x+d)/10=0 := by
    rcases ret.2.2.1 with h | h | h | h
    · have hh := pair_second _ 7 4 h; omega
    · have hh := pair_second _ 7 9 h; omega
    · have hh := pair_second _ 7 13 h; omega
    · have hh := pair_second _ 7 18 h; omega
  have h78 : (rows.getD (b+78) []).take 3=[7,4,y] := by
    simpa only [cut77] using h78raw
  have yb : y≤18 := by dsimp only [y]; omega
  have he78 := caps_late_partial_edge width rows hc b hb
    78 (by decide) (by decide) 3 (by decide) hw
  have hf78 := partial_edge_forward 78 _ _ e he78
  have h79 : (rows.getD (b+79) []).take 3=[8,11,z] := by
    have h := hf78.2
    change (rows.getD (b+79) []).take 3=
      step 78 ((rows.getD (b+78) []).take 3) e at h
    rw [h78,step78_four_third y e yb hf78.1] at h
    exact h
  have sec79 : ((rows.getD (b+79) []).take 3).getD 1 0=11 :=
    congrArg (fun q : List Nat => q.getD 1 0) h79
  rw [take_getD _ 3 1 (by decide)] at sec79
  change (rows.getD (b+79) []).getD 1 0=11 at sec79
  have cut2 : highCarryAt (rows.getD (b+79) []) (scalarCarry (b+79)) 2=1 := by
    rcases ret.2.2.2 with h | h
    · exact h.2.1
    · have hh := pair_second _ 8 16 h.1; omega
  have third79 : ((rows.getD (b+79) []).take 3).getD 2 0=z :=
    congrArg (fun q : List Nat => q.getD 2 0) h79
  rw [take_getD _ 3 2 (by decide)] at third79
  change (rows.getD (b+79) []).getD 2 0=z at third79
  have len79 := (caps_head_data width rows hc (b+79) (by omega)).source_length
  have hcut := highCarryAt_eq (rows.getD (b+79) [])
    (scalarCarry (b+79)) 2 (by omega)
  have cut79 : (z+f)/10=1 := by
    change highCarryAt (rows.getD (b+79) []) (scalarCarry (b+79)) 2=
      ((rows.getD (b+79) []).getD 2 0+f)/10 at hcut
    omega
  have eb : e≤1 := hf78.1
  have zb : z≤18 := by dsimp only [z]; omega
  have he79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc b hb 3 (by decide) hw
  have hf79 := partial_edge_forward 79 _ _ f he79
  have next : (rows.getD ((b+80)%240) []).take 3=[17,3,w] := by
    have h := hf79.2
    change (rows.getD ((b+80)%240) []).take 3=
      step 79 ((rows.getD (b+79) []).take 3) f at h
    rw [h79,step79_eleven_third z f zb hf79.1,cut79] at h
    exact h
  have wb : w≤18 := by dsimp only [w]; omega
  have early := caps_next_base_pair_third_cover width rows hc b hb hw
    3 w (Or.inl rfl) wb next
  exact zero_pair_return x d e f y z w hx hf77.1 hf78.1 hf79.1
    cut77 rfl rfl cut79 rfl early

theorem caps_phase76_zero_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 4≤width)
    (ht : (rows.getD (b+76) []).getD 2 0=0) :
    (rows.getD (b+76) []).getD 3 0=3 ∨
    (rows.getD (b+76) []).getD 3 0=4 ∨
    (rows.getD (b+76) []).getD 3 0=7 ∨
    (rows.getD (b+76) []).getD 3 0=8 ∨
    (rows.getD (b+76) []).getD 3 0=12 ∨
    (rows.getD (b+76) []).getD 3 0=13 ∨
    (rows.getD (b+76) []).getD 3 0=16 ∨
    (rows.getD (b+76) []).getD 3 0=17 := by
  let t := (rows.getD (b+76) []).getD 3 0
  let a := actualInlet rows b 76 4
  let x := t%10+(t+a)/10
  have hp : (rows.getD (b+76) []).take 2=[1,2] := by
    simpa only [Terminal73TwoCell.live76,List.mem_singleton] using
      Terminal73TwoCell.caps_pair76 width rows hc b hb (by omega)
  have len76 := (caps_head_data width rows hc (b+76) (by omega)).source_length
  have entry : (rows.getD (b+76) []).take 4=[1,2,0,t] :=
    take4_of_pair _ 1 2 0 t (by omega) hp ht rfl
  have he := caps_late_partial_edge width rows hc b hb
    76 (by decide) (by decide) 4 (by decide) hw
  have hs := he
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨_phase,_positive⟩,hsrc⟩,_dst⟩,_inlet⟩,_exit⟩,_raw⟩
  have tb : t≤18 := by
    have hm : t∈(rows.getD (b+76) []).take 4 := by rw [entry]; simp
    exact of_decide_eq_true (List.all_eq_true.mp hsrc t hm)
  have hf := partial_edge_forward 76 _ _ a he
  have ab : a≤1 := hf.1
  have h77 : (rows.getD (b+77) []).take 3=[3,2,x] := by
    have h := hf.2
    change (rows.getD (b+77) []).take 3=
      step 76 ((rows.getD (b+76) []).take 4) a at h
    rw [entry,step76_zero_fourth t a tb ab] at h
    exact h
  have pair77 : (rows.getD (b+77) []).take 2=[3,2] := by
    have h := congrArg (fun q : List Nat => q.take 2) h77
    simpa only [List.take_take,show min 2 3=2 by rfl] using h
  have third77 : ((rows.getD (b+77) []).take 3).getD 2 0=x :=
    congrArg (fun q : List Nat => q.getD 2 0) h77
  rw [take_getD _ 3 2 (by decide)] at third77
  change (rows.getD (b+77) []).getD 2 0=x at third77
  have xb : x≤10 := by dsimp only [x]; omega
  have profile := caps_phase77_two_small_profile width rows hc b hb
    (by omega) pair77 (by omega)
  rw [third77] at profile
  have xc : x=3 ∨ x=4 ∨ x=7 ∨ x=8 := by
    unfold PairProfile at profile
    omega
  exact zero_fourth_cover t a x tb ab rfl xc

#print axioms step76_zero_fourth
#print axioms step77_two_third
#print axioms step78_four_third
#print axioms step79_eleven_third
#print axioms caps_phase77_two_small_profile
#print axioms caps_phase76_zero_fourth_cover
end W20ScalarT240.Terminal76ZeroFourth
