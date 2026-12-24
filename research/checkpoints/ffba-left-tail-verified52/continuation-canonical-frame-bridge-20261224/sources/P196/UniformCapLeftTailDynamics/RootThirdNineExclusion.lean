import P196.UniformCapLeftTailDynamics.RootThirdDomain
import P196.UniformCapLeftTailDynamics.FourthTail
import P196.UniformCapLeftTailDynamics.OpeningHeads

/-! Exclude the actual root-third-nine branch by retaining the same
fourth coefficients through the opening rows. Small widths use the
verified root-head theorem; no missing physical coefficient is assumed.
The all-phase scalar domains and physical tail extraction are reused. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem nine_split_last (A : List Nat) (h : A≠[]) :
    A=A.dropLast++[A.getLastD 0] := by
  have he := List.dropLast_concat_getLast h
  simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast h,
    Option.getD_some] using he.symm

private theorem nine_split_three (A : List Nat) (hlen : 3≤A.length) :
    ∃ P w z x, A=P++[w,z,x] := by
  have h0 : A≠[] := by intro he; simp [he] at hlen
  have h1 : A.dropLast≠[] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_dropLast,List.length_nil] at hh
    omega
  have h2 : A.dropLast.dropLast≠[] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_dropLast,List.length_nil] at hh
    omega
  refine ⟨A.dropLast.dropLast.dropLast,A.dropLast.dropLast.getLastD 0,
    A.dropLast.getLastD 0,A.getLastD 0,?_⟩
  calc
    A=A.dropLast++[A.getLastD 0] := nine_split_last A h0
    _=(A.dropLast.dropLast++[A.dropLast.getLastD 0])++[A.getLastD 0] :=
      congrArg (fun B : List Nat => B++[A.getLastD 0]) (nine_split_last A.dropLast h1)
    _=((A.dropLast.dropLast.dropLast++[A.dropLast.dropLast.getLastD 0])++
        [A.dropLast.getLastD 0])++[A.getLastD 0] :=
      congrArg (fun B : List Nat => (B++[A.dropLast.getLastD 0])++[A.getLastD 0])
        (nine_split_last A.dropLast.dropLast h2)
    _=A.dropLast.dropLast.dropLast++[A.dropLast.dropLast.getLastD 0,
        A.dropLast.getLastD 0,A.getLastD 0] := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem nine_split_four (A : List Nat) (hlen : 4≤A.length) :
    ∃ P v w z x, A=P++[v,w,z,x] := by
  obtain ⟨R,w,z,x,hR⟩ := nine_split_three A (by omega)
  have hlenR : 1≤R.length := by
    have he := congrArg List.length hR
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hne : R≠[] := by intro he; simp [he] at hlenR
  refine ⟨R.dropLast,R.getLastD 0,w,z,x,?_⟩
  calc
    A=R++[w,z,x] := hR
    _=(R.dropLast++[R.getLastD 0])++[w,z,x] :=
      congrArg (fun B : List Nat => B++[w,z,x]) (nine_split_last R hne)
    _=R.dropLast++[R.getLastD 0,w,z,x] := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem nine_append_tails (P : List Nat) (w z x : Nat) :
    prefix3 (P++[w,z,x])=P ∧ tail2 (P++[w,z,x])=w ∧
    tail1 (P++[w,z,x])=z ∧ tail0 (P++[w,z,x])=x := by
  simp [prefix3,tail0,tail1,tail2,List.getLastD_eq_getLast?,
    List.dropLast_append_cons]

private theorem nine_root_head_false (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (T : List Nat) (hroot : Q 0=9::T) : False := by
  have hh := UniformCapOpeningHeads.returning_left_root_head
    0 Q h (⟨0,by decide⟩ : Fin 3) 9 T hroot
  omega

private theorem nine_actual_last_domains (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) :
    (tail0 (Q 3)=12 ∨ tail0 (Q 3)=16) ∧
    (tail0 (Q 5)=10 ∨ tail0 (Q 5)=15) := by
  have h3 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨3,by decide⟩ : Fin 228)
  have h5 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨5,by decide⟩ : Fin 228)
  have hd3 : UniformCapLeftTailDomains.admissibleLast 0 3=[12,16] := by decide +kernel
  have hd5 : UniformCapLeftTailDomains.admissibleLast 0 5=[10,15] := by decide +kernel
  change tail0 (Q 3)∈UniformCapLeftTailDomains.admissibleLast 0 3 at h3
  change tail0 (Q 5)∈UniformCapLeftTailDomains.admissibleLast 0 5 at h5
  rw [hd3] at h3
  rw [hd5] at h5
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h3 h5
  exact ⟨h3,h5⟩

private theorem nine_next_third_outlet
    {q k1 w2 k2 z2 x2 z3 x3 : Nat}
    (h1 : TwoTailStep false false 4 16 8 q k1 z2 x2)
    (h2 : TwoTailStep true false 8 z2 x2 w2 k2 z3 x3)
    (h3 : x3=12 ∨ x3=16) : (q+k1)/10=1 := by
  dsimp only [TwoTailStep] at h1
  rcases h1 with ⟨_,_,_,hq,hk1,_,_,_,hx2,hz2⟩
  let a1 := (q+k1)/10
  have ha1 : a1≤1 := by dsimp [a1]; omega
  have hb1 : (16+a1)/10=1 := by omega
  have hx2' := hx2 rfl
  change x2=(8+(16+(q+k1)/10)/10)%10+8 at hx2'
  change z2=(16+(q+k1)/10)%10+6 at hz2
  have hx2v : x2=17 := by omega
  have hz2v : z2=12+a1 := by dsimp [a1]; omega
  rw [hz2v,hx2v] at h2
  dsimp only [TwoTailStep] at h2
  rcases h2 with ⟨_,_,_,hw2,hk2,_,_,_,hx3,_⟩
  have ha2 : (w2+k2)/10≤1 := by omega
  have hb2 : (12+a1+(w2+k2)/10)/10=1 := by omega
  have hx3' := hx3 rfl
  change x3=(17+(12+a1+(w2+k2)/10)/10)%10+(12+a1+1)%10 at hx3'
  have hx3v : x3=11+a1 := by omega
  have ha1v : a1=1 := by omega
  exact ha1v

private theorem nine_zero_fourth_obstruction (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (T2 : List Nat)
    (hrow2 : Q 2=T2++[0,0,13,17]) : False := by
  have hw2 : 4≤(Q 2).length := by
    rw [hrow2]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hwidth := returning_left_constant_width 0 Q h
  have hw0 : 4≤(Q 0).length := by rw [hwidth 2 (by decide)] at hw2; exact hw2
  have hw3 : 4≤(Q 3).length := by rw [hwidth 3 (by decide)]; exact hw0
  have hw4 : 3≤(Q 4).length := by rw [hwidth 4 (by decide)]; omega
  obtain ⟨T3,w3,z3,x3,hrow3⟩ := nine_split_three (Q 3) (by omega)
  obtain ⟨T4,w4,z4,x4,hrow4⟩ := nine_split_three (Q 4) hw4
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  rw [hrow2,hrow3] at h2
  have h2' : Accept (leftFrame (tableFrame 2) 0 8 16)
      (T2++[0,0,13,17,8,8]) (T3++[w3,z3,x3,16,16]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2
  have hf2 := table_shape 2 (by decide)
  have hp2 : bounded T2 := by
    intro a ha
    exact h2'.1 a (List.mem_append_left _ ha)
  have ha2 := exit_bound T2 (tableFrame 2).lowIn hf2.lowIn hp2
  have hr2 : ∀ a, a≤1 → (8+a)/10=0 := by intro a ha; omega
  have ht2 := accepted_left_third_tail (tableFrame 2) true false T2 T3
    8 0 8 0 0 13 17 w3 z3 x3 hf2 (by decide) hr2 (by decide)
    (by decide +kernel) (by decide +kernel) h2'
  change w3=(0+(0+exitCarry T2 (tableFrame 2).lowIn)/10)%10+0 at ht2
  have hw3v : w3=0 := by omega
  have hp2' := accepted_two_tail_relation (tableFrame 2) true false
    (T2++[0]) (T3++[w3]) 8 0 13 17 z3 x3 hf2
    (by simp [N76UniformCapGluing.LeftTail.Six])
    (by decide +kernel) (by decide +kernel)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2')
  dsimp only [TwoTailStep] at hp2'
  rcases hp2' with ⟨_,_,_,_,hk2,_,_,_,hx3,hz3⟩
  have hx3' := hx3 rfl
  change x3=(17+(13+(0+exitCarry (T2++[0]) (tableFrame 2).lowIn)/10)/10)%10+4 at hx3'
  change z3=(13+(0+exitCarry (T2++[0]) (tableFrame 2).lowIn)/10)%10+1 at hz3
  have hz3v : z3=4 := by omega
  have hx3v : x3=12 := by omega
  have hrow3' : Q 3=T3++[0,4,12] := by
    simpa only [hw3v,hz3v,hx3v] using hrow3
  have hT3len : 1≤T3.length := by
    have he := congrArg List.length hrow3'
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hT3ne : T3≠[] := by intro he; simp [he] at hT3len
  have hT3split := nine_split_last T3 hT3ne
  have hrow3four : Q 3=T3.dropLast++[T3.getLastD 0,0,4,12] := by
    calc
      Q 3=T3++[0,4,12] := hrow3'
      _=(T3.dropLast++[T3.getLastD 0])++[0,4,12] :=
        congrArg (fun A : List Nat => A++[0,4,12]) hT3split
      _=T3.dropLast++[T3.getLastD 0,0,4,12] := by
        simp only [List.append_assoc,List.cons_append,List.nil_append]
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  rw [hrow3four,hrow4] at h3
  have h3' : Accept (leftFrame (tableFrame 3) 1 7 14)
      (T3.dropLast++[T3.getLastD 0,0,4,12,16,16])
      (T4++[w4,z4,x4,14,14]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3
  have hf3 := table_shape 3 (by decide)
  have hv3 : T3.getLastD 0≤18 := h3'.1 _ (by simp)
  have hp3 : bounded T3.dropLast := by
    intro a ha
    exact h3'.1 a (List.mem_append_left _ ha)
  have ha3 := exit_bound T3.dropLast (tableFrame 3).lowIn hf3.lowIn hp3
  have hk3 : (T3.getLastD 0+exitCarry T3.dropLast (tableFrame 3).lowIn)/10≤1 := by
    omega
  have hr3 : ∀ a, a≤1 → (16+a)/10=1 := by intro a ha; omega
  have ht3 := accepted_left_third_tail (tableFrame 3) false false T3.dropLast T4
    16 1 7 (T3.getLastD 0) 0 4 12 w4 z4 x4 hf3 (by decide) hr3 (by decide)
    (by decide +kernel) (by decide +kernel) h3'
  change w4=(0+(T3.getLastD 0+exitCarry T3.dropLast (tableFrame 3).lowIn)/10)%10+0 at ht3
  have hw4v : w4≤1 := by omega
  have hp3' := accepted_two_tail_relation (tableFrame 3) false false
    (T3.dropLast++[T3.getLastD 0]) (T4++[w4]) 16 0 4 12 z4 x4 hf3
    (by simp [N76UniformCapGluing.LeftTail.Six])
    (by decide +kernel) (by decide +kernel)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3')
  dsimp only [TwoTailStep] at hp3'
  rcases hp3' with ⟨_,_,_,_,hk3',_,_,_,hx4,hz4⟩
  have hx4' := hx4 rfl
  change x4=(12+(4+(0+exitCarry (T3.dropLast++[T3.getLastD 0]) (tableFrame 3).lowIn)/10)/10)%10+3 at hx4'
  change z4=(4+(0+exitCarry (T3.dropLast++[T3.getLastD 0]) (tableFrame 3).lowIn)/10)%10+5 at hz4
  have hz4v : z4=9 := by omega
  have hx4v : x4=5 := by omega
  have hrow4' : Q 4=T4++[w4,9,5] := by
    simpa only [hz4v,hx4v] using hrow4
  have hp4 := returning_left_two_tail 0 Q h (by omega) 4 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 4)) (tail0 (Q 4))
    (tail2 (Q 4)) (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail1 (Q 5)) (tail0 (Q 5)) at hp4
  have htt4 := nine_append_tails T4 w4 9 5
  rw [hrow4',htt4.1,htt4.2.1,htt4.2.2.1,htt4.2.2.2] at hp4
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,_,hk4,_,_,_,hx5,_⟩
  have ha4 : (w4+exitCarry T4 (tableFrame 4).lowIn)/10=0 := by omega
  have hx5' := hx5 rfl
  change tail0 (Q 5)=(5+(9+(w4+exitCarry T4 (tableFrame 4).lowIn)/10)/10)%10+9 at hx5'
  have hx5v : tail0 (Q 5)=14 := by omega
  have hd5 := (nine_actual_last_domains Q h).2
  omega


private theorem nine_forced_inner_boundary (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P : List Nat)
    (hroot : Q 0=P++[9,6,2]) :
    ∃ U R, Q 0=U++[9,9,6,2] ∧ U≠[] ∧ 5≤(Q 0).length ∧
      Q 1=R++[9,16,8] ∧
      exitCarry U (tableFrame 0).lowIn=1 ∧
      exitCarry R (tableFrame 1).lowIn=1 := by
  have hk0 := (returning_left_suffix_w62_third_domain Q h P 9 hroot).2 rfl
  have hPne : P≠[] := by
    intro he
    exact nine_root_head_false Q h [6,2] (by simpa only [he,List.nil_append] using hroot)
  have hPsplit := nine_split_last P hPne
  let U := P.dropLast
  let v := P.getLastD 0
  have hroot4 : Q 0=U++[v,9,6,2] := by
    calc
      Q 0=P++[9,6,2] := hroot
      _=(P.dropLast++[P.getLastD 0])++[9,6,2] :=
        congrArg (fun A : List Nat => A++[9,6,2]) hPsplit
      _=U++[v,9,6,2] := by
        simp only [U,v,List.append_assoc,List.cons_append,List.nil_append]
  have hw0 : 4≤(Q 0).length := by
    rw [hroot4]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hwidth := returning_left_constant_width 0 Q h
  have hw1 : 3≤(Q 1).length := by rw [hwidth 1 (by decide)]; omega
  obtain ⟨R,q,z1,x1,hrow1⟩ := nine_split_three (Q 1) hw1
  have hp0 := returning_left_two_tail 0 Q h (by omega) 0 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 0)) (tail0 (Q 0))
    (tail2 (Q 0)) (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) at hp0
  have htt0 := nine_append_tails P 9 6 2
  have htt1 := nine_append_tails R q z1 x1
  rw [hroot,htt0.1,htt0.2.1,htt0.2.2.1,htt0.2.2.2,hk0,
    hrow1,htt1.2.2.1,htt1.2.2.2] at hp0
  dsimp only [TwoTailStep] at hp0
  rcases hp0 with ⟨_,_,_,_,_,_,_,_,hx1,hz1⟩
  have hx1' := hx1 rfl
  change x1=8 at hx1'
  change z1=16 at hz1
  have hz1v : z1=16 := by omega
  have hx1v : x1=8 := by omega
  have hrow1' : Q 1=R++[q,16,8] := by simpa only [hz1v,hx1v] using hrow1
  have hp1 := returning_left_two_tail 0 Q h (by omega) 1 (by decide)
  change TwoTailStep false false 4 (tail1 (Q 1)) (tail0 (Q 1))
    (tail2 (Q 1)) (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) at hp1
  have htt1' := nine_append_tails R q 16 8
  rw [hrow1',htt1'.1,htt1'.2.1,htt1'.2.2.1,htt1'.2.2.2] at hp1
  have hp2 := returning_left_two_tail 0 Q h (by omega) 2 (by decide)
  change TwoTailStep true false 8 (tail1 (Q 2)) (tail0 (Q 2))
    (tail2 (Q 2)) (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) at hp2
  have ha1 := nine_next_third_outlet hp1 hp2 (nine_actual_last_domains Q h).1
  have hk1 : exitCarry R (tableFrame 1).lowIn≤1 := hp1.2.2.2.2.1
  have hc0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at hc0
  rw [hroot4,hrow1'] at hc0
  have hc0' : Accept (leftFrame (tableFrame 0) 0 2 4)
      (U++[v,9,6,2,2,2]) (R++[q,16,8,4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc0
  have hf0 := table_shape 0 (by decide)
  have hv : v≤18 := hc0'.1 v (by simp)
  have hpU : bounded U := by
    intro a ha
    exact hc0'.1 a (List.mem_append_left _ ha)
  have haU := exit_bound U (tableFrame 0).lowIn hf0.lowIn hpU
  have hcarryP : exitCarry P (tableFrame 0).lowIn=
      (v+exitCarry U (tableFrame 0).lowIn)/10 := by
    have he := congrArg (fun A : List Nat => exitCarry A (tableFrame 0).lowIn) hPsplit
    simpa only [U,v,exit_append,exitCarry] using he
  have hk0' : (v+exitCarry U (tableFrame 0).lowIn)/10=1 := by omega
  have hr0 : ∀ a, a≤1 → (2+a)/10=0 := by intro a ha; omega
  have ht0 := accepted_left_third_tail (tableFrame 0) true false U R
    2 0 2 v 9 6 2 q 16 8 hf0 (by decide) hr0 (by decide)
    (by decide +kernel) (by decide +kernel) hc0'
  change q=(9+(v+exitCarry U (tableFrame 0).lowIn)/10)%10+v%10 at ht0
  have hqmod : q=v%10 := by omega
  have hqB : q≤9 := by omega
  have hq9 : q=9 := by omega
  have hRcarry : exitCarry R (tableFrame 1).lowIn=1 := by omega
  have hv9 : v=9 := by omega
  have hUcarry : exitCarry U (tableFrame 0).lowIn=1 := by omega
  have hroot4' : Q 0=U++[9,9,6,2] := by simpa only [hv9] using hroot4
  have hUne : U≠[] := by
    intro he
    exact nine_root_head_false Q h [9,6,2]
      (by simpa only [he,List.nil_append] using hroot4')
  have hUlen : 1≤U.length := by
    cases he : U with
    | nil => exact False.elim (hUne he)
    | cons a A => simp
  have hw5 : 5≤(Q 0).length := by
    rw [hroot4']
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨U,R,hroot4',hUne,hw5,?_,hUcarry,hRcarry⟩
  simpa only [hq9] using hrow1'


/-- An actual returning LEFT cap cannot have third-from-last root
coefficient nine when its last pair is (6,2). The root-head theorem
dispatches both short boundary cases before any fifth cell is used. -/
theorem returning_left_root_third_ne_nine (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P : List Nat)
    (hroot : Q 0=P++[9,6,2]) : False := by
  obtain ⟨U,R,hQ0,hUne,hw0,hQ1,hUcarry,hRcarry⟩ :=
    nine_forced_inner_boundary Q h P hroot
  have hwidth := returning_left_constant_width 0 Q h
  have hw1 : 5≤(Q 1).length := by rw [hwidth 1 (by decide)]; exact hw0
  have hw2 : 4≤(Q 2).length := by rw [hwidth 2 (by decide)]; omega
  have hUsplit := nine_split_last U hUne
  let T := U.dropLast
  let n := U.getLastD 0
  have hQ05 : Q 0=T++[n,9,9,6,2] := by
    calc
      Q 0=U++[9,9,6,2] := hQ0
      _=(U.dropLast++[U.getLastD 0])++[9,9,6,2] :=
        congrArg (fun A : List Nat => A++[9,9,6,2]) hUsplit
      _=T++[n,9,9,6,2] := by
        simp only [T,n,List.append_assoc,List.cons_append,List.nil_append]
  have hRlen : 2≤R.length := by
    have he := congrArg List.length hQ1
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hRne : R≠[] := by intro he; simp [he] at hRlen
  have hSne : R.dropLast≠[] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_dropLast,List.length_nil] at hh
    omega
  have hRsplit := nine_split_last R hRne
  have hSsplit := nine_split_last R.dropLast hSne
  let S := R.dropLast
  let v1 := R.getLastD 0
  let T1 := R.dropLast.dropLast
  let n1 := R.dropLast.getLastD 0
  have hQ14 : Q 1=S++[v1,9,16,8] := by
    calc
      Q 1=R++[9,16,8] := hQ1
      _=(R.dropLast++[R.getLastD 0])++[9,16,8] :=
        congrArg (fun A : List Nat => A++[9,16,8]) hRsplit
      _=S++[v1,9,16,8] := by
        simp only [S,v1,List.append_assoc,List.cons_append,List.nil_append]
  have hcarryU : exitCarry U (tableFrame 0).lowIn=
      (n+exitCarry T (tableFrame 0).lowIn)/10 := by
    have he := congrArg (fun A : List Nat => exitCarry A (tableFrame 0).lowIn) hUsplit
    simpa only [T,n,exit_append,exitCarry] using he
  have hbeta0 : (n+exitCarry T (tableFrame 0).lowIn)/10=1 := by omega
  have hc0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at hc0
  rw [hQ05,hQ14] at hc0
  have hc0' : Accept (leftFrame (tableFrame 0) 0 2 4)
      (T++[n,9,9,6,2,2,2]) (S++[v1,9,16,8,4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc0
  have hf0 := table_shape 0 (by decide)
  have hr0 : ∀ a, a≤1 → (2+a)/10=0 := by intro a ha; omega
  have hfour0 := accepted_left_fourth_tail (tableFrame 0) true false T S
    2 0 2 n 9 9 6 2 v1 9 16 8 hf0 (by decide) hr0 (by decide)
    (by decide +kernel) (by decide +kernel) hc0'
  change v1=(9+(n+exitCarry T (tableFrame 0).lowIn)/10)%10+n%10 at hfour0
  have hv1B : v1≤9 := by omega
  have hc1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at hc1
  have hc1four := hc1
  rw [hQ14] at hc1four
  have hpS : bounded S := by
    intro a ha
    exact hc1four.1 a (List.mem_append_left _ (List.mem_append_left _ ha))
  have hf1 := table_shape 1 (by decide)
  have haS := exit_bound S (tableFrame 1).lowIn hf1.lowIn hpS
  have hcarryR : exitCarry R (tableFrame 1).lowIn=
      (v1+exitCarry S (tableFrame 1).lowIn)/10 := by
    have he := congrArg (fun A : List Nat => exitCarry A (tableFrame 1).lowIn) hRsplit
    simpa only [S,v1,exit_append,exitCarry] using he
  have hv1 : v1=9 := by omega
  have hScarry : exitCarry S (tableFrame 1).lowIn=1 := by omega
  have hcarryS : exitCarry S (tableFrame 1).lowIn=
      (n1+exitCarry T1 (tableFrame 1).lowIn)/10 := by
    have he := congrArg (fun A : List Nat => exitCarry A (tableFrame 1).lowIn) hSsplit
    simpa only [S,T1,n1,exit_append,exitCarry] using he
  have hbeta1 : (n1+exitCarry T1 (tableFrame 1).lowIn)/10=1 := by omega
  have hQ15 : Q 1=T1++[n1,9,9,16,8] := by
    calc
      Q 1=S++[v1,9,16,8] := hQ14
      _=(T1++[n1])++[v1,9,16,8] :=
        congrArg (fun A : List Nat => A++[v1,9,16,8]) hSsplit
      _=T1++[n1,9,9,16,8] := by
        simp only [hv1,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨T2,v2,w2,z2,x2,hrow2⟩ := nine_split_four (Q 2) hw2
  rw [hQ15,hrow2] at hc1
  have hc1' : Accept (leftFrame (tableFrame 1) 0 4 8)
      (T1++[n1,9,9,16,8,4,4]) (T2++[v2,w2,z2,x2,8,8]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc1
  have hrel1 := accepted_four_tail_relation (tableFrame 1) false false T1 T2
    4 n1 9 9 16 8 v2 w2 z2 x2 hf1
    (by simp [N76UniformCapGluing.LeftTail.Six])
    (by decide +kernel) (by decide +kernel) hc1'
  dsimp only [FourTailStep,ThreeTailStep] at hrel1
  rcases hrel1 with ⟨_,_,_,⟨_,_,_,hpair1,hthird1⟩,hfour1⟩
  rw [hbeta1] at hpair1 hthird1 hfour1
  change v2=0 at hfour1
  change w2=0 at hthird1
  have hv2 : v2=0 := by omega
  have hw2v : w2=0 := by omega
  dsimp only [TwoTailStep] at hpair1
  rcases hpair1 with ⟨_,_,_,_,_,_,_,_,hx2,hz2⟩
  have hx2' := hx2 rfl
  change x2=17 at hx2'
  change z2=13 at hz2
  have hz2v : z2=13 := by omega
  have hx2v : x2=17 := by omega
  have hrow2' : Q 2=T2++[0,0,13,17] := by
    simpa only [hv2,hw2v,hz2v,hx2v] using hrow2
  exact nine_zero_fourth_obstruction Q h T2 hrow2'

/-- Remove nine from the existing root-third domain without replacing
its actual-return premise or adding a shorter cap period. -/
theorem returning_left_suffix_w62_third_domain_refined
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (w : Nat) (hroot : Q 0=P++[w,6,2]) :
    w∈[6,8,15,17] := by
  have hm := (returning_left_suffix_w62_third_domain Q h P w hroot).1
  have hn : w≠9 := by
    intro he
    exact returning_left_root_third_ne_nine Q h P (by simpa only [he] using hroot)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm ⊢
  omega

theorem checked_left_suffix_w62_third_domain_refined
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (w : Nat) (hroot : rowFn rows 0=P++[w,6,2]) :
    w∈[6,8,15,17] := by
  exact returning_left_suffix_w62_third_domain_refined (rowFn rows)
    (returning_left_of_checked 0 rows h) P w hroot

#print axioms returning_left_root_third_ne_nine
#print axioms returning_left_suffix_w62_third_domain_refined
#print axioms checked_left_suffix_w62_third_domain_refined

end UniformCapLeftTailDynamics
