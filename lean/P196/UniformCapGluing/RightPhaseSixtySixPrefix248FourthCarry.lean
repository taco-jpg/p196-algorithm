import P196.UniformCapGluing.RightPhaseSixtyNinePrefix1289Carry

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual66 [2,4,8] forces the original drop3 exit at67 to be1 and
restricts its correlated fourth coefficients at66--68.
All carries come from the same original row suffixes and original high inlets.
No fixed width or nonempty residual suffix is assumed.
Routine supports and retained triple projections receive zero repeated credit.
-/
namespace N76RightPhaseSixtySixPrefix248FourthCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem high_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+k)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+k)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) k=coeff Z 2 := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    bound he
  rw [reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩

private theorem low_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+k)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue b c (exitCarry [u,u,a] l) k=
      (coeff Z 1,coeff Z 2) := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_low_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  have h1 := actual_low_value f [u,u,a] T ([v,v]++Z)
    b c l d v 3 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length=0+3 from rfl))
    bound he
  rw [reverse_exit] at h0
  exact ⟨h0,h1⟩

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem fourth_strip_cases
    (d66 d67 d68 c69 e66 e67 e68 k66 k67 k68 k69 : Nat)
    (d66b : d66≤18) (d67b : d67≤18) (d68b : d68≤18)
    (e66b : e66≤1) (e67b : e67≤1) (e68b : e68≤1)
    (k66b : k66≤1) (k67b : k67≤1) (k68b : k68≤1)
    (rel66 : k66=(d66+e66)/10)
    (rel67 : k67=(d67+e67)/10)
    (rel68 : k68=(d68+e68)/10)
    (out67 : d67=d66%10+8+k66)
    (out68 : d68=(d67+1)%10+(d67+e67)%10)
    (out69 : c69=d68%10+4+k67+k68)
    (late : c69+k69≤9) :
    k67=1 ∧
    (d67=9 ∨ d67=10 ∨ d67=11 ∨ d67=14 ∨ d67=15 ∨ d67=16) ∧
    (d67=9 → e67=1) ∧ (d67=14 → e67=1) ∧ (d67=16 → e67=0) ∧
    (d68≤4 ∨ (10≤d68 ∧ d68≤13)) ∧
    (d66=1 ∨ d66=2 ∨ d66=3 ∨ d66=6 ∨ d66=7 ∨ d66=8 ∨
      d66=10 ∨ d66=11 ∨ d66=12 ∨ d66=15 ∨ d66=16 ∨ d66=17) := by
  have d67lower : 8≤d67 := by omega
  have nonzero67 : k67≠0 := by
    intro zero67
    have d67cases : d67=8 ∨ d67=9 := by omega
    rcases d67cases with eight|nine
    · have remE67 : (8+e67)%10=8+e67 := Nat.mod_eq_of_lt (by omega)
      have d68eq : d68=17+e67 := by
        have h8 := out68
        rw [eight] at h8
        simp only [Nat.reduceAdd,Nat.reduceMod,remE67] at h8
        omega
      have one68 : k68=1 := by omega
      have remD68 : d68%10+10=d68 := by omega
      omega
    · have zeroE67 : e67=0 := by omega
      have d68nine : d68=9 := by
        simpa only [nine,zeroE67,Nat.reduceAdd,Nat.reduceMod] using out68
      simp only [d68nine,zero67,Nat.reduceMod,Nat.add_zero] at out69
      omega
  have one67 : k67=1 := by omega
  have d67nine : 9≤d67 := by omega
  have rem67a : (d67+1)%10+10=d67+1 := by omega
  have rem67b : (d67+e67)%10+10=d67+e67 := by omega
  have sum68 : d68+19=2*d67+e67 := by omega
  have d68range : d68≤4 ∨ (10≤d68 ∧ d68≤13) := by
    have cases68 : k68=0 ∨ k68=1 := by omega
    rcases cases68 with zero68|one68
    · have small68 : d68<10 := by omega
      have rem68 : d68%10=d68 := Nat.mod_eq_of_lt small68
      left
      omega
    · have large68 : 10≤d68 := by
        by_cases small68 : d68<10
        · have rem68 : d68%10=d68 := Nat.mod_eq_of_lt small68
          omega
        · omega
      have rem68 : d68%10+10=d68 := by omega
      right
      omega
  have d67options :
      d67=9 ∨ d67=10 ∨ d67=11 ∨ d67=14 ∨ d67=15 ∨ d67=16 := by omega
  have nineE (nine : d67=9) : e67=1 := by omega
  have fourteenE (fourteen : d67=14) : e67=1 := by omega
  have sixteenE (sixteen : d67=16) : e67=0 := by omega
  have d66options :
      d66=1 ∨ d66=2 ∨ d66=3 ∨ d66=6 ∨ d66=7 ∨ d66=8 ∨
      d66=10 ∨ d66=11 ∨ d66=12 ∨ d66=15 ∨ d66=16 ∨ d66=17 := by
    have d67upper : d67≤16 := by omega
    by_cases small66 : d66<10
    · have rem66 : d66%10=d66 := Nat.mod_eq_of_lt small66
      have upper66 : d66≤8 := by omega
      have zero66 : k66=0 := by omega
      omega
    · have one66 : k66=1 := by omega
      have rem66 : d66%10+10=d66 := by omega
      omega
  exact ⟨one67,d67options,nineE,fourteenE,sixteenE,d68range,d66options⟩

theorem right228_phase66_prefix248_fourth_carry_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=4)
    (c66 : coeff (R 66) 2=8) :
    let D := fun t : Nat => coeff (R t) 3
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    K 67=1 ∧
    (D 67=9 ∨ D 67=10 ∨ D 67=11 ∨ D 67=14 ∨ D 67=15 ∨ D 67=16) ∧
    (D 67=9 → E 67=1) ∧ (D 67=14 → E 67=1) ∧ (D 67=16 → E 67=0) ∧
    (D 68≤4 ∨ (10≤D 68 ∧ D 68≤13)) ∧
    (D 66=1 ∨ D 66=2 ∨ D 66=3 ∨ D 66=6 ∨ D 66=7 ∨ D 66=8 ∨
      D 66=10 ∨ D 66=11 ∨ D 66=12 ∨ D 66=15 ∨ D 66=16 ∨ D 66=17) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let S := fun t : Nat => (R t).drop 3
  let U := fun t : Nat => (R t).drop 4
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat =>
    exitCarry (U t).reverse (tableFrame t).highIn
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have k66b : K 66≤1 := actual_suffix_bound R h (66 : Fin 228) 3
  have k67b : K 67≤1 := actual_suffix_bound R h (67 : Fin 228) 3
  have k68b : K 68≤1 := actual_suffix_bound R h (68 : Fin 228) 3
  have e66b : E 66≤1 := actual_suffix_bound R h (66 : Fin 228) 4
  have e67b : E 67≤1 := actual_suffix_bound R h (67 : Fin 228) 4
  have e68b : E 68≤1 := actual_suffix_bound R h (68 : Fin 228) 4
  have rel66 : K 66=(D 66+E 66)/10 :=
    fourth_exit (R 66) (hw (66 : Fin 228)) (tableFrame 66).highIn
  have rel67 : K 67=(D 67+E 67)/10 :=
    fourth_exit (R 67) (hw (67 : Fin 228)) (tableFrame 67).highIn
  have rel68 : K 68=(D 68+E 68)/10 :=
    fourth_exit (R 68) (hw (68 : Fin 228)) (tableFrame 68).highIn

  have row66 := split_three (R 66) (hw3 (66 : Fin 228))
  rw [a66,b66,c66] at row66
  change R 66=2::4::8::S 66 at row66
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have out67 := high_three (tableFrame 66) 2 2 4 8 0 2 4
    (S 66) (R 67) rfl rfl (hw3 (67 : Fin 228)) edge66
  change highPairValue 2 2 0 ((4+(8+K 66)/10)/10)=coeff (R 67) 0 ∧
    highPairValue 2 4 0 ((8+K 66)/10)=coeff (R 67) 1 ∧
    highPairValue 4 8 0 (K 66)=C 67 at out67
  have q66 : (8+K 66)/10=0 := by omega
  have a67 : coeff (R 67) 0=4 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.1.symm
  have b67 : coeff (R 67) 1=6 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.1.symm
  have c67 : coeff (R 67) 2=12 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using out67.2.2.symm
  clear edge66 row66 out67

  have four66 := split_four (R 66) (hw (66 : Fin 228))
  rw [a66,b66,c66] at four66
  change R 66=2::4::8::D 66::U 66 at four66
  have full66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at full66
  rw [four66] at full66
  have d66b : D 66≤18 := full66.1 (D 66) (by simp)
  have target67 : 5<([4,4]++R (67 : Nat)).length :=
    padded_four_bound 4 (R 67) (hw (67 : Fin 228))
  have fourth67 := actual_high_value (tableFrame 66) [2,2,2,4] (U 66)
    ([4,4]++R 67) 8 (D 66) 0 2 4 5 rfl rfl target67 full66
  change highPairValue 8 (D 66) 0 (E 66)=D 67 at fourth67
  unfold highPairValue at fourth67
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,← rel66] at fourth67
  have remK66 : (8+K 66)%10=8+K 66 := Nat.mod_eq_of_lt (by omega)
  rw [remK66] at fourth67
  have d67eq : D 67=(D 66)%10+8+K 66 := by omega
  clear full66 four66 fourth67

  have row67 := split_three (R 67) (hw3 (67 : Fin 228))
  rw [a67,b67,c67] at row67
  change R 67=4::6::12::S 67 at row67
  have edge67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at edge67
  rw [row67] at edge67
  have out68 := low_three (tableFrame 67) 4 4 6 12 0 4 8
    (S 67) (R 68) rfl rfl (hw3 (68 : Fin 228)) edge67
  change lowJointValue 4 6 0 ((12+K 67)/10)=
      (coeff (R 68) 0,coeff (R 68) 1) ∧
    lowJointValue 6 12 0 (K 67)=(coeff (R 68) 1,C 68) at out68
  have q67 : (12+K 67)/10=1 := by omega
  have a68 : coeff (R 68) 0=8 := by
    simpa only [lowJointValue,q67,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out68.1).symm
  have b68 : coeff (R 68) 1=13 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q67,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out68.1).symm
  have third68 := congrArg Prod.snd out68.2
  change 2+(12+K 67)%10=C 68 at third68
  have rem67 : (12+K 67)%10=2+K 67 := by omega
  rw [rem67] at third68
  have c68eq : C 68=4+K 67 := by omega
  clear edge67 row67 out68 third68

  have four67 := split_four (R 67) (hw (67 : Fin 228))
  rw [a67,b67,c67] at four67
  change R 67=4::6::12::D 67::U 67 at four67
  have full67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at full67
  rw [four67] at full67
  have d67b : D 67≤18 := full67.1 (D 67) (by simp)
  have target68 : 5<([8,8]++R (68 : Nat)).length :=
    padded_four_bound 8 (R 68) (hw (68 : Fin 228))
  have pairFourth68 := actual_low_value (tableFrame 67) [4,4,4,6] (U 67)
    ([8,8]++R 68) 12 (D 67) 0 4 8 4 rfl rfl target68 full67
  have fourth68 := congrArg Prod.snd pairFourth68
  change (D 67+1)%10+(D 67+E 67)%10=D 68 at fourth68
  clear full67 four67 pairFourth68

  have four68 := split_four (R 68) (hw (68 : Fin 228))
  rw [a68,b68] at four68
  change R 68=8::13::C 68::D 68::U 68 at four68
  have full68 := h 68 (by decide)
  change Accept (rightFrame (tableFrame 68) 0 8 16)
    ([8,8]++R 68) ([16,16]++R 69) at full68
  rw [four68] at full68
  have d68b : D 68≤18 := full68.1 (D 68) (by simp)
  have target69 : 5<([16,16]++R (69 : Nat)).length :=
    padded_four_bound 16 (R 69) (hw (69 : Fin 228))
  have third69 := actual_high_value (tableFrame 68) [8,8,8,13] (U 68)
    ([16,16]++R 69) (C 68) (D 68) 0 8 16 4 rfl rfl (by omega) full68
  change highPairValue (C 68) (D 68) 1 (E 68)=C 69 at third69
  unfold highPairValue at third69
  have qC68 : (C 68+1)/10=0 := by omega
  rw [qC68,← rel68] at third69
  simp only [Nat.add_zero] at third69
  have remCK68 : (C 68+K 68)%10=C 68+K 68 := Nat.mod_eq_of_lt (by omega)
  rw [remCK68] at third69
  have c69eq : C 69=(D 68)%10+4+K 67+K 68 := by omega
  clear full68 four68 third69
  have late := N76RightPhaseSixtyNinePrefix1289Carry.right228_phase66_prefix248_phase69_carry_bound
    R h hw3 a66 b66 c66
  have lateBound : C 69+K 69≤9 := late.2.2
  exact fourth_strip_cases (D 66) (D 67) (D 68) (C 69)
    (E 66) (E 67) (E 68) (K 66) (K 67) (K 68) (K 69)
    d66b d67b d68b e66b e67b e68b k66b k67b k68b
    rel66 rel67 rel68 d67eq fourth68.symm c69eq lateBound

end N76RightPhaseSixtySixPrefix248FourthCarry

#print axioms N76RightPhaseSixtySixPrefix248FourthCarry.right228_phase66_prefix248_fourth_carry_options
