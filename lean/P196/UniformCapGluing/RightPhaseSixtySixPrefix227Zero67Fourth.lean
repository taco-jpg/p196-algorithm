import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual66[2,2,7] with actual67 drop3 exit0 has fourth66 in{0,1,2,10,11}.
The same actual rows force K68=1 and69[16,17,C69] with14<=C69<=18.
Independent widths>=4; no pending head/rank/1718 result is assumed.
Eleven exact routine support copies receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtySixPrefix227Zero67Fourth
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

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem actual_fourth_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228)
    (hw : 4≤(R t).length) : coeff (R t) 3≤18 := by
  have row := split_four (R t) hw
  have hm : coeff (R t) 3∈
      coeff (R t) 0::coeff (R t) 1::coeff (R t) 2::coeff (R t) 3::(R t).drop 4 := by simp
  rw [← row] at hm
  exact (h t t.isLt).1 _ (by simp [hm])

theorem right228_phase66_prefix227_zero67_fourth_refinement
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=2)
    (c66 : coeff (R 66) 2=7)
    (k67zero : exitCarry ((R 67).drop 3).reverse (tableFrame 67).highIn=0) :
    let D := fun t : Nat => coeff (R t) 3
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    D 67+9*K 66=D 66+7 ∧ 7≤D 67 ∧ D 67≤9 ∧
    D 68=2*D 67+E 67 ∧ K 68=1 ∧
    coeff (R 69) 0=16 ∧ coeff (R 69) 1=17 ∧
    coeff (R 69) 2=D 68 ∧ 14≤coeff (R 69) 2 ∧ coeff (R 69) 2≤18 ∧
    (D 66=0 ∨ D 66=1 ∨ D 66=2 ∨ D 66=10 ∨ D 66=11) := by
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    have hp := hw p
    omega
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let T := fun t : Nat => (R t).drop 3
  let S := fun t : Nat => (R t).drop 4
  let K := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change K 67=0 at k67zero
  change D 67+9*K 66=D 66+7 ∧ 7≤D 67 ∧ D 67≤9 ∧
    D 68=2*D 67+E 67 ∧ K 68=1 ∧
    coeff (R 69) 0=16 ∧ coeff (R 69) 1=17 ∧
    C 69=D 68 ∧ 14≤C 69 ∧ C 69≤18 ∧
    (D 66=0 ∨ D 66=1 ∨ D 66=2 ∨ D 66=10 ∨ D 66=11)
  have k66b : K 66≤1 := actual_suffix_bound R h (66 : Fin 228) 3
  have k68b : K 68≤1 := actual_suffix_bound R h (68 : Fin 228) 3
  have row66 := split_three (R 66) (hw3 (66 : Fin 228))
  rw [a66,b66,c66] at row66
  change R 66=2::2::7::T 66 at row66
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have out67 := high_three (tableFrame 66) 2 2 2 7 0 2 4
    (T 66) (R 67) rfl rfl (hw3 (67 : Fin 228)) edge66
  change highPairValue 2 2 0 ((2+(7+K 66)/10)/10)=coeff (R 67) 0 ∧
    highPairValue 2 2 0 ((7+K 66)/10)=coeff (R 67) 1 ∧
    highPairValue 2 7 0 (K 66)=C 67 at out67
  have q66 : (7+K 66)/10=0 := by omega
  have a67 : coeff (R 67) 0=4 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.1.symm
  have b67 : coeff (R 67) 1=4 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.1.symm
  have c67 : coeff (R 67) 2=9 := by
    change C 67=9
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.2.symm
  clear row66 edge66 out67
  have row67 := split_three (R 67) (hw3 (67 : Fin 228))
  rw [a67,b67,c67] at row67
  change R 67=4::4::9::T 67 at row67
  have edge67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at edge67
  rw [row67] at edge67
  have out68 := low_three (tableFrame 67) 4 4 4 9 0 4 8
    (T 67) (R 68) rfl rfl (hw3 (68 : Fin 228)) edge67
  change lowJointValue 4 4 0 ((9+K 67)/10)=
      (coeff (R 68) 0,coeff (R 68) 1) ∧
    lowJointValue 4 9 0 (K 67)=(coeff (R 68) 1,C 68) at out68
  rw [k67zero] at out68
  have a68 : coeff (R 68) 0=8 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out68.1).symm
  have b68 : coeff (R 68) 1=8 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out68.1).symm
  have c68 : coeff (R 68) 2=18 := by
    change C 68=18
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out68.2).symm
  clear row67 edge67 out68
  have d66b : D 66≤18 := actual_fourth_bound R h (66 : Fin 228) (hw (66 : Fin 228))
  have d67b : D 67≤18 := actual_fourth_bound R h (67 : Fin 228) (hw (67 : Fin 228))
  have d68b : D 68≤18 := actual_fourth_bound R h (68 : Fin 228) (hw (68 : Fin 228))
  have e66b : E 66≤1 := actual_suffix_bound R h (66 : Fin 228) 4
  have e67b : E 67≤1 := actual_suffix_bound R h (67 : Fin 228) 4
  have e68b : E 68≤1 := actual_suffix_bound R h (68 : Fin 228) 4
  have row66 := split_four (R 66) (hw (66 : Fin 228))
  rw [a66,b66,c66] at row66
  change R 66=2::2::7::D 66::S 66 at row66
  have row67 := split_four (R 67) (hw (67 : Fin 228))
  rw [a67,b67,c67] at row67
  change R 67=4::4::9::D 67::S 67 at row67
  have row68 := split_four (R 68) (hw (68 : Fin 228))
  rw [a68,b68,c68] at row68
  change R 68=8::8::18::D 68::S 68 at row68
  have suffix66 : T 66=D 66::S 66 := by change (R 66).drop 3=_; rw [row66]; rfl
  have suffix67 : T 67=D 67::S 67 := by change (R 67).drop 3=_; rw [row67]; rfl
  have suffix68 : T 68=D 68::S 68 := by change (R 68).drop 3=_; rw [row68]; rfl
  have k66eq : K 66=(D 66+E 66)/10 := by
    change exitCarry (T 66).reverse (tableFrame 66).highIn=_
    rw [suffix66,reverse_exit]
  have k67eq : K 67=(D 67+E 67)/10 := by
    change exitCarry (T 67).reverse (tableFrame 67).highIn=_
    rw [suffix67,reverse_exit]
  have k68eq : K 68=(D 68+E 68)/10 := by
    change exitCarry (T 68).reverse (tableFrame 68).highIn=_
    rw [suffix68,reverse_exit]
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have fourth67 := actual_high_value (tableFrame 66) [2,2,2,2] (S 66)
    ([4,4]++R 67) 7 (D 66) 0 2 4 5 rfl rfl
      (padded_four_bound 4 (R 67) (hw (67 : Fin 228))) edge66
  change D 66%10+(7+(D 66+E 66)/10)%10=D 67 at fourth67
  rw [← k66eq] at fourth67
  have edge67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at edge67
  rw [row67] at edge67
  have out68 := actual_low_value (tableFrame 67) [4,4,4,4] (S 67)
    ([8,8]++R 68) 9 (D 67) 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 68) (hw (68 : Fin 228))) edge67
  have fourth68 := congrArg Prod.snd out68
  change D 67%10+(D 67+E 67)%10=D 68 at fourth68
  have d67l : 7≤D 67 := by omega
  have d67u : D 67≤9 := by omega
  have d68eq : D 68=2*D 67+E 67 := by omega
  have d68l : 14≤D 68 := by omega
  have k68one : K 68=1 := by omega
  have correlation : D 67+9*K 66=D 66+7 := by omega
  have d66cases : D 66=0 ∨ D 66=1 ∨ D 66=2 ∨ D 66=10 ∨ D 66=11 := by omega
  have edge68 := h 68 (by decide)
  change Accept (rightFrame (tableFrame 68) 0 8 16)
    ([8,8]++R 68) ([16,16]++R 69) at edge68
  rw [row68] at edge68
  have target69 : 5<([16,16]++R (69 : Nat)).length :=
    padded_four_bound 16 (R 69) (hw (69 : Fin 228))
  have first69 := actual_high_value (tableFrame 68) [8,8] (18::D 68::S 68)
    ([16,16]++R 69) 8 8 0 8 16 2 rfl rfl
      (Nat.lt_trans (by decide : 2<5) target69) edge68
  rw [reverse_exit,reverse_exit] at first69
  change highPairValue 8 8 0 ((18+(D 68+E 68)/10)/10)=coeff (R 69) 0 at first69
  rw [← k68eq,k68one] at first69
  have a69 : coeff (R 69) 0=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first69.symm
  have second69 := actual_high_value (tableFrame 68) [8,8,8] (D 68::S 68)
    ([16,16]++R 69) 8 18 0 8 16 3 rfl rfl
      (Nat.lt_trans (by decide : 3<5) target69) edge68
  rw [reverse_exit] at second69
  change highPairValue 8 18 0 ((D 68+E 68)/10)=coeff (R 69) 1 at second69
  rw [← k68eq,k68one] at second69
  have b69 : coeff (R 69) 1=17 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second69.symm
  have third69 := actual_high_value (tableFrame 68) [8,8,8,8] (S 68)
    ([16,16]++R 69) 18 (D 68) 0 8 16 4 rfl rfl
      (Nat.lt_trans (by decide : 4<5) target69) edge68
  change (D 68+1)%10+(18+(D 68+E 68)/10)%10=C 69 at third69
  rw [← k68eq,k68one] at third69
  have c69eq : C 69=D 68 := by omega
  exact ⟨correlation,d67l,d67u,d68eq,k68one,a69,b69,c69eq,by omega,by omega,d66cases⟩

end N76RightPhaseSixtySixPrefix227Zero67Fourth
#print axioms N76RightPhaseSixtySixPrefix227Zero67Fourth.right228_phase66_prefix227_zero67_fourth_refinement
