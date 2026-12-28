import P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269OneFifthNine
import P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineForcedBranch
import P196.UniformCapGluing.RightPhaseSeventySevenFifthNineSixthSelection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Transport the exact original76/77 sixth-column bound to the retained
actual73 branch without a new width or carry premise.
The explicit corrected original84 third3 dependency is required by the
forced-branch import; the superseded false second87=17 source is held history.
The original76 first-four projection is copied from the retained strip and
receives zero repeated credit. All clocks and suffix exits remain actual.
-/
namespace N76RightPhaseSeventyThreePrefix481269SixthSeventyEightBound
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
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

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem eleven_carry_one (e : Nat) (he : e≤1) :
    (11+e)/10=1 := by omega

private theorem original76_prefix145911_next_four
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=11) :
    coeff (R 77) 0=10 ∧ coeff (R 77) 1=10 ∧
      coeff (R 77) 2=15 ∧ coeff (R 77) 3=1 := by
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  let D := fun t : Nat => coeff (R t) 3
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  change D 76=11 at d76
  have e76b : E 76≤1 := actual_suffix_bound R h (76 : Fin 228) 4
  have k76eq : K 76=(D 76+E 76)/10 :=
    fourth_exit (R 76) (hw (76 : Fin 228)) (tableFrame 0).highIn
  have k76one : K 76=1 := by
    rw [k76eq,d76]
    exact eleven_carry_one (E 76) e76b

  have row76three := split_three (R 76) (hw3 (76 : Fin 228))
  rw [a76,b76,c76] at row76three
  have edge76three := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76three
  rw [row76three] at edge76three
  have out77 := high_three (tableFrame 0) 14 14 5 9 1 5 10
    ((R 76).drop 3) (R 77) rfl rfl (hw3 (77 : Fin 228)) edge76three
  change highPairValue 14 14 1 ((5+(9+K 76)/10)/10)=coeff (R 77) 0 ∧
    highPairValue 14 5 1 ((9+K 76)/10)=coeff (R 77) 1 ∧
    highPairValue 5 9 1 (K 76)=coeff (R 77) 2 at out77
  rw [k76one] at out77
  have a77 : coeff (R 77) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.1.symm
  have b77 : coeff (R 77) 1=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.1.symm
  have c77 : coeff (R 77) 2=15 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.2.symm
  clear row76three edge76three out77

  have row76four := split_four (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76] at row76four
  change R 76=14::5::9::D 76::(R 76).drop 4 at row76four
  have edge76four := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76four
  rw [row76four] at edge76four
  have fourth77 := actual_high_value (tableFrame 0) [14,14,14,5]
    ((R 76).drop 4) ([10,10]++R 77) 9 (D 76) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 77) (hw (77 : Fin 228))) edge76four
  change D 76%10+(9+(D 76+E 76)/10)%10=D 77 at fourth77
  rw [←k76eq,k76one,d76] at fourth77
  have d77 : D 77=1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using fourth77.symm
  clear row76four edge76four fourth77
  exact ⟨a77,b77,c77,d77⟩

theorem right228_phase73_prefix481269_sixth78_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (a73 : coeff (R 73) 0=4) (b73 : coeff (R 73) 1=8)
    (c73 : coeff (R 73) 2=12) (d73 : coeff (R 73) 3=6)
    (f73 : coeff (R 73) 4=9)
    (oneG73 : exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1)
    (oneG74 : exitCarry ((R 74).drop 5).reverse (tableFrame 74).highIn=1)
    (zeroG75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=0) :
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,6≤(R p).length) ∧ X 77≤17 ∧ 9≤X 78 ∧ X 78≤15 ∧
    G 78=1 ∧ G 79=0 ∧ G 81=1 ∧ E 83=1 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3=5+G 83 ∧
    (14≤X 78 →
      X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧
      F 76=7 ∧ E 76=0 ∧ X 76=9 ∧ I 76=1 ∧ X 77=17 ∧
      X 78=14+I 77) := by
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  change (∀ p : Fin 228,6≤(R p).length) ∧ X 77≤17 ∧ 9≤X 78 ∧ X 78≤15 ∧
    G 78=1 ∧ G 79=0 ∧ G 81=1 ∧ E 83=1 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3=5+G 83 ∧
    (14≤X 78 →
      X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧
      F 76=7 ∧ E 76=0 ∧ X 76=9 ∧ I 76=1 ∧ X 77=17 ∧
      X 78=14+I 77)
  obtain ⟨hw6,a76,b76,c76,d76,_e77,f77,g77,previousCases⟩ :=
    N76RightPhaseSeventyThreePrefix481269OneFifthNine.right228_phase73_prefix481269_one_fifth_nine
      R h a73 b73 c73 d73 f73 oneG73 oneG74 zeroG75
  change
    (X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧ F 76=7 ∧ E 76=0) ∨
    (X 73=18 ∧ I 73=1 ∧ X 74=17 ∧ X 75=8 ∧ I 75=0 ∧ F 76=16 ∧ E 76=1)
    at previousCases
  have f76cases : coeff (R 76) 4=7 ∨ coeff (R 76) 4=16 := by
    rcases previousCases with first|second
    · exact Or.inl first.2.2.2.2.2.1
    · exact Or.inr second.2.2.2.2.2.1
  obtain ⟨_hw5,g78,g79,g81,e83,_f78,_f79,_f80,_f81,_f82,_f83,
      a84,b84,c84,d84,_d84cases⟩ :=
    N76RightPhaseSeventySixPrefix145911FifthNineForcedBranch.right228_phase76_prefix145911_fifth77_nine_forced_branch
      R h a76 b76 c76 d76 f77 g77
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤6) (hw6 p)
  obtain ⟨a77,b77,c77,d77⟩ :=
    original76_prefix145911_next_four R h hw4 a76 b76 c76 d76
  obtain ⟨_hw6again,bound77,lower78,upper78,large78⟩ :=
    N76RightPhaseSeventySevenFifthNineSixthSelection.right228_phase76_77_fifth_nine_sixth78_bound
      R h a76 b76 c76 d76 f76cases a77 b77 c77 d77 f77 g77 g78
  change X 77≤17 at bound77
  change 9≤X 78 at lower78
  change X 78≤15 at upper78
  change 14≤X 78 → F 76=7 ∧ X 76=9 ∧ I 76=1 ∧
    X 77=17 ∧ X 78=14+I 77 at large78
  refine ⟨hw6,bound77,lower78,upper78,g78,g79,g81,e83,a84,b84,c84,d84,?_⟩
  intro hlarge
  obtain ⟨f76seven,x76nine,i76one,x77seventeen,x78eq⟩ := large78 hlarge
  rcases previousCases with first|second
  · obtain ⟨x73,i73,x74,x75,i75,_f76,e76⟩ := first
    exact ⟨x73,i73,x74,x75,i75,f76seven,e76,x76nine,i76one,x77seventeen,x78eq⟩
  · have f76sixteen : F 76=16 := second.2.2.2.2.2.1
    have bad : (16 : Nat)=7 := f76sixteen.symm.trans f76seven
    exact False.elim ((by decide : (16 : Nat)≠7) bad)

#print axioms right228_phase73_prefix481269_sixth78_bound
end N76RightPhaseSeventyThreePrefix481269SixthSeventyEightBound
