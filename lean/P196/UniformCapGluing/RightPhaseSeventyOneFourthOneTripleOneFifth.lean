import P196.UniformCapGluing.RightPhaseSeventyOnePrefix101217FourthOneOneRefinement
import P196.UniformCapGluing.RightPhaseSeventyThreePrefix48121014ZeroChain
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
This keeps the original71 fourth-one family with actual drop-four
exits E71=E73=E75=1. Existing exact upper-third carry restrictions give
K77=0. The new actual72--76 fifth/fourth strip and the complete73/74
zero-chain obstruction force fifth73=13, with correlated predecessor
and successor alternatives. The actual G73/G75 exits remain correlated;
neither surviving alternative is excluded here.
Fourteen exact support/flow copies receive zero repeated mathematical
credit. Width five is derived from the original73 high-zero exit.
-/
namespace N76RightPhaseSeventyOneFourthOneTripleOneFifth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection N76RightLowPairProjection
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

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem actual71_first_three_through75
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17)
    (zero71 : exitCarry ((R 71).drop 3).reverse (tableFrame 71).highIn=0) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    coeff (R 72) 0=2 ∧ coeff (R 72) 1=6 ∧ coeff (R 72) 2=15 ∧
    coeff (R 73) 0=4 ∧ coeff (R 73) 1=8 ∧ coeff (R 73) 2=12 ∧
    coeff (R 74) 0=8 ∧ coeff (R 74) 1=17 ∧ coeff (R 74) 2=4+K 73 ∧
    coeff (R 75) 0=16 ∧ coeff (R 75) 1=16 ∧ coeff (R 75) 2=12+K 73 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  change K 71=0 at zero71
  change coeff (R 72) 0=2 ∧ coeff (R 72) 1=6 ∧ C 72=15 ∧
    coeff (R 73) 0=4 ∧ coeff (R 73) 1=8 ∧ C 73=12 ∧
    coeff (R 74) 0=8 ∧ coeff (R 74) 1=17 ∧ C 74=4+K 73 ∧
    coeff (R 75) 0=16 ∧ coeff (R 75) 1=16 ∧ C 75=12+K 73
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 3
  have k75b : K 75≤1 := actual_suffix_bound R h (75 : Fin 228) 3

  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71,c71] at row71
  change R 71=10::12::17::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have out72 := low_three (tableFrame 71) 10 10 12 17 1 1 2
    (S 71) (R 72) rfl rfl (hw (72 : Fin 228)) edge71
  change lowJointValue 10 12 1 ((17+K 71)/10)=
      (coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue 12 17 1 (K 71)=(coeff (R 72) 1,C 72) at out72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [zero71,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out72.1).symm
  have b72 : coeff (R 72) 1=6 := by
    simpa only [zero71,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out72.1).symm
  have c72 : C 72=15 := by
    simpa only [zero71,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out72.2).symm
  clear row71 edge71 out72

  have row72 := split_three (R 72) (hw (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=15 from c72] at row72
  change R 72=2::6::15::S 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have out73 := high_three (tableFrame 72) 2 2 6 15 0 2 4
    (S 72) (R 73) rfl rfl (hw (73 : Fin 228)) edge72
  change highPairValue 2 2 0 ((6+(15+K 72)/10)/10)=coeff (R 73) 0 ∧
    highPairValue 2 6 0 ((15+K 72)/10)=coeff (R 73) 1 ∧
    highPairValue 6 15 0 (K 72)=C 73 at out73
  have q72one : (15+K 72)/10=1 := by omega
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have b73 : coeff (R 73) 1=8 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.1.symm
  have c73 : C 73=12 := by
    simpa only [highPairValue,q72one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.2.symm
  clear row72 edge72 out73

  have row73 := split_three (R 73) (hw (73 : Fin 228))
  rw [a73,b73,show coeff (R 73) 2=12 from c73] at row73
  change R 73=4::8::12::S 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have out74 := low_three (tableFrame 73) 4 4 8 12 0 4 8
    (S 73) (R 74) rfl rfl (hw (74 : Fin 228)) edge73
  change lowJointValue 4 8 0 ((12+K 73)/10)=
      (coeff (R 74) 0,coeff (R 74) 1) ∧
    lowJointValue 8 12 0 (K 73)=(coeff (R 74) 1,C 74) at out74
  have q73one : (12+K 73)/10=1 := by omega
  have a74 : coeff (R 74) 0=8 := by
    simpa only [lowJointValue,q73one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out74.1).symm
  have b74 : coeff (R 74) 1=17 := by
    simpa only [lowJointValue,lowPairValue,q73one,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out74.1).symm
  have rem73 : (12+K 73)%10=2+K 73 := by omega
  have c74 : C 74=4+K 73 := by
    have third74 := congrArg Prod.snd out74.2
    simp only [lowJointValue,lowPairValue,rem73,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] at third74
    omega
  clear row73 edge73 out74

  have row74 := split_three (R 74) (hw (74 : Fin 228))
  rw [a74,b74] at row74
  change R 74=8::17::C 74::S 74 at row74
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74] at edge74
  have out75 := high_three (tableFrame 74) 8 8 17 (C 74) 0 8 16
    (S 74) (R 75) rfl rfl (hw (75 : Fin 228)) edge74
  change highPairValue 8 8 0 ((17+(C 74+K 74)/10)/10)=coeff (R 75) 0 ∧
    highPairValue 8 17 0 ((C 74+K 74)/10)=coeff (R 75) 1 ∧
    highPairValue 17 (C 74) 0 (K 74)=C 75 at out75
  have q74zero : (C 74+K 74)/10=0 := by omega
  have a75 : coeff (R 75) 0=16 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.1.symm
  have b75 : coeff (R 75) 1=16 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.1.symm
  have rem74 : (C 74+1)%10=C 74+1 := Nat.mod_eq_of_lt (by omega)
  have c75 : C 75=12+K 73 := by
    have third75 := out75.2.2
    simp only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,rem74] at third75
    omega
  clear row74 edge74 out75

  exact ⟨a72,b72,c72,a73,b73,c73,a74,b74,c74,a75,b75,c75⟩

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem fifth_strip_cases
    (f73 f74 f75 d76 d77 e74 g73 g74 g75 k76 : Nat)
    (lo73 : 9≤f73) (hi73 : f73≤14)
    (bg73 : g73≤1) (bg74 : g74≤1) (bg75 : g75≤1) (bk76 : k76≤1)
    (exit73 : (f73+g73)/10=1)
    (exit74 : e74=(f74+g74)/10)
    (exit75 : (f75+g75)/10=1)
    (step74 : f74=(f73+1)%10+(f73+g73)%10)
    (step75 : f75=f74%10+2+e74)
    (step76 : d76=f75%10+(f75+g75)%10)
    (step77 : d77=(d76+1)%10+6+k76)
    (small77 : d77≤9) :
    f73=13 ∨
      (f73=14 ∧ g73=0 ∧ f74=9 ∧ g74=0 ∧ f75=11 ∧ g75=0 ∧ d76=2) := by
  subst f74
  subst e74
  subst f75
  subst d76
  subst d77
  have cases73 : f73=9 ∨ f73=10 ∨ f73=11 ∨ f73=12 ∨ f73=13 ∨ f73=14 := by omega
  have casesG73 : g73=0 ∨ g73=1 := by omega
  have casesG74 : g74=0 ∨ g74=1 := by omega
  have casesG75 : g75=0 ∨ g75=1 := by omega
  have casesK76 : k76=0 ∨ k76=1 := by omega
  rcases cases73 with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesG73 with rfl|rfl <;>
    rcases casesG74 with rfl|rfl <;>
    rcases casesG75 with rfl|rfl <;>
    rcases casesK76 with rfl|rfl <;>
    simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] <;> simp_all

private theorem fifth_thirteen_pullback (f g e : Nat)
    (bf : f≤18) (bg : g≤1) (be : e≤1)
    (actual_exit : e=(f+g)/10)
    (output : f%10+4+e=13) :
    (f=9 ∧ g=0 ∧ e=0) ∨ (f=18 ∧ e=1) := by
  have casesE : e=0 ∨ e=1 := by omega
  rcases casesE with rfl|rfl
  · have small : f<10 := by omega
    have remainder : f%10=f := Nat.mod_eq_of_lt small
    rw [remainder] at output
    exact Or.inl ⟨by omega,by omega,rfl⟩
  · have balance := Nat.mod_add_div f 10
    have quotient_bound : f/10≤1 := by omega
    have selected : f=18 := by omega
    exact Or.inr ⟨selected,rfl⟩

/-- The triple-one fourth-one branch has fifth73 exactly thirteen,
with two retained correlated fifth-strip alternatives. -/
theorem right228_phase71_fourth_one_triple_one_fifth_refinement
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1)
    (oneE71 : exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn=1)
    (oneE73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1)
    (oneE75 : exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn=1) :
    let F := fun t : Nat => coeff (R t) 4
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    (∀ p : Fin 228,5≤(R p).length) ∧
      F 73=13 ∧ F 74=7+G 73 ∧ F 75=9+G 73 ∧ E 74=0 ∧ K 77=0 ∧
      ((F 72=9 ∧ G 72=0 ∧ E 72=0) ∨ (F 72=18 ∧ E 72=1)) ∧
      ((G 73=0 ∧ F 74=7 ∧ F 75=9 ∧ G 75=1 ∧ coeff (R 76) 3=9) ∨
       (G 73=1 ∧ F 74=8 ∧ F 75=10 ∧ coeff (R 76) 3=G 75)) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let T := fun t : Nat => (R t).drop 5
  let G := fun t : Nat =>
    exitCarry (T t).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  change E 71=1 at oneE71
  change E 73=1 at oneE73
  change E 75=1 at oneE75
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have prior :=
    N76RightPhaseSeventyOnePrefix101217FourthOneOptions.right228_phase71_prefix101217_fourth_one_options
      R h hw a71 b71 c71 d71
  change coeff (R 76) 0=14 ∧ coeff (R 76) 1=6+E 71 ∧
    K 73=E 71 ∧ K 73+K 75=1 ∧
    ((E 71=0 ∧ E 73=0 ∧ D 72=3 ∧ D 73=9 ∧ D 74=9 ∧
        D 75=13+E 74 ∧ K 74=E 74 ∧ C 76=7+2*E 74+E 75 ∧ E 74+E 75≤1) ∨
     (E 71=1 ∧ D 72=4 ∧ D 73=10 ∧ D 74=1+E 73 ∧
        D 75=6+E 73 ∧ K 74=0 ∧ C 76=13+2*E 73+E 75)) at prior
  rcases prior with ⟨a76,b76,k73,total,families⟩
  have one_family :
      D 72=4 ∧ D 73=10 ∧ D 74=1+E 73 ∧
        D 75=6+E 73 ∧ K 74=0 ∧ C 76=13+2*E 73+E 75 := by
    rcases families with zero_family|one_family
    · have zero : E 71=0 := zero_family.1
      omega
    · exact one_family.2
  rcases one_family with ⟨d72,d73,d74,d75,k74,c76⟩
  have k73one : K 73=1 := by omega
  have b76seven : coeff (R 76) 1=7 := by omega
  have c76sixteen : C 76=16 := by omega
  have d74two : D 74=2 := by omega
  have d75seven : D 75=7 := by omega
  have late :=
    N76RightPhaseSeventyOnePrefix101217FourthOneOneRefinement.right228_phase71_prefix101217_fourth_one_one71_late_carries
      R h hw a71 b71 c71 d71 oneE71
  rcases late with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sixteen⟩
  have k77zero : K 77=0 := (sixteen oneE73 oneE75).1
  have rel71 : K 71=(D 71+E 71)/10 :=
    fourth_exit (R 71) (hw (71 : Fin 228)) (tableFrame 71).highIn
  have d71one : D 71=1 := d71
  have zero71 : K 71=0 := by omega
  obtain ⟨a72,b72,c72,a73,b73,c73,a74,b74,c74,a75,b75,c75⟩ :=
    actual71_first_three_through75 R h hw3 a71 b71 c71 zero71
  change C 72=15 at c72
  change C 73=12 at c73
  change C 74=4+K 73 at c74
  change C 75=12+K 73 at c75
  have c74five : C 74=5 := by omega
  have c75thirteen : C 75=13 := by omega
  have width73 : 5≤(R 73).length := by
    cases ht : (R 73).drop 4 with
    | nil =>
        have impossible := oneE73
        change exitCarry ((R 73).drop 4).reverse 0=1 at impossible
        simp [ht,exitCarry] at impossible
    | cons a T =>
        have lengthEq := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at lengthEq
        omega
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (73 : Fin 228) 5 width73
  have relE (t : Fin 228) : E t=(F t+G t)/10 :=
    fifth_exit (R t) (hw5 t) (tableFrame (t.val%76)).highIn
  have rel72 : E 72=(F 72+G 72)/10 := relE (72 : Fin 228)
  have rel73 : E 73=(F 73+G 73)/10 := relE (73 : Fin 228)
  have rel74 : E 74=(F 74+G 74)/10 := relE (74 : Fin 228)
  have rel75 : E 75=(F 75+G 75)/10 := relE (75 : Fin 228)
  have e72b : E 72≤1 := actual_suffix_bound R h (72 : Fin 228) 4
  have e74b : E 74≤1 := actual_suffix_bound R h (74 : Fin 228) 4
  have g72b : G 72≤1 := actual_suffix_bound R h (72 : Fin 228) 5
  have g73b : G 73≤1 := actual_suffix_bound R h (73 : Fin 228) 5
  have g74b : G 74≤1 := actual_suffix_bound R h (74 : Fin 228) 5
  have g75b : G 75≤1 := actual_suffix_bound R h (75 : Fin 228) 5
  have k76b : K 76≤1 := actual_suffix_bound R h (76 : Fin 228) 3

  have row72 := split_five (R 72) (hw5 (72 : Fin 228))
  rw [a72,b72,show coeff (R 72) 2=15 from c72,
    show coeff (R 72) 3=4 from d72] at row72
  change R 72=2::6::15::4::F 72::T 72 at row72
  have mem72 : F 72∈R 72 := by rw [row72]; simp
  have f72b : F 72≤18 := (h 72 (by decide)).1 (F 72) (by simp [mem72])
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have fifth73 := actual_high_value (tableFrame 72) [2,2,2,6,15]
    (T 72) ([4,4]++R 73) 4 (F 72) 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 73) (hw5 (73 : Fin 228))) edge72
  change F 72%10+(4+(F 72+G 72)/10)%10=F 73 at fifth73
  have rem4 : (4+E 72)%10=4+E 72 := Nat.mod_eq_of_lt (by omega)
  rw [← rel72,rem4] at fifth73
  have step73 : F 73=F 72%10+4+E 72 := by omega
  clear row72 edge72 fifth73

  have row73 := split_five (R 73) (hw5 (73 : Fin 228))
  rw [a73,b73,show coeff (R 73) 2=12 from c73,
    show coeff (R 73) 3=10 from d73] at row73
  change R 73=4::8::12::10::F 73::T 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have fifth74 := congrArg Prod.snd
    (actual_low_value (tableFrame 73) [4,4,4,8,12]
      (T 73) ([8,8]++R 74) 10 (F 73) 0 4 8 5 rfl rfl
      (padded_five_bound 8 (R 74) (hw5 (74 : Fin 228))) edge73)
  change (F 73+1)%10+(F 73+G 73)%10=F 74 at fifth74
  have step74 : F 74=(F 73+1)%10+(F 73+G 73)%10 := fifth74.symm
  clear row73 edge73 fifth74

  have row74 := split_five (R 74) (hw5 (74 : Fin 228))
  rw [a74,b74,show coeff (R 74) 2=5 from c74five,
    show coeff (R 74) 3=2 from d74two] at row74
  change R 74=8::17::5::2::F 74::T 74 at row74
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74] at edge74
  have fifth75 := actual_high_value (tableFrame 74) [8,8,8,17,5]
    (T 74) ([16,16]++R 75) 2 (F 74) 0 8 16 6 rfl rfl
    (padded_five_bound 16 (R 75) (hw5 (75 : Fin 228))) edge74
  change F 74%10+(2+(F 74+G 74)/10)%10=F 75 at fifth75
  have rem2 : (2+E 74)%10=2+E 74 := Nat.mod_eq_of_lt (by omega)
  rw [← rel74,rem2] at fifth75
  have step75 : F 75=F 74%10+2+E 74 := by omega
  clear row74 edge74 fifth75

  have row75 := split_five (R 75) (hw5 (75 : Fin 228))
  rw [a75,b75,show coeff (R 75) 2=13 from c75thirteen,
    show coeff (R 75) 3=7 from d75seven] at row75
  change R 75=16::16::13::7::F 75::T 75 at row75
  have edge75 := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75
  rw [row75] at edge75
  have fourth76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16,13]
      (T 75) ([14,14]++R 76) 7 (F 75) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 76) (hw (76 : Fin 228))) edge75)
  change F 75%10+(F 75+G 75)%10=D 76 at fourth76
  have step76 : D 76=F 75%10+(F 75+G 75)%10 := fourth76.symm
  clear row75 edge75 fourth76

  have row76 := split_four (R 76) (hw (76 : Fin 228))
  rw [a76,b76seven,show coeff (R 76) 2=16 from c76sixteen] at row76
  change R 76=14::7::16::D 76::(R 76).drop 4 at row76
  have edge76 := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76
  rw [row76] at edge76
  have fourth77 := actual_high_value (tableFrame 0) [14,14,14,7]
    ((R 76).drop 4) ([10,10]++R 77) 16 (D 76) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 77) (hw (77 : Fin 228))) edge76
  change (D 76+1)%10+(16+(D 76+E 76)/10)%10=D 77 at fourth77
  have rel76 : K 76=(D 76+E 76)/10 :=
    fourth_exit (R 76) (hw (76 : Fin 228)) (tableFrame 0).highIn
  have rem16 : (16+K 76)%10=6+K 76 := by omega
  rw [← rel76,rem16] at fourth77
  have step77 : D 77=(D 76+1)%10+6+K 76 := by omega
  clear row76 edge76 fourth77
  have rel77 : K 77=(D 77+E 77)/10 :=
    fourth_exit (R 77) (hw (77 : Fin 228)) (tableFrame 1).highIn
  have small77 : D 77≤9 := by omega
  have rem72b : F 72%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have lo73 : 9≤F 73 := by omega
  have hi73 : F 73≤14 := by omega
  have exit73 : (F 73+G 73)/10=1 := rel73.symm.trans oneE73
  have exit75 : (F 75+G 75)/10=1 := rel75.symm.trans oneE75
  have options := fifth_strip_cases
    (F 73) (F 74) (F 75) (D 76) (D 77) (E 74)
    (G 73) (G 74) (G 75) (K 76)
    lo73 hi73 g73b g74b g75b k76b exit73 rel74 exit75
    step74 step75 step76 step77 small77
  have f73thirteen : F 73=13 := by
    rcases options with thirteen|fourteen
    · exact thirteen
    · rcases fourteen with ⟨f73,g73,_,g74,_,g75,_⟩
      exact False.elim
        (N76RightPhaseSeventyThreePrefix48121014ZeroChain.right228_phase73_prefix48121014_no_zero_chain
          R h hw5 a73 b73 c73 d73 f73 g73 g74 g75)
  have pullback : (F 72=9 ∧ G 72=0 ∧ E 72=0) ∨ (F 72=18 ∧ E 72=1) :=
    fifth_thirteen_pullback (F 72) (G 72) (E 72)
      f72b g72b e72b rel72 (step73.symm.trans f73thirteen)
  have rem13 : (13+G 73)%10=3+G 73 := by omega
  have f74value : F 74=7+G 73 := by
    rw [f73thirteen] at step74
    simp only [rem13,Nat.reduceAdd,Nat.reduceMod] at step74
    omega
  have e74zero : E 74=0 := by omega
  have rem74 : F 74%10=F 74 := Nat.mod_eq_of_lt (by omega)
  have f75value : F 75=9+G 73 := by
    rw [rem74,e74zero] at step75
    omega
  have families :
      (G 73=0 ∧ F 74=7 ∧ F 75=9 ∧ G 75=1 ∧ D 76=9) ∨
      (G 73=1 ∧ F 74=8 ∧ F 75=10 ∧ D 76=G 75) := by
    have casesG : G 73=0 ∨ G 73=1 := by omega
    rcases casesG with zero|one
    · have f74seven : F 74=7 := by omega
      have f75nine : F 75=9 := by omega
      have g75one : G 75=1 := by omega
      have d76nine : D 76=9 := by
        simpa only [f75nine,g75one,Nat.reduceAdd,Nat.reduceMod] using step76
      exact Or.inl ⟨zero,f74seven,f75nine,g75one,d76nine⟩
    · have f74eight : F 74=8 := by omega
      have f75ten : F 75=10 := by omega
      have rem10 : (10+G 75)%10=G 75 := by omega
      have d76value : D 76=G 75 := by
        simpa only [f75ten,rem10,Nat.reduceMod,Nat.zero_add] using step76
      exact Or.inr ⟨one,f74eight,f75ten,d76value⟩
  exact ⟨hw5,f73thirteen,f74value,f75value,e74zero,k77zero,pullback,families⟩

#print axioms right228_phase71_fourth_one_triple_one_fifth_refinement
end N76RightPhaseSeventyOneFourthOneTripleOneFifth
