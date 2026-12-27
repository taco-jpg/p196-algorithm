import P196.UniformCapGluing.RightPhaseSeventySixHeadEightToTwelveCut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual69[16,16,14/15] reaches original72[2,1], which is excluded
by the direct local support theorem. Actual suffix carries remain on
the original69--71 rows; independent widths>=3 are retained.
Seven exact routine support copies receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyNinePrefix1616Third14Or15Cut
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

theorem right228_phase69_prefix1616_third14_or15_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a69 : coeff (R 69) 0=16) (b69 : coeff (R 69) 1=16)
    (c69 : coeff (R 69) 2=14 ∨ coeff (R 69) 2=15) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change C 69=14 ∨ C 69=15 at c69
  have k69b : K 69≤1 := actual_suffix_bound R h (69 : Fin 228) 3
  have k70b : K 70≤1 := actual_suffix_bound R h (70 : Fin 228) 3
  have k71b : K 71≤1 := actual_suffix_bound R h (71 : Fin 228) 3
  have q69 : (C 69+K 69)/10=1 := by rcases c69 with hc|hc <;> omega
  have row69 := split_three (R 69) (hw (69 : Fin 228))
  rw [a69,b69] at row69
  change R 69=16::16::C 69::S 69 at row69
  have edge69 := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69
  rw [row69] at edge69
  have out70 := low_three (tableFrame 69) 16 16 16 (C 69) 1 7 14
    (S 69) (R 70) rfl rfl (hw (70 : Fin 228)) edge69
  change lowJointValue 16 16 1 ((C 69+K 69)/10)=
      (coeff (R 70) 0,coeff (R 70) 1) ∧
    lowJointValue 16 (C 69) 1 (K 69)=(coeff (R 70) 1,C 70) at out70
  have a70 : coeff (R 70) 0=14 := by
    simpa only [lowJointValue,q69,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out70.1).symm
  have b70 : coeff (R 70) 1=14 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q69,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out70.1).symm
  have third70 := congrArg Prod.snd out70.2
  change (C 69+1)%10+(C 69+K 69)%10=C 70 at third70
  have c70range : 9≤C 70 ∧ C 70≤12 := by
    rcases c69 with hc|hc <;> rw [hc] at third70 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third70 <;>
      constructor <;> omega
  clear row69 edge69 out70 third70
  have q70b : (C 70+K 70)/10≤1 := by omega
  have inner70 : (14+(C 70+K 70)/10)/10=1 := by omega
  have row70 := split_three (R 70) (hw (70 : Fin 228))
  rw [a70,b70] at row70
  change R 70=14::14::C 70::S 70 at row70
  have edge70 := h 70 (by decide)
  change Accept (rightFrame (tableFrame 70) 1 5 10)
    ([14,14]++R 70) ([10,10]++R 71) at edge70
  rw [row70] at edge70
  have out71 := high_three (tableFrame 70) 14 14 14 (C 70) 1 5 10
    (S 70) (R 71) rfl rfl (hw (71 : Fin 228)) edge70
  change highPairValue 14 14 1 ((14+(C 70+K 70)/10)/10)=coeff (R 71) 0 ∧
    highPairValue 14 14 1 ((C 70+K 70)/10)=coeff (R 71) 1 ∧
    highPairValue 14 (C 70) 1 (K 70)=C 71 at out71
  have a71 : coeff (R 71) 0=10 := by
    simpa only [highPairValue,inner70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.1.symm
  have b71 : coeff (R 71) 1=10 := by
    simpa only [highPairValue,inner70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.2.1.symm
  have third71 := out71.2.2
  change (C 70+1)%10+(14+(C 70+K 70)/10)%10=C 71 at third71
  have c71range : 4≤C 71 ∧ C 71≤8 := by
    have ccases : C 70=9 ∨ C 70=10 ∨ C 70=11 ∨ C 70=12 := by omega
    have qcases : (C 70+K 70)/10=0 ∨ (C 70+K 70)/10=1 := by omega
    rcases ccases with hc|hc|hc|hc <;> rcases qcases with hq|hq <;>
      rw [hq,hc] at third71 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third71 <;>
      constructor <;> omega
  clear row70 edge70 out71 third71
  have q71 : (C 71+K 71)/10=0 := by omega
  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71] at row71
  change R 71=10::10::C 71::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have out72 := low_three (tableFrame 71) 10 10 10 (C 71) 1 1 2
    (S 71) (R 72) rfl rfl (hw (72 : Fin 228)) edge71
  change lowJointValue 10 10 1 ((C 71+K 71)/10)=
      (coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue 10 (C 71) 1 (K 71)=(coeff (R 72) 1,C 72) at out72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [lowJointValue,q71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out72.1).symm
  have b72 : coeff (R 72) 1=1 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q71,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out72.1).symm
  exact N76RightPhaseSeventySixHeadEightToTwelveCut.right228_phase72_prefix21_impossible
    R h hw a72 b72

end N76RightPhaseSixtyNinePrefix1616Third14Or15Cut
#print axioms N76RightPhaseSixtyNinePrefix1616Third14Or15Cut.right228_phase69_prefix1616_third14_or15_impossible
