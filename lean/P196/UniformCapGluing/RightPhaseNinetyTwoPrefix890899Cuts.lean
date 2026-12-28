import P196.UniformCapGluing.RightPhaseNinetyThreeThirdNineCuts

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Two thin adapters on the original phase92 high frame, with highIn1.
Prefix[8,9,0] gives original93[16,17,9]. Prefix[8,9,9] with its actual
fourth coefficient from10 through16 gives original93[16,18,9] and actual
drop3 reverse exit0. Both consume the pending exact third-nine core.
Global width3 suffices: the positive source fourth coefficient gives
local width4, and the target drop3 is explicitly split empty/nonempty.
All omitted tails remain the actual words; no new rank table is used.
-/
namespace N76RightPhaseNinetyTwoPrefix890899Cuts
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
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

private theorem width_four_of_positive_fourth
    (V : List Nat) (hp : 0<coeff V 3) : 4≤V.length := by
  match V with
  | _::_::_::_::T => simp
  | [] => simp [coeff] at hp
  | [_] => simp [coeff] at hp
  | [_,_] => simp [coeff] at hp
  | [_,_,_] => simp [coeff] at hp

private theorem width_four_of_nonempty_drop_three
    (V : List Nat) (hn : V.drop 3≠[]) : 4≤V.length := by
  match V with
  | _::_::_::_::T => simp
  | [] => simp at hn
  | [_] => simp at hn
  | [_,_] => simp at hn
  | [_,_,_] => simp at hn

private theorem drop_three_reverse_exit
    (V : List Nat) (hv : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | _::_::_::d::T => exact reverse_exit d T i
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem original92_zero_scalar
    (k a b c : Nat) (hk : k≤1)
    (steps :
      highPairValue 8 8 0 ((9+(0+k)/10)/10)=a ∧
      highPairValue 8 9 0 ((0+k)/10)=b ∧
      highPairValue 9 0 0 k=c) :
    a=16 ∧ b=17 ∧ c=9 := by
  have q : (0+k)/10=0 := by omega
  simp only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at steps
  exact ⟨steps.1.symm,steps.2.1.symm,steps.2.2.symm⟩

private theorem original92_nine_scalar
    (a b c : Nat)
    (steps :
      highPairValue 8 8 0 ((9+(9+1)/10)/10)=a ∧
      highPairValue 8 9 0 ((9+1)/10)=b ∧
      highPairValue 9 9 0 1=c) :
    a=16 ∧ b=18 ∧ c=9 := by
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at steps
  exact ⟨steps.1.symm,steps.2.1.symm,steps.2.2.symm⟩

private theorem original92_nine_quotient
    (d e : Nat) (hdlo : 10≤d) (hdhi : d≤16) (he : e≤1) :
    (d+e)/10=1 := by
  omega

private theorem original92_nine_fourth_bound
    (d e y : Nat) (hdlo : 10≤d) (hdhi : d≤16) (he : e≤1)
    (step : highPairValue 9 d 0 e=y) : y≤6 := by
  have q : (d+e)/10=1 := original92_nine_quotient d e hdlo hdhi he
  have r : d%10≤6 := by omega
  simp only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at step
  omega

private theorem small_fourth_quotient
    (d e : Nat) (hd : d≤6) (he : e≤1) : (d+e)/10=0 := by
  omega

theorem right228_phase92_prefix890_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw3 : ∀ p : Fin 228,3≤(R p).length)
    (a92 : coeff (R 92) 0=8) (b92 : coeff (R 92) 1=9)
    (c92 : coeff (R 92) 2=0) : False := by
  let K := exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn
  have kb : K≤1 := actual_suffix_bound R h (92 : Fin 228) 3
  have row92 := split_three (R 92) (hw3 (92 : Fin 228))
  rw [a92,b92,c92] at row92
  have edge92 := h 92 (by decide)
  change Accept (rightFrame (tableFrame 16) 0 8 16)
    ([8,8]++R 92) ([16,16]++R 93) at edge92
  rw [row92] at edge92
  have out93 := high_three (tableFrame 16) 8 8 9 0 0 8 16
    ((R 92).drop 3) (R 93) rfl rfl (hw3 (93 : Fin 228)) edge92
  change highPairValue 8 8 0 ((9+(0+K)/10)/10)=coeff (R 93) 0 ∧
    highPairValue 8 9 0 ((0+K)/10)=coeff (R 93) 1 ∧
    highPairValue 9 0 0 K=coeff (R 93) 2 at out93
  obtain ⟨a93,b93,c93⟩ := original92_zero_scalar K
    (coeff (R 93) 0) (coeff (R 93) 1) (coeff (R 93) 2) kb out93
  exact N76RightPhaseNinetyThreeThirdNineCuts.right228_phase93_prefix16179_impossible
    R h hw3 a93 b93 c93

theorem right228_phase92_prefix899_fourth10to16_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw3 : ∀ p : Fin 228,3≤(R p).length)
    (a92 : coeff (R 92) 0=8) (b92 : coeff (R 92) 1=9)
    (c92 : coeff (R 92) 2=9)
    (d92lo : 10≤coeff (R 92) 3) (d92hi : coeff (R 92) 3≤16) :
    False := by
  have four92 : 4≤(R 92).length :=
    width_four_of_positive_fourth (R 92)
      (Nat.lt_of_lt_of_le (by decide : 0<10) d92lo)
  let K := exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn
  let E := exitCarry ((R 92).drop 4).reverse (tableFrame 16).highIn
  have eb : E≤1 := actual_suffix_bound R h (92 : Fin 228) 4
  have carry92 := drop_three_reverse_exit (R 92) four92 (tableFrame 16).highIn
  change K=(coeff (R 92) 3+E)/10 at carry92
  have one92 : K=1 :=
    carry92.trans (original92_nine_quotient (coeff (R 92) 3) E d92lo d92hi eb)

  have row92 := split_three (R 92) (hw3 (92 : Fin 228))
  rw [a92,b92,c92] at row92
  have edge92 := h 92 (by decide)
  change Accept (rightFrame (tableFrame 16) 0 8 16)
    ([8,8]++R 92) ([16,16]++R 93) at edge92
  rw [row92] at edge92
  have out93 := high_three (tableFrame 16) 8 8 9 9 0 8 16
    ((R 92).drop 3) (R 93) rfl rfl (hw3 (93 : Fin 228)) edge92
  change highPairValue 8 8 0 ((9+(9+K)/10)/10)=coeff (R 93) 0 ∧
    highPairValue 8 9 0 ((9+K)/10)=coeff (R 93) 1 ∧
    highPairValue 9 9 0 K=coeff (R 93) 2 at out93
  rw [one92] at out93
  obtain ⟨a93,b93,c93⟩ := original92_nine_scalar
    (coeff (R 93) 0) (coeff (R 93) 1) (coeff (R 93) 2) out93

  have zero93 :
      exitCarry ((R 93).drop 3).reverse (tableFrame 17).highIn=0 := by
    by_cases empty93 : (R 93).drop 3=[]
    · rw [empty93]
      rfl
    · have four93 : 4≤(R 93).length :=
        width_four_of_nonempty_drop_three (R 93) empty93
      have row92four := split_four (R 92) four92
      rw [a92,b92,c92] at row92four
      have edge92four := h 92 (by decide)
      change Accept (rightFrame (tableFrame 16) 0 8 16)
        ([8,8]++R 92) ([16,16]++R 93) at edge92four
      rw [row92four] at edge92four
      have fourth93 := actual_high_value (tableFrame 16) [8,8,8,9]
        ((R 92).drop 4) ([16,16]++R 93) 9 (coeff (R 92) 3)
        0 8 16 5 rfl rfl (padded_four_bound 16 (R 93) four93) edge92four
      change highPairValue 9 (coeff (R 92) 3) 0 E=coeff (R 93) 3 at fourth93
      have d93 : coeff (R 93) 3≤6 :=
        original92_nine_fourth_bound (coeff (R 92) 3) E (coeff (R 93) 3)
          d92lo d92hi eb fourth93
      have eb93 := actual_suffix_bound R h (93 : Fin 228) 4
      rw [drop_three_reverse_exit (R 93) four93 (tableFrame 17).highIn]
      exact small_fourth_quotient (coeff (R 93) 3)
        (exitCarry ((R 93).drop 4).reverse (tableFrame 17).highIn) d93 eb93

  exact N76RightPhaseNinetyThreeThirdNineCuts.right228_phase93_prefix16189_zero_third_impossible
    R h hw3 a93 b93 c93 zero93

#print axioms right228_phase92_prefix890_impossible
#print axioms right228_phase92_prefix899_fourth10to16_impossible
end N76RightPhaseNinetyTwoPrefix890899Cuts
