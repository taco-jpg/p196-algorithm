import P196.UniformCapGluing.RightPhaseFortyNinePrefix8149One51One53

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original phase49[8,14,9] branch retains its actual one51/one53
coupling. The physical phase54[2,6] continuation forces the actual
drop2 quotient at55 to be one. This excludes fourth53=9 and10 and
restricts the genuine fourth coefficients at50 and52.
No constant-width assumption, independent suffix port or full-cap
exclusion is introduced. All fourteen copied supports receive zero
repeated mathematical credit; the copied 57--59 proof includes the
explicit q58 split from the preserved diagnostic repair.
-/
namespace N76RightPhaseFortyNinePrefix8149FourthOptions
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseFiftyFourHeadSelection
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Adapted shifted-nine descent: inlet0 needs the explicit positive pad. -/

private theorem high_arithmetic (u a b y z : Nat)
    (h : LocalEdge true false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(u+(a+(b+k)/10)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(a+(b+k)/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  change some ((a+u/10)%10+(u+(a+(b+k)/10)/10)%10,
    (b+(a+u/10)/10)%10+(a+(b+k)/10)%10)=some (y,z) at hs
  have hp := Option.some.inj hs
  exact ⟨k,hk,(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩

private theorem low_arithmetic_with_collar (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm,hc⟩
  · simp [localStep,hc] at hs

private theorem phase56_pair8_second15_16_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a56 : (A (56 : Fin 228) : Nat)=8)
    (b56 : (B (56 : Fin 228) : Nat)=15 ∨ (B 56 : Nat)=16) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have selected := prefix_orbit_phase54_head_selection A B h
  have a59 : (A (59 : Fin 228) : Nat)=10 := selected.2.2.1
  have a60 : (A (60 : Fin 228) : Nat)=2 := selected.2.2.2
  clear selected
  have e56 := h (56 : Fin 228)
  change LocalEdge true false 8 (A 56) (B 56) (A 57) (B 57) at e56
  obtain ⟨k56,hk56,first56,second56⟩ := high_arithmetic 8 _ _ _ _ e56
  clear e56
  have q56 : ((B (56 : Fin 228) : Nat)+k56)/10=1 := by
    rcases b56 with b | b <;> omega
  have outer56 : (8+((B (56 : Fin 228) : Nat)+k56)/10)/10=0 := by
    rw [q56] <;> rfl
  have a57 : (A (57 : Fin 228) : Nat)=16 := by
    simpa only [a56,outer56,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] using first56
  have b57range :
      (14≤(B (57 : Fin 228) : Nat) ∧ (B 57 : Nat)≤15) ∨
      (9≤(B (57 : Fin 228) : Nat) ∧ (B 57 : Nat)≤10) := by
    apply Or.inl
    rcases b56 with b | b <;>
      simp only [a56,b,q56,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second56 <;> constructor <;> omega
  clear first56 second56

  have e57 := h (57 : Fin 228)
  change LocalEdge false false 16 (A 57) (B 57) (A 58) (B 58) at e57
  obtain ⟨k57,hk57,first57,second57,_collar57⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e57
  clear e57 _collar57
  have q57bound : ((B (57 : Fin 228) : Nat)+k57)/10≤1 := by
    have bb := boundB 57
    omega
  have a58range : 13≤(A (58 : Fin 228) : Nat) ∧ (A 58 : Nat)≤14 := by
    simp only [a57,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first57
    constructor <;> omega
  have e58 := h (58 : Fin 228)
  change LocalEdge true false 14 (A 58) (B 58) (A 59) (B 59) at e58
  obtain ⟨k58,hk58,first58,second58⟩ := high_arithmetic 14 _ _ _ _ e58
  clear e58
  have q58bound : ((B (58 : Fin 228) : Nat)+k58)/10≤1 := by
    have bb := boundB 58
    omega
  have outer58 : ((A (58 : Fin 228) : Nat)+
      ((B (58 : Fin 228) : Nat)+k58)/10)/10=1 := by omega
  have a58 : (A (58 : Fin 228) : Nat)=14 := by
    simp only [a59,outer58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      at first58
    omega
  have q57 : ((B (57 : Fin 228) : Nat)+k57)/10=1 := by
    simp only [a57,a58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first57
    omega
  have b58range :
      (9≤(B (58 : Fin 228) : Nat) ∧ (B 58 : Nat)≤12) ∨
      (B (58 : Fin 228) : Nat)≤2 := by
    simp only [a57,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second57
    rcases b57range with large | small
    · apply Or.inl
      constructor <;> omega
    · apply Or.inr
      omega
  clear first57 second57 first58
  have b59upper : (B (59 : Fin 228) : Nat)≤8 := by
    have choices : ((B (58 : Fin 228) : Nat)+k58)/10=0 ∨
        ((B (58 : Fin 228) : Nat)+k58)/10=1 := by omega
    rcases choices with q58 | q58 <;>
      simp only [a58,q58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second58 <;>
      rcases b58range with large | small <;> omega
  clear second58

  have e59 := h (59 : Fin 228)
  change LocalEdge false false 10 (A 59) (B 59) (A 60) (B 60) at e59
  obtain ⟨k59,hk59,first59,_second59,_collar59⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e59
  clear e59 _second59 _collar59
  have q59 : ((B (59 : Fin 228) : Nat)+k59)/10=0 := by omega
  have bad60 : (A (60 : Fin 228) : Nat)=1 := by
    simpa only [a59,q59,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] using first59
  omega

private theorem actual54_pair26_third_lower
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6) :
    let C := fun t : Nat => coeff (R t) 2
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    (C 55+K 55)/10=1 ∧ 9≤C 55 ∧
      C 54%10+(6+(C 54+K 54)/10)%10=C 55 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change (C 55+K 55)/10=1 ∧ 9≤C 55 ∧
    C 54%10+(6+(C 54+K 54)/10)%10=C 55
  have hk54 : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have hk55 : K 55≤1 := actual_suffix_bound R h (55 : Fin 228) 3
  have row54 := split_three (R 54) (hw (54 : Fin 228))
  rw [a54,b54] at row54
  change R 54=2::6::C 54::S 54 at row54
  have c54bound : C 54≤18 :=
    (h 54 (by decide)).1 (C 54) (by rw [row54]; simp)
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have out55 := high_three (tableFrame 54) 2 2 6 (C 54) 0 2 4
    (S 54) (R 55) rfl rfl (hw (55 : Fin 228)) edge54
  change
    highPairValue 2 2 0 ((6+(C 54+K 54)/10)/10)=coeff (R 55) 0 ∧
    highPairValue 2 6 0 ((C 54+K 54)/10)=coeff (R 55) 1 ∧
    highPairValue 6 (C 54) 0 (K 54)=C 55 at out55
  have q54bound : (C 54+K 54)/10≤1 := by omega
  have outer54 : (6+(C 54+K 54)/10)/10=0 := by omega
  have a55 : coeff (R 55) 0=4 := by
    simpa only [outer54,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.1.symm
  have b55 : coeff (R 55) 1=8 := by
    simpa only [highPairValue,outer54,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.2.1.symm
  have third55 := out55.2.2
  change (C 54+(6+0)/10)%10+
    (6+(C 54+K 54)/10)%10=C 55 at third55
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at third55
  have c55bound : C 55≤18 := by
    have rm1 : C 54%10<10 := Nat.mod_lt _ (by decide)
    have rm2 : (6+(C 54+K 54)/10)%10<10 := Nat.mod_lt _ (by decide)
    omega
  clear edge54 out55 row54
  have row55 := split_three (R 55) (hw (55 : Fin 228))
  rw [a55,b55] at row55
  change R 55=4::8::C 55::S 55 at row55
  have edge55 := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55
  rw [row55] at edge55
  have out56 := low_three (tableFrame 55) 4 4 8 (C 55) 0 4 8
    (S 55) (R 56) rfl rfl (hw (56 : Fin 228)) edge55
  change lowJointValue 4 8 0 ((C 55+K 55)/10)=
      (coeff (R 56) 0,coeff (R 56) 1) ∧
    lowJointValue 8 (C 55) 0 (K 55)=
      (coeff (R 56) 1,C 56) at out56
  have q55bound : (C 55+K 55)/10≤1 := by omega
  have q55one : (C 55+K 55)/10=1 := by
    by_cases zero : (C 55+K 55)/10=0
    · have pair56 : (8,16)=(coeff (R 56) 0,coeff (R 56) 1) := by
        simpa only [zero,lowJointValue,N76RightLowPairProjection.lowPairValue,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
          using out56.1
      have a56 : coeff (R 56) 0=8 := (congrArg Prod.fst pair56).symm
      have b56 : coeff (R 56) 1=16 := (congrArg Prod.snd pair56).symm
      have ret := returning_right R h
      have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
      have cap56 : (capA 0 R ret (56 : Fin 228) : Nat)=8 := by
        change (R 56).headD 0=8
        simpa only [coeff_zero] using a56
      have second56 : (capB 0 R ret (56 : Fin 228) : Nat)=16 := by
        change (R 56).tail.headD 0=16
        simpa only [coeff_one] using b56
      exact False.elim (phase56_pair8_second15_16_impossible
        (capA 0 R ret) (capB 0 R ret) orbit cap56 (Or.inr second56))
    · omega
  exact ⟨q55one,by omega,third55⟩

private theorem one53_fourth_lower
    (d e k x y : Nat) (he : e≤1) (hk : k≤1)
    (hq : (d+e)/10=1)
    (hx : (d+1)%10+(d+e)%10=x)
    (hy : x%10+(6+(x+k)/10)%10=y) (hyLower : 9≤y) :
    11≤d := by
  have lower : 9≤d := by omega
  by_cases small : d≤10
  · have dc : d=9 ∨ d=10 := by omega
    have ec : e=0 ∨ e=1 := by omega
    have kc : k=0 ∨ k=1 := by omega
    rcases dc with rfl|rfl <;>
      rcases ec with rfl|rfl <;> rcases kc with rfl|rfl
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hx
    all_goals
      subst x
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
      omega
  · omega

private theorem fourth52_options
    (d e k y : Nat) (hd : d≤18) (he : e≤1) (hk : k≤1)
    (hkEq : k=(d+e)/10)
    (hy : (d+1)%10+6+k=y) (hyLower : 11≤y) :
    (4≤d ∧ d≤8) ∨ (13≤d ∧ d≤18) := by
  by_cases low : d≤8
  · have zero : k=0 := by omega
    have rem : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    rw [zero,rem] at hy
    exact Or.inl ⟨by omega,low⟩
  · by_cases middle : d≤12
    · have dc : d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
      rcases dc with rfl|rfl|rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod] at hy <;> omega
    · exact Or.inr ⟨by omega,hd⟩

private theorem fourth50_options
    (a d e : Nat) (ha : 1≤a ∧ a≤9) (he : e≤1)
    (hrel : d+1=2*a+e)
    (hd : (4≤d ∧ d≤8) ∨ (13≤d ∧ d≤18)) :
    (a=2 ∨ a=3 ∨ a=4 ∨ a=7 ∨ a=8 ∨ a=9) ∧
      (a=2 → e=1) := by
  constructor <;> omega

private theorem low51_fourth_identity
    (a b d e : Nat) (ha : 1≤a ∧ a≤9) (he : e≤1)
    (hb : b=a+9)
    (hrow : (b+1)%10+(b+e)%10=d) :
    d+1=2*a+e := by
  have left : (b+1)%10=a := by omega
  have right : (b+e)%10+1=a+e := by omega
  omega

/-- The surviving original49 branch has a restricted actual fourth column. -/
theorem right228_phase49_prefix8149_fourth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) :
    let C := fun t : Nat => coeff (R t) 2
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    (D 50=2 ∨ D 50=3 ∨ D 50=4 ∨ D 50=7 ∨ D 50=8 ∨ D 50=9) ∧
    (D 50=2 → E 51=1) ∧
    ((4≤D 52 ∧ D 52≤8) ∨ (13≤D 52 ∧ D 52≤18)) ∧
    11≤D 53 ∧
    ((C 55+K 55)/10=1 ∧ 9≤C 55) ∧
    (D 52+1=2*D 50+E 51 ∧
      D 53=(D 52+1)%10+6+K 52) ∧
    ((D 53+1)%10+(D 53+E 53)%10=C 54 ∧
      C 54%10+(6+(C 54+K 54)/10)%10=C 55) ∧
    (4≤(R 52).length ∧ 4≤(R 53).length) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let S := fun t : Nat => (R t).drop 3
  let T := fun t : Nat => (R t).drop 4
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  rcases N76RightPhaseFortyNinePrefix8149One51One53.
      right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨⟨_zero49,_zero50,_one51,one53⟩,
      ⟨_a50,_b50,_c50⟩,⟨a51,b51,c51⟩,⟨a52,b52,c52⟩,
      ⟨a53,b53,c53⟩,⟨a54,b54⟩,
      ⟨d50positive,d50upper,d51eq⟩,⟨_long49,_long50,long51⟩⟩
  change C 51=17 at c51
  change C 52=16 at c52
  change C 53=12 at c53
  change 1≤D 50 at d50positive
  change D 50≤9 at d50upper
  change D 51=D 50+9 at d51eq
  change K 53=1 at one53
  have hk52 : K 52≤1 := actual_suffix_bound R h (52 : Fin 228) 3
  have hk54 : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have he51 : E 51≤1 := actual_suffix_bound R h (51 : Fin 228) 4
  have he52 : E 52≤1 := actual_suffix_bound R h (52 : Fin 228) 4
  have he53 : E 53≤1 := actual_suffix_bound R h (53 : Fin 228) 4
  have late := actual54_pair26_third_lower R h hw a54 b54
  change (C 55+K 55)/10=1 ∧ 9≤C 55 ∧
    C 54%10+(6+(C 54+K 54)/10)%10=C 55 at late

  have row53 := split_three (R 53) (hw (53 : Fin 228))
  rw [a53,b53] at row53
  change R 53=10::10::C 53::S 53 at row53
  rw [c53] at row53
  have long53 : 4≤(R (53 : Nat)).length := by
    cases row : S 53 with
    | nil =>
      have bad := one53
      change exitCarry (S 53).reverse 0=1 at bad
      rw [row] at bad
      change 0=1 at bad
      omega
    | cons d U =>
      rw [row53,row]
      simp only [List.length_cons]
      omega
  have row52 := split_three (R 52) (hw (52 : Fin 228))
  rw [a52,b52] at row52
  change R 52=14::14::C 52::S 52 at row52
  rw [c52] at row52
  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  have long52 : 4≤(R (52 : Nat)).length := by
    cases row : S 52 with
    | nil =>
      have whole := edge52.2.2.1
      rw [row52,row] at whole
      change [10,10,10,10,12,11]=([10,10]++R 53)++[5] at whole
      have lengths := congrArg List.length whole
      simp only [List.length_append,List.length_cons,List.length_nil] at lengths
      omega
    | cons d U =>
      rw [row52,row]
      simp only [List.length_cons]
      omega
  clear row52 row53

  have row51four := split_four (R 51) long51
  rw [a51,b51] at row51four
  change R 51=16::16::C 51::D 51::T 51 at row51four
  rw [c51] at row51four
  have row52four := split_four (R 52) long52
  rw [a52,b52] at row52four
  change R 52=14::14::C 52::D 52::T 52 at row52four
  rw [c52] at row52four
  have row53four := split_four (R 53) long53
  rw [a53,b53] at row53four
  change R 53=10::10::C 53::D 53::T 53 at row53four
  rw [c53] at row53four
  have tail52 : S 52=D 52::T 52 := by
    change (R 52).drop 3=D 52::T 52
    rw [row52four] <;> rfl
  have tail53 : S 53=D 53::T 53 := by
    change (R 53).drop 3=D 53::T 53
    rw [row53four] <;> rfl
  have d52bound : D 52≤18 :=
    (h 52 (by decide)).1 (D 52) (by rw [row52four]; simp)
  have k52eq : K 52=(D 52+E 52)/10 := by
    change exitCarry (S 52).reverse 0=
      (D 52+exitCarry (T 52).reverse 0)/10
    rw [tail52,reverse_exit]
  have q53 : (D 53+E 53)/10=1 := by
    have same := one53
    change exitCarry (S 53).reverse 0=1 at same
    rw [tail53,reverse_exit] at same
    exact same

  have edge51 := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51
  rw [row51four] at edge51
  have longTarget52 : 5<([14,14]++R (52 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth52 := actual_low_value (tableFrame 51) [16,16,16,16] (T 51)
    ([14,14]++R 52) 17 (D 51) 1 7 14 4 rfl rfl longTarget52 edge51
  change lowJointValue 17 (D 51) 1 (E 51)=(C 52,D 52) at fourth52
  have d52raw := congrArg Prod.snd fourth52
  change (D 51+(17+1)/10)%10+(D 51+E 51)%10=D 52 at d52raw
  simp only [Nat.reduceAdd,Nat.reduceDiv] at d52raw
  have d52eq : D 52+1=2*D 50+E 51 :=
    low51_fourth_identity (D 50) (D 51) (D 52) (E 51)
      ⟨d50positive,d50upper⟩ he51 d51eq d52raw
  clear edge51 fourth52 d52raw row51four

  rw [row52four] at edge52
  have longTarget53 : 5<([10,10]++R (53 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth53 := actual_high_value (tableFrame 52) [14,14,14,14] (T 52)
    ([10,10]++R 53) 16 (D 52) 1 5 10 5 rfl rfl longTarget53 edge52
  change highPairValue 16 (D 52) 1 (E 52)=D 53 at fourth53
  change (D 52+1)%10+(16+(D 52+E 52)/10)%10=D 53 at fourth53
  rw [← k52eq] at fourth53
  have rem52 : (16+K 52)%10=6+K 52 := by omega
  rw [rem52] at fourth53
  have d53eq : D 53=(D 52+1)%10+6+K 52 := by omega
  clear edge52 row52four

  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [row53four] at edge53
  have longTarget54 : 4<([2,2]++R (54 : Nat)).length := by
    have width54 : 3≤(R (54 : Nat)).length := hw (54 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have inner54 := actual_low_value (tableFrame 53) [10,10,10,10] (T 53)
    ([2,2]++R 54) 12 (D 53) 1 1 2 3 rfl rfl longTarget54 edge53
  change lowJointValue 12 (D 53) 1 (E 53)=
    (coeff (R 54) 1,C 54) at inner54
  have c54eq := congrArg Prod.snd inner54
  change (D 53+(12+1)/10)%10+(D 53+E 53)%10=C 54 at c54eq
  simp only [Nat.reduceAdd,Nat.reduceDiv] at c54eq
  have d53lower : 11≤D 53 :=
    one53_fourth_lower (D 53) (E 53) (K 54) (C 54) (C 55)
      he53 hk54 q53 c54eq late.2.2 late.2.1
  have d52options := fourth52_options (D 52) (E 52) (K 52) (D 53)
    d52bound he52 hk52 k52eq (by omega) d53lower
  have d50options := fourth50_options (D 50) (D 52) (E 51)
    ⟨d50positive,d50upper⟩ he51 d52eq d52options
  exact ⟨d50options.1,d50options.2,d52options,d53lower,
    ⟨late.1,late.2.1⟩,⟨d52eq,d53eq⟩,⟨c54eq,late.2.2⟩,⟨long52,long53⟩⟩

end N76RightPhaseFortyNinePrefix8149FourthOptions

#print axioms N76RightPhaseFortyNinePrefix8149FourthOptions.right228_phase49_prefix8149_fourth_options
