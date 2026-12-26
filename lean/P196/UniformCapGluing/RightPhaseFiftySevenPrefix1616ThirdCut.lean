import P196.UniformCapGluing.RightPhaseFiftyFourHeadSelection
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original moving60 edge cannot start with the pair [2,1]: its next
head is3, which contradicts the actual stationary61--65 collar chain.
For original physical phase57[16,16], three genuine local projections
then exclude eight third-coefficient values. Every suffix carry uses
its original frame inlet. Widths remain independent and tails may be
empty. Exact support copies and repeated scalar-pattern instantiation
receive zero repeated mathematical credit.
-/
namespace N76RightPhaseFiftySevenPrefix1616ThirdCut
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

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

private theorem isolated_quotient_bound
    (b k : Nat) (hb : b≤18) (hk : k≤1) : (b+k)/10≤1 := by omega

private theorem isolated_quotient_cases
    (b k : Nat) (hb : b≤18) (hk : k≤1) :
    (b+k)/10=0 ∨ (b+k)/10=1 := by omega

private theorem isolated_one_middle
    (q : Nat) (hq : q≤1) : (1+q)/10=0 := by omega

private theorem isolated_sixteen_middle
    (q : Nat) (hq : q≤1) : (16+q)/10=1 := by omega

private theorem isolated_sixteen_remainder
    (q : Nat) (hq : q≤1) : (16+q)%10=6+q := by omega

private theorem isolated_second58
    (q b : Nat) (h : 7+(6+q)=b) : b=13+q := by omega

private theorem isolated_second58_bounds
    (q b : Nat) (hq : q≤1) (h : b=13+q) : 13≤b ∧ b≤14 := by
  constructor <;> omega

private theorem isolated_middle58
    (b q : Nat) (hb : 13≤b ∧ b≤14) (hq : q≤1) :
    (b+q)/10=1 := by omega

private theorem isolated_lower58
    (b : Nat) (hb : 13≤b ∧ b≤14) : (b+1)/10=1 := by omega

private theorem isolated_head62
    (a b k y : Nat) (ha : a=3) (hb : b≤18) (hk : k≤1)
    (hy : y=(a+4/10)%10+(a+(b+k)/10)%10) :
    y=6 ∨ y=7 := by
  have q := isolated_quotient_cases b k hb hk
  rcases q with q|q <;>
    simp only [ha,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] at hy <;> omega

private theorem isolated_head63
    (a b k y : Nat) (ha : a=6 ∨ a=7) (hb : b≤18) (hk : k≤1)
    (hy : y=(a+8/10)%10+(8+(a+(b+k)/10)/10)%10) :
    y=14 ∨ y=15 := by
  have q := isolated_quotient_cases b k hb hk
  rcases ha with a|a <;> rcases q with q|q <;>
    simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] at hy <;> omega

private theorem isolated_head64
    (a b k y : Nat) (ha : a=14 ∨ a=15) (hb : b≤18) (hk : k≤1)
    (hy : y=(a+16/10)%10+(a+(b+k)/10)%10) :
    y=9 ∨ y=10 ∨ y=11 ∨ y=12 := by
  have q := isolated_quotient_cases b k hb hk
  rcases ha with a|a <;> rcases q with q|q <;>
    simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy <;> omega

private theorem isolated_head65
    (a b k y : Nat) (ha : a=9 ∨ a=10 ∨ a=11 ∨ a=12)
    (hb : b≤18) (hk : k≤1)
    (hy : y=(a+14/10)%10+(14+(a+(b+k)/10)/10)%10) :
    y≤8 := by
  have q := isolated_quotient_cases b k hb hk
  rcases ha with a|a|a|a <;> rcases q with q|q <;>
    simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy <;> omega

private theorem isolated_collar65
    (a b k : Nat) (ha : a≤8) (hb : b≤18) (hk : k≤1)
    (hc : (10+(a+(b+k)/10)/10)%10=(10+10/10)%10) : False := by
  have qb := isolated_quotient_bound b k hb hk
  have outer : (a+(b+k)/10)/10=0 := by omega
  simp only [outer,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hc
  omega

private theorem phase61_head_three_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a61 : (A (61 : Fin 228) : Nat)=3) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e61 := h (61 : Fin 228)
  change LocalEdge false false 4 (A 61) (B 61) (A 62) (B 62) at e61
  obtain ⟨k61,hk61,first61,_second61,_collar61⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e61
  have a62 := isolated_head62 (A 61) (B 61) k61 (A 62)
    a61 (boundB 61) hk61 first61
  clear e61 first61 _second61 _collar61

  have e62 := h (62 : Fin 228)
  change LocalEdge true false 8 (A 62) (B 62) (A 63) (B 63) at e62
  obtain ⟨k62,hk62,first62,_second62⟩ := high_arithmetic 8 _ _ _ _ e62
  have a63 := isolated_head63 (A 62) (B 62) k62 (A 63)
    a62 (boundB 62) hk62 first62
  clear e62 first62 _second62 a62

  have e63 := h (63 : Fin 228)
  change LocalEdge false false 16 (A 63) (B 63) (A 64) (B 64) at e63
  obtain ⟨k63,hk63,first63,_second63,_collar63⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e63
  have a64 := isolated_head64 (A 63) (B 63) k63 (A 64)
    a63 (boundB 63) hk63 first63
  clear e63 first63 _second63 _collar63 a63

  have e64 := h (64 : Fin 228)
  change LocalEdge true false 14 (A 64) (B 64) (A 65) (B 65) at e64
  obtain ⟨k64,hk64,first64,_second64⟩ := high_arithmetic 14 _ _ _ _ e64
  have a65 := isolated_head65 (A 64) (B 64) k64 (A 65)
    a64 (boundB 64) hk64 first64
  clear e64 first64 _second64 a64

  have e65 := h (65 : Fin 228)
  change LocalEdge false false 10 (A 65) (B 65) (A 66) (B 66) at e65
  obtain ⟨k65,hk65,_first65,_second65,collar65⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e65
  exact isolated_collar65 (A 65) (B 65) k65 a65 (boundB 65) hk65 collar65

/-- The original moving60 pair [2,1] is incompatible with the later collar. -/
theorem prefix_orbit_phase60_ne_2_1
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a60 : (A (60 : Fin 228) : Nat)=2)
    (b60 : (B (60 : Fin 228) : Nat)=1) : False := by
  have e60 := h (60 : Fin 228)
  change LocalEdge true true 2 (A 60) (B 60) (A 61) (B 61) at e60
  rcases e60 with ⟨e,k,he,hk,_hm,hs⟩
  have q60bound : (e+k)/10≤1 := isolated_quotient_bound e k he hk
  have middle60 : (1+(e+k)/10)/10=0 := isolated_one_middle ((e+k)/10) q60bound
  have pair61 : 3=(A 61 : Nat) ∧
      e%10+(1+(e+k)/10)%10=(B 61 : Nat) := by
    simpa [localStep,a60,b60,middle60] using hs
  exact phase61_head_three_impossible A B h pair61.1.symm

private theorem eight_thirds_force_bad60
    (c x y b58 b59 a60 b60 k57 k58 k59 : Nat)
    (hk57 : k57≤1) (hk58 : k58≤1) (hk59 : k59≤1)
    (hc : c=0 ∨ c=1 ∨ c=4 ∨ c=5 ∨ c=9 ∨ c=10 ∨ c=14 ∨ c=15)
    (hb58 : b58=13+(c+k57)/10)
    (hx : x=(c+1)%10+(c+k57)%10)
    (hb59 : b59=(b58+1)%10+(14+(b58+(x+k58)/10)/10)%10)
    (hy : y=(x+1)%10+(b58+(x+k58)/10)%10)
    (ha60 : a60=(10+1)%10+(10+(b59+(y+k59)/10)/10)%10)
    (hb60 : b60=(b59+(10+1)/10)%10+(b59+(y+k59)/10)%10) :
    a60≠2 ∨ b60=1 := by
  have cases57 : k57=0 ∨ k57=1 := by omega
  have cases58 : k58=0 ∨ k58=1 := by omega
  have cases59 : k59=0 ∨ k59=1 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases57 with rfl|rfl <;>
    rcases cases58 with rfl|rfl <;>
    rcases cases59 with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at hb58 hx
    subst b58
    subst x
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at hb59 hy
    subst b59
    subst y
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at ha60 hb60
    omega

/-- Eight third values are incompatible with the original phase57 pair [16,16]. -/
theorem right228_phase57_prefix1616_third_eight_values_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a57 : coeff (R 57) 0=16) (b57 : coeff (R 57) 1=16)
    (c57 : coeff (R 57) 2=0 ∨ coeff (R 57) 2=1 ∨
      coeff (R 57) 2=4 ∨ coeff (R 57) 2=5 ∨
      coeff (R 57) 2=9 ∨ coeff (R 57) 2=10 ∨
      coeff (R 57) 2=14 ∨ coeff (R 57) 2=15) : False := by
  let B := fun t : Nat => coeff (R t) 1
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change C 57=0 ∨ C 57=1 ∨ C 57=4 ∨ C 57=5 ∨
    C 57=9 ∨ C 57=10 ∨ C 57=14 ∨ C 57=15 at c57
  have hk57 : K 57≤1 := actual_suffix_bound R h (57 : Fin 228) 3
  have hk58 : K 58≤1 := actual_suffix_bound R h (58 : Fin 228) 3
  have hk59 : K 59≤1 := actual_suffix_bound R h (59 : Fin 228) 3

  have row57 := split_three (R 57) (hw (57 : Fin 228))
  rw [a57,b57] at row57
  change R 57=16::16::C 57::S 57 at row57
  have c57bound : C 57≤18 :=
    (h 57 (by decide)).1 (C 57) (by rw [row57]; simp)
  have edge57 := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at edge57
  rw [row57] at edge57
  have out58 := low_three (tableFrame 57) 16 16 16 (C 57) 1 7 14
    (S 57) (R 58) rfl rfl (hw (58 : Fin 228)) edge57
  change lowJointValue 16 16 1 ((C 57+K 57)/10)=
      (coeff (R 58) 0,B 58) ∧
    lowJointValue 16 (C 57) 1 (K 57)=(B 58,C 58) at out58
  have q57bound : (C 57+K 57)/10≤1 := isolated_quotient_bound (C 57) (K 57) c57bound hk57
  have middle57 : (16+(C 57+K 57)/10)/10=1 :=
    isolated_sixteen_middle ((C 57+K 57)/10) q57bound
  have first58 := congrArg Prod.fst out58.1
  change (16+1)%10+(16+(16+(C 57+K 57)/10)/10)%10=
    coeff (R 58) 0 at first58
  have a58 : coeff (R 58) 0=14 := by
    simpa only [middle57,Nat.reduceAdd,Nat.reduceMod] using first58.symm
  have second58 := congrArg Prod.snd out58.1
  change (16+(16+1)/10)%10+(16+(C 57+K 57)/10)%10=B 58 at second58
  have rem57 : (16+(C 57+K 57)/10)%10=6+(C 57+K 57)/10 :=
    isolated_sixteen_remainder ((C 57+K 57)/10) q57bound
  have b58eq : B 58=13+(C 57+K 57)/10 :=
    isolated_second58 ((C 57+K 57)/10) (B 58) (by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,rem57] using second58)
  have third58 := congrArg Prod.snd out58.2
  change (C 57+(16+1)/10)%10+(C 57+K 57)%10=C 58 at third58
  have c58eq : C 58=(C 57+1)%10+(C 57+K 57)%10 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using third58.symm
  have b58bounds : 13≤B 58 ∧ B 58≤14 :=
    isolated_second58_bounds ((C 57+K 57)/10) (B 58) q57bound b58eq
  clear edge57 out58 first58 second58 third58 row57

  have row58 := split_three (R 58) (hw (58 : Fin 228))
  rw [a58] at row58
  change R 58=14::B 58::C 58::S 58 at row58
  have c58bound : C 58≤18 :=
    (h 58 (by decide)).1 (C 58) (by rw [row58]; simp)
  have edge58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at edge58
  rw [row58] at edge58
  have out59 := high_three (tableFrame 58) 14 14 (B 58) (C 58) 1 5 10
    (S 58) (R 59) rfl rfl (hw (59 : Fin 228)) edge58
  change highPairValue 14 14 1 ((B 58+(C 58+K 58)/10)/10)=
      coeff (R 59) 0 ∧
    highPairValue 14 (B 58) 1 ((C 58+K 58)/10)=B 59 ∧
    highPairValue (B 58) (C 58) 1 (K 58)=C 59 at out59
  have q58bound : (C 58+K 58)/10≤1 := isolated_quotient_bound (C 58) (K 58) c58bound hk58
  have middle58 : (B 58+(C 58+K 58)/10)/10=1 :=
    isolated_middle58 (B 58) ((C 58+K 58)/10) b58bounds q58bound
  have a59 : coeff (R 59) 0=10 := by
    simpa only [middle58,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using out59.1.symm
  have second59 := out59.2.1
  change (B 58+(14+1)/10)%10+
    (14+(B 58+(C 58+K 58)/10)/10)%10=B 59 at second59
  have b59eq : B 59=(B 58+1)%10+
      (14+(B 58+(C 58+K 58)/10)/10)%10 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using second59.symm
  have third59 := out59.2.2
  change (C 58+(B 58+1)/10)%10+
    (B 58+(C 58+K 58)/10)%10=C 59 at third59
  have lower58 : (B 58+1)/10=1 := isolated_lower58 (B 58) b58bounds
  have c59eq : C 59=(C 58+1)%10+(B 58+(C 58+K 58)/10)%10 := by
    simpa only [lower58] using third59.symm
  clear edge58 out59 second59 third59 row58

  have row59 := split_three (R 59) (hw (59 : Fin 228))
  rw [a59] at row59
  change R 59=10::B 59::C 59::S 59 at row59
  have edge59 := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at edge59
  rw [row59] at edge59
  have out60 := low_three (tableFrame 59) 10 10 (B 59) (C 59) 1 1 2
    (S 59) (R 60) rfl rfl (hw (60 : Fin 228)) edge59
  change lowJointValue 10 (B 59) 1 ((C 59+K 59)/10)=
      (coeff (R 60) 0,B 60) ∧
    lowJointValue (B 59) (C 59) 1 (K 59)=(B 60,C 60) at out60
  have first60 := congrArg Prod.fst out60.1
  change (10+1)%10+(10+(B 59+(C 59+K 59)/10)/10)%10=
    coeff (R 60) 0 at first60
  have second60 := congrArg Prod.snd out60.1
  change (B 59+(10+1)/10)%10+(B 59+(C 59+K 59)/10)%10=B 60 at second60
  have bad := eight_thirds_force_bad60 (C 57) (C 58) (C 59)
    (B 58) (B 59) (coeff (R 60) 0) (B 60) (K 57) (K 58) (K 59)
    hk57 hk58 hk59 c57 b58eq c58eq b59eq c59eq first60.symm second60.symm
  have a60 := (N76RightPhaseFiftyFourHeadSelection.
    right228_phase54_head_selection R h hw).2.2.2
  rcases bad with wrongHead|b60
  · exact wrongHead a60
  · have ret := returning_right R h
    have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
    have cap60 : (capA 0 R ret (60 : Fin 228) : Nat)=2 := by
      change (R 60).headD 0=2
      simpa only [coeff_zero] using a60
    have secondCap60 : (capB 0 R ret (60 : Fin 228) : Nat)=1 := by
      change (R 60).tail.headD 0=1
      change coeff (R 60) 1=1 at b60
      simpa only [coeff_one] using b60
    exact prefix_orbit_phase60_ne_2_1 (capA 0 R ret) (capB 0 R ret)
      orbit cap60 secondCap60

#print axioms prefix_orbit_phase60_ne_2_1
#print axioms right228_phase57_prefix1616_third_eight_values_impossible
end N76RightPhaseFiftySevenPrefix1616ThirdCut
