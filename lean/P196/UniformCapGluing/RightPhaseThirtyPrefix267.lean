import P196.UniformCapGluing.RightPhaseTwentyThreeSmallToThirty

/-!
SOURCE ONLY, UNCOMPILED.
The original stationary edges31..36 and moving37 collar exclude the
phase31 pair[8,13]. The actual moving30 projection sends phase30
prefix[2,6,7] to that pair. The physical statement retains the original
Right228 rotation-zero family, all its edges, and independent row widths
at least three. No independent exterior port is substituted for the
physical phase30 suffix exit. This removes one precise Small-to30
third-coefficient case; it does not exclude phase30 pair[2,6] as a whole,
construct a cap, exhaust the cap domain, or establish an entry from196.
-/
namespace N76RightPhaseThirtyPrefix267
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact private support copy: carry_cases. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact private support copy: high_arithmetic. -/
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

/- Exact private support copy: low_arithmetic. -/
private theorem low_arithmetic (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm⟩
  · simp [localStep,hc] at hs

/- Exact private support copy: returning_right. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact private support copy: reverse_exit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact private support copy: actual_high_value. -/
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

/- Exact private support copy: actual_suffix_bound. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact private support copy: split_three. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact private support copy: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact private support copy: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact private support copy: moving37_head. -/
private theorem moving37_head (a b y z : Nat)
    (au : a≤18) (bu : b≤18)
    (h : LocalEdge false true 4 a b y z) : a=4 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have hb : (b+(e+k)/10)/10≤1 := by omega
  have ha : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  have collar : (4+(a+(b+(e+k)/10)/10)/10)%10=4 := by
    by_cases hc : (4+(a+(b+(e+k)/10)/10)/10)%10=4
    · exact hc
    · simp [localStep,hc] at hs
  have zero : (a+(b+(e+k)/10)/10)/10=0 := by omega
  have first : a%10+(a+(b+(e+k)/10)/10)%10=8 := by
    by_cases hf : a%10+(a+(b+(e+k)/10)/10)%10=8
    · exact hf
    · simp [localStep,collar,hf] at hs
  omega

private theorem low31_pair813 (y z : Nat)
    (h : LocalEdge false false 4 8 13 y z) :
    y=17 ∧ (z=6 ∨ z=7) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 4 8 13 y z h
  rcases carry_cases k hk with hc|hc <;> subst k
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hy hz
    omega

private theorem high32_pair17 (b y z : Nat)
    (hb : b=6 ∨ b=7) (h : LocalEdge true false 8 17 b y z) :
    y=16 ∧ (z=14 ∨ z=15) := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 17 b y z h
  rcases hb with hb|hb <;> subst b
  all_goals rcases carry_cases k hk with hc|hc <;> subst k
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hy hz
    omega

private theorem low33_pair16 (b y z : Nat)
    (hb : b=14 ∨ b=15) (h : LocalEdge false false 16 16 b y z) :
    y=14 ∧ 9≤z ∧ z≤12 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 16 16 b y z h
  rcases hb with hb|hb <;> subst b
  all_goals rcases carry_cases k hk with hc|hc <;> subst k
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hy hz
    omega

private theorem high34_pair14 (b y z : Nat)
    (bl : 9≤b) (bu : b≤12) (h : LocalEdge true false 14 14 b y z) :
    y=10 ∧ z≤8 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 14 14 b y z h
  have hq : (b+k)/10≤1 := by omega
  have middle : (14+(b+k)/10)/10=1 := by omega
  rw [middle] at hy
  have head : y=10 := by
    simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hy
  change z=(b+1)%10+(14+(b+k)/10)%10 at hz
  have rem : (b+1)%10=b-9 := by omega
  rw [rem] at hz
  have upper : z≤8 := by
    rcases carry_cases ((b+k)/10) hq with h0|h1
    · rw [h0] at hz
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hz
      omega
    · rw [h1] at hz
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hz
      omega
  exact ⟨head,upper⟩

private theorem low35_small (b y z : Nat) (bu : b≤8)
    (h : LocalEdge false false 10 10 b y z) : y=1 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 10 10 b y z h
  have quotient : (b+k)/10=0 := by omega
  rw [quotient] at hy
  simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hy

private theorem high36_one (b y z : Nat) (bu : b≤18)
    (h : LocalEdge true false 2 1 b y z) : y=3 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 2 1 b y z h
  have quotient : (b+k)/10≤1 := by omega
  have outer : (1+(b+k)/10)/10=0 := by omega
  rw [outer] at hy
  simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hy

/-- The exact original local clocks exclude phase31 pair[8,13].
All seven transitions are those of the same prefix orbit. -/
theorem prefix_orbit_phase31_ne_8_13
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a31 : (A (31 : Fin 228) : Nat)=8)
    (b31 : (B (31 : Fin 228) : Nat)=13) : False := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 := Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have e31 := h (31 : Fin 228)
  change LocalEdge false false 4 (A 31) (B 31) (A 32) (B 32) at e31
  rw [a31,b31] at e31
  obtain ⟨a32,b32⟩ := low31_pair813 _ _ e31
  have e32 := h (32 : Fin 228)
  change LocalEdge true false 8 (A 32) (B 32) (A 33) (B 33) at e32
  rw [a32] at e32
  obtain ⟨a33,b33⟩ := high32_pair17 _ _ _ b32 e32
  have e33 := h (33 : Fin 228)
  change LocalEdge false false 16 (A 33) (B 33) (A 34) (B 34) at e33
  rw [a33] at e33
  obtain ⟨a34,b34lo,b34hi⟩ := low33_pair16 _ _ _ b33 e33
  have e34 := h (34 : Fin 228)
  change LocalEdge true false 14 (A 34) (B 34) (A 35) (B 35) at e34
  rw [a34] at e34
  obtain ⟨a35,b35⟩ := high34_pair14 _ _ _ b34lo b34hi e34
  have e35 := h (35 : Fin 228)
  change LocalEdge false false 10 (A 35) (B 35) (A 36) (B 36) at e35
  rw [a35] at e35
  have a36 := low35_small _ _ _ b35 e35
  have e36 := h (36 : Fin 228)
  change LocalEdge true false 2 (A 36) (B 36) (A 37) (B 37) at e36
  rw [a36] at e36
  have a37 := high36_one _ _ _ (boundB 36) e36
  have e37 := h (37 : Fin 228)
  change LocalEdge false true 4 (A 37) (B 37) (A 38) (B 38) at e37
  have forced := moving37_head _ _ _ _ (boundA 37) (boundB 37) e37
  omega

/-- The actual moving30 edge sends prefix[2,6,7] to the impossible
phase31 pair[8,13]. The inward carry is the real suffix exit at inlet1. -/
theorem right228_phase30_prefix267_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30 : coeff (R 30) 2=7) : False := by
  let T30 := (R 30).drop 3
  let k30 := exitCarry T30.reverse (tableFrame 30).highIn
  have hk30 : k30≤1 := actual_suffix_bound R h (30 : Fin 228) 3
  have length30 : 3≤(R (30 : Nat)).length := hw (30 : Fin 228)
  have length31 : 3≤(R (31 : Nat)).length := hw (31 : Fin 228)
  have row30 := split_three (R 30) length30
  rw [a30,b30,c30] at row30
  change R 30=2::6::7::T30 at row30
  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  have long31 : 3<([4,4]++R (31 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have first := actual_high_value (tableFrame 30) [2,2] (7::T30)
    ([4,4]++R 31) 2 6 0 2 4 2
    (by rfl) (by rfl) (by omega) edge30
  rw [reverse_exit] at first
  change highPairValue 2 6 0 ((7+k30)/10)=coeff (R 31) 0 at first
  have quotient : (7+k30)/10=0 := by omega
  rw [quotient] at first
  have a31 : coeff (R 31) 0=8 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using first.symm
  have second := actual_high_value (tableFrame 30) [2,2,2] T30
    ([4,4]++R 31) 6 7 0 2 4 3
    (by rfl) (by rfl) long31 edge30
  change 7+(6+(7+k30)/10)%10=coeff (R 31) 1 at second
  rw [quotient] at second
  have b31 : coeff (R 31) 1=13 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using second.symm
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first31 : (capA 0 R ret (31 : Fin 228) : Nat)=8 := by
    change (R 31).headD 0=8
    simpa only [coeff_zero] using a31
  have second31 : (capB 0 R ret (31 : Fin 228) : Nat)=13 := by
    change (R 31).tail.headD 0=13
    simpa only [coeff_one] using b31
  exact prefix_orbit_phase31_ne_8_13
    (capA 0 R ret) (capB 0 R ret) orbit first31 second31

end N76RightPhaseThirtyPrefix267
#print axioms N76RightPhaseThirtyPrefix267.prefix_orbit_phase31_ne_8_13
#print axioms N76RightPhaseThirtyPrefix267.right228_phase30_prefix267_impossible
