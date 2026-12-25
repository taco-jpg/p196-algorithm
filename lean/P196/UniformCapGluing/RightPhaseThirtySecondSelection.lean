import P196.UniformCapGluing.RightPhaseTwentyThreeSmallToThirty

/-!
SOURCE ONLY, UNCOMPILED.
The original stationary clocks31..36 and moving37 collar restrict
phase31[8,b], 7<=b<=16, to b in {11,12,14,16}. The actual moving30
projection therefore restricts phase30[2,6,c], 3<=c<=14, to
c in {5,6,8,9,14}; c=9 additionally forces its actual drop3 exit1.
The earlier Prefix267 exclusion is preserved as source history, and its
overlapping b=13 case receives no new mathematical credit. The retained
alternatives are necessary only, not realized prefix cycles or caps.
All actual Right228 rotation-zero edges and independent widths>=3 remain.
No graph generation, global rank assumption or original196 entry is used.
-/
namespace N76RightPhaseThirtySecondSelection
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

/-- Retain the same local carry for both output equations and the low
collar. No independently chosen exterior port is introduced. -/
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

/-- The second-column alternatives after the head chain has forced the
three low inward quotients. These are scalar consequences of the same
successive LocalEdge witnesses. -/
private theorem second_column_options
    (b31 b32 b33 b34 b35 k31 k32 k33 k34 k35 : Nat)
    (lo : 7≤b31) (hi : b31≤16)
    (hk31 : k31≤1) (hk32 : k32≤1) (hk33 : k33≤1)
    (hk34 : k34≤1) (hk35 : k35≤1)
    (q31 : (b31+k31)/10=1)
    (q33 : (b33+k33)/10=1)
    (q35 : (b35+k35)/10=1)
    (h32 : b32=b31%10+(b31+k31)%10)
    (h33 : b33=(b32+1)%10+(17+(b32+k32)/10)%10)
    (h34 : b34=(b33+1)%10+(b33+k33)%10)
    (h35 : b35=(b34+1)%10+(14+(b34+k34)/10)%10) :
    b31=11 ∨ b31=12 ∨ b31=14 ∨ b31=16 := by
  by_cases selected : b31=11 ∨ b31=12 ∨ b31=14 ∨ b31=16
  · exact selected
  · have rejected : b31=7 ∨ b31=8 ∨ b31=9 ∨ b31=10 ∨ b31=13 ∨ b31=15 := by
      clear hk31 hk32 hk33 hk34 hk35 q31 q33 q35 h32 h33 h34 h35
      omega
    rcases rejected with hb|hb|hb|hb|hb|hb <;> subst b31
    all_goals rcases carry_cases k31 hk31 with hc|hc <;> subst k31
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
        at q31 h32
    all_goals try (simp at q31)
    all_goals subst b32
    all_goals rcases carry_cases k32 hk32 with hc|hc <;> subst k32
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h33
    all_goals subst b33
    all_goals rcases carry_cases k33 hk33 with hc|hc <;> subst k33
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
        at q33 h34
    all_goals try (simp at q33)
    all_goals subst b34
    all_goals rcases carry_cases k34 hk34 with hc|hc <;> subst k34
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h35
    all_goals subst b35
    all_goals rcases carry_cases k35 hk35 with hc|hc <;> subst k35
    all_goals simp at q35

/-- The original clocks31..37 restrict the second coefficient of a
phase31 head8 row. This is a necessary selection, not a realization. -/
theorem prefix_orbit_phase31_eight_second_options
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a31 : (A (31 : Fin 228) : Nat)=8)
    (b31lo : 7≤(B (31 : Fin 228) : Nat))
    (b31hi : (B (31 : Fin 228) : Nat)≤16) :
    (B (31 : Fin 228) : Nat)=11 ∨
    (B (31 : Fin 228) : Nat)=12 ∨
    (B (31 : Fin 228) : Nat)=14 ∨
    (B (31 : Fin 228) : Nat)=16 := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 := Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have e31 := h (31 : Fin 228)
  change LocalEdge false false 4 (A 31) (B 31) (A 32) (B 32) at e31
  rw [a31] at e31
  obtain ⟨k31,hk31,h31a,h31b⟩ := low_arithmetic 4 8 _ _ _ e31
  have q31b : ((B 31 : Nat)+k31)/10≤1 := by have hb := boundB 31; clear h31b; omega
  change (A 32 : Nat)=8+(8+((B 31 : Nat)+k31)/10)%10 at h31a
  have step31 : (A 32 : Nat)=16+((B 31 : Nat)+k31)/10 := by clear h31b; omega
  have a32lo : 16≤(A 32 : Nat) := by clear h31b; omega
  have a32hi : (A 32 : Nat)≤17 := by clear h31b; omega
  change (B 32 : Nat)=(B 31 : Nat)%10+((B 31 : Nat)+k31)%10 at h31b
  have e32 := h (32 : Fin 228)
  change LocalEdge true false 8 (A 32) (B 32) (A 33) (B 33) at e32
  obtain ⟨k32,hk32,h32a,h32b⟩ := high_arithmetic 8 _ _ _ _ e32
  have q32b : ((B 32 : Nat)+k32)/10≤1 := by have hb := boundB 32; clear h31b h32b; omega
  change (A 33 : Nat)=(A 32 : Nat)%10+
    (8+((A 32 : Nat)+((B 32 : Nat)+k32)/10)/10)%10 at h32a
  have middle32 : ((A 32 : Nat)+((B 32 : Nat)+k32)/10)/10=1 := by clear h31b h32b; omega
  rw [middle32] at h32a
  have step32 : (A 33 : Nat)+1=(A 32 : Nat) := by clear h31b h32b; omega
  have a33lo : 15≤(A 33 : Nat) := by clear h31b h32b; omega
  have a33hi : (A 33 : Nat)≤16 := by clear h31b h32b; omega
  have e33 := h (33 : Fin 228)
  change LocalEdge false false 16 (A 33) (B 33) (A 34) (B 34) at e33
  obtain ⟨k33,hk33,h33a,h33b⟩ := low_arithmetic 16 _ _ _ _ e33
  have q33b : ((B 33 : Nat)+k33)/10≤1 := by have hb := boundB 33; clear h31b h32b h33b; omega
  change (A 34 : Nat)=((A 33 : Nat)+1)%10+
    ((A 33 : Nat)+((B 33 : Nat)+k33)/10)%10 at h33a
  have step33 : (A 34 : Nat)+19=2*(A 33 : Nat)+((B 33 : Nat)+k33)/10 := by
    clear h31b h32b h33b
    omega
  have a34lo : 11≤(A 34 : Nat) := by clear h31b h32b h33b; omega
  have a34hi : (A 34 : Nat)≤14 := by clear h31b h32b h33b; omega
  have e34 := h (34 : Fin 228)
  change LocalEdge true false 14 (A 34) (B 34) (A 35) (B 35) at e34
  obtain ⟨k34,hk34,h34a,h34b⟩ := high_arithmetic 14 _ _ _ _ e34
  have q34b : ((B 34 : Nat)+k34)/10≤1 := by have hb := boundB 34; clear h31b h32b h33b h34b; omega
  change (A 35 : Nat)=((A 34 : Nat)+1)%10+
    (14+((A 34 : Nat)+((B 34 : Nat)+k34)/10)/10)%10 at h34a
  have middle34 : ((A 34 : Nat)+((B 34 : Nat)+k34)/10)/10=1 := by clear h31b h32b h33b h34b; omega
  rw [middle34] at h34a
  have step34 : (A 35 : Nat)+4=(A 34 : Nat) := by clear h31b h32b h33b h34b; omega
  have a35lo : 7≤(A 35 : Nat) := by clear h31b h32b h33b h34b; omega
  have a35hi : (A 35 : Nat)≤10 := by clear h31b h32b h33b h34b; omega
  have e35 := h (35 : Fin 228)
  change LocalEdge false false 10 (A 35) (B 35) (A 36) (B 36) at e35
  obtain ⟨k35,hk35,h35a,_h35b,h35c⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e35
  have q35b : ((B 35 : Nat)+k35)/10≤1 := by have hb := boundB 35; clear h31b h32b h33b h34b _h35b; omega
  change (A 36 : Nat)=((A 35 : Nat)+1)%10+
    ((A 35 : Nat)+((B 35 : Nat)+k35)/10)%10 at h35a
  change (10+((A 35 : Nat)+((B 35 : Nat)+k35)/10)/10)%10=1 at h35c
  have middle35 : ((A 35 : Nat)+((B 35 : Nat)+k35)/10)/10=1 := by clear h31b h32b h33b h34b _h35b; omega
  have a36hi : (A 36 : Nat)≤2 := by clear h31b h32b h33b h34b _h35b; omega
  have e36 := h (36 : Fin 228)
  change LocalEdge true false 2 (A 36) (B 36) (A 37) (B 37) at e36
  obtain ⟨k36,hk36,h36a,_h36b⟩ := high_arithmetic 2 _ _ _ _ e36
  have q36b : ((B 36 : Nat)+k36)/10≤1 := by have hb := boundB 36; clear h31b h32b h33b h34b _h35b _h36b; omega
  change (A 37 : Nat)=(A 36 : Nat)%10+
    (2+((A 36 : Nat)+((B 36 : Nat)+k36)/10)/10)%10 at h36a
  have middle36 : ((A 36 : Nat)+((B 36 : Nat)+k36)/10)/10=0 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  rw [middle36] at h36a
  have step36 : (A 37 : Nat)=(A 36 : Nat)+2 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have e37 := h (37 : Fin 228)
  change LocalEdge false true 4 (A 37) (B 37) (A 38) (B 38) at e37
  have a37 := moving37_head _ _ _ _ (boundA 37) (boundB 37) e37
  have a36 : (A 36 : Nat)=2 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have a35 : (A 35 : Nat)=10 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have q35 : ((B 35 : Nat)+k35)/10=1 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have a34 : (A 34 : Nat)=14 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have a33 : (A 33 : Nat)=16 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have q33 : ((B 33 : Nat)+k33)/10=1 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have a32 : (A 32 : Nat)=17 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  have q31 : ((B 31 : Nat)+k31)/10=1 := by clear h31b h32b h33b h34b _h35b _h36b; omega
  rw [a32] at h32b
  change (B 33 : Nat)=((B 32 : Nat)+1)%10+
    (17+((B 32 : Nat)+k32)/10)%10 at h32b
  rw [a33] at h33b
  change (B 34 : Nat)=((B 33 : Nat)+1)%10+
    ((B 33 : Nat)+k33)%10 at h33b
  rw [a34] at h34b
  change (B 35 : Nat)=((B 34 : Nat)+1)%10+
    (14+((B 34 : Nat)+k34)/10)%10 at h34b
  exact second_column_options _ _ _ _ _ _ _ _ _ _ b31lo b31hi
    hk31 hk32 hk33 hk34 hk35 q31 q33 q35 h31b h32b h33b h34b

/-- The original moving30 edge and the subsequent original collars
restrict the actual third coefficient. The carry in the final clause is
the actual reverse suffix exit at frame30's inlet1. -/
theorem right228_phase30_prefix26_third_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30lo : 3≤coeff (R 30) 2) (c30hi : coeff (R 30) 2≤14) :
    (coeff (R 30) 2=5 ∨ coeff (R 30) 2=6 ∨ coeff (R 30) 2=8 ∨
      coeff (R 30) 2=9 ∨ coeff (R 30) 2=14) ∧
    (coeff (R 30) 2=9 →
      exitCarry ((R 30).drop 3).reverse (tableFrame 30).highIn=1) := by
  let c30 := coeff (R 30) 2
  let T30 := (R 30).drop 3
  let k30 := exitCarry T30.reverse (tableFrame 30).highIn
  have hk30 : k30≤1 := actual_suffix_bound R h (30 : Fin 228) 3
  have cl : 3≤c30 := c30lo
  have cu : c30≤14 := c30hi
  have length30 : 3≤(R (30 : Nat)).length := hw (30 : Fin 228)
  have length31 : 3≤(R (31 : Nat)).length := hw (31 : Fin 228)
  have row30 := split_three (R 30) length30
  rw [a30,b30] at row30
  change R 30=2::6::c30::T30 at row30
  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  have long31 : 3<([4,4]++R (31 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have first := actual_high_value (tableFrame 30) [2,2] (c30::T30)
    ([4,4]++R 31) 2 6 0 2 4 2
    (by rfl) (by rfl) (by omega) edge30
  rw [reverse_exit] at first
  change 6+(2+(6+(c30+k30)/10)/10)%10=coeff (R 31) 0 at first
  have quotient : (c30+k30)/10≤1 := by omega
  have zero : (6+(c30+k30)/10)/10=0 := by omega
  rw [zero] at first
  have a31 : coeff (R 31) 0=8 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using first.symm
  have second := actual_high_value (tableFrame 30) [2,2,2] T30
    ([4,4]++R 31) 6 c30 0 2 4 3
    (by rfl) (by rfl) long31 edge30
  change c30%10+(6+(c30+k30)/10)%10=coeff (R 31) 1 at second
  have second_value : coeff (R 31) 1=c30%10+6+(c30+k30)/10 := by omega
  have b31lo : 7≤coeff (R 31) 1 := by omega
  have b31hi : coeff (R 31) 1≤16 := by omega
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first31 : (capA 0 R ret (31 : Fin 228) : Nat)=8 := by
    change (R 31).headD 0=8
    simpa only [coeff_zero] using a31
  have second31lo : 7≤(capB 0 R ret (31 : Fin 228) : Nat) := by
    change 7≤(R 31).tail.headD 0
    simpa only [coeff_one] using b31lo
  have second31hi : (capB 0 R ret (31 : Fin 228) : Nat)≤16 := by
    change (R 31).tail.headD 0≤16
    simpa only [coeff_one] using b31hi
  have selected := prefix_orbit_phase31_eight_second_options
    (capA 0 R ret) (capB 0 R ret) orbit first31 second31lo second31hi
  have selectedB : coeff (R 31) 1=11 ∨ coeff (R 31) 1=12 ∨
      coeff (R 31) 1=14 ∨ coeff (R 31) 1=16 := by
    change (R 31).tail.headD 0=11 ∨ (R 31).tail.headD 0=12 ∨
      (R 31).tail.headD 0=14 ∨ (R 31).tail.headD 0=16 at selected
    simpa only [coeff_one] using selected
  have selectedC : c30=5 ∨ c30=6 ∨ c30=8 ∨ c30=9 ∨ c30=14 := by
    have carry_cases : (c30+k30)/10=0 ∨ (c30+k30)/10=1 := by omega
    have digit_cases : c30/10=0 ∨ c30/10=1 := by omega
    rcases carry_cases with hc|hc <;> rcases digit_cases with hd|hd
    all_goals rcases selectedB with hb|hb|hb|hb <;> omega
  have nineCarry : c30=9 → k30=1 := by
    intro nine
    rcases selectedB with hb|hb|hb|hb <;> omega
  exact ⟨selectedC,nineCarry⟩

end N76RightPhaseThirtySecondSelection
#print axioms N76RightPhaseThirtySecondSelection.prefix_orbit_phase31_eight_second_options
#print axioms N76RightPhaseThirtySecondSelection.right228_phase30_prefix26_third_options
