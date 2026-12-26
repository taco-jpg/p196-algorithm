import P196.UniformCapGluing.RightPhaseTwentyThreeSmallToThirty

/-!
SOURCE ONLY, UNCOMPILED.
Necessary original Right228 rotation-zero phase30[2,6,14] continuation.
The already derived head-chain proof is copied exactly from the source-only
SecondSelection module and receives no new credit. Under phase31[8,11],
the same local witnesses force second coefficients3,11,4,9 at32..35.
An actual moving30 projection supplies that phase31 pair. These are
necessary finite-row consequences, not a cap realization or contradiction.
Independent phase widths>=3 and all original frame inlets are preserved.
The conditional Column14Arithmetic source is separate and is not used here.
-/
namespace N76RightPhaseThirtyFourteenTrace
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

/- Exact private support copy from SecondSelection. -/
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

/- Exact private support copy from SecondSelection. -/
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

/- Exact private support copy from SecondSelection. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact private support copy from SecondSelection. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact private support copy from SecondSelection. -/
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

/- Exact private support copy from SecondSelection. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact private support copy from SecondSelection. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact private support copy from SecondSelection. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact private support copy from SecondSelection. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact private support copy from SecondSelection. -/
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

/- Exact private support copy from SecondSelection. -/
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

private theorem eleven_second_column
    (b32 b33 b34 b35 k31 k32 k33 k34 k35 : Nat)
    (hk31 : k31≤1) (hk32 : k32≤1) (hk33 : k33≤1)
    (hk34 : k34≤1) (hk35 : k35≤1)
    (q35 : (b35+k35)/10=1)
    (h31 : b32=11%10+(11+k31)%10)
    (h32 : b33=(b32+1)%10+(17+(b32+k32)/10)%10)
    (h33 : b34=(b33+1)%10+(b33+k33)%10)
    (h34 : b35=(b34+1)%10+(14+(b34+k34)/10)%10) :
    b32=3 ∧ b33=11 ∧ b34=4 ∧ b35=9 := by
  have b32bounds : 2≤b32 ∧ b32≤3 := by
    clear h32 h33 h34
    omega
  have b33bounds : 10≤b33 ∧ b33≤11 := by
    clear h33 h34
    omega
  have b34bounds : 1≤b34 ∧ b34≤4 := by
    clear h34
    omega
  have b35bounds : 6≤b35 ∧ b35≤9 := by omega
  have hb35 : b35=9 := by
    clear h31 h32 h33 h34
    omega
  have hb34 : b34=4 := by
    clear h31 h32 h33
    have zero34 : (b34+k34)/10=0 := by
      clear h34
      have upper34 : b34≤4 := b34bounds.2
      omega
    rw [zero34] at h34
    omega
  have hb33 : b33=11 := by
    clear h31 h32 h34
    omega
  have hb32 : b32=3 := by
    clear h31 h33 h34
    omega
  exact ⟨hb32,hb33,hb34,hb35⟩

/-- A necessary continuation of the original phase31 pair[8,11]. -/
theorem prefix_orbit_phase31_eight_eleven_trace
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a31 : (A (31 : Fin 228) : Nat)=8)
    (b31 : (B (31 : Fin 228) : Nat)=11) :
    (A (32 : Fin 228) : Nat)=17 ∧ (B (32 : Fin 228) : Nat)=3 ∧
    (A (33 : Fin 228) : Nat)=16 ∧ (B (33 : Fin 228) : Nat)=11 ∧
    (A (34 : Fin 228) : Nat)=14 ∧ (B (34 : Fin 228) : Nat)=4 ∧
    (A (35 : Fin 228) : Nat)=10 ∧ (B (35 : Fin 228) : Nat)=9 ∧
    (A (36 : Fin 228) : Nat)=2 ∧ (A (37 : Fin 228) : Nat)=4 := by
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
  rw [b31] at h31b
  obtain ⟨b32,b33,b34,b35⟩ := eleven_second_column
    (B (32 : Fin 228) : Nat) (B (33 : Fin 228) : Nat)
    (B (34 : Fin 228) : Nat) (B (35 : Fin 228) : Nat)
    k31 k32 k33 k34 k35 hk31 hk32 hk33 hk34 hk35
    q35 h31b h32b h33b h34b
  exact ⟨a32,b32,a33,b33,a34,b34,a35,b35,a36,a37⟩

/-- The exact moving30 edge maps original phase30[2,6,14] to the
pair[8,11]; original stationary edges and the moving37 collar force the
following first-two-coefficient trace. No independent carry is inserted. -/
theorem right228_phase30_prefix2614_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30fourteen : coeff (R 30) 2=14) :
    coeff (R 31) 0=8 ∧ coeff (R 31) 1=11 ∧
    coeff (R 32) 0=17 ∧ coeff (R 32) 1=3 ∧
    coeff (R 33) 0=16 ∧ coeff (R 33) 1=11 ∧
    coeff (R 34) 0=14 ∧ coeff (R 34) 1=4 ∧
    coeff (R 35) 0=10 ∧ coeff (R 35) 1=9 ∧
    coeff (R 36) 0=2 ∧ coeff (R 37) 0=4 := by
  let c30 := coeff (R 30) 2
  let T30 := (R 30).drop 3
  let k30 := exitCarry T30.reverse (tableFrame 30).highIn
  have hk30 : k30≤1 := actual_suffix_bound R h (30 : Fin 228) 3
  have c30eq : c30=14 := c30fourteen
  have cl : 3≤c30 := by omega
  have cu : c30≤14 := by omega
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
  have b31 : coeff (R 31) 1=11 := by omega
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first31 : (capA 0 R ret (31 : Fin 228) : Nat)=8 := by
    change (R 31).headD 0=8
    simpa only [coeff_zero] using a31
  have second31 : (capB 0 R ret (31 : Fin 228) : Nat)=11 := by
    change (R 31).tail.headD 0=11
    simpa only [coeff_one] using b31
  have trace := prefix_orbit_phase31_eight_eleven_trace
    (capA 0 R ret) (capB 0 R ret) orbit first31 second31
  change
    (R 32).headD 0=17 ∧ (R 32).tail.headD 0=3 ∧
    (R 33).headD 0=16 ∧ (R 33).tail.headD 0=11 ∧
    (R 34).headD 0=14 ∧ (R 34).tail.headD 0=4 ∧
    (R 35).headD 0=10 ∧ (R 35).tail.headD 0=9 ∧
    (R 36).headD 0=2 ∧ (R 37).headD 0=4 at trace
  have converted :
      coeff (R 32) 0=17 ∧ coeff (R 32) 1=3 ∧
      coeff (R 33) 0=16 ∧ coeff (R 33) 1=11 ∧
      coeff (R 34) 0=14 ∧ coeff (R 34) 1=4 ∧
      coeff (R 35) 0=10 ∧ coeff (R 35) 1=9 ∧
      coeff (R 36) 0=2 ∧ coeff (R 37) 0=4 := by
    simpa only [coeff_zero,coeff_one] using trace
  exact ⟨a31,b31,converted⟩

end N76RightPhaseThirtyFourteenTrace
#print axioms N76RightPhaseThirtyFourteenTrace.prefix_orbit_phase31_eight_eleven_trace
#print axioms N76RightPhaseThirtyFourteenTrace.right228_phase30_prefix2614_trace
