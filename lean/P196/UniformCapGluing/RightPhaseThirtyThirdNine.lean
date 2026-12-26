import P196.UniformCapGluing.RightPhaseThirtySecondSelection

/-!
SOURCE ONLY, UNCOMPILED.
The phase30 prefix[2,6,9] is one remaining alternative of the accepted
selector. Its actual moving30 carry is1. Original clocks31..37 force
the subsequent low/high column strip to have phase31 inward carry1,
and reduce the phase30 fourth coefficient to9 or18. The two cases
retain their distinct actual phase31/32 coefficients and suffix exits.
Independent phase widths>=4 suffice; empty drop4 suffixes are allowed.
No phase23 condition, constant width, free independent carry, actual
cap witness or entry of the original196 orbit is assumed.
This is a necessary original-row restriction, not a cap exclusion or
a decision of196. Copied accepted support and the head-chain prefix
receive no new mathematical credit. Native acceptance is pending.
-/
namespace N76RightPhaseThirtyThirdNine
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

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

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem fourth_exit (V : List Nat) (hv : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  have row := split_four V hv
  have tail : V.drop 3=coeff V 3::V.drop 4 :=
    congrArg (fun W : List Nat => W.drop 3) row
  rw [tail,reverse_exit]

private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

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

private theorem phase31_eight_sixteen_trace
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a31 : (A (31 : Fin 228) : Nat)=8)
    (b31 : (B (31 : Fin 228) : Nat)=16) :
    (A (32 : Fin 228) : Nat)=17 ∧
    (A (33 : Fin 228) : Nat)=16 ∧
    (A (34 : Fin 228) : Nat)=14 ∧
    (A (35 : Fin 228) : Nat)=10 ∧
    (A (36 : Fin 228) : Nat)=2 ∧
    ((B (32 : Fin 228) : Nat)=12 ∨ (B (32 : Fin 228) : Nat)=13) ∧
    ((B (32 : Fin 228) : Nat)=12 →
      (B (33 : Fin 228) : Nat)=11 ∧
      (B (34 : Fin 228) : Nat)=4 ∧
      (B (35 : Fin 228) : Nat)=9 ∧
      (B (36 : Fin 228) : Nat)=0) := by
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
  rw [b31] at h31b
  change (B 32 : Nat)=6+(16+k31)%10 at h31b
  have second32 : (B 32 : Nat)=12+k31 := by
    clear h32b h33b h34b _h35b _h36b
    omega
  rw [a32] at h32b
  change (B 33 : Nat)=((B 32 : Nat)+1)%10+
    (17+((B 32 : Nat)+k32)/10)%10 at h32b
  have second33 : (B 33 : Nat)+1=(B 32 : Nat) := by
    clear h33b h34b _h35b _h36b
    omega
  rw [a33] at h33b
  change (B 34 : Nat)=((B 33 : Nat)+1)%10+
    ((B 33 : Nat)+k33)%10 at h33b
  have second34 : (B 34 : Nat)+19=2*(B 33 : Nat)+k33 := by
    clear h34b _h35b _h36b
    omega
  rw [a34] at h34b
  change (B 35 : Nat)=((B 34 : Nat)+1)%10+
    (14+((B 34 : Nat)+k34)/10)%10 at h34b
  have second35 : (B 35 : Nat)=(B 34 : Nat)+5 := by
    clear _h35b _h36b
    omega
  rw [a35] at _h35b
  change (B 36 : Nat)=((B 35 : Nat)+1)%10+
    ((B 35 : Nat)+k35)%10 at _h35b
  have twelve_case : (B 32 : Nat)=12 →
      (B 33 : Nat)=11 ∧ (B 34 : Nat)=4 ∧
      (B 35 : Nat)=9 ∧ (B 36 : Nat)=0 := by
    intro twelve
    have b33 : (B 33 : Nat)=11 := by omega
    have one33 : k33=1 := by
      clear _h35b _h36b
      omega
    have b34 : (B 34 : Nat)=4 := by omega
    have b35 : (B 35 : Nat)=9 := by omega
    have one35 : k35=1 := by omega
    have b36 : (B 36 : Nat)=0 := by omega
    exact ⟨b33,b34,b35,b36⟩
  exact ⟨a32,a33,a34,a35,a36,by omega,twelve_case⟩

private theorem sixteen_twelve_scalar
    (c31 c32 c33 c34 c35 k31 k32 k33 k34 k35 : Nat)
    (c31bound : c31≤9) (c32bound : c32≤18)
    (k31bound : k31≤1) (k32bound : k32≤1)
    (k33bound : k33≤1) (k34bound : k34≤1) (k35bound : k35≤1)
    (zero31 : (c31+k31)/10=0)
    (h32 : c32=(c31+1)%10+(c31+k31)%10)
    (h33 : c33=(c32+1)%10+2+(c32+k32)/10)
    (b34 : 3+(c33+k33)/10=4)
    (h34 : c34=(c33+1)%10+(c33+k33)%10)
    (h35 : c35=c34%10+4+(c34+k34)/10)
    (b36 : (9+(c35+k35)/10)%10=0) : c31=8 ∧ k31=1 := by
  have quotient32 : (c32+k32)/10≤1 := by omega
  have upper33 : c33≤12 := by omega
  have one33 : (c33+k33)/10=1 := by omega
  have lower33 : 9≤c33 := by omega
  have exact34 : c34+19=2*c33+k33 := by omega
  have upper34 : c34≤6 := by omega
  have exact35 : c35=c34+4 := by omega
  have upper35 : c35≤10 := by omega
  have quotient35 : (c35+k35)/10≤1 := by omega
  have one35 : (c35+k35)/10=1 := by omega
  have lower35 : 9≤c35 := by omega
  have exact33 : c33=12 := by omega
  have exact32 : c32=18 := by omega
  omega

/-- The actual phase30 prefix269 branch has exactly two possible fourth
coefficients, and both force the same actual phase31 inward carry. -/
theorem right228_phase30_prefix269_actual_fourth_cases
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30nine : coeff (R 30) 2=9) :
    exitCarry ((R 30).drop 3).reverse (tableFrame 30).highIn=1 ∧
    exitCarry ((R 31).drop 3).reverse (tableFrame 31).highIn=1 ∧
    coeff (R 31) 0=8 ∧ coeff (R 31) 1=16 ∧ coeff (R 32) 0=17 ∧
    ((coeff (R 30) 3=9 ∧
      exitCarry ((R 30).drop 4).reverse (tableFrame 30).highIn=1 ∧
      coeff (R 31) 2=9 ∧ coeff (R 32) 1=13 ∧ coeff (R 32) 2=0) ∨
     (coeff (R 30) 3=18 ∧ coeff (R 31) 2=8 ∧
      coeff (R 32) 1=12 ∧ coeff (R 32) 2=18)) := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by have hp := hw p; omega
  have zlen (p : Nat) (hp : p<228) (v : Nat) :
      4<([v,v]++R p).length := by
    have lengthp : 4≤(R p).length := hw ⟨p,hp⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let C := fun p : Nat => coeff (R p) 2
  let S := fun p : Nat => (R p).drop 3
  let K := fun p : Nat => exitCarry (S p).reverse (tableFrame p).highIn
  let d30 := coeff (R 30) 3
  let T30 := (R 30).drop 4
  let e30 := exitCarry T30.reverse (tableFrame 30).highIn
  have row3 (p : Nat) (hp : p<228) :
      R p=coeff (R p) 0::coeff (R p) 1::C p::S p :=
    split_three (R p) (hw3 ⟨p,hp⟩)
  have cbound (p : Nat) (hp : p<228) : C p≤18 :=
    (h p hp).1 (C p) (by rw [row3 p hp]; simp)
  have row30 := split_four (R 30) (hw (30 : Fin 228))
  rw [a30,b30,c30nine] at row30
  change R 30=2::6::9::d30::T30 at row30
  have dbound : d30≤18 := (h 30 (by decide)).1 d30 (by rw [row30]; simp)
  have e30bound : e30≤1 := actual_suffix_bound R h (30 : Fin 228) 4
  have rel30 : K 30=(d30+e30)/10 :=
    fourth_exit (R 30) (hw (30 : Fin 228)) (tableFrame 30).highIn
  have selection :=
    N76RightPhaseThirtySecondSelection.right228_phase30_prefix26_third_options
      R h hw3 a30 b30 (by omega) (by omega)
  have one30 : K 30=1 := selection.2 c30nine
  have lowerD : 9≤d30 := by omega
  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  have e30a := actual_high_value (tableFrame 30) [2,2] (9::d30::T30)
    ([4,4]++R 31) 2 6 0 2 4 2
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30
  rw [reverse_exit,reverse_exit] at e30a
  change 6+(2+(6+(9+(d30+e30)/10)/10)/10)%10=coeff (R 31) 0 at e30a
  rw [← rel30,one30] at e30a
  have a31 : coeff (R 31) 0=8 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using e30a.symm
  have e30b := actual_high_value (tableFrame 30) [2,2,2] (d30::T30)
    ([4,4]++R 31) 6 9 0 2 4 3
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30
  rw [reverse_exit] at e30b
  change 9+(6+(9+(d30+e30)/10)/10)%10=coeff (R 31) 1 at e30b
  rw [← rel30,one30] at e30b
  have b31 : coeff (R 31) 1=16 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using e30b.symm
  have e30c := actual_high_value (tableFrame 30) [2,2,2,6] T30
    ([4,4]++R 31) 9 d30 0 2 4 4
    (by rfl) (by rfl) (zlen 31 (by decide) 4) edge30
  change d30%10+(9+(d30+e30)/10)%10=C 31 at e30c
  rw [← rel30,one30] at e30c
  have c31eq : C 31=d30%10 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using e30c.symm
  have c31bound : C 31≤9 := by omega
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw3
  have liftA (p : Fin 228) : (capA 0 R ret p : Nat)=coeff (R p) 0 := rfl
  have liftB (p : Fin 228) : (capB 0 R ret p : Nat)=coeff (R p) 1 := by
    change (R p).tail.headD 0=coeff (R p) 1
    exact (coeff_one (R p)).symm
  obtain ⟨ta32,ta33,ta34,ta35,_ta36,_b32choices,twelve⟩ :=
    phase31_eight_sixteen_trace (capA 0 R ret) (capB 0 R ret) orbit
      (by simpa only [liftA] using a31) (by simpa only [liftB] using b31)
  have a32 : coeff (R 32) 0=17 := by simpa only [liftA] using ta32
  have a33 : coeff (R 33) 0=16 := by simpa only [liftA] using ta33
  have a34 : coeff (R 34) 0=14 := by simpa only [liftA] using ta34
  have a35 : coeff (R 35) 0=10 := by simpa only [liftA] using ta35
  have twelveB : coeff (R 32) 1=12 →
      coeff (R 33) 1=11 ∧ coeff (R 34) 1=4 ∧
      coeff (R 35) 1=9 ∧ coeff (R 36) 1=0 := by
    intro h12
    have hp : (capB 0 R ret (32 : Fin 228) : Nat)=12 := by
      simpa only [liftB] using h12
    simpa only [liftB] using twelve hp
  have k31 : K 31≤1 := actual_suffix_bound R h (31 : Fin 228) 3
  have k32 : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have k33 : K 33≤1 := actual_suffix_bound R h (33 : Fin 228) 3
  have k34 : K 34≤1 := actual_suffix_bound R h (34 : Fin 228) 3
  have k35 : K 35≤1 := actual_suffix_bound R h (35 : Fin 228) 3
  have row31 := row3 31 (by decide)
  rw [a31,b31] at row31
  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [row31] at edge31
  have e31 := actual_low_value (tableFrame 31) [4,4,8] (S 31)
    ([8,8]++R 32) 16 (C 31) 0 4 8 3
    (by rfl) (by rfl) (zlen 32 (by decide) 8) edge31
  change lowJointValue 16 (C 31) 0 (K 31)=(coeff (R 32) 1,C 32) at e31
  have first31 := congrArg Prod.fst e31
  change 6+(16+(C 31+K 31)/10)%10=coeff (R 32) 1 at first31
  have q31bound : (C 31+K 31)/10≤1 := by omega
  have b32eq : coeff (R 32) 1=12+(C 31+K 31)/10 := by omega
  have second31 := congrArg Prod.snd e31
  change (C 31+1)%10+(C 31+K 31)%10=C 32 at second31
  have h32 : C 32=(C 31+1)%10+(C 31+K 31)%10 := second31.symm
  have cases31 : K 31=1 ∧
      ((C 31=8 ∧ coeff (R 32) 1=12 ∧ C 32=18) ∨
       (C 31=9 ∧ coeff (R 32) 1=13 ∧ C 32=0)) := by
    by_cases b32 : coeff (R 32) 1=12
    · obtain ⟨b33,b34,b35,b36⟩ := twelveB b32
      have zero31 : (C 31+K 31)/10=0 := by omega
      have row32 := row3 32 (by decide)
      rw [a32,b32] at row32
      have edge32 := h 32 (by decide)
      change Accept (rightFrame (tableFrame 32) 0 8 16)
        ([8,8]++R 32) ([16,16]++R 33) at edge32
      rw [row32] at edge32
      have e32 := actual_high_value (tableFrame 32) [8,8,17] (S 32)
        ([16,16]++R 33) 12 (C 32) 0 8 16 4
        (by rfl) (by rfl) (zlen 33 (by decide) 16) edge32
      change (C 32+1)%10+(12+(C 32+K 32)/10)%10=C 33 at e32
      have q32bound : (C 32+K 32)/10≤1 := by
        have hc := cbound 32 (by decide)
        omega
      have h33 : C 33=(C 32+1)%10+2+(C 32+K 32)/10 := by omega
      have row33 := row3 33 (by decide)
      rw [a33,b33] at row33
      have edge33 := h 33 (by decide)
      change Accept (rightFrame (tableFrame 33) 1 7 14)
        ([16,16]++R 33) ([14,14]++R 34) at edge33
      rw [row33] at edge33
      have e33 := actual_low_value (tableFrame 33) [16,16,16] (S 33)
        ([14,14]++R 34) 11 (C 33) 1 7 14 3
        (by rfl) (by rfl) (zlen 34 (by decide) 14) edge33
      change lowJointValue 11 (C 33) 1 (K 33)=(coeff (R 34) 1,C 34) at e33
      have first33 := congrArg Prod.fst e33
      change 2+(11+(C 33+K 33)/10)%10=coeff (R 34) 1 at first33
      rw [b34] at first33
      have q33bound : (C 33+K 33)/10≤1 := by
        have hc := cbound 33 (by decide)
        omega
      have actualB34 : 3+(C 33+K 33)/10=4 := by omega
      have second33 := congrArg Prod.snd e33
      change (C 33+1)%10+(C 33+K 33)%10=C 34 at second33
      have h34 : C 34=(C 33+1)%10+(C 33+K 33)%10 := second33.symm
      have row34 := row3 34 (by decide)
      rw [a34,b34] at row34
      have edge34 := h 34 (by decide)
      change Accept (rightFrame (tableFrame 34) 1 5 10)
        ([14,14]++R 34) ([10,10]++R 35) at edge34
      rw [row34] at edge34
      have e34 := actual_high_value (tableFrame 34) [14,14,14] (S 34)
        ([10,10]++R 35) 4 (C 34) 1 5 10 4
        (by rfl) (by rfl) (zlen 35 (by decide) 10) edge34
      change C 34%10+(4+(C 34+K 34)/10)%10=C 35 at e34
      have q34bound : (C 34+K 34)/10≤1 := by
        have hc := cbound 34 (by decide)
        omega
      have h35 : C 35=C 34%10+4+(C 34+K 34)/10 := by omega
      have row35 := row3 35 (by decide)
      rw [a35,b35] at row35
      have edge35 := h 35 (by decide)
      change Accept (rightFrame (tableFrame 35) 1 1 2)
        ([10,10]++R 35) ([2,2]++R 36) at edge35
      rw [row35] at edge35
      have e35 := actual_low_value (tableFrame 35) [10,10,10] (S 35)
        ([2,2]++R 36) 9 (C 35) 1 1 2 3
        (by rfl) (by rfl) (zlen 36 (by decide) 2) edge35
      change lowJointValue 9 (C 35) 1 (K 35)=(coeff (R 36) 1,C 36) at e35
      have first35 := congrArg Prod.fst e35
      change (9+(C 35+K 35)/10)%10=coeff (R 36) 1 at first35
      rw [b36] at first35
      obtain ⟨exact31,one31⟩ := sixteen_twelve_scalar
        (C 31) (C 32) (C 33) (C 34) (C 35)
        (K 31) (K 32) (K 33) (K 34) (K 35)
        c31bound (cbound 32 (by decide)) k31 k32 k33 k34 k35
        zero31 h32 h33 actualB34 h34 h35 first35
      have exact32 : C 32=18 := by
        rw [exact31,one31] at h32
        simpa only [Nat.reduceAdd,Nat.reduceMod] using h32
      exact ⟨one31,Or.inl ⟨exact31,b32,exact32⟩⟩
    · have oneQuotient31 : (C 31+K 31)/10=1 := by omega
      have exact31 : C 31=9 := by omega
      have one31 : K 31=1 := by omega
      have exactB32 : coeff (R 32) 1=13 := by omega
      have exact32 : C 32=0 := by
        rw [exact31,one31] at h32
        simpa only [Nat.reduceAdd,Nat.reduceMod] using h32
      exact ⟨one31,Or.inr ⟨exact31,exactB32,exact32⟩⟩
  obtain ⟨one31,alternatives⟩ := cases31
  refine ⟨one30,one31,a31,b31,a32,?_⟩
  rcases alternatives with ⟨c31,b32,c32⟩|⟨c31,b32,c32⟩
  · have exactD : d30=18 := by omega
    exact Or.inr ⟨exactD,c31,b32,c32⟩
  · have exactD : d30=9 := by omega
    have exactE : e30=1 := by omega
    exact Or.inl ⟨exactD,exactE,c31,b32,c32⟩

end N76RightPhaseThirtyThirdNine
#print axioms N76RightPhaseThirtyThirdNine.right228_phase30_prefix269_actual_fourth_cases
