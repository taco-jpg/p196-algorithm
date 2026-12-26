import P196.UniformCapGluing.RightPhaseThirtyThirdNine

/-!
SOURCE ONLY, UNCOMPILED.
This separate continuation retains the original phase30 prefix[2,6,9]
and its actual fourth-eighteen alternative. It derives the next third
column and its correlated phase33/35 suffix exits through phase36.
All carries are exits of the original suffix at its original table inlet.
Independent phase widths at least4 suffice; no constant-width premise,
cap witness or entry of the original196 orbit is added.
Fourteen private support bodies are copied exactly from the existing
C9 source and receive zero new mathematical credit.
The result is a necessary restriction, not a complete cap exclusion.
-/
namespace N76RightPhaseThirtyNineEighteenToThirtySix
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

private theorem eighteen_third_strip
    (c33 c34 c35 c36 k32 k33 k34 k35 : Nat)
    (hk32 : k32≤1) (hk33 : k33≤1) (hk34 : k34≤1) (hk35 : k35≤1)
    (h32 : (18+1)%10+(12+(18+k32)/10)%10=c33)
    (h33 : (c33+1)%10+(c33+k33)%10=c34)
    (h34 : c34%10+(4+(c34+k34)/10)%10=c35)
    (h35b : (9+(c35+k35)/10)%10=0)
    (h35c : (c35+1)%10+(c35+k35)%10=c36) :
    c33=12 ∧ c34=5+k33 ∧ c35=9+k33 ∧ c36≤2 ∧
    ((k33=0 ∧ k35=1 ∧ c36=0) ∨ (k33=1 ∧ c36=1+k35)) := by
  have v33 : c33=12 := by
    clear h33 h34 h35b h35c
    omega
  have v34 : c34=5+k33 := by
    clear h34 h35b h35c
    omega
  have v35 : c35=9+k33 := by
    clear h35b h35c
    omega
  have cases33 : k33=0 ∨ k33=1 := by omega
  have tail : c36≤2 ∧
      ((k33=0 ∧ k35=1 ∧ c36=0) ∨ (k33=1 ∧ c36=1+k35)) := by
    rcases cases33 with zero|one
    · have carry35 : k35=1 := by
        clear h32 h33 h34 h35c
        omega
      have cell36 : c36=0 := by
        clear h32 h33 h34 h35b
        omega
      exact ⟨by omega,Or.inl ⟨zero,carry35,cell36⟩⟩
    · have cell36 : c36=1+k35 := by
        clear h32 h33 h34 h35b
        omega
      exact ⟨by omega,Or.inr ⟨one,cell36⟩⟩
  exact ⟨v33,v34,v35,tail.1,tail.2⟩

/-- The actual fourth-eighteen branch has an exact third-column strip
and can reach phase36 only through third coefficient0,1 or2. -/
theorem right228_phase30_prefix269_fourth18_to_phase36
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30nine : coeff (R 30) 2=9) (d30eighteen : coeff (R 30) 3=18) :
    coeff (R 33) 2=12 ∧
    coeff (R 34) 2=5+exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn ∧
    coeff (R 35) 2=9+exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn ∧
    coeff (R 36) 0=2 ∧ coeff (R 36) 1=0 ∧ coeff (R 36) 2≤2 ∧
    ((exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=0 ∧
      exitCarry ((R 35).drop 3).reverse (tableFrame 35).highIn=1 ∧
      coeff (R 36) 2=0) ∨
     (exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=1 ∧
      coeff (R 36) 2=1+exitCarry ((R 35).drop 3).reverse (tableFrame 35).highIn)) := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by
    have hp := hw p
    omega
  have zlen (p : Nat) (hp : p<228) (v : Nat) :
      4<([v,v]++R p).length := by
    have lengthp : 4≤(R p).length := hw ⟨p,hp⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let C := fun p : Nat => coeff (R p) 2
  let S := fun p : Nat => (R p).drop 3
  let K := fun p : Nat => exitCarry (S p).reverse (tableFrame p).highIn
  have row3 (p : Nat) (hp : p<228) :
      R p=coeff (R p) 0::coeff (R p) 1::C p::S p :=
    split_three (R p) (hw3 ⟨p,hp⟩)
  obtain ⟨_one30,_one31,a31,b31,a32,alternatives⟩ :=
    N76RightPhaseThirtyThirdNine.right228_phase30_prefix269_actual_fourth_cases
      R h hw a30 b30 c30nine
  have chosen : coeff (R 32) 1=12 ∧ C 32=18 := by
    rcases alternatives with ⟨bad,_e30,_c31,_b32,_c32⟩|⟨_d30,_c31,b32,c32⟩
    · omega
    · exact ⟨b32,c32⟩
  obtain ⟨b32,c32⟩ := chosen
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw3
  have liftA (p : Fin 228) : (capA 0 R ret p : Nat)=coeff (R p) 0 := rfl
  have liftB (p : Fin 228) : (capB 0 R ret p : Nat)=coeff (R p) 1 := by
    change (R p).tail.headD 0=coeff (R p) 1
    exact (coeff_one (R p)).symm
  obtain ⟨_ta32,ta33,ta34,ta35,ta36,_b32choices,twelve⟩ :=
    phase31_eight_sixteen_trace (capA 0 R ret) (capB 0 R ret) orbit
      (by simpa only [liftA] using a31) (by simpa only [liftB] using b31)
  have a33 : coeff (R 33) 0=16 := by simpa only [liftA] using ta33
  have a34 : coeff (R 34) 0=14 := by simpa only [liftA] using ta34
  have a35 : coeff (R 35) 0=10 := by simpa only [liftA] using ta35
  have a36 : coeff (R 36) 0=2 := by simpa only [liftA] using ta36
  have twelveRows : coeff (R 33) 1=11 ∧ coeff (R 34) 1=4 ∧
      coeff (R 35) 1=9 ∧ coeff (R 36) 1=0 := by
    have hp : (capB 0 R ret (32 : Fin 228) : Nat)=12 := by
      simpa only [liftB] using b32
    simpa only [liftB] using twelve hp
  obtain ⟨b33,b34,b35,b36⟩ := twelveRows
  have k32 : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have k33 : K 33≤1 := actual_suffix_bound R h (33 : Fin 228) 3
  have k34 : K 34≤1 := actual_suffix_bound R h (34 : Fin 228) 3
  have k35 : K 35≤1 := actual_suffix_bound R h (35 : Fin 228) 3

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
  rw [c32] at e32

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
  have third34 := congrArg Prod.snd e33
  change (C 33+1)%10+(C 33+K 33)%10=C 34 at third34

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
  have second36 := congrArg Prod.fst e35
  change (9+(C 35+K 35)/10)%10=coeff (R 36) 1 at second36
  rw [b36] at second36
  have third36 := congrArg Prod.snd e35
  change (C 35+1)%10+(C 35+K 35)%10=C 36 at third36

  obtain ⟨v33,v34,v35,upper36,tail⟩ := eighteen_third_strip
    (C 33) (C 34) (C 35) (C 36) (K 32) (K 33) (K 34) (K 35)
    k32 k33 k34 k35 e32 third34 e34 second36 third36
  exact ⟨v33,v34,v35,a36,b36,upper36,tail⟩

/- Exact existing moving45 collar proof; zero new mathematical credit. -/
private theorem moving45_head (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (h : LocalEdge false true 16 a b y z) : a=16 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have collar : (16+(a+(b+(e+k)/10)/10)/10)%10=7 := by
    by_cases hc : (16+(a+(b+(e+k)/10)/10)/10)%10=7
    · exact hc
    · simp [localStep,hc] at hs
  have first : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14 := by
    by_cases hf : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,collar,hf] at hs
  omega


private theorem phase38_four_one_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a38 : (A (38 : Fin 228) : Nat)=4)
    (b38 : (B (38 : Fin 228) : Nat)=1) : False := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 := Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have e38 := h (38 : Fin 228)
  change LocalEdge true false 8 (A 38) (B 38) (A 39) (B 39) at e38
  rw [a38,b38] at e38
  obtain ⟨k38,hk38,h38a,h38b⟩ := high_arithmetic 8 4 1 _ _ e38
  have q38 : (1+k38)/10=0 := by omega
  rw [q38] at h38a h38b
  have a39 : (A 39 : Nat)=12 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h38a
  have b39 : (B 39 : Nat)=5 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h38b

  have e39 := h (39 : Fin 228)
  change LocalEdge false false 16 (A 39) (B 39) (A 40) (B 40) at e39
  rw [a39,b39] at e39
  obtain ⟨k39,hk39,h39a,h39b⟩ := low_arithmetic 16 12 5 _ _ e39
  have q39 : (5+k39)/10=0 := by omega
  rw [q39] at h39a
  have a40 : (A 40 : Nat)=5 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h39a
  change (B 40 : Nat)=6+(5+k39)%10 at h39b
  have b40 : 11≤(B 40 : Nat) ∧ (B 40 : Nat)≤12 := by omega

  have e40 := h (40 : Fin 228)
  change LocalEdge true false 14 (A 40) (B 40) (A 41) (B 41) at e40
  rw [a40] at e40
  obtain ⟨k40,hk40,h40a,h40b⟩ := high_arithmetic 14 5 _ _ _ e40
  have q40 : ((B 40 : Nat)+k40)/10=1 := by omega
  rw [q40] at h40a h40b
  have a41 : (A 41 : Nat)=10 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h40a
  change (B 41 : Nat)=(B 40 : Nat)%10+6 at h40b
  have b41 : 7≤(B 41 : Nat) ∧ (B 41 : Nat)≤8 := by omega

  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41] at e41
  obtain ⟨k41,hk41,h41a,_h41b⟩ := low_arithmetic 10 10 _ _ _ e41
  clear _h41b
  have q41 : ((B 41 : Nat)+k41)/10=0 := by omega
  rw [q41] at h41a
  have a42 : (A 42 : Nat)=1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h41a

  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  rw [a42] at e42
  obtain ⟨k42,hk42,h42a,_h42b⟩ := high_arithmetic 2 1 _ _ _ e42
  clear _h42b
  have q42 : ((B 42 : Nat)+k42)/10≤1 := by have hb := boundB 42; omega
  have middle42 : (1+((B 42 : Nat)+k42)/10)/10=0 := by omega
  rw [middle42] at h42a
  have a43 : (A 43 : Nat)=3 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h42a

  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  rw [a43] at e43
  obtain ⟨k43,hk43,h43a,_h43b⟩ := low_arithmetic 4 3 _ _ _ e43
  clear _h43b
  have q43 : ((B 43 : Nat)+k43)/10≤1 := by have hb := boundB 43; omega
  change (A 44 : Nat)=3+(3+((B 43 : Nat)+k43)/10)%10 at h43a
  have a44 : 6≤(A 44 : Nat) ∧ (A 44 : Nat)≤7 := by omega

  have e44 := h (44 : Fin 228)
  change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at e44
  obtain ⟨k44,hk44,h44a,_h44b⟩ := high_arithmetic 8 _ _ _ _ e44
  clear _h44b
  have q44 : ((B 44 : Nat)+k44)/10≤1 := by have hb := boundB 44; omega
  have middle44 : ((A 44 : Nat)+((B 44 : Nat)+k44)/10)/10=0 := by omega
  rw [middle44] at h44a
  change (A 45 : Nat)=(A 44 : Nat)%10+8 at h44a
  have a45 : (A 45 : Nat)≤15 := by omega
  have e45 := h (45 : Fin 228)
  change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at e45
  have required := moving45_head _ _ _ _ (boundA 45) (boundB 45) e45
  omega

/-- The original actual phase36 prefix [2,0,0] forces the phase37
drop-three reverse exit to be zero. -/
theorem right228_phase36_prefix200_exit37_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=0)
    (c36 : coeff (R 36) 2=0) :
    exitCarry ((R 37).drop 3).reverse (tableFrame 37).highIn=0 := by
  let T36 := (R 36).drop 3
  let k36 := exitCarry T36.reverse (tableFrame 36).highIn
  let T37 := (R 37).drop 3
  let k37 := exitCarry T37.reverse (tableFrame 37).highIn
  have hk36 : k36≤1 := actual_suffix_bound R h (36 : Fin 228) 3
  have hk37 : k37≤1 := actual_suffix_bound R h (37 : Fin 228) 3
  by_cases zero37 : k37=0
  · exact zero37
  have one37 : k37=1 := by omega
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first36 : (capA 0 R ret (36 : Fin 228) : Nat)=2 := by
    change (R 36).headD 0=2
    simpa only [coeff_zero] using a36
  have second36 : (capB 0 R ret (36 : Fin 228) : Nat)=0 := by
    change (R 36).tail.headD 0=0
    simpa only [coeff_one] using b36
  have local36 := orbit (36 : Fin 228)
  change LocalEdge true false 2 (capA 0 R ret 36) (capB 0 R ret 36)
    (capA 0 R ret 37) (capB 0 R ret 37) at local36
  rw [first36,second36] at local36
  obtain ⟨j36,hj36,h37a,h37b⟩ := high_arithmetic 2 2 0 _ _ local36
  have quotient36 : (0+j36)/10=0 := by omega
  rw [quotient36] at h37a h37b
  have a37 : coeff (R 37) 0=4 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      using h37a
  have b37 : coeff (R 37) 1=2 := by
    simpa only [coeff_one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      using h37b

  have row36 := split_three (R 36) (hw (36 : Fin 228))
  rw [a36,b36,c36] at row36
  change R 36=2::0::0::T36 at row36
  have edge36 := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge36
  rw [row36] at edge36
  have length37 : 3≤(R (37 : Nat)).length := hw (37 : Fin 228)
  have long37 : 4<([4,4]++R (37 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third37 := actual_high_value (tableFrame 36) [2,2,2] T36
    ([4,4]++R 37) 0 0 0 2 4 4 (by rfl) (by rfl) long37 edge36
  change 0%10+(0+(0+k36)/10)%10=coeff (R 37) 2 at third37
  have carry36 : (0+k36)/10=0 := by omega
  rw [carry36] at third37
  have c37 : coeff (R 37) 2=0 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using third37.symm

  have row37 := split_three (R 37) length37
  rw [a37,b37,c37] at row37
  change R 37=4::2::0::T37 at row37
  have edge37 := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37
  rw [row37] at edge37
  have length38 : 3≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have long38 : 2+1<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair38 := actual_low_value (tableFrame 37) [4,4,4] T37
    ([8,8]++R 38) 2 0 0 4 8 2 (by rfl) (by rfl) long38 edge37
  change lowJointValue 2 0 0 k37=(coeff (R 38) 0,coeff (R 38) 1) at pair38
  rw [one37] at pair38
  have first38 := congrArg Prod.fst pair38
  have second38 := congrArg Prod.snd pair38
  change 2+(2+(0+1)/10)%10=coeff (R 38) 0 at first38
  change 0%10+(0+1)%10=coeff (R 38) 1 at second38
  have a38 : coeff (R 38) 0=4 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first38.symm
  have b38 : coeff (R 38) 1=1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using second38.symm
  have first38' : (capA 0 R ret (38 : Fin 228) : Nat)=4 := by
    change (R 38).headD 0=4
    simpa only [coeff_zero] using a38
  have second38' : (capB 0 R ret (38 : Fin 228) : Nat)=1 := by
    change (R 38).tail.headD 0=1
    simpa only [coeff_one] using b38
  exact False.elim
    (phase38_four_one_impossible (capA 0 R ret) (capB 0 R ret)
      orbit first38' second38')

/-- The fourth-eighteen alternative with actual K33=0 requires
actual K35=1 and actual K37=0 on the same original rows. -/
theorem right228_phase30_prefix26918_zero33_carries35_37
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30nine : coeff (R 30) 2=9) (d30eighteen : coeff (R 30) 3=18)
    (zero33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=0) :
    exitCarry ((R 35).drop 3).reverse (tableFrame 35).highIn=1 ∧
    exitCarry ((R 37).drop 3).reverse (tableFrame 37).highIn=0 := by
  obtain ⟨_c33,_c34,_c35,a36,b36,_upper36,cases36⟩ :=
    right228_phase30_prefix269_fourth18_to_phase36
      R h hw a30 b30 c30nine d30eighteen
  clear _c33 _c34 _c35 _upper36
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide) (hw p)
  rcases cases36 with ⟨_zero33,one35,c36⟩ | ⟨one33,_c36⟩
  · exact ⟨one35,right228_phase36_prefix200_exit37_zero R h hw3 a36 b36 c36⟩
  · omega

/-! Additive source-only late C9 routing. Existing parent declarations
remain byte-identical. Reused phase40/41 proof tails receive zero new
research credit. All new endpoints remain uncompiled and unselected. -/

private theorem moving45_next_head_range
    (b y z : Nat) (blo : 14≤b) (bhi : b≤15)
    (h : LocalEdge false true 16 16 b y z) : 9≤y ∧ y≤12 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10=1 := by omega
  have pair :
      (b+1)%10+(b+(e+k)/10)%10=y ∧
      (e+(b+1)/10)%10+(e+k)%10=z := by
    simpa [localStep,middle] using hs
  omega

private theorem phase46_middle_head_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a46range : 9≤(A (46 : Fin 228) : Nat) ∧ (A 46 : Nat)≤12) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e46 := h (46 : Fin 228)
  change LocalEdge true false 14 (A 46) (B 46) (A 47) (B 47) at e46
  obtain ⟨k46,hk46,first46,_second46⟩ := high_arithmetic 14 _ _ _ _ e46
  have q46 : ((B 46 : Nat)+k46)/10≤1 := by
    have hb := boundB 46
    omega
  have middle46 : ((A 46 : Nat)+((B 46 : Nat)+k46)/10)/10≤1 := by omega
  have upper47 : (A 47 : Nat)≤8 := by
    simp only [Nat.reduceDiv] at first46
    have middle_cases :
        ((A 46 : Nat)+((B 46 : Nat)+k46)/10)/10=0 ∨
        ((A 46 : Nat)+((B 46 : Nat)+k46)/10)/10=1 := by omega
    rcases middle_cases with hm | hm
    · simp only [hm,Nat.reduceAdd,Nat.reduceMod] at first46
      omega
    · simp only [hm,Nat.reduceAdd,Nat.reduceMod] at first46
      omega
  clear e46 first46 _second46

  have e47 := h (47 : Fin 228)
  change LocalEdge false false 10 (A 47) (B 47) (A 48) (B 48) at e47
  obtain ⟨k47,hk47,_first47,_second47,collar47⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e47
  clear _first47 _second47
  have q47 : ((B 47 : Nat)+k47)/10≤1 := by
    have hb := boundB 47
    omega
  have outer47 : ((A 47 : Nat)+((B 47 : Nat)+k47)/10)/10=0 := by omega
  change (10+((A 47 : Nat)+((B 47 : Nat)+k47)/10)/10)%10=1 at collar47
  simp only [outer47,Nat.reduceAdd,Nat.reduceMod] at collar47
  omega

private theorem phase41_ten_small_second_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a41 : (A (41 : Fin 228) : Nat)=10)
    (b41 : (B (41 : Fin 228) : Nat)≤8) : False := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 := Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41] at e41
  obtain ⟨k41,hk41,h41a,_h41b⟩ := low_arithmetic 10 10 _ _ _ e41
  clear _h41b
  have q41 : ((B 41 : Nat)+k41)/10=0 := by omega
  rw [q41] at h41a
  have a42 : (A 42 : Nat)=1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h41a

  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  rw [a42] at e42
  obtain ⟨k42,hk42,h42a,_h42b⟩ := high_arithmetic 2 1 _ _ _ e42
  clear _h42b
  have q42 : ((B 42 : Nat)+k42)/10≤1 := by have hb := boundB 42; omega
  have middle42 : (1+((B 42 : Nat)+k42)/10)/10=0 := by omega
  rw [middle42] at h42a
  have a43 : (A 43 : Nat)=3 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h42a

  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  rw [a43] at e43
  obtain ⟨k43,hk43,h43a,_h43b⟩ := low_arithmetic 4 3 _ _ _ e43
  clear _h43b
  have q43 : ((B 43 : Nat)+k43)/10≤1 := by have hb := boundB 43; omega
  change (A 44 : Nat)=3+(3+((B 43 : Nat)+k43)/10)%10 at h43a
  have a44 : 6≤(A 44 : Nat) ∧ (A 44 : Nat)≤7 := by omega

  have e44 := h (44 : Fin 228)
  change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at e44
  obtain ⟨k44,hk44,h44a,_h44b⟩ := high_arithmetic 8 _ _ _ _ e44
  clear _h44b
  have q44 : ((B 44 : Nat)+k44)/10≤1 := by have hb := boundB 44; omega
  have middle44 : ((A 44 : Nat)+((B 44 : Nat)+k44)/10)/10=0 := by omega
  rw [middle44] at h44a
  change (A 45 : Nat)=(A 44 : Nat)%10+8 at h44a
  have a45 : (A 45 : Nat)≤15 := by omega
  have e45 := h (45 : Fin 228)
  change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at e45
  have required := moving45_head _ _ _ _ (boundA 45) (boundB 45) e45
  omega

private theorem phase41_ten_fourteen_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a41 : (A (41 : Fin 228) : Nat)=10)
    (b41 : (B (41 : Fin 228) : Nat)=14) : False := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 := Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41,b41] at e41
  obtain ⟨k41,hk41,first41,second41,_collar41⟩ :=
    low_arithmetic_with_collar 10 10 14 _ _ e41
  have q41 : (14+k41)/10=1 := by omega
  simp only [q41,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first41 second41
  have a42 : (A 42 : Nat)=2 := by omega
  have b42 : (B 42 : Nat)=9 ∨ (B 42 : Nat)=10 := by omega
  clear e41 first41 second41 _collar41

  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  rw [a42] at e42
  obtain ⟨k42,hk42,first42,second42⟩ := high_arithmetic 2 2 _ _ _ e42
  have q42 : ((B 42 : Nat)+k42)/10≤1 := by omega
  have middle42 : (2+((B 42 : Nat)+k42)/10)/10=0 := by omega
  simp only [middle42,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first42 second42
  have a43 : (A 43 : Nat)=4 := by omega
  have b43 : (B 43 : Nat)=3 ∨ (B 43 : Nat)=11 ∨ (B 43 : Nat)=12 := by
    rcases b42 with nine|ten <;> omega
  clear e42 first42 second42

  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  rw [a43] at e43
  obtain ⟨k43,hk43,first43,second43,_collar43⟩ :=
    low_arithmetic_with_collar 4 4 _ _ _ e43
  have q43bound : ((B 43 : Nat)+k43)/10≤1 := by
    have hb := boundB 43
    omega
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first43 second43
  have a44options : (A 44 : Nat)=8 ∨ (A 44 : Nat)=9 := by omega
  clear e43 _collar43

  have e45 := h (45 : Fin 228)
  change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at e45
  have a45 : (A 45 : Nat)=16 :=
    moving45_head _ _ _ _ (boundA 45) (boundB 45) e45

  have e44 := h (44 : Fin 228)
  change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at e44
  obtain ⟨k44,hk44,first44,second44⟩ := high_arithmetic 8 _ _ _ _ e44
  have q44bound : ((B 44 : Nat)+k44)/10≤1 := by
    have hb := boundB 44
    omega
  have a44 : (A 44 : Nat)=8 := by
    rcases a44options with eight|nine
    · exact eight
    · rw [nine,a45] at first44
      have middle : (9+((B 44 : Nat)+k44)/10)/10≤1 := by omega
      simp only [Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] at first44
      omega
  have q43 : ((B 43 : Nat)+k43)/10=0 := by omega
  have b43three : (B 43 : Nat)=3 := by
    rcases b43 with three|eleven|twelve <;> omega
  rw [b43three] at second43
  have b44range : 6≤(B 44 : Nat) ∧ (B 44 : Nat)≤7 := by omega
  rw [a44] at second44
  have q44 : ((B 44 : Nat)+k44)/10=0 := by omega
  simp only [q44,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at second44
  have b45range : 14≤(B 45 : Nat) ∧ (B 45 : Nat)≤15 := by omega
  rw [a45] at e45
  have a46range : 9≤(A 46 : Nat) ∧ (A 46 : Nat)≤12 :=
    moving45_next_head_range _ _ _ b45range.1 b45range.2 e45
  clear e44 e45 first44 second44 first43 second43

  exact phase46_middle_head_impossible A B h a46range

private theorem phase38_four_zero_late_pair
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a38 : (A (38 : Fin 228) : Nat)=4)
    (b38 : (B (38 : Fin 228) : Nat)=0) :
    (A 40 : Nat)=5 ∧ (B 40 : Nat)=9 ∧
    (A 41 : Nat)=10 ∧ (B 41 : Nat)=15 := by
  have e38 := h (38 : Fin 228)
  change LocalEdge true false 8 (A 38) (B 38) (A 39) (B 39) at e38
  rw [a38,b38] at e38
  obtain ⟨k38,hk38,first38,second38⟩ := high_arithmetic 8 4 0 _ _ e38
  have q38 : (0+k38)/10=0 := by omega
  simp only [q38,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first38 second38
  have a39 : (A 39 : Nat)=12 := by omega
  have b39 : (B 39 : Nat)=4 := by omega
  clear e38 first38 second38

  have e39 := h (39 : Fin 228)
  change LocalEdge false false 16 (A 39) (B 39) (A 40) (B 40) at e39
  rw [a39,b39] at e39
  obtain ⟨k39,hk39,first39,second39⟩ := low_arithmetic 16 12 4 _ _ e39
  have q39 : (4+k39)/10=0 := by omega
  simp only [q39,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first39 second39
  have a40 : (A 40 : Nat)=5 := by omega
  have options40 : (B 40 : Nat)=9 ∨ (B 40 : Nat)=10 := by omega
  clear e39 first39 second39

  have e40 := h (40 : Fin 228)
  change LocalEdge true false 14 (A 40) (B 40) (A 41) (B 41) at e40
  rw [a40] at e40
  obtain ⟨k40,hk40,first40,second40⟩ := high_arithmetic 14 5 _ _ _ e40
  have bound40 : 9≤(B 40 : Nat) ∧ (B 40 : Nat)≤10 := by
    rcases options40 with nine|ten <;> omega
  have q40bound : ((B 40 : Nat)+k40)/10≤1 := by omega
  have middle40 : (5+((B 40 : Nat)+k40)/10)/10=0 := by omega
  rw [middle40] at first40
  have a41 : (A 41 : Nat)=10 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first40
  change (B 41 : Nat)=(B 40 : Nat)%10+
    (5+((B 40 : Nat)+k40)/10)%10 at second40
  have options41 : (B 41 : Nat)=6 ∨ (B 41 : Nat)=14 ∨ (B 41 : Nat)=15 := by
    rcases options40 with nine|ten <;> omega
  have b41 : (B 41 : Nat)=15 := by
    rcases options41 with six|fourteen|fifteen
    · exact False.elim
        (phase41_ten_small_second_impossible A B h a41 (by omega))
    · exact False.elim (phase41_ten_fourteen_impossible A B h a41 fourteen)
    · exact fifteen
  have b40 : (B 40 : Nat)=9 := by
    rcases options40 with nine|ten
    · exact nine
    · have q40 : ((B 40 : Nat)+k40)/10=1 := by omega
      omega
  exact ⟨a40,b40,a41,b41⟩


/-- Original phase38 first pair [4,0] has a unique surviving
phase40--41 first-pair route. No independent carry ports are added. -/
theorem right228_phase38_prefix40_phase41_pair1015
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a38 : coeff (R 38) 0=4) (b38 : coeff (R 38) 1=0) :
    coeff (R 40) 0=5 ∧ coeff (R 40) 1=9 ∧
    coeff (R 41) 0=10 ∧ coeff (R 41) 1=15 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first38 : (capA 0 R ret (38 : Fin 228) : Nat)=4 := by
    change (R 38).headD 0=4
    simpa only [coeff_zero] using a38
  have second38 : (capB 0 R ret (38 : Fin 228) : Nat)=0 := by
    change (R 38).tail.headD 0=0
    simpa only [coeff_one] using b38
  obtain ⟨first40,second40,first41,second41⟩ :=
    phase38_four_zero_late_pair (capA 0 R ret) (capB 0 R ret) orbit first38 second38
  have a40 : coeff (R 40) 0=5 := by
    change (R 40).headD 0=5 at first40
    simpa only [coeff_zero] using first40
  have b40 : coeff (R 40) 1=9 := by
    change (R 40).tail.headD 0=9 at second40
    simpa only [coeff_one] using second40
  have a41 : coeff (R 41) 0=10 := by
    change (R 41).headD 0=10 at first41
    simpa only [coeff_zero] using first41
  have b41 : coeff (R 41) 1=15 := by
    change (R 41).tail.headD 0=15 at second41
    simpa only [coeff_one] using second41
  exact ⟨a40,b40,a41,b41⟩


/-- The existing actual phase37 zero-exit result routes the original
phase36 prefix [2,0,0] into the surviving phase41 pair [10,15]. -/
theorem right228_phase36_prefix200_phase41_pair1015
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=0)
    (c36 : coeff (R 36) 2=0) :
    coeff (R 40) 0=5 ∧ coeff (R 40) 1=9 ∧
    coeff (R 41) 0=10 ∧ coeff (R 41) 1=15 := by
  let T36 := (R 36).drop 3
  let k36 := exitCarry T36.reverse (tableFrame 36).highIn
  let T37 := (R 37).drop 3
  let k37 := exitCarry T37.reverse (tableFrame 37).highIn
  have hk36 : k36≤1 := actual_suffix_bound R h (36 : Fin 228) 3
  have hk37 : k37≤1 := actual_suffix_bound R h (37 : Fin 228) 3
  have zero37 : k37=0 :=
    right228_phase36_prefix200_exit37_zero R h hw a36 b36 c36
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first36 : (capA 0 R ret (36 : Fin 228) : Nat)=2 := by
    change (R 36).headD 0=2
    simpa only [coeff_zero] using a36
  have second36 : (capB 0 R ret (36 : Fin 228) : Nat)=0 := by
    change (R 36).tail.headD 0=0
    simpa only [coeff_one] using b36
  have local36 := orbit (36 : Fin 228)
  change LocalEdge true false 2 (capA 0 R ret 36) (capB 0 R ret 36)
    (capA 0 R ret 37) (capB 0 R ret 37) at local36
  rw [first36,second36] at local36
  obtain ⟨j36,hj36,h37a,h37b⟩ := high_arithmetic 2 2 0 _ _ local36
  have quotient36 : (0+j36)/10=0 := by omega
  rw [quotient36] at h37a h37b
  have a37 : coeff (R 37) 0=4 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      using h37a
  have b37 : coeff (R 37) 1=2 := by
    simpa only [coeff_one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      using h37b

  have row36 := split_three (R 36) (hw (36 : Fin 228))
  rw [a36,b36,c36] at row36
  change R 36=2::0::0::T36 at row36
  have edge36 := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge36
  rw [row36] at edge36
  have length37 : 3≤(R (37 : Nat)).length := hw (37 : Fin 228)
  have long37 : 4<([4,4]++R (37 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third37 := actual_high_value (tableFrame 36) [2,2,2] T36
    ([4,4]++R 37) 0 0 0 2 4 4 (by rfl) (by rfl) long37 edge36
  change 0%10+(0+(0+k36)/10)%10=coeff (R 37) 2 at third37
  have carry36 : (0+k36)/10=0 := by omega
  rw [carry36] at third37
  have c37 : coeff (R 37) 2=0 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using third37.symm

  have row37 := split_three (R 37) length37
  rw [a37,b37,c37] at row37
  change R 37=4::2::0::T37 at row37
  have edge37 := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37
  rw [row37] at edge37
  have length38 : 3≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have long38 : 2+1<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair38 := actual_low_value (tableFrame 37) [4,4,4] T37
    ([8,8]++R 38) 2 0 0 4 8 2 (by rfl) (by rfl) long38 edge37
  change lowJointValue 2 0 0 k37=(coeff (R 38) 0,coeff (R 38) 1) at pair38
  rw [zero37] at pair38
  have first38 := congrArg Prod.fst pair38
  have second38 := congrArg Prod.snd pair38
  change 2+(2+(0+0)/10)%10=coeff (R 38) 0 at first38
  change 0%10+(0+0)%10=coeff (R 38) 1 at second38
  have a38 : coeff (R 38) 0=4 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first38.symm
  have b38 : coeff (R 38) 1=0 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using second38.symm
  exact right228_phase38_prefix40_phase41_pair1015 R h hw a38 b38


/-- Original C9 fourth-eighteen, actual zero33 alternative.
The result retains the original rows and has no phase23 premise. -/
theorem right228_phase30_prefix26918_zero33_phase41_pair1015
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30nine : coeff (R 30) 2=9) (d30eighteen : coeff (R 30) 3=18)
    (zero33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=0) :
    coeff (R 40) 0=5 ∧ coeff (R 40) 1=9 ∧
    coeff (R 41) 0=10 ∧ coeff (R 41) 1=15 := by
  obtain ⟨_c33,_c34,_c35,a36,b36,_upper36,cases36⟩ :=
    right228_phase30_prefix269_fourth18_to_phase36
      R h hw a30 b30 c30nine d30eighteen
  clear _c33 _c34 _c35 _upper36
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide) (hw p)
  rcases cases36 with ⟨_zero33,_one35,c36⟩ | ⟨one33,_c36⟩
  · exact right228_phase36_prefix200_phase41_pair1015 R h hw3 a36 b36 c36
  · omega



/-- The original high46 edge sends a head at most two below the
stationary47 collar threshold. This adds only the small-head case. -/
private theorem phase46_small_head_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a46small : (A (46 : Fin 228) : Nat)≤2) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e46 := h (46 : Fin 228)
  change LocalEdge true false 14 (A 46) (B 46) (A 47) (B 47) at e46
  obtain ⟨k46,hk46,first46,_second46⟩ := high_arithmetic 14 _ _ _ _ e46
  have q46 : ((B 46 : Nat)+k46)/10≤1 := by
    have hb := boundB 46
    omega
  have middle46 : ((A 46 : Nat)+((B 46 : Nat)+k46)/10)/10=0 := by omega
  have upper47 : (A 47 : Nat)≤7 := by
    simp only [Nat.reduceDiv,middle46,Nat.reduceAdd,Nat.reduceMod] at first46
    omega
  have e47 := h (47 : Fin 228)
  change LocalEdge false false 10 (A 47) (B 47) (A 48) (B 48) at e47
  obtain ⟨k47,hk47,_first47,_second47,collar47⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e47
  have q47 : ((B 47 : Nat)+k47)/10≤1 := by
    have hb := boundB 47
    omega
  have outer47 : ((A 47 : Nat)+((B 47 : Nat)+k47)/10)/10=0 := by omega
  change (10+((A 47 : Nat)+((B 47 : Nat)+k47)/10)/10)%10=1 at collar47
  simp only [outer47,Nat.reduceAdd,Nat.reduceMod] at collar47
  omega

/-- The true moving45 collar excludes its small quotient before the
second output is used. Both surviving small-second cases give head<=2. -/
private theorem moving45_small_second_head
    (b y z : Nat) (bchoices : b=9 ∨ b=10)
    (h : LocalEdge false true 16 16 b y z) : y≤2 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middleBound : (b+(e+k)/10)/10≤1 := by
    rcases bchoices with nine | ten <;> omega
  have middle : (b+(e+k)/10)/10=1 := by
    apply Classical.byContradiction
    intro hn
    have zero : (b+(e+k)/10)/10=0 := by omega
    simp [localStep,zero] at hs
  have pair :
      (b+1)%10+(b+(e+k)/10)%10=y ∧
      (e+(b+1)/10)%10+(e+k)%10=z := by
    simpa [localStep,middle] using hs
  rcases bchoices with nine | ten <;> omega


/-- Necessary original-clock continuation of the surviving pair[10,15].
The alternative second cell12 at phase42 violates the real45--47 collars. -/
theorem prefix_orbit_phase41_pair1015_next_pairs
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a41 : (A (41 : Fin 228) : Nat)=10)
    (b41 : (B (41 : Fin 228) : Nat)=15) :
    (A (42 : Fin 228) : Nat)=2 ∧ (B (42 : Fin 228) : Nat)=11 ∧
    (A (43 : Fin 228) : Nat)=4 ∧ (B (43 : Fin 228) : Nat)=4 := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 :=
    Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e41 := h (41 : Fin 228)
  change LocalEdge false false 10 (A 41) (B 41) (A 42) (B 42) at e41
  rw [a41,b41] at e41
  obtain ⟨k41,hk41,first41,second41,_collar41⟩ :=
    low_arithmetic_with_collar 10 10 15 _ _ e41
  have q41 : (15+k41)/10=1 := by omega
  simp only [q41,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first41 second41
  have a42 : (A 42 : Nat)=2 := by omega
  have b42options : (B 42 : Nat)=11 ∨ (B 42 : Nat)=12 := by omega
  have e42 := h (42 : Fin 228)
  change LocalEdge true false 2 (A 42) (B 42) (A 43) (B 43) at e42
  rw [a42] at e42
  obtain ⟨k42,hk42,first42,second42⟩ := high_arithmetic 2 2 _ _ _ e42
  have q42 : ((B 42 : Nat)+k42)/10=1 := by
    rcases b42options with eleven | twelve <;> omega
  simp only [q42,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first42 second42
  have a43 : (A 43 : Nat)=4 := by omega
  have relation43 : (B 43 : Nat)+7=(B 42 : Nat) := by
    rcases b42options with eleven | twelve <;> omega
  have b43options : (B 43 : Nat)=4 ∨ (B 43 : Nat)=5 := by omega
  have b43bound : 4≤(B 43 : Nat) ∧ (B 43 : Nat)≤5 := by omega
  have e43 := h (43 : Fin 228)
  change LocalEdge false false 4 (A 43) (B 43) (A 44) (B 44) at e43
  rw [a43] at e43
  obtain ⟨k43,hk43,first43,second43,_collar43⟩ :=
    low_arithmetic_with_collar 4 4 _ _ _ e43
  have q43 : ((B 43 : Nat)+k43)/10=0 := by omega
  simp only [q43,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
    at first43 second43
  have a44 : (A 44 : Nat)=8 := by omega
  have b44relation : (B 44 : Nat)=2*(B 43 : Nat)+k43 := by omega
  have b43four : (B 43 : Nat)=4 := by
    rcases b43options with four | five
    · exact four
    · exfalso
      have b44options : (B 44 : Nat)=10 ∨ (B 44 : Nat)=11 := by omega
      have e44 := h (44 : Fin 228)
      change LocalEdge true false 8 (A 44) (B 44) (A 45) (B 45) at e44
      rw [a44] at e44
      obtain ⟨k44,hk44,_first44,second44⟩ := high_arithmetic 8 8 _ _ _ e44
      have q44 : ((B 44 : Nat)+k44)/10=1 := by
        rcases b44options with ten | eleven <;> omega
      simp only [q44,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
        at second44
      have b45options : (B 45 : Nat)=9 ∨ (B 45 : Nat)=10 := by omega
      have e45 := h (45 : Fin 228)
      change LocalEdge false true 16 (A 45) (B 45) (A 46) (B 46) at e45
      have a45 : (A 45 : Nat)=16 :=
        moving45_head _ _ _ _ (boundA 45) (boundB 45) e45
      rw [a45] at e45
      have small46 : (A 46 : Nat)≤2 :=
        moving45_small_second_head _ _ _ b45options e45
      exact phase46_small_head_impossible A B h small46
  have b42 : (B 42 : Nat)=11 := by omega
  exact ⟨a42,b42,a43,b43four⟩


/-- The new local obstruction is applied to one actual returning cap.
Its phase41 drop-two exit is zero; the drop-three exit is not set to zero. -/
theorem right228_phase41_pair1015_exit41_two_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a41 : coeff (R 41) 0=10) (b41 : coeff (R 41) 1=15) :
    coeff (R 42) 0=2 ∧ coeff (R 42) 1=11 ∧
    coeff (R 43) 0=4 ∧ coeff (R 43) 1=4 ∧
    exitCarry ((R 41).drop 2).reverse (tableFrame 41).highIn=0 ∧
    coeff (R 41) 2+
      exitCarry ((R 41).drop 3).reverse (tableFrame 41).highIn≤9 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first41 : (capA 0 R ret (41 : Fin 228) : Nat)=10 := by
    change (R 41).headD 0=10
    simpa only [coeff_zero] using a41
  have second41 : (capB 0 R ret (41 : Fin 228) : Nat)=15 := by
    change (R 41).tail.headD 0=15
    simpa only [coeff_one] using b41
  obtain ⟨pa42,pb42,pa43,pb43⟩ :=
    prefix_orbit_phase41_pair1015_next_pairs
      (capA 0 R ret) (capB 0 R ret) orbit first41 second41
  have a42 : coeff (R 42) 0=2 := by
    change (R 42).headD 0=2 at pa42
    simpa only [coeff_zero] using pa42
  have b42 : coeff (R 42) 1=11 := by
    change (R 42).tail.headD 0=11 at pb42
    simpa only [coeff_one] using pb42
  have a43 : coeff (R 43) 0=4 := by
    change (R 43).headD 0=4 at pa43
    simpa only [coeff_zero] using pa43
  have b43 : coeff (R 43) 1=4 := by
    change (R 43).tail.headD 0=4 at pb43
    simpa only [coeff_one] using pb43
  let c41 : Nat := coeff (R 41) 2
  let T41 : List Nat := (R 41).drop 3
  let J41 : Nat := exitCarry (c41::T41).reverse (tableFrame 41).highIn
  have row41 := split_three (R 41) (hw (41 : Fin 228))
  rw [a41,b41] at row41
  change R 41=10::15::c41::T41 at row41
  have boundJ41 : J41≤1 := by
    have bound := actual_suffix_bound R h (41 : Fin 228) 2
    rw [row41] at bound
    exact bound
  have edge41 := h 41 (by decide)
  change Accept (rightFrame (tableFrame 41) 1 1 2)
    ([10,10]++R 41) ([2,2]++R 42) at edge41
  rw [row41] at edge41
  have long42 : 2+1<([2,2]++R (42 : Nat)).length := by
    have length42 : 3≤(R (42 : Nat)).length := hw (42 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have physical41 := actual_low_value (tableFrame 41) [10,10]
    (c41::T41) ([2,2]++R 42) 10 15 1 1 2 2
    (by rfl) (by rfl) long42 edge41
  change lowJointValue 10 15 1 J41=
    (coeff (R 42) 0,coeff (R 42) 1) at physical41
  have zeroJ41 : J41=0 := by
    have second := congrArg Prod.snd physical41
    change (15+(10+1)/10)%10+(15+J41)%10=coeff (R 42) 1 at second
    rw [b42] at second
    omega
  have zero41 : exitCarry ((R 41).drop 2).reverse (tableFrame 41).highIn=0 := by
    rw [row41]
    exact zeroJ41
  have small41 : coeff (R 41) 2+
      exitCarry ((R 41).drop 3).reverse (tableFrame 41).highIn≤9 := by
    change exitCarry (c41::T41).reverse 0=0 at zeroJ41
    rw [reverse_exit] at zeroJ41
    change c41+exitCarry T41.reverse 0≤9
    omega
  exact ⟨a42,b42,a43,b43,zero41,small41⟩

/-- The original C9 fourth-eighteen/zero33 branch inherits the new
actual carry restriction without any phase23 or new width premise. -/
theorem right228_phase30_prefix26918_zero33_exit41_two_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30nine : coeff (R 30) 2=9) (d30eighteen : coeff (R 30) 3=18)
    (zero33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=0) :
    coeff (R 42) 0=2 ∧ coeff (R 42) 1=11 ∧
    coeff (R 43) 0=4 ∧ coeff (R 43) 1=4 ∧
    exitCarry ((R 41).drop 2).reverse (tableFrame 41).highIn=0 ∧
    coeff (R 41) 2+
      exitCarry ((R 41).drop 3).reverse (tableFrame 41).highIn≤9 := by
  obtain ⟨_a40,_b40,a41,b41⟩ :=
    right228_phase30_prefix26918_zero33_phase41_pair1015
      R h hw a30 b30 c30nine d30eighteen zero33
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide) (hw p)
  exact right228_phase41_pair1015_exit41_two_zero R h hw3 a41 b41


end N76RightPhaseThirtyNineEighteenToThirtySix
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase30_prefix269_fourth18_to_phase36
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase36_prefix200_exit37_zero
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase30_prefix26918_zero33_carries35_37
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase38_prefix40_phase41_pair1015
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase36_prefix200_phase41_pair1015
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase30_prefix26918_zero33_phase41_pair1015
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.prefix_orbit_phase41_pair1015_next_pairs
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase41_pair1015_exit41_two_zero
#print axioms N76RightPhaseThirtyNineEighteenToThirtySix.right228_phase30_prefix26918_zero33_exit41_two_zero
