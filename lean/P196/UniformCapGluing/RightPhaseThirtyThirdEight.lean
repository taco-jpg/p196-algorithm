import P196.UniformCapGluing.RightPhaseTwentyThreeSmallToThirty

/-!
SOURCE ONLY, UNCOMPILED.
The remaining phase30 third8 branch is constrained by its physical
phase25..32 column equations and the original stationary31..36 and
moving37 collars. Its phase30 fourth coefficient is10, the actual
phase30 inward carry is1, and the phase31/32 third coefficients are9.
The phase31 inward carry is0 and the phase32 prefix is[17,8,9].
Every phase width is independently at least4, with empty drop4 suffixes
allowed. No independent suffix carry, global rank, cap existence, or
entry of the original196 orbit is assumed. This is a necessary strip
restriction, not a cap exclusion or a decision of196.
Exact support copies and the reused accepted head-chain prefix receive
no new mathematical credit. All public endpoints remain uncompiled
until original canonical compilation and official same-object replay.
-/
namespace N76RightPhaseThirtyThirdEight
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

/- Exact projection support copy; zero new mathematical credit. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact projection support copy; zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact projection support copy; zero new mathematical credit. -/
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

/- Exact projection support copy; zero new mathematical credit. -/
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

/- Exact projection support copy; zero new mathematical credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact projection support copy; zero new mathematical credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact projection support copy; zero new mathematical credit. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact projection support copy; zero new mathematical credit. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact projection support copy; zero new mathematical credit. -/
private theorem actual_local_edge
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) (t : Fin 228) :
    LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
      (coeff (R t) 0) (coeff (R t) 1)
      (coeff (R ((t.val+1)%228)) 0) (coeff (R ((t.val+1)%228)) 1) := by
  have ret := returning_right R h
  have edge := returning_right_prefix_orbit (0 : Fin 2) R ret hw t
  change LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
    ((R t).headD 0) ((R t).tail.headD 0)
    ((R ((t.val+1)%228)).headD 0) ((R ((t.val+1)%228)).tail.headD 0) at edge
  simpa only [coeff_zero,coeff_one] using edge

/- Exact projection support copy; zero new mathematical credit. -/
private theorem high18_large_third (q k y : Nat)
    (ql : 16≤q) (qu : q≤18) (hk : k≤1)
    (he : highPairValue 18 q 0 k=y) : y=q := by
  have quotient : (q+k)/10=1 := by omega
  have remainder : (q+1)%10=q-9 := by omega
  change (q+1)%10+(18+(q+k)/10)%10=y at he
  rw [quotient,remainder] at he
  have reduced : q-9+9=y := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  omega

/- Exact projection support copy; zero new mathematical credit. -/
private theorem high16_middle_third (q k y : Nat)
    (ql : 13≤q) (qu : q≤18) (hk : k≤1)
    (he : highPairValue 16 q 1 k=y) : y+2=q := by
  have quotient : (q+k)/10=1 := by omega
  have remainder : (q+1)%10=q-9 := by omega
  change (q+1)%10+(16+(q+k)/10)%10=y at he
  rw [quotient,remainder] at he
  have reduced : q-9+7=y := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  omega

/- Exact projection support copy; zero new mathematical credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact projection support copy; zero new mathematical credit. -/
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

private theorem phase31_eight_fourteen_second
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a31 : (A (31 : Fin 228) : Nat)=8)
    (b31 : (B (31 : Fin 228) : Nat)=14) :
    (B (32 : Fin 228) : Nat)=8 := by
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
  change (B 32 : Nat)=4+(14+k31)%10 at h31b
  have next32 : (B 32 : Nat)=8+k31 := by
    clear h32b h33b h34b _h35b _h36b
    omega
  rw [a32] at h32b
  change (B 33 : Nat)=((B 32 : Nat)+1)%10+
    (17+((B 32 : Nat)+k32)/10)%10 at h32b
  have zero31 : k31=0 := by
    rcases carry_cases k31 hk31 with hz|ho
    · exact hz
    · have second32 : (B 32 : Nat)=9 := by omega
      rw [second32] at h32b
      have inner32 : (9+k32)/10≤1 := by omega
      have upper33 : (B 33 : Nat)≤8 := by
        clear h33b h34b _h35b _h36b
        omega
      omega
  omega

private theorem eighth_branch_fourth_range
    (d26 d27 d28 d29 d30 e26 e27 e28 e29 : Nat)
    (d26bound : d26≤18)
    (e26bound : e26≤1) (e27bound : e27≤1)
    (e28bound : e28≤1) (e29bound : e29≤1)
    (h27 : d27=(d26+1)%10+7+(d26+e26)/10)
    (zero27 : (d27+e27)/10=0)
    (h28 : d28=(d27+1)%10+(d27+e27)%10)
    (h29 : d29=(d28+1)%10+5+(d28+e28)/10)
    (one29 : (d29+e29)/10=1)
    (h30 : d30+19=2*d29+e29) : 5≤d30 ∧ d30≤12 := by
  have quotient26 : (d26+e26)/10≤1 := by omega
  have lower27 : 7≤d27 := by omega
  have upper27 : d27≤9 := by omega
  have notNine : d27≠9 := by
    intro nine
    have zeroE27 : e27=0 := by omega
    have nine28 : d28=9 := by omega
    have upper29 : d29≤6 := by omega
    omega
  have small27 : d27≤8 := by omega
  have exact28 : d28=2*d27+1+e27 := by omega
  have lower28 : 15≤d28 := by omega
  have upper28 : d28≤18 := by omega
  have exact29 : d29+3=d28 := by omega
  omega

private theorem eighth_branch_next_exact
    (d e c k : Nat) (lower : 5≤d) (upper : d≤12)
    (eb : e≤1) (kb : k≤1)
    (value : c=d%10+8+(d+e)/10) (small : c+k≤9) :
    d=10 ∧ c=9 ∧ k=0 ∧ (d+e)/10=1 := by
  omega

/-- The actual third8 branch has a forced fourth coefficient and exact
next third-column values. All suffix exits refer to the same physical rows. -/
theorem right228_phase23_small_phase30_eight_inward_exact
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) (c30eight : coeff (R 30) 2=8) :
    coeff (R 30) 3=10 ∧
    exitCarry ((R 30).drop 3).reverse (tableFrame 30).highIn=1 ∧
    coeff (R 31) 0=8 ∧ coeff (R 31) 1=14 ∧ coeff (R 31) 2=9 ∧
    exitCarry ((R 31).drop 3).reverse (tableFrame 31).highIn=0 ∧
    coeff (R 32) 0=17 ∧ coeff (R 32) 1=8 ∧ coeff (R 32) 2=9 := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by have hp := hw p; omega
  have zlen (p : Nat) (hp : p<228) (v : Nat) :
      5<([v,v]++R p).length := by
    have lengthp : 4≤(R p).length := hw ⟨p,hp⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let C := fun p : Nat => coeff (R p) 2
  let D := fun p : Nat => coeff (R p) 3
  let S := fun p : Nat => (R p).drop 3
  let T := fun p : Nat => (R p).drop 4
  let K := fun p : Nat => exitCarry (S p).reverse (tableFrame p).highIn
  let E := fun p : Nat => exitCarry (T p).reverse (tableFrame p).highIn
  have row4 (p : Nat) (hp : p<228) :
      R p=coeff (R p) 0::coeff (R p) 1::C p::D p::T p :=
    split_four (R p) (hw ⟨p,hp⟩)
  have cbound (p : Nat) (hp : p<228) : C p≤18 :=
    (h p hp).1 (C p) (by rw [row4 p hp]; simp)
  have dbound (p : Nat) (hp : p<228) : D p≤18 :=
    (h p hp).1 (D p) (by rw [row4 p hp]; simp)
  have trace :=
    N76RightPhaseTwentyThreeSmallToThirty.right228_phase23_prefix1013_small_to_phase30_prefix26
      R h hw3 a23 b23 c23
  dsimp only at trace
  obtain ⟨choices,a26,b26,a27,b27,a28,b28,a29,b29,a30,b30,
    relation,_lower30,_upper30⟩ := trace
  change C 25=8 ∨ C 25=9 at choices
  have c30 : C 30=8 := c30eight
  have weighted : C 30+61=8*C 25+4*K 25+2*K 27+K 29 := relation
  have k25 : K 25≤1 := actual_suffix_bound R h (25 : Fin 228) 3
  have k27 : K 27≤1 := actual_suffix_bound R h (27 : Fin 228) 3
  have k29 : K 29≤1 := actual_suffix_bound R h (29 : Fin 228) 3
  have c25 : C 25=8 := by rcases choices with hc|hc <;> omega
  have one25 : K 25=1 := by omega
  have zero27 : K 27=0 := by omega
  have one29 : K 29=1 := by omega
  obtain ⟨_choices23,head24,head25,_head29,_head30,_lower23⟩ :=
    N76RightPhaseTwentyThreeToThirty.right228_phase23_small_to_phase30
      R h hw3 (by omega)
  have a25 : coeff (R 25) 0=4 := by omega
  have ret := returning_right R h
  have b25bound : coeff (R 25) 1≤18 := by
    rw [coeff_one]
    exact Nat.le_of_lt_succ (capB 0 R ret (25 : Fin 228)).isLt
  have local25 := actual_local_edge R h hw3 (25 : Fin 228)
  change LocalEdge false false 4 (coeff (R 25) 0) (coeff (R 25) 1)
    (coeff (R 26) 0) (coeff (R 26) 1) at local25
  rw [a25,a26,b26] at local25
  obtain ⟨port25,port25bound,head26,second26⟩ :=
    low_arithmetic 4 4 (coeff (R 25) 1) 8 18 local25
  change 8=4+(4+(coeff (R 25) 1+port25)/10)%10 at head26
  change 18=coeff (R 25) 1%10+(coeff (R 25) 1+port25)%10 at second26
  have b25 : coeff (R 25) 1=9 := by omega
  have e25 : E 25≤1 := actual_suffix_bound R h (25 : Fin 228) 4
  have e26 : E 26≤1 := actual_suffix_bound R h (26 : Fin 228) 4
  have e27 : E 27≤1 := actual_suffix_bound R h (27 : Fin 228) 4
  have e28 : E 28≤1 := actual_suffix_bound R h (28 : Fin 228) 4
  have e29 : E 29≤1 := actual_suffix_bound R h (29 : Fin 228) 4
  have e30 : E 30≤1 := actual_suffix_bound R h (30 : Fin 228) 4
  have rel25 : K 25=(D 25+E 25)/10 :=
    fourth_exit (R 25) (hw (25 : Fin 228)) (tableFrame 25).highIn
  have rel27 : K 27=(D 27+E 27)/10 :=
    fourth_exit (R 27) (hw (27 : Fin 228)) (tableFrame 27).highIn
  have rel29 : K 29=(D 29+E 29)/10 :=
    fourth_exit (R 29) (hw (29 : Fin 228)) (tableFrame 29).highIn
  have row25 := row4 25 (by decide)
  rw [a25,b25,c25] at row25
  have edge25 := h 25 (by decide)
  change Accept (rightFrame (tableFrame 25) 0 4 8)
    ([4,4]++R 25) ([8,8]++R 26) at edge25
  rw [row25] at edge25
  have e25c := actual_low_value (tableFrame 25) [4,4,4] (D 25::T 25)
    ([8,8]++R 26) 9 8 0 4 8 3
    (by rfl) (by rfl) (by have hz := zlen 26 (by decide) 8; omega) edge25
  rw [reverse_exit] at e25c
  change lowJointValue 9 8 0 ((D 25+E 25)/10)=(coeff (R 26) 1,C 26) at e25c
  rw [← rel25,one25] at e25c
  have c26 : C 26=17 := by
    have second := congrArg Prod.snd e25c
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have row26 := row4 26 (by decide)
  rw [a26,b26,c26] at row26
  have edge26 := h 26 (by decide)
  change Accept (rightFrame (tableFrame 26) 0 8 16)
    ([8,8]++R 26) ([16,16]++R 27) at edge26
  rw [row26] at edge26
  have e26c := actual_high_value (tableFrame 26) [8,8,8] (D 26::T 26)
    ([16,16]++R 27) 18 17 0 8 16 4
    (by rfl) (by rfl) (by have hz := zlen 27 (by decide) 16; omega) edge26
  rw [reverse_exit] at e26c
  change highPairValue 18 17 0 ((D 26+E 26)/10)=C 27 at e26c
  have div26bound : (D 26+E 26)/10≤1 := by have hd := dbound 26 (by decide); omega
  have c27 : C 27=17 :=
    high18_large_third 17 ((D 26+E 26)/10) (C 27)
      (by decide) (by decide) div26bound e26c
  have e26d := actual_high_value (tableFrame 26) [8,8,8,18] (T 26)
    ([16,16]++R 27) 17 (D 26) 0 8 16 5
    (by rfl) (by rfl) (zlen 27 (by decide) 16) edge26
  change (D 26+1)%10+(17+(D 26+E 26)/10)%10=D 27 at e26d
  have h27 : D 27=(D 26+1)%10+7+(D 26+E 26)/10 := by omega
  have row27 := row4 27 (by decide)
  rw [a27,b27,c27] at row27
  have edge27 := h 27 (by decide)
  change Accept (rightFrame (tableFrame 27) 1 7 14)
    ([16,16]++R 27) ([14,14]++R 28) at edge27
  rw [row27] at edge27
  have e27c := actual_low_value (tableFrame 27) [16,16,16] (D 27::T 27)
    ([14,14]++R 28) 17 17 1 7 14 3
    (by rfl) (by rfl) (by have hz := zlen 28 (by decide) 14; omega) edge27
  rw [reverse_exit] at e27c
  change lowJointValue 17 17 1 ((D 27+E 27)/10)=(coeff (R 28) 1,C 28) at e27c
  rw [← rel27,zero27] at e27c
  have c28 : C 28=15 := by
    have second := congrArg Prod.snd e27c
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have e27d := actual_low_value (tableFrame 27) [16,16,16,17] (T 27)
    ([14,14]++R 28) 17 (D 27) 1 7 14 4
    (by rfl) (by rfl) (zlen 28 (by decide) 14) edge27
  have snd27 := congrArg Prod.snd e27d
  change (D 27+1)%10+(D 27+E 27)%10=D 28 at snd27
  have h28 : D 28=(D 27+1)%10+(D 27+E 27)%10 := snd27.symm
  have row28 := row4 28 (by decide)
  rw [a28,b28,c28] at row28
  have edge28 := h 28 (by decide)
  change Accept (rightFrame (tableFrame 28) 1 5 10)
    ([14,14]++R 28) ([10,10]++R 29) at edge28
  rw [row28] at edge28
  have e28c := actual_high_value (tableFrame 28) [14,14,14] (D 28::T 28)
    ([10,10]++R 29) 16 15 1 5 10 4
    (by rfl) (by rfl) (by have hz := zlen 29 (by decide) 10; omega) edge28
  rw [reverse_exit] at e28c
  change highPairValue 16 15 1 ((D 28+E 28)/10)=C 29 at e28c
  have div28bound : (D 28+E 28)/10≤1 := by have hd := dbound 28 (by decide); omega
  have c29relation := high16_middle_third 15 ((D 28+E 28)/10) (C 29)
    (by decide) (by decide) div28bound e28c
  have c29 : C 29=13 := by omega
  have e28d := actual_high_value (tableFrame 28) [14,14,14,16] (T 28)
    ([10,10]++R 29) 15 (D 28) 1 5 10 5
    (by rfl) (by rfl) (zlen 29 (by decide) 10) edge28
  change (D 28+1)%10+(15+(D 28+E 28)/10)%10=D 29 at e28d
  have h29 : D 29=(D 28+1)%10+5+(D 28+E 28)/10 := by omega
  have row29 := row4 29 (by decide)
  rw [a29,b29,c29] at row29
  have edge29 := h 29 (by decide)
  change Accept (rightFrame (tableFrame 29) 1 1 2)
    ([10,10]++R 29) ([2,2]++R 30) at edge29
  rw [row29] at edge29
  have e29d := actual_low_value (tableFrame 29) [10,10,10,13] (T 29)
    ([2,2]++R 30) 13 (D 29) 1 1 2 4
    (by rfl) (by rfl) (zlen 30 (by decide) 2) edge29
  have snd29 := congrArg Prod.snd e29d
  change (D 29+1)%10+(D 29+E 29)%10=D 30 at snd29
  have h30 : D 30+19=2*D 29+E 29 := by
    have hd := dbound 29 (by decide)
    omega
  have row30 := row4 30 (by decide)
  rw [a30,b30,c30] at row30
  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  have e30c := actual_high_value (tableFrame 30) [2,2,2,6] (T 30)
    ([4,4]++R 31) 8 (D 30) 0 2 4 4
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30
  change D 30%10+(8+(D 30+E 30)/10)%10=C 31 at e30c
  have div30bound : (D 30+E 30)/10≤1 := by have hd := dbound 30 (by decide); omega
  have h31 : C 31=D 30%10+8+(D 30+E 30)/10 := by omega
  have lowerCarry27 : (D 27+E 27)/10=0 := by omega
  have higherCarry29 : (D 29+E 29)/10=1 := by omega
  obtain ⟨lower30,upper30⟩ :=
    eighth_branch_fourth_range (D 26) (D 27) (D 28) (D 29) (D 30)
      (E 26) (E 27) (E 28) (E 29)
      (dbound 26 (by decide)) e26 e27 e28 e29
      h27 lowerCarry27 h28 h29 higherCarry29 h30
  have zeroInner30 : (8+(D 30+E 30)/10)/10=0 := by omega
  have e30a := actual_high_value (tableFrame 30) [2,2] (8::D 30::T 30)
    ([4,4]++R 31) 2 6 0 2 4 2
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30
  rw [reverse_exit,reverse_exit] at e30a
  change 6+(2+(6+(8+(D 30+E 30)/10)/10)/10)%10=coeff (R 31) 0 at e30a
  rw [zeroInner30] at e30a
  have a31 : coeff (R 31) 0=8 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using e30a.symm
  have e30b := actual_high_value (tableFrame 30) [2,2,2] (D 30::T 30)
    ([4,4]++R 31) 6 8 0 2 4 3
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30
  rw [reverse_exit] at e30b
  change 8+(6+(8+(D 30+E 30)/10)/10)%10=coeff (R 31) 1 at e30b
  rw [zeroInner30] at e30b
  have b31 : coeff (R 31) 1=14 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using e30b.symm
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw3
  have first31 : (capA 0 R ret (31 : Fin 228) : Nat)=8 := by
    change (R 31).headD 0=8
    simpa only [coeff_zero] using a31
  have second31 : (capB 0 R ret (31 : Fin 228) : Nat)=14 := by
    change (R 31).tail.headD 0=14
    simpa only [coeff_one] using b31
  have nextSecond := phase31_eight_fourteen_second
    (capA 0 R ret) (capB 0 R ret) orbit first31 second31
  have b32 : coeff (R 32) 1=8 := by
    change (R 32).tail.headD 0=8 at nextSecond
    simpa only [coeff_one] using nextSecond
  have k31 : K 31≤1 := actual_suffix_bound R h (31 : Fin 228) 3
  have rel31 : K 31=(D 31+E 31)/10 :=
    fourth_exit (R 31) (hw (31 : Fin 228)) (tableFrame 31).highIn
  have row31 := row4 31 (by decide)
  rw [a31,b31] at row31
  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [row31] at edge31
  have e31c := actual_low_value (tableFrame 31) [4,4,8] (D 31::T 31)
    ([8,8]++R 32) 14 (C 31) 0 4 8 3
    (by rfl) (by rfl) (by have hz := zlen 32 (by decide) 8; omega) edge31
  rw [reverse_exit] at e31c
  change lowJointValue 14 (C 31) 0 ((D 31+E 31)/10)=
    (coeff (R 32) 1,C 32) at e31c
  rw [← rel31] at e31c
  have firstOutput31 := congrArg Prod.fst e31c
  change 4+(14+(C 31+K 31)/10)%10=coeff (R 32) 1 at firstOutput31
  rw [b32] at firstOutput31
  have quotient31bound : (C 31+K 31)/10≤1 := by
    have hc := cbound 31 (by decide)
    omega
  have small31 : C 31+K 31≤9 := by omega
  obtain ⟨exact30,exact31,zero31,quotient30⟩ :=
    eighth_branch_next_exact (D 30) (E 30) (C 31) (K 31)
      lower30 upper30 e30 k31 h31 small31
  have rel30 : K 30=(D 30+E 30)/10 :=
    fourth_exit (R 30) (hw (30 : Fin 228)) (tableFrame 30).highIn
  have one30 : K 30=1 := by omega
  have secondOutput31 := congrArg Prod.snd e31c
  change (C 31+1)%10+(C 31+K 31)%10=C 32 at secondOutput31
  rw [exact31,zero31] at secondOutput31
  have c32 : C 32=9 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using secondOutput31.symm
  have e31a := actual_low_value (tableFrame 31) [4,4] (C 31::D 31::T 31)
    ([8,8]++R 32) 8 14 0 4 8 2
    (by rfl) (by rfl) (by have hz := zlen 32 (by decide) 8; omega) edge31
  rw [reverse_exit,reverse_exit] at e31a
  change lowJointValue 8 14 0 ((C 31+(D 31+E 31)/10)/10)=
    (coeff (R 32) 0,coeff (R 32) 1) at e31a
  rw [← rel31,exact31,zero31] at e31a
  have a32 : coeff (R 32) 0=17 := by
    have first := congrArg Prod.fst e31a
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using first.symm
  exact ⟨exact30,one30,a31,b31,exact31,zero31,a32,b32,c32⟩

end N76RightPhaseThirtyThirdEight
#print axioms N76RightPhaseThirtyThirdEight.right228_phase23_small_phase30_eight_inward_exact
