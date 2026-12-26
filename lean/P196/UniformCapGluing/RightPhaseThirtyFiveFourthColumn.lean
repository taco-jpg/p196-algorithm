import P196.UniformCapGluing.RightPhaseThirtyFourteenTrace

/-!
SOURCE ONLY, UNCOMPILED.
Original phase30[2,6,5] has only two necessary fourth-column cases:
D30=9 with its actual drop4 reverse exit0, or D30=18.
The actual phase31 third is14, its actual drop3 reverse exit is0,
and phase32 third is9. All original Right228 R0 edges remain.
The pending generic phase31[8,11] head trace is reused without discovery
credit. No selector, C23 discriminator, common width, cap existence
or full cap exclusion is assumed or concluded.
-/
namespace N76RightPhaseThirtyFiveFourthColumn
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

/- Exact reused private support: carry_cases. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact reused private support: returning_right. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact reused private support: reverse_exit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact reused private support: actual_high_value. -/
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

/- Exact reused private support: actual_low_value. -/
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

/- Exact reused private support: actual_suffix_bound. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact reused private support: split_three. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact reused private support: split_four. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact reused private support: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact reused private support: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem later_chain_below_sixteen
    (c31 c32 c33 c34 c35 k31 k32 k33 k34 k35 : Nat)
    (upper : c31≤15)
    (hk31 : k31≤1) (hk32 : k32≤1) (hk33 : k33≤1)
    (hk34 : k34≤1) (hk35 : k35≤1)
    (q31 : (c31+k31)/10=1) (q33 : (c33+k33)/10=1)
    (q35 : (c35+k35)/10=1)
    (h32 : c32=(c31+1)%10+(c31+k31)%10)
    (h33 : c33=c32%10+3+(c32+k32)/10)
    (h34 : c34=(c33+1)%10+(c33+k33)%10)
    (h35 : c35=c34%10+4+(c34+k34)/10) :
    c31=14 ∧ k31=0 ∧ c32=9 := by
  by_cases selected : c31=14 ∧ k31=0 ∧ c32=9
  · exact selected
  · have cases31 : c31=9 ∨ c31=10 ∨ c31=11 ∨ c31=12 ∨
        c31=13 ∨ c31=14 ∨ c31=15 := by
      clear hk32 hk33 hk34 hk35 q33 q35 h32 h33 h34 h35 selected
      omega
    rcases cases31 with hc|hc|hc|hc|hc|hc|hc <;> subst c31
    all_goals rcases carry_cases k31 hk31 with hk|hk <;> subst k31
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at q31 h32
    all_goals try (simp at q31)
    all_goals subst c32
    all_goals try (simp at selected)
    all_goals rcases carry_cases k32 hk32 with hk|hk <;> subst k32
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h33
    all_goals subst c33
    all_goals rcases carry_cases k33 hk33 with hk|hk <;> subst k33
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at q33 h34
    all_goals try (simp at q33)
    all_goals subst c34
    all_goals rcases carry_cases k34 hk34 with hk|hk <;> subst k34
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h35
    all_goals subst c35
    all_goals rcases carry_cases k35 hk35 with hk|hk <;> subst k35
    all_goals simp at q35

private theorem high5_fourth_cases (d k c : Nat)
    (hd : d≤18) (hk : k≤1)
    (he : c=d%10+5+(d+k)/10) (hc : c=14) :
    (d=9 ∧ k=0) ∨ d=18 := by
  have quotient_bound : (d+k)/10≤1 := by omega
  rcases carry_cases ((d+k)/10) quotient_bound with zero | one
  · rw [zero] at he
    exact Or.inl (by omega)
  · rw [one] at he
    exact Or.inr (by omega)

/-- Necessary fourth-column cases for the original actual phase30[2,6,5].
All reverse exits refer to their own original row and table inlet. -/
theorem right228_phase30_prefix265_actual_fourth_cases
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30five : coeff (R 30) 2=5) :
    coeff (R 31) 2=14 ∧ coeff (R 32) 2=9 ∧
    exitCarry ((R 31).drop 3).reverse (tableFrame 31).highIn=0 ∧
    ((coeff (R 30) 3=9 ∧
      exitCarry ((R 30).drop 4).reverse (tableFrame 30).highIn=0) ∨
      coeff (R 30) 3=18) := by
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
  have c30 : C 30=5 := c30five
  have k30 : K 30≤1 := actual_suffix_bound R h (30 : Fin 228) 3
  have e30 : E 30≤1 := actual_suffix_bound R h (30 : Fin 228) 4
  have k31 : K 31≤1 := actual_suffix_bound R h (31 : Fin 228) 3
  have k32 : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have k33 : K 33≤1 := actual_suffix_bound R h (33 : Fin 228) 3
  have k34 : K 34≤1 := actual_suffix_bound R h (34 : Fin 228) 3
  have k35 : K 35≤1 := actual_suffix_bound R h (35 : Fin 228) 3
  have head30 := split_three (R 30) (hw3 (30 : Fin 228))
  rw [a30,b30,c30five] at head30
  change R 30=2::6::5::S 30 at head30
  have edge30head := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30head
  rw [head30] at edge30head
  have first := actual_high_value (tableFrame 30) [2,2] (5::S 30)
    ([4,4]++R 31) 2 6 0 2 4 2
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30head
  rw [reverse_exit] at first
  change 6+(2+(6+(5+K 30)/10)/10)%10=coeff (R 31) 0 at first
  have quotient30 : (5+K 30)/10=0 := by omega
  rw [quotient30] at first
  have a31 : coeff (R 31) 0=8 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using first.symm
  have second := actual_high_value (tableFrame 30) [2,2,2] (S 30)
    ([4,4]++R 31) 6 5 0 2 4 3
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30head
  change 5%10+(6+(5+K 30)/10)%10=coeff (R 31) 1 at second
  rw [quotient30] at second
  have b31 : coeff (R 31) 1=11 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw3
  have first31 : (capA 0 R ret (31 : Fin 228) : Nat)=8 := by
    change (R 31).headD 0=8
    simpa only [coeff_zero] using a31
  have second31 : (capB 0 R ret (31 : Fin 228) : Nat)=11 := by
    change (R 31).tail.headD 0=11
    simpa only [coeff_one] using b31
  have trace := N76RightPhaseThirtyFourteenTrace.prefix_orbit_phase31_eight_eleven_trace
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
  obtain ⟨a32,b32,a33,b33,a34,b34,a35,b35,a36,_a37⟩ := converted
  have row30 := row4 30 (by decide)
  rw [a30,b30,c30] at row30
  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  have e30c := actual_high_value (tableFrame 30) [2,2,2,6] (T 30)
    ([4,4]++R 31) 5 (D 30) 0 2 4 4
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30
  change D 30%10+(5+(D 30+E 30)/10)%10=C 31 at e30c
  have quotientBound : (D 30+E 30)/10≤1 := by
    have hd := dbound 30 (by decide)
    omega
  have h31 : C 31=D 30%10+5+(D 30+E 30)/10 := by omega
  have upper31 : C 31≤15 := by
    have remBound := Nat.mod_lt (D 30) (by decide : 0<10)
    omega
  have row31 := split_three (R 31) (hw3 (31 : Fin 228))
  rw [a31,b31] at row31
  change R 31=8::11::C 31::S 31 at row31
  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [row31] at edge31
  have e31c := actual_low_value (tableFrame 31) [4,4,8] (S 31)
    ([8,8]++R 32) 11 (C 31) 0 4 8 3
    (by rfl) (by rfl) (by have hz := zlen 32 (by decide) 8; omega) edge31
  have first31 := congrArg Prod.fst e31c
  have second31 := congrArg Prod.snd e31c
  change 1+(11+(C 31+K 31)/10)%10=coeff (R 32) 1 at first31
  change (C 31+1)%10+(C 31+K 31)%10=C 32 at second31
  rw [b32] at first31
  have q31 : (C 31+K 31)/10=1 := by
    have hc := cbound 31 (by decide)
    omega
  have h32 : C 32+19=2*C 31+K 31 := by
    have hc := cbound 31 (by decide)
    omega
  have row32 := split_three (R 32) (hw3 (32 : Fin 228))
  rw [a32,b32] at row32
  change R 32=17::3::C 32::S 32 at row32
  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  rw [row32] at edge32
  have e32c := actual_high_value (tableFrame 32) [8,8,17] (S 32)
    ([16,16]++R 33) 3 (C 32) 0 8 16 4
    (by rfl) (by rfl) (by have hz := zlen 33 (by decide) 16; omega) edge32
  change C 32%10+(3+(C 32+K 32)/10)%10=C 33 at e32c
  have h33 : C 33=C 32%10+3+(C 32+K 32)/10 := by
    have hc := cbound 32 (by decide)
    omega
  have row33 := split_three (R 33) (hw3 (33 : Fin 228))
  rw [a33,b33] at row33
  change R 33=16::11::C 33::S 33 at row33
  have edge33 := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33
  rw [row33] at edge33
  have e33c := actual_low_value (tableFrame 33) [16,16,16] (S 33)
    ([14,14]++R 34) 11 (C 33) 1 7 14 3
    (by rfl) (by rfl) (by have hz := zlen 34 (by decide) 14; omega) edge33
  have first33 := congrArg Prod.fst e33c
  have second33 := congrArg Prod.snd e33c
  change 2+(11+(C 33+K 33)/10)%10=coeff (R 34) 1 at first33
  change (C 33+1)%10+(C 33+K 33)%10=C 34 at second33
  rw [b34] at first33
  have q33 : (C 33+K 33)/10=1 := by
    have hc := cbound 33 (by decide)
    omega
  have h34 : C 34+19=2*C 33+K 33 := by
    have hc := cbound 33 (by decide)
    omega
  have row34 := split_three (R 34) (hw3 (34 : Fin 228))
  rw [a34,b34] at row34
  change R 34=14::4::C 34::S 34 at row34
  have edge34 := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34
  rw [row34] at edge34
  have e34c := actual_high_value (tableFrame 34) [14,14,14] (S 34)
    ([10,10]++R 35) 4 (C 34) 1 5 10 4
    (by rfl) (by rfl) (by have hz := zlen 35 (by decide) 10; omega) edge34
  change C 34%10+(4+(C 34+K 34)/10)%10=C 35 at e34c
  have h35 : C 35=C 34%10+4+(C 34+K 34)/10 := by
    have hc := cbound 34 (by decide)
    omega
  have row35 := split_three (R 35) (hw3 (35 : Fin 228))
  rw [a35,b35] at row35
  change R 35=10::9::C 35::S 35 at row35
  have edge35 := h 35 (by decide)
  change Accept (rightFrame (tableFrame 35) 1 1 2)
    ([10,10]++R 35) ([2,2]++R 36) at edge35
  rw [row35] at edge35
  have e35a := actual_low_value (tableFrame 35) [10,10] (C 35::S 35)
    ([2,2]++R 36) 10 9 1 1 2 2
    (by rfl) (by rfl) (by have hz := zlen 36 (by decide) 2; omega) edge35
  rw [reverse_exit] at e35a
  have first35 := congrArg Prod.fst e35a
  change 1+(10+(9+(C 35+K 35)/10)/10)%10=coeff (R 36) 0 at first35
  rw [a36] at first35
  have q35 : (C 35+K 35)/10=1 := by
    have hc := cbound 35 (by decide)
    omega
  have rigid := later_chain_below_sixteen
    (C 31) (C 32) (C 33) (C 34) (C 35)
    (K 31) (K 32) (K 33) (K 34) (K 35)
    upper31 k31 k32 k33 k34 k35 q31 q33 q35
    second31.symm h33 second33.symm h35
  have fourth := high5_fourth_cases (D 30) (E 30) (C 31)
    (dbound 30 (by decide)) e30 h31 rigid.1
  exact ⟨rigid.1,rigid.2.2,rigid.2.1,fourth⟩

end N76RightPhaseThirtyFiveFourthColumn
#print axioms N76RightPhaseThirtyFiveFourthColumn.right228_phase30_prefix265_actual_fourth_cases
