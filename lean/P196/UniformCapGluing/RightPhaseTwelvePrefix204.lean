import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightPeriodSplit

/-!
Source-only continuation of the actual phase12 prefix [2,0,4].
The original phase22 frame is high and moving. Its consumed collar
eliminates the alternate intermediate head values, but permits head5,
which differs from the bulk14 by nine. A separate actual-row argument
excludes phase16 prefix [6,9,9] by keeping its adjacent high outputs on
the same suffix carry. Phase12 pair(2,0) is not excluded by this draft.
No returning-cap existence, packed-rank certificate or graph is used.

The eleven private normalization/projection helpers below retain their
recorded source text. Their existing physical API content receives no
additional mathematical credit. New claims require a separate native
compile and official replay; this draft has not been executed.
-/
namespace N76RightPhaseTwelvePrefix204
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76UniformCapAccounting
open N76LiteralBridge N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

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

private theorem high16_head (b y z : Nat) (hb : b≤18)
    (h : LocalEdge true false 14 6 b y z) : y=11 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 14 6 b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (6+(b+k)/10)/10=0 := by omega
  simpa only [ha,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hy

private theorem low17_head (b y z : Nat) (hb : b≤18)
    (h : LocalEdge false false 10 11 b y z) :
    3≤y ∧ y≤4 ∧ (y=4 → 9≤b) := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 10 11 b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with h0|h1
  · rw [h0] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega
  · rw [h1] at hy
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega

private theorem high18_head (a b y z : Nat)
    (al : 3≤a) (au : a≤4) (hb : b≤18)
    (h : LocalEdge true false 2 a b y z) : y=a+2 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 2 a b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (a+(b+k)/10)/10=0 := by omega
  simp only [ha,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at hy
  omega

private theorem low19_head (a b y z : Nat)
    (al : 5≤a) (au : a≤6) (hb : b≤18)
    (h : LocalEdge false false 4 a b y z) :
    2*a≤y ∧ y≤2*a+1 ∧ (a=6 → y=13 → 9≤b) := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 4 a b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with h0|h1
  · rw [h0] at hy
    simp only [Nat.reduceDiv,Nat.add_zero] at hy
    omega
  · rw [h1] at hy
    simp only [Nat.reduceDiv,Nat.add_zero] at hy
    omega

private theorem high20_head (a b y z : Nat)
    (al : 10≤a) (au : a≤13) (hb : b≤18)
    (h : LocalEdge true false 8 a b y z) : y+1=a := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 8 a b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (a+(b+k)/10)/10=1 := by omega
  simp only [ha,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at hy
  omega

private theorem moving22_heads (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (h : LocalEdge true true 14 a b y z) : a=5 ∨ a=14 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have hc : (e+k)/10≤1 := by omega
  have hd : (b+(e+k)/10)/10≤1 := by omega
  have hf :
      (a+14/10)%10+(14+(a+(b+(e+k)/10)/10)/10)%10 =
        (14+14/10)%10+(14+14/10)%10 := by
    by_cases hfirst :
        (a+14/10)%10+(14+(a+(b+(e+k)/10)/10)/10)%10 =
          (14+14/10)%10+(14+14/10)%10
    · exact hfirst
    · simp [localStep,hfirst] at hs
  have hh : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  rcases carry_cases ((a+(b+(e+k)/10)/10)/10) hh with h0|h1
  · rw [h0] at hf
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hf
    omega
  · rw [h1] at hf
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hf
    omega

private theorem low21_forced (a b y z : Nat)
    (al : 9≤a) (au : a≤12) (hb : b≤18)
    (hy : y=5 ∨ y=14) (h : LocalEdge false false 16 a b y z) :
    a=12 ∧ y=5 ∧ b≤9 := by
  obtain ⟨k,hk,he,_hz⟩ := low_arithmetic 16 a b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with h0|h1
  · rw [h0] at he
    simp only [Nat.reduceDiv,Nat.add_zero] at he
    omega
  · rw [h1] at he
    simp only [Nat.reduceDiv] at he
    omega

/-- The actual high-moving phase22 collar rules out the other forward
head alternatives after phase16 head6. The result permits phase22 head5;
it does not claim a forbidden edge or a closed orbit witness. -/
theorem prefix_orbit_phase16_six_to_phase22_five
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a16 : (A (16 : Fin 228) : Nat)=6) :
    (A (17 : Fin 228) : Nat)=11 ∧
    (A (18 : Fin 228) : Nat)=4 ∧
    (A (19 : Fin 228) : Nat)=6 ∧
    (A (20 : Fin 228) : Nat)=13 ∧
    (A (21 : Fin 228) : Nat)=12 ∧
    (A (22 : Fin 228) : Nat)=5 ∧
    9≤(B (17 : Fin 228) : Nat) ∧
    9≤(B (19 : Fin 228) : Nat) ∧
    (B (21 : Fin 228) : Nat)≤9 := by
  have bbound (t : Fin 228) : (B t : Nat)≤18 := Nat.le_of_lt_succ (B t).isLt
  have h16 := h (16 : Fin 228)
  change LocalEdge true false 14 (A 16) (B 16) (A 17) (B 17) at h16
  rw [a16] at h16
  have a17 := high16_head _ _ _ (bbound 16) h16
  have h17 := h (17 : Fin 228)
  change LocalEdge false false 10 (A 17) (B 17) (A 18) (B 18) at h17
  rw [a17] at h17
  have s17 := low17_head _ _ _ (bbound 17) h17
  have h18 := h (18 : Fin 228)
  change LocalEdge true false 2 (A 18) (B 18) (A 19) (B 19) at h18
  have s18 := high18_head _ _ _ _ s17.1 s17.2.1 (bbound 18) h18
  have a19lo : 5≤(A (19 : Fin 228) : Nat) := by omega
  have a19hi : (A (19 : Fin 228) : Nat)≤6 := by omega
  have h19 := h (19 : Fin 228)
  change LocalEdge false false 4 (A 19) (B 19) (A 20) (B 20) at h19
  have s19 := low19_head _ _ _ _ a19lo a19hi (bbound 19) h19
  have a20lo : 10≤(A (20 : Fin 228) : Nat) := by omega
  have a20hi : (A (20 : Fin 228) : Nat)≤13 := by omega
  have h20 := h (20 : Fin 228)
  change LocalEdge true false 8 (A 20) (B 20) (A 21) (B 21) at h20
  have s20 := high20_head _ _ _ _ a20lo a20hi (bbound 20) h20
  have a21lo : 9≤(A (21 : Fin 228) : Nat) := by omega
  have a21hi : (A (21 : Fin 228) : Nat)≤12 := by omega
  have h22 := h (22 : Fin 228)
  change LocalEdge true true 14 (A 22) (B 22) (A 23) (B 23) at h22
  have s22 := moving22_heads _ _ _ _
    (Nat.le_of_lt_succ (A 22).isLt) (bbound 22) h22
  have h21 := h (21 : Fin 228)
  change LocalEdge false false 16 (A 21) (B 21) (A 22) (B 22) at h21
  have s21 := low21_forced _ _ _ _ a21lo a21hi (bbound 21) s22 h21
  have a20 : (A (20 : Fin 228) : Nat)=13 := by omega
  have a19 : (A (19 : Fin 228) : Nat)=6 := by omega
  have a18 : (A (18 : Fin 228) : Nat)=4 := by omega
  exact ⟨a17,a18,a19,a20,s21.1,s21.2.1,s17.2.2 a18,
    s19.2.2 a19 a20,s21.2.2⟩

private theorem phase12_to16
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=4) :
    coeff (R 16) 0=6 ∧ 5≤coeff (R 16) 1 ∧ coeff (R 16) 1≤10 := by
  have h12 := actual_local_edge R h hw (12 : Fin 228)
  change LocalEdge true false 2 (coeff (R 12) 0) (coeff (R 12) 1)
    (coeff (R 13) 0) (coeff (R 13) 1) at h12
  rw [a12,b12] at h12
  obtain ⟨k12,hk12,ha13,hb13⟩ := high_arithmetic _ _ _ _ _ h12
  have hq12 : (0+k12)/10=0 := by omega
  have a13 : coeff (R 13) 0=4 := by
    simpa only [hq12,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using ha13
  have b13 : coeff (R 13) 1=2 := by
    simpa only [hq12,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hb13
  have hc13 := right228_high_pair_projection R 0 h (12 : Fin 228) 1 (by rfl) hw
  change HighPairAllowed (coeff (R 12) 1) (coeff (R 12) 2)
    (coeff (R 13) 2) at hc13
  rw [b12,c12] at hc13
  have c13 : coeff (R 13) 2=4 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hc13

  let T13 := (R 13).drop 3
  let k13 := exitCarry T13.reverse (tableFrame 13).highIn
  have bk13 : k13≤1 := actual_suffix_bound R h (13 : Fin 228) 3
  have row13 := split_three (R 13) (hw (13 : Fin 228))
  rw [a13,b13,c13] at row13
  change R 13=4::2::4::T13 at row13
  have edge13 := h 13 (by decide)
  change Accept (rightFrame (tableFrame 13) 0 4 8)
    ([4,4]++R 13) ([8,8]++R 14) at edge13
  rw [row13] at edge13
  have len14 : 4<([8,8]++R 14).length := by
    have hh := hw (14 : Fin 228)
    change 3≤(R 14).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair14 := actual_low_value (tableFrame 13) [4,4,4] T13
    ([8,8]++R 14) 2 4 0 4 8 3 (by rfl) (by rfl) len14 edge13
  change lowJointValue 2 4 0 k13=(coeff (R 14) 1,coeff (R 14) 2) at pair14
  have bc14 : coeff (R 14) 1=4 ∧
      (coeff (R 14) 2=8 ∨ coeff (R 14) 2=9) := by
    rcases carry_cases k13 bk13 with h0|h1
    · rw [h0] at pair14
      simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at pair14
      omega
    · rw [h1] at pair14
      simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at pair14
      omega
  have local13 := actual_local_edge R h hw (13 : Fin 228)
  change LocalEdge false false 4 (coeff (R 13) 0) (coeff (R 13) 1)
    (coeff (R 14) 0) (coeff (R 14) 1) at local13
  rw [a13,b13] at local13
  obtain ⟨j13,hj13,ha14,_hb14⟩ := low_arithmetic _ _ _ _ _ local13
  have hq13 : (2+j13)/10=0 := by omega
  have a14 : coeff (R 14) 0=8 := by
    simpa only [hq13,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using ha14

  have local14 := actual_local_edge R h hw (14 : Fin 228)
  change LocalEdge true false 8 (coeff (R 14) 0) (coeff (R 14) 1)
    (coeff (R 15) 0) (coeff (R 15) 1) at local14
  rw [a14,bc14.1] at local14
  obtain ⟨j14,hj14,ha15,hb15⟩ := high_arithmetic _ _ _ _ _ local14
  have hq14 : (4+j14)/10=0 := by omega
  have a15 : coeff (R 15) 0=16 := by
    simpa only [hq14,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using ha15
  have b15 : coeff (R 15) 1=12 := by
    simpa only [hq14,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hb15
  have hc15 := right228_high_pair_projection R 0 h (14 : Fin 228) 1 (by rfl) hw
  change HighPairAllowed (coeff (R 14) 1) (coeff (R 14) 2)
    (coeff (R 15) 2) at hc15
  rw [bc14.1] at hc15
  have c15bounds : 12≤coeff (R 15) 2 ∧ coeff (R 15) 2≤14 := by
    rcases bc14.2 with h8|h9
    · rw [h8] at hc15
      simp [HighPairAllowed,highPairOutputs,highPairValue] at hc15
      omega
    · rw [h9] at hc15
      simp [HighPairAllowed,highPairOutputs,highPairValue] at hc15
      omega

  let T15 := (R 15).drop 3
  let k15 := exitCarry T15.reverse (tableFrame 15).highIn
  have bk15 : k15≤1 := actual_suffix_bound R h (15 : Fin 228) 3
  have row15 := split_three (R 15) (hw (15 : Fin 228))
  rw [a15,b15] at row15
  change R 15=16::12::coeff (R 15) 2::T15 at row15
  have edge15 := h 15 (by decide)
  change Accept (rightFrame (tableFrame 15) 1 7 14)
    ([16,16]++R 15) ([14,14]++R 16) at edge15
  rw [row15] at edge15
  have len16 : 3<([14,14]++R 16).length := by
    have hh := hw (16 : Fin 228)
    change 3≤(R 16).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair16 := actual_low_value (tableFrame 15) [16,16,16] T15
    ([14,14]++R 16) 12 (coeff (R 15) 2) 1 7 14 2
    (by rfl) (by rfl) len16 edge15
  change lowJointValue 12 (coeff (R 15) 2) 1 k15=
    (coeff (R 16) 0,coeff (R 16) 1) at pair16
  have hq15 : (coeff (R 15) 2+k15)/10=1 := by omega
  have first16 := congrArg Prod.fst pair16
  have second16 := congrArg Prod.snd pair16
  change (12+1)%10+(12+(coeff (R 15) 2+k15)/10)%10=coeff (R 16) 0 at first16
  change (coeff (R 15) 2+(12+1)/10)%10+(coeff (R 15) 2+k15)%10=
    coeff (R 16) 1 at second16
  simp only [hq15,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first16 second16
  omega

/-- A standalone original right-cap orbit with phase12 prefix [2,0,4]
must follow the displayed head trace through its true moving22 frame.
The bounded second cells are consequences, not independently supplied
ports. All228 accepted edges remain in the premise; widths may vary. -/
theorem right228_phase12_prefix204_to_phase22_five
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=4) :
    coeff (R 16) 0=6 ∧
    coeff (R 17) 0=11 ∧
    coeff (R 18) 0=4 ∧
    coeff (R 19) 0=6 ∧
    coeff (R 20) 0=13 ∧
    coeff (R 21) 0=12 ∧
    coeff (R 22) 0=5 ∧
    9≤coeff (R 17) 1 ∧ 9≤coeff (R 19) 1 ∧ coeff (R 21) 1≤9 := by
  have first := phase12_to16 R h hw a12 b12 c12
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have start : (capA 0 R ret (16 : Fin 228) : Nat)=6 := by
    change (R 16).headD 0=6
    simpa only [coeff_zero] using first.1
  have trace := prefix_orbit_phase16_six_to_phase22_five
    (capA 0 R ret) (capB 0 R ret) orbit start
  change (R 17).headD 0=11 ∧ (R 18).headD 0=4 ∧
    (R 19).headD 0=6 ∧ (R 20).headD 0=13 ∧
    (R 21).headD 0=12 ∧ (R 22).headD 0=5 ∧
    9≤(R 17).tail.headD 0 ∧ 9≤(R 19).tail.headD 0 ∧
    (R 21).tail.headD 0≤9 at trace
  exact ⟨first.1,by simpa only [coeff_zero,coeff_one] using trace⟩


/-- A three-cell actual-row obstruction. The two high16 outputs retain
one shared suffix carry; no independent port assignment is used.
The phase22 consumed collar supplies the necessary head trace. -/
theorem right228_phase16_prefix699_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b16 : coeff (R 16) 1=9)
    (c16 : coeff (R 16) 2=9) : False := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have start : (capA 0 R ret (16 : Fin 228) : Nat)=6 := by
    change (R 16).headD 0=6
    simpa only [coeff_zero] using a16
  have trace := prefix_orbit_phase16_six_to_phase22_five
    (capA 0 R ret) (capB 0 R ret) orbit start
  change (R 17).headD 0=11 ∧ (R 18).headD 0=4 ∧
    (R 19).headD 0=6 ∧ (R 20).headD 0=13 ∧
    (R 21).headD 0=12 ∧ (R 22).headD 0=5 ∧
    9≤(R 17).tail.headD 0 ∧ 9≤(R 19).tail.headD 0 ∧
    (R 21).tail.headD 0≤9 at trace
  have ht :
      coeff (R 17) 0=11 ∧ coeff (R 18) 0=4 ∧
      coeff (R 19) 0=6 ∧ coeff (R 20) 0=13 ∧
      coeff (R 21) 0=12 ∧ coeff (R 22) 0=5 ∧
      9≤coeff (R 17) 1 ∧ 9≤coeff (R 19) 1 ∧
      coeff (R 21) 1≤9 := by
    simpa only [coeff_zero,coeff_one] using trace
  have a17 := ht.1
  have a18 := ht.2.1
  have a19 := ht.2.2.1
  have a20 := ht.2.2.2.1
  have b19lo := ht.2.2.2.2.2.2.2.1
  have hw2 (p : Fin 228) : 2≤(R p).length := by
    have hp := hw p
    omega
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  let T16 := (R 16).drop 3
  let k16 := exitCarry T16.reverse (tableFrame 16).highIn
  have bk16 : k16≤1 := actual_suffix_bound R h (16 : Fin 228) 3
  have row16 := split_three (R 16) (hw (16 : Fin 228))
  rw [a16,b16,c16] at row16
  change R 16=6::9::9::T16 at row16
  have edge16 := h 16 (by decide)
  change Accept (rightFrame (tableFrame 16) 1 5 10)
    ([14,14]++R 16) ([10,10]++R 17) at edge16
  rw [row16] at edge16
  have hb17 := actual_high_value (tableFrame 16) [14,14] (9::T16)
    ([10,10]++R 17) 6 9 1 5 10 3 (by rfl) (by rfl)
    (by have hz : 4<([10,10]++R (17 : Nat)).length := zlen (17 : Fin 228) 10; omega) edge16
  rw [reverse_exit] at hb17
  change highPairValue 6 9 1 ((9+k16)/10)=coeff (R 17) 1 at hb17
  have hc17 := actual_high_value (tableFrame 16) [14,14,6] T16
    ([10,10]++R 17) 9 9 1 5 10 4 (by rfl) (by rfl)
    (zlen (17 : Fin 228) 10) edge16
  change highPairValue 9 9 0 k16=coeff (R 17) 2 at hc17
  have pair17 :
      (coeff (R 17) 1=15 ∧ coeff (R 17) 2=18) ∨
      (coeff (R 17) 1=16 ∧ coeff (R 17) 2=9) := by
    rcases carry_cases k16 bk16 with zero|one
    · rw [zero] at hb17 hc17
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb17 hc17
      exact Or.inl ⟨hb17.symm,hc17.symm⟩
    · rw [one] at hb17 hc17
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb17 hc17
      exact Or.inr ⟨hb17.symm,hc17.symm⟩

  let T17 := (R 17).drop 3
  let k17 := exitCarry T17.reverse (tableFrame 17).highIn
  have bk17 : k17≤1 := actual_suffix_bound R h (17 : Fin 228) 3
  have row17 := split_three (R 17) (hw (17 : Fin 228))
  rw [a17] at row17
  change R 17=11::coeff (R 17) 1::coeff (R 17) 2::T17 at row17
  have edge17 := h 17 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 1 2)
    ([10,10]++R 17) ([2,2]++R 18) at edge17
  rw [row17] at edge17
  have pair18 := actual_low_value (tableFrame 17) [10,10,11] T17
    ([2,2]++R 18) (coeff (R 17) 1) (coeff (R 17) 2)
    1 1 2 3 (by rfl) (by rfl) (zlen (18 : Fin 228) 2) edge17
  change lowJointValue (coeff (R 17) 1) (coeff (R 17) 2) 1 k17=
    (coeff (R 18) 1,coeff (R 18) 2) at pair18
  have alternatives :
      coeff (R 18) 1=12 ∨ coeff (R 18) 1=13 ∨
      (coeff (R 18) 1=14 ∧ coeff (R 18) 2=0) := by
    rcases pair17 with branch|branch <;>
      rcases carry_cases k17 bk17 with carry|carry <;>
      rw [branch.1,branch.2,carry] at pair18 <;>
      simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at pair18 <;>
      omega
  have hp19 := right228_high_pair_projection R 0 h (18 : Fin 228) 0 (by rfl) hw2
  change HighPairAllowed (coeff (R 18) 0) (coeff (R 18) 1)
    (coeff (R 19) 1) at hp19
  rw [a18] at hp19
  rcases alternatives with twelve|thirteen|⟨fourteen,zero⟩
  · rw [twelve] at hp19
    simp [HighPairAllowed,highPairOutputs,highPairValue] at hp19
    omega
  · rw [thirteen] at hp19
    simp [HighPairAllowed,highPairOutputs,highPairValue] at hp19
    omega
  · rw [fourteen] at hp19
    have b19 : coeff (R 19) 1=9 := by
      simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp19
    have hc19 := right228_high_pair_projection R 0 h (18 : Fin 228) 1 (by rfl) hw
    change HighPairAllowed (coeff (R 18) 1) (coeff (R 18) 2)
      (coeff (R 19) 2) at hc19
    rw [fourteen,zero] at hc19
    have c19 : coeff (R 19) 2=5 := by
      simpa [HighPairAllowed,highPairOutputs,highPairValue] using hc19
    let T19 := (R 19).drop 3
    let k19 := exitCarry T19.reverse (tableFrame 19).highIn
    have bk19 : k19≤1 := actual_suffix_bound R h (19 : Fin 228) 3
    have row19 := split_three (R 19) (hw (19 : Fin 228))
    rw [a19,b19,c19] at row19
    change R 19=6::9::5::T19 at row19
    have edge19 := h 19 (by decide)
    change Accept (rightFrame (tableFrame 19) 0 4 8)
      ([4,4]++R 19) ([8,8]++R 20) at edge19
    rw [row19] at edge19
    have pair20 := actual_low_value (tableFrame 19) [4,4] (5::T19)
      ([8,8]++R 20) 6 9 0 4 8 2 (by rfl) (by rfl)
      (by have hz : 4<([8,8]++R (20 : Nat)).length := zlen (20 : Fin 228) 8; omega) edge19
    rw [reverse_exit] at pair20
    change lowJointValue 6 9 0 ((5+k19)/10)=
      (coeff (R 20) 0,coeff (R 20) 1) at pair20
    have inner : (5+k19)/10=0 := by omega
    have first20 := congrArg Prod.fst pair20
    change (6+0)%10+(6+(9+(5+k19)/10)/10)%10=coeff (R 20) 0 at first20
    simp only [inner,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first20
    omega


end N76RightPhaseTwelvePrefix204
#print axioms N76RightPhaseTwelvePrefix204.prefix_orbit_phase16_six_to_phase22_five
#print axioms N76RightPhaseTwelvePrefix204.right228_phase12_prefix204_to_phase22_five
#print axioms N76RightPhaseTwelvePrefix204.right228_phase16_prefix699_impossible
