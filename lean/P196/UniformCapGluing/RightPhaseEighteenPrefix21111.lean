import P196.UniformCapGluing.RightPhaseTwentyThreePrefix1013
import P196.UniformCapGluing.RightPhaseTwentyThreePair1014

/-!
SOURCE ONLY, UNCOMPILED.
For a standalone original Right228 R0 with variable widths at least4,
the actual phase18 prefix[2,11,11] cannot have both actual drop3 reverse
carries at phases19 and20 equal to1. The fourth coefficient at phase19
is bounded by11, not by9. The two shared carry premises then force
the fourth coefficients at phases19,20,21 to9. The actual phase21
carry0 alternative reaches phase23[10,13,7/8], and carry1 reaches
phase23 pair[10,14]. Both use their existing source-only exclusions.
Every suffix retains its actual tableFrame.highIn. There is no rank
premise, independent exterior port, common width, full-cap exclusion,
Prefix5915 premise, solver result or actual196 entry claim.
-/
namespace N76RightPhaseEighteenPrefix21111
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseTwentyThreePrefix1013 N76RightPhaseTwentyThreePair1014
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

/- Exact reused private support: high_arithmetic. -/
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

/- Exact reused private support: low_arithmetic. -/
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

/- Exact reused private support: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact reused private support: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact reused private support: actual_local_edge. -/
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

/- Exact reused private support: split_four. -/
private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem high11_fourth_upper (x k y : Nat)
    (hx : x≤18) (hk : k≤1)
    (he : highPairValue 11 x 1 k=y) : y≤11 := by
  have hq : (x+k)/10≤1 := by omega
  have hm := Nat.mod_lt (x+1) (show 0<10 by decide)
  rcases carry_cases ((x+k)/10) hq with h0|h1
  · simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,h0,
      Nat.reduceMod,Nat.add_zero] at he
    omega
  · simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,h1,
      Nat.reduceMod,Nat.add_zero] at he
    omega

private theorem shared_one19_one20_fourth
    (d19 d20 d21 l19 l20 : Nat)
    (hu19 : d19≤11) (hl19 : l19≤1) (hl20 : l20≤1)
    (div19 : (d19+l19)/10=1) (div20 : (d20+l20)/10=1)
    (e19 : lowJointValue 4 d19 0 l19=(9,d20))
    (e20 : highPairValue 9 d20 0 l20=d21) :
    d19=9 ∧ l19=1 ∧ d20=9 ∧ l20=1 ∧ d21=9 := by
  have snd19 := congrArg Prod.snd e19
  change N76RightLowPairProjection.lowPairValue 4 d19 0 l19=d20 at snd19
  have range : d19=9 ∨ d19=10 ∨ d19=11 := by omega
  rcases range with h9|h10|h11
  · have one19 : l19=1 := by omega
    rw [h9,one19] at snd19
    have nine20 : d20=9 := by
      simpa only [N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using snd19.symm
    have one20 : l20=1 := by omega
    rw [nine20,one20] at e20
    have nine21 : d21=9 := by
      simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using e20.symm
    exact ⟨h9,one19,nine20,one20,nine21⟩
  · rw [h10] at snd19
    rcases carry_cases l19 hl19 with h0|h1
    · rw [h0] at snd19
      simp only [N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at snd19
      omega
    · rw [h1] at snd19
      simp only [N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at snd19
      omega
  · rw [h11] at snd19
    rcases carry_cases l19 hl19 with h0|h1
    · rw [h0] at snd19
      simp only [N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at snd19
      omega
    · rw [h1] at snd19
      simp only [N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at snd19
      omega

/-- The two premises are the actual reverse exits of the same physical
phase19 and phase20 suffixes, each with its own tableFrame.highIn. -/
theorem right228_phase18_prefix21111_not_both_carries_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a18 : coeff (R 18) 0=2) (b18 : coeff (R 18) 1=11)
    (c18 : coeff (R 18) 2=11)
    (in19 : exitCarry ((R 19).drop 3).reverse (tableFrame 19).highIn=1)
    (in20 : exitCarry ((R 20).drop 3).reverse (tableFrame 20).highIn=1) : False := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by
    have hp := hw p
    omega
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw3 p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have zlen4 (p : Fin 228) (v : Nat) : 5<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let T18 := (R 18).drop 3
  let T19 := (R 19).drop 3
  let T20 := (R 20).drop 3
  let T21 := (R 21).drop 3
  let T22 := (R 22).drop 3
  let k18 := exitCarry T18.reverse (tableFrame 18).highIn
  let k19 := exitCarry T19.reverse (tableFrame 19).highIn
  let k20 := exitCarry T20.reverse (tableFrame 20).highIn
  let k21 := exitCarry T21.reverse (tableFrame 21).highIn
  let k22 := exitCarry T22.reverse (tableFrame 22).highIn
  have hk18 : k18≤1 := actual_suffix_bound R h (18 : Fin 228) 3
  have hk21 : k21≤1 := actual_suffix_bound R h (21 : Fin 228) 3
  have hk22 : k22≤1 := actual_suffix_bound R h (22 : Fin 228) 3
  have one19 : k19=1 := in19
  have one20 : k20=1 := in20

  have local18 := actual_local_edge R h hw3 (18 : Fin 228)
  change LocalEdge true false 2 (coeff (R 18) 0) (coeff (R 18) 1)
    (coeff (R 19) 0) (coeff (R 19) 1) at local18
  rw [a18,b18] at local18
  have a19 : coeff (R 19) 0=4 := by
    obtain ⟨j,hj,hy,_hz⟩ := high_arithmetic 2 2 11 _ _ local18
    rcases carry_cases j hj with h0|h1
    · rw [h0] at hy
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
      omega
    · rw [h1] at hy
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
      omega
  have row18 := split_three (R 18) (hw3 (18 : Fin 228))
  rw [a18,b18,c18] at row18
  change R 18=2::11::11::T18 at row18
  have edge18 := h 18 (by decide)
  change Accept (rightFrame (tableFrame 18) 0 2 4)
    ([2,2]++R 18) ([4,4]++R 19) at edge18
  have cap18 := edge18
  rw [row18] at edge18
  have e18b := actual_high_value (tableFrame 18) [2,2] (11::T18)
    ([4,4]++R 19) 2 11 0 2 4 3
    (by rfl) (by rfl)
    (by have hz : 4<([4,4]++R (19 : Nat)).length := zlen (19 : Fin 228) 4; omega)
    edge18
  rw [reverse_exit] at e18b
  change highPairValue 2 11 0 ((11+k18)/10)=coeff (R 19) 1 at e18b
  have quotient18 : (11+k18)/10=1 := by omega
  rw [quotient18] at e18b
  have b19 : coeff (R 19) 1=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using e18b.symm
  have e18c := actual_high_value (tableFrame 18) [2,2,2] T18
    ([4,4]++R 19) 11 11 0 2 4 4
    (by rfl) (by rfl) (zlen (19 : Fin 228) 4) edge18
  change highPairValue 11 11 0 k18=coeff (R 19) 2 at e18c
  have c19 : coeff (R 19) 2=4 := by
    rcases carry_cases k18 hk18 with h0|h1
    · rw [h0] at e18c
      simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using e18c.symm
    · rw [h1] at e18c
      simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using e18c.symm

  have local19 := actual_local_edge R h hw3 (19 : Fin 228)
  change LocalEdge false false 4 (coeff (R 19) 0) (coeff (R 19) 1)
    (coeff (R 20) 0) (coeff (R 20) 1) at local19
  rw [a19,b19] at local19
  have a20 : coeff (R 20) 0=8 := by
    obtain ⟨j,hj,hy,_hz⟩ := low_arithmetic 4 4 4 _ _ local19
    rcases carry_cases j hj with h0|h1
    · rw [h0] at hy
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
      omega
    · rw [h1] at hy
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
      omega
  have row19 := split_three (R 19) (hw3 (19 : Fin 228))
  rw [a19,b19,c19] at row19
  change R 19=4::4::4::T19 at row19
  have edge19 := h 19 (by decide)
  change Accept (rightFrame (tableFrame 19) 0 4 8)
    ([4,4]++R 19) ([8,8]++R 20) at edge19
  rw [row19] at edge19
  have e19 := actual_low_value (tableFrame 19) [4,4,4] T19
    ([8,8]++R 20) 4 4 0 4 8 3
    (by rfl) (by rfl) (zlen (20 : Fin 228) 8) edge19
  change lowJointValue 4 4 0 k19=
    (coeff (R 20) 1,coeff (R 20) 2) at e19
  rw [one19] at e19
  have pair20 : (8,9)=(coeff (R 20) 1,coeff (R 20) 2) := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using e19
  have b20 : coeff (R 20) 1=8 := (congrArg Prod.fst pair20).symm
  have c20 : coeff (R 20) 2=9 := (congrArg Prod.snd pair20).symm

  have local20 := actual_local_edge R h hw3 (20 : Fin 228)
  change LocalEdge true false 8 (coeff (R 20) 0) (coeff (R 20) 1)
    (coeff (R 21) 0) (coeff (R 21) 1) at local20
  rw [a20,b20] at local20
  have pair21 : coeff (R 21) 0=16 ∧ coeff (R 21) 1=16 := by
    obtain ⟨j,hj,hy,hz⟩ := high_arithmetic 8 8 8 _ _ local20
    rcases carry_cases j hj with h0|h1
    · rw [h0] at hy hz
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
      omega
    · rw [h1] at hy hz
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
      omega
  obtain ⟨a21,b21⟩ := pair21
  have row20 := split_three (R 20) (hw3 (20 : Fin 228))
  rw [a20,b20,c20] at row20
  change R 20=8::8::9::T20 at row20
  have edge20 := h 20 (by decide)
  change Accept (rightFrame (tableFrame 20) 0 8 16)
    ([8,8]++R 20) ([16,16]++R 21) at edge20
  rw [row20] at edge20
  have e20c := actual_high_value (tableFrame 20) [8,8,8] T20
    ([16,16]++R 21) 8 9 0 8 16 4
    (by rfl) (by rfl) (zlen (21 : Fin 228) 16) edge20
  change highPairValue 8 9 0 k20=coeff (R 21) 2 at e20c
  rw [one20] at e20c
  have c21 : coeff (R 21) 2=18 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using e20c.symm

  have local21 := actual_local_edge R h hw3 (21 : Fin 228)
  change LocalEdge false false 16 (coeff (R 21) 0) (coeff (R 21) 1)
    (coeff (R 22) 0) (coeff (R 22) 1) at local21
  rw [a21,b21] at local21
  have a22 : coeff (R 22) 0=14 := by
    obtain ⟨j,hj,hy,_hz⟩ := low_arithmetic 16 16 16 _ _ local21
    rcases carry_cases j hj with h0|h1
    · rw [h0] at hy
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
      omega
    · rw [h1] at hy
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
      omega
  have row21 := split_three (R 21) (hw3 (21 : Fin 228))
  rw [a21,b21,c21] at row21
  change R 21=16::16::18::T21 at row21
  have edge21 := h 21 (by decide)
  change Accept (rightFrame (tableFrame 21) 1 7 14)
    ([16,16]++R 21) ([14,14]++R 22) at edge21
  rw [row21] at edge21
  have e21 := actual_low_value (tableFrame 21) [16,16,16] T21
    ([14,14]++R 22) 16 18 1 7 14 3
    (by rfl) (by rfl) (zlen (22 : Fin 228) 14) edge21
  change lowJointValue 16 18 1 k21=
    (coeff (R 22) 1,coeff (R 22) 2) at e21
  have pair22 : coeff (R 22) 1=14 ∧ coeff (R 22) 2=17+k21 := by
    rcases carry_cases k21 hk21 with h0|h1
    · rw [h0] at e21
      simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        Prod.mk.injEq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at e21
      omega
    · rw [h1] at e21
      simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        Prod.mk.injEq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at e21
      omega
  obtain ⟨b22,c22formula⟩ := pair22
  have row22 := split_three (R 22) (hw3 (22 : Fin 228))
  rw [a22,b22] at row22
  change R 22=14::14::coeff (R 22) 2::T22 at row22
  have edge22 := h 22 (by decide)
  change Accept (rightFrame (tableFrame 22) 1 5 10)
    ([14,14]++R 22) ([10,10]++R 23) at edge22
  rw [row22] at edge22
  have e22a := actual_high_value (tableFrame 22) [14,14]
    (coeff (R 22) 2::T22) ([10,10]++R 23) 14 14 1 5 10 2
    (by rfl) (by rfl)
    (by have hz : 4<([10,10]++R (23 : Nat)).length := zlen (23 : Fin 228) 10; omega)
    edge22
  rw [reverse_exit] at e22a
  change highPairValue 14 14 1 ((coeff (R 22) 2+k22)/10)=
    coeff (R 23) 0 at e22a
  have quotient22 : (coeff (R 22) 2+k22)/10=1 := by omega
  rw [quotient22] at e22a
  have a23 : coeff (R 23) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using e22a.symm
  have e22b := actual_high_value (tableFrame 22) [14,14,14] T22
    ([10,10]++R 23) 14 (coeff (R 22) 2) 1 5 10 3
    (by rfl) (by rfl)
    (by have hz : 4<([10,10]++R (23 : Nat)).length := zlen (23 : Fin 228) 10; omega)
    edge22
  change highPairValue 14 (coeff (R 22) 2) 1 k22=
    coeff (R 23) 1 at e22b
  rw [c22formula] at e22b
  have b23formula : coeff (R 23) 1=13+k21 := by
    rcases carry_cases k21 hk21 with h21|h21 <;>
      rcases carry_cases k22 hk22 with h22|h22
    all_goals rw [h21,h22] at e22b
    all_goals simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] at e22b
    all_goals omega

  by_cases zero21 : k21=0
  · let U18 := (R 18).drop 4
    let U19 := (R 19).drop 4
    let U20 := (R 20).drop 4
    let U21 := (R 21).drop 4
    let U22 := (R 22).drop 4
    let l18 := exitCarry U18.reverse (tableFrame 18).highIn
    let l19 := exitCarry U19.reverse (tableFrame 19).highIn
    let l20 := exitCarry U20.reverse (tableFrame 20).highIn
    let l21 := exitCarry U21.reverse (tableFrame 21).highIn
    let l22 := exitCarry U22.reverse (tableFrame 22).highIn
    have hl18 : l18≤1 := actual_suffix_bound R h (18 : Fin 228) 4
    have hl19 : l19≤1 := actual_suffix_bound R h (19 : Fin 228) 4
    have hl20 : l20≤1 := actual_suffix_bound R h (20 : Fin 228) 4
    have hl21 : l21≤1 := actual_suffix_bound R h (21 : Fin 228) 4
    have hl22 : l22≤1 := actual_suffix_bound R h (22 : Fin 228) 4
    have four18 := split_four (R 18) (hw (18 : Fin 228))
    have four19 := split_four (R 19) (hw (19 : Fin 228))
    have four20 := split_four (R 20) (hw (20 : Fin 228))
    have four21 := split_four (R 21) (hw (21 : Fin 228))
    have four22 := split_four (R 22) (hw (22 : Fin 228))
    have tail18 : T18=coeff (R 18) 3::U18 :=
      congrArg (fun W : List Nat => W.drop 3) four18
    have tail19 : T19=coeff (R 19) 3::U19 :=
      congrArg (fun W : List Nat => W.drop 3) four19
    have tail20 : T20=coeff (R 20) 3::U20 :=
      congrArg (fun W : List Nat => W.drop 3) four20
    have tail21 : T21=coeff (R 21) 3::U21 :=
      congrArg (fun W : List Nat => W.drop 3) four21
    have tail22 : T22=coeff (R 22) 3::U22 :=
      congrArg (fun W : List Nat => W.drop 3) four22
    have div19 : (coeff (R 19) 3+l19)/10=1 := by
      calc
        (coeff (R 19) 3+l19)/10=k19 := by
          change (coeff (R 19) 3+exitCarry U19.reverse (tableFrame 19).highIn)/10=
            exitCarry T19.reverse (tableFrame 19).highIn
          rw [tail19,reverse_exit]
        _=1 := one19
    have div20 : (coeff (R 20) 3+l20)/10=1 := by
      calc
        (coeff (R 20) 3+l20)/10=k20 := by
          change (coeff (R 20) 3+exitCarry U20.reverse (tableFrame 20).highIn)/10=
            exitCarry T20.reverse (tableFrame 20).highIn
          rw [tail20,reverse_exit]
        _=1 := one20
    have div21 : (coeff (R 21) 3+l21)/10=k21 := by
      change (coeff (R 21) 3+exitCarry U21.reverse (tableFrame 21).highIn)/10=
        exitCarry T21.reverse (tableFrame 21).highIn
      rw [tail21,reverse_exit]
    have d18bound : coeff (R 18) 3≤18 := by
      have hm : coeff (R 18) 3∈T18 := by
        rw [tail18]
        simp
      exact cap18.1 _ (List.mem_append_right _ (List.mem_of_mem_drop hm))
    have edge18four := edge18
    rw [tail18] at edge18four
    have e18d := actual_high_value (tableFrame 18) [2,2,2,11] U18
      ([4,4]++R 19) 11 (coeff (R 18) 3) 0 2 4 5
      (by rfl) (by rfl) (zlen4 (19 : Fin 228) 4) edge18four
    change highPairValue 11 (coeff (R 18) 3) 1 l18=coeff (R 19) 3 at e18d
    have d19upper := high11_fourth_upper
      (coeff (R 18) 3) l18 (coeff (R 19) 3) d18bound hl18 e18d
    have edge19four := edge19
    rw [tail19] at edge19four
    have e19d := actual_low_value (tableFrame 19) [4,4,4,4] U19
      ([8,8]++R 20) 4 (coeff (R 19) 3) 0 4 8 4
      (by rfl) (by rfl) (zlen4 (20 : Fin 228) 8) edge19four
    change lowJointValue 4 (coeff (R 19) 3) 0 l19=
      (coeff (R 20) 2,coeff (R 20) 3) at e19d
    rw [c20] at e19d
    have edge20four := edge20
    rw [tail20] at edge20four
    have e20d := actual_high_value (tableFrame 20) [8,8,8,8] U20
      ([16,16]++R 21) 9 (coeff (R 20) 3) 0 8 16 5
      (by rfl) (by rfl) (zlen4 (21 : Fin 228) 16) edge20four
    change highPairValue 9 (coeff (R 20) 3) 0 l20=coeff (R 21) 3 at e20d
    obtain ⟨_d19nine,_l19one,_d20nine,_l20one,d21nine⟩ :=
      shared_one19_one20_fourth
        (coeff (R 19) 3) (coeff (R 20) 3) (coeff (R 21) 3) l19 l20
        d19upper hl19 hl20 div19 div20 e19d e20d
    have l21zero : l21=0 := by omega
    have edge21four := edge21
    rw [tail21] at edge21four
    have e21d := actual_low_value (tableFrame 21) [16,16,16,16] U21
      ([14,14]++R 22) 18 (coeff (R 21) 3) 1 7 14 4
      (by rfl) (by rfl) (zlen4 (22 : Fin 228) 14) edge21four
    change lowJointValue 18 (coeff (R 21) 3) 1 l21=
      (coeff (R 22) 2,coeff (R 22) 3) at e21d
    have e21snd := congrArg Prod.snd e21d
    change N76RightLowPairProjection.lowPairValue 18 (coeff (R 21) 3) 1 l21=
      coeff (R 22) 3 at e21snd
    rw [d21nine,l21zero] at e21snd
    have d22nine : coeff (R 22) 3=9 := by
      simpa only [N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using e21snd.symm
    have c22seventeen : coeff (R 22) 2=17 := by omega
    have edge22four := edge22
    rw [tail22] at edge22four
    have e22c := actual_high_value (tableFrame 22) [14,14,14,14] U22
      ([10,10]++R 23) (coeff (R 22) 2) (coeff (R 22) 3) 1 5 10 4
      (by rfl) (by rfl) (zlen (23 : Fin 228) 10) edge22four
    change highPairValue (coeff (R 22) 2) (coeff (R 22) 3) 1 l22=
      coeff (R 23) 2 at e22c
    rw [c22seventeen,d22nine] at e22c
    have c23choices : coeff (R 23) 2=7 ∨ coeff (R 23) 2=8 := by
      rcases carry_cases l22 hl22 with h0|h1
      · rw [h0] at e22c
        simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.add_zero] at e22c
        omega
      · rw [h1] at e22c
        simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.add_zero] at e22c
        omega
    have b23thirteen : coeff (R 23) 1=13 := by omega
    exact right228_phase23_prefix1013_third_seven_eight_impossible
      R h hw3 a23 b23thirteen c23choices
  · have k21one : k21=1 := by omega
    have b23fourteen : coeff (R 23) 1=14 := by omega
    exact right228_phase23_ne_10_14 R h hw3 a23 b23fourteen

end N76RightPhaseEighteenPrefix21111
#print axioms N76RightPhaseEighteenPrefix21111.right228_phase18_prefix21111_not_both_carries_one
