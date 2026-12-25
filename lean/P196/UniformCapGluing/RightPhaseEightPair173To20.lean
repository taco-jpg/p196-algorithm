import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightPeriodSplit

/-!
Uncompiled symbolic propagation from phase8 pair(17,3).
Original LocalEdge hypotheses force phase12 pair(2,0): all alternate
head1 cases fail at the original moving15 collar. A separate actual-row
argument uses the same low9 suffix for both adjacent coefficients and
derives phase8 third9 or18, and selects9 under an upper bound10.
No packed-table evaluation, rank certificate, independent physical
carry, fixed common width, cap witness or actual196 entry is assumed.
All claims await a native canonical compile and official replay.
-/
namespace N76RightPhaseEightPair173To20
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


private theorem coeff_lt (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (j : Nat) : coeff (R t) j<19 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop j with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop j := by simp [he]
    have ha := hb a (List.mem_of_mem_drop hm)
    simp only [List.headD_cons]
    omega


private theorem edge8 (y z : Nat)
    (h : LocalEdge true false 8 17 3 y z) : y=16 ∧ z=11 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 17 3 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge9 (y z : Nat)
    (h : LocalEdge false false 16 16 11 y z) :
    y=14 ∧ (z=3 ∨ z=4) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 16 16 11 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge10 (b y z : Nat) (hb : b=3 ∨ b=4)
    (h : LocalEdge true false 14 14 b y z) : y=10 ∧ z=b+5 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 14 14 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge11 (b y z : Nat) (hb : b=8 ∨ b=9)
    (h : LocalEdge false false 10 10 b y z) :
    (b=9 ∧ y=2 ∧ z=0) ∨ (y=1 ∧ (z=9 ∨ z=17 ∨ z=18)) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 10 10 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge12_bad (b y z : Nat) (hb : b=9 ∨ b=17 ∨ b=18)
    (h : LocalEdge true false 2 1 b y z) : y=3 ∧ 9≤z ∧ z≤11 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 1 b y z h
  rcases hb with rfl|rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge13_bad (b y z : Nat) (_bl : 9≤b) (bu : b≤11)
    (h : LocalEdge false false 4 3 b y z) : 6≤y ∧ y≤7 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 4 3 b y z h
  have hc : (b+k)/10≤1 := by omega
  rcases carry_cases ((b+k)/10) hc with zero|one
  · rw [zero] at hy
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy
    omega
  · rw [one] at hy
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy
    omega

private theorem edge14_bad (a b y z : Nat)
    (al : 6≤a) (au : a≤7) (hb : b≤18)
    (h : LocalEdge true false 8 a b y z) : 14≤y ∧ y≤15 := by
  obtain ⟨k,hk,hy,_hz⟩ := high_arithmetic 8 a b y z h
  have hc : (b+k)/10≤1 := by omega
  have ha : (a+(b+k)/10)/10=0 := by omega
  simp only [ha,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
    Nat.add_zero,Nat.zero_add] at hy
  omega

private theorem moving15_forbids_fourteen_fifteen (a b y z : Nat)
    (al : 14≤a) (au : a≤15) (hb : b≤18)
    (h : LocalEdge false true 16 a b y z) : False := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have hc : (e+k)/10≤1 := by omega
  have hd : (b+(e+k)/10)/10≤1 := by omega
  have hbad : (a+1)%10+(a+(b+(e+k)/10)/10)%10≠14 := by omega
  simp [localStep,hbad] at hs

/-- Original two-cell prefix edges alone determine the phase9..12
pairs from phase8(17,3). The head1 alternatives fail at moving15. -/
theorem prefix_orbit_phase8_17_3_to_phase12_2_0
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (start : (A (8 : Fin 228) : Nat)=17 ∧ (B (8 : Fin 228) : Nat)=3) :
    ((A (9 : Fin 228) : Nat)=16 ∧ (B (9 : Fin 228) : Nat)=11) ∧
    ((A (10 : Fin 228) : Nat)=14 ∧ (B (10 : Fin 228) : Nat)=4) ∧
    ((A (11 : Fin 228) : Nat)=10 ∧ (B (11 : Fin 228) : Nat)=9) ∧
    ((A (12 : Fin 228) : Nat)=2 ∧ (B (12 : Fin 228) : Nat)=0) := by
  have h8 := h (8 : Fin 228)
  change LocalEdge true false 8 (A 8) (B 8) (A 9) (B 9) at h8
  rw [start.1,start.2] at h8
  have s8 := edge8 (A 9) (B 9) h8
  have h9 := h (9 : Fin 228)
  change LocalEdge false false 16 (A 9) (B 9) (A 10) (B 10) at h9
  rw [s8.1,s8.2] at h9
  have s9 := edge9 (A 10) (B 10) h9
  have h10 := h (10 : Fin 228)
  change LocalEdge true false 14 (A 10) (B 10) (A 11) (B 11) at h10
  rw [s9.1] at h10
  have s10 := edge10 (B 10) (A 11) (B 11) s9.2 h10
  have b11 : (B (11 : Fin 228) : Nat)=8 ∨ (B (11 : Fin 228) : Nat)=9 := by
    omega
  have h11 := h (11 : Fin 228)
  change LocalEdge false false 10 (A 11) (B 11) (A 12) (B 12) at h11
  rw [s10.1] at h11
  have s11 := edge11 (B 11) (A 12) (B 12) b11 h11
  rcases s11 with good|bad
  · have b10 : (B (10 : Fin 228) : Nat)=4 := by omega
    exact ⟨s8,⟨s9.1,b10⟩,⟨s10.1,good.1⟩,good.2⟩
  · have h12 := h (12 : Fin 228)
    change LocalEdge true false 2 (A 12) (B 12) (A 13) (B 13) at h12
    rw [bad.1] at h12
    have s12 := edge12_bad (B 12) (A 13) (B 13) bad.2 h12
    have h13 := h (13 : Fin 228)
    change LocalEdge false false 4 (A 13) (B 13) (A 14) (B 14) at h13
    rw [s12.1] at h13
    have s13 := edge13_bad (B 13) (A 14) (B 14) s12.2.1 s12.2.2 h13
    have h14 := h (14 : Fin 228)
    change LocalEdge true false 8 (A 14) (B 14) (A 15) (B 15) at h14
    have s14 := edge14_bad (A 14) (B 14) (A 15) (B 15)
      s13.1 s13.2 (Nat.le_of_lt_succ (B 14).isLt) h14
    have h15 := h (15 : Fin 228)
    change LocalEdge false true 16 (A 15) (B 15) (A 16) (B 16) at h15
    exact False.elim (moving15_forbids_fourteen_fifteen
      (A 15) (B 15) (A 16) (B 16)
      s14.1 s14.2 (Nat.le_of_lt_succ (B 15).isLt) h15)

/-- Physical version with all original228 edges and arbitrary widths>=3.
No third-cell value or root22 premise is required for this pair trace. -/
theorem right228_phase8_17_3_to_phase12_2_0
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3) :
    (coeff (R 9) 0=16 ∧ coeff (R 9) 1=11) ∧
    (coeff (R 10) 0=14 ∧ coeff (R 10) 1=4) ∧
    (coeff (R 11) 0=10 ∧ coeff (R 11) 1=9) ∧
    (coeff (R 12) 0=2 ∧ coeff (R 12) 1=0) := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have start :
      (capA 0 R ret (8 : Fin 228) : Nat)=17 ∧
      (capB 0 R ret (8 : Fin 228) : Nat)=3 := by
    change (R 8).headD 0=17 ∧ (R 8).tail.headD 0=3
    simpa only [coeff_zero,coeff_one] using And.intro a8 b8
  have trace := prefix_orbit_phase8_17_3_to_phase12_2_0
    (capA 0 R ret) (capB 0 R ret) orbit start
  change ((R 9).headD 0=16 ∧ (R 9).tail.headD 0=11) ∧
    ((R 10).headD 0=14 ∧ (R 10).tail.headD 0=4) ∧
    ((R 11).headD 0=10 ∧ (R 11).tail.headD 0=9) ∧
    ((R 12).headD 0=2 ∧ (R 12).tail.headD 0=0) at trace
  simpa only [coeff_zero,coeff_one] using trace


private theorem high3_third_options (q k y : Nat) (hq : q≤18) (hk : k≤1)
    (he : highPairValue 3 q 1 k=y) :
    y≤13 ∧ (12≤y → q=9 ∨ q=18) := by
  change q%10+(3+(q+k)/10)%10=y at he
  have hc : (q+k)/10≤1 := by omega
  have hm : (3+(q+k)/10)%10=3+(q+k)/10 := by omega
  rw [hm] at he
  have hmod : q%10<10 := Nat.mod_lt _ (by decide)
  constructor
  · omega
  · intro lower
    rcases carry_cases ((q+k)/10) hc with zero|one
    · rw [zero] at he
      have qsmall : q<10 := by omega
      rw [Nat.mod_eq_of_lt qsmall] at he
      exact Or.inl (by omega)
    · rw [one] at he
      by_cases nine : q=9
      · exact Or.inl nine
      · have qlarge : 10≤q := by omega
        have rem : q%10=q-10 := by omega
        rw [rem] at he
        exact Or.inr (by omega)

private theorem low11_four_third (q k y : Nat) (hq : q≤13) (hk : k≤1)
    (he : lowJointValue 11 q 1 k=(4,y)) :
    (q+k)/10=1 ∧ y≤8 ∧ (5≤y → 12≤q) := by
  have first := congrArg Prod.fst he
  have second := congrArg Prod.snd he
  change (11+1)%10+(11+(q+k)/10)%10=4 at first
  change (q+1)%10+(q+k)%10=y at second
  have hc : (q+k)/10≤1 := by omega
  have carry : (q+k)/10=1 := by
    rcases carry_cases ((q+k)/10) hc with zero|one
    · rw [zero] at first
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first <;> omega
    · exact one
  refine ⟨carry,?_,?_⟩
  · omega
  · intro lower
    omega

private theorem high4_small_third (q k y : Nat) (hq : q≤8) (hk : k≤1)
    (he : highPairValue 4 q 1 k=y) : y=q+4 := by
  have hc : (q+k)/10=0 := by omega
  change q%10+(4+(q+k)/10)%10=y at he
  rw [hc] at he
  have hm : q%10=q := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  simpa only [Nat.add_zero,Nat.reduceMod] using he.symm

private theorem low10_head_two_lower (q k z : Nat) (hq : q≤18) (hk : k≤1)
    (he : lowJointValue 10 9 1 ((q+k)/10)=(2,z)) : 9≤q := by
  have first := congrArg Prod.fst he
  change (10+1)%10+(10+(9+(q+k)/10)/10)%10=2 at first
  have hc : (q+k)/10≤1 := by omega
  rcases carry_cases ((q+k)/10) hc with zero|one
  · rw [zero] at first
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first <;> omega
  · omega

/-- Actual shared low9 carries strengthen the pair trace: phase8 third
is9 or18. The conclusion is not obtained by choosing independent ports
for the two low9 outputs. -/
theorem right228_phase8_17_3_third_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3) :
    coeff (R 8) 2=9 ∨ coeff (R 8) 2=18 := by
  have trace := right228_phase8_17_3_to_phase12_2_0 R h hw a8 b8
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  let T8 := (R 8).drop 3
  let k8 := exitCarry T8.reverse (tableFrame 8).highIn
  have bk8 : k8≤1 := actual_suffix_bound R h (8 : Fin 228) 3
  have row8 := split_three (R 8) (hw (8 : Fin 228))
  rw [a8,b8] at row8
  change R 8=17::3::coeff (R 8) 2::T8 at row8
  have edge8 := h 8 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 8 16)
    ([8,8]++R 8) ([16,16]++R 9) at edge8
  rw [row8] at edge8
  have e8 := actual_high_value (tableFrame 8) [8,8,17] T8
    ([16,16]++R 9) 3 (coeff (R 8) 2) 0 8 16 4
    (by rfl) (by rfl) (zlen (9 : Fin 228) 16) edge8
  change highPairValue 3 (coeff (R 8) 2) 1 k8=coeff (R 9) 2 at e8
  have out9 := high3_third_options _ _ _
    (Nat.le_of_lt_succ (coeff_lt R h (8 : Fin 228) 2)) bk8 e8

  let T9 := (R 9).drop 3
  let k9 := exitCarry T9.reverse (tableFrame 9).highIn
  have bk9 : k9≤1 := actual_suffix_bound R h (9 : Fin 228) 3
  have row9 := split_three (R 9) (hw (9 : Fin 228))
  rw [trace.1.1,trace.1.2] at row9
  change R 9=16::11::coeff (R 9) 2::T9 at row9
  have edge9 := h 9 (by decide)
  change Accept (rightFrame (tableFrame 9) 1 7 14)
    ([16,16]++R 9) ([14,14]++R 10) at edge9
  rw [row9] at edge9
  have e9 := actual_low_value (tableFrame 9) [16,16,16] T9
    ([14,14]++R 10) 11 (coeff (R 9) 2) 1 7 14 3
    (by rfl) (by rfl) (zlen (10 : Fin 228) 14) edge9
  change lowJointValue 11 (coeff (R 9) 2) 1 k9=
    (coeff (R 10) 1,coeff (R 10) 2) at e9
  rw [trace.2.1.2] at e9
  have out10 := low11_four_third _ _ _ out9.1 bk9 e9

  let T10 := (R 10).drop 3
  let k10 := exitCarry T10.reverse (tableFrame 10).highIn
  have bk10 : k10≤1 := actual_suffix_bound R h (10 : Fin 228) 3
  have row10 := split_three (R 10) (hw (10 : Fin 228))
  rw [trace.2.1.1,trace.2.1.2] at row10
  change R 10=14::4::coeff (R 10) 2::T10 at row10
  have edge10 := h 10 (by decide)
  change Accept (rightFrame (tableFrame 10) 1 5 10)
    ([14,14]++R 10) ([10,10]++R 11) at edge10
  rw [row10] at edge10
  have e10 := actual_high_value (tableFrame 10) [14,14,14] T10
    ([10,10]++R 11) 4 (coeff (R 10) 2) 1 5 10 4
    (by rfl) (by rfl) (zlen (11 : Fin 228) 10) edge10
  change highPairValue 4 (coeff (R 10) 2) 1 k10=coeff (R 11) 2 at e10
  have out11 := high4_small_third _ _ _ out10.2.1 bk10 e10

  let T11 := (R 11).drop 3
  let k11 := exitCarry T11.reverse (tableFrame 11).highIn
  have bk11 : k11≤1 := actual_suffix_bound R h (11 : Fin 228) 3
  have row11 := split_three (R 11) (hw (11 : Fin 228))
  rw [trace.2.2.1.1,trace.2.2.1.2] at row11
  change R 11=10::9::coeff (R 11) 2::T11 at row11
  have edge11 := h 11 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 1 2)
    ([10,10]++R 11) ([2,2]++R 12) at edge11
  rw [row11] at edge11
  have e11 := actual_low_value (tableFrame 11) [10,10] (coeff (R 11) 2::T11)
    ([2,2]++R 12) 10 9 1 1 2 2
    (by rfl) (by rfl) (by have hz : 4<([2,2]++R (12 : Nat)).length := zlen (12 : Fin 228) 2; omega) edge11
  rw [reverse_exit] at e11
  change lowJointValue 10 9 1 ((coeff (R 11) 2+k11)/10)=
    (coeff (R 12) 0,coeff (R 12) 1) at e11
  rw [trace.2.2.2.1] at e11
  have q11bound : coeff (R 11) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h (11 : Fin 228) 2)
  have lower11 := low10_head_two_lower _ _ _ q11bound bk11 e11
  have lower10 : 5≤coeff (R 10) 2 := by omega
  exact out9.2 (out10.2.2 lower10)

/-- An independently established upper bound10 selects the actual
third9 alternative; it does not supply a missing orbit or rank premise. -/
theorem right228_phase8_17_3_third_eq_nine_of_le_ten
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (upper : coeff (R 8) 2≤10) : coeff (R 8) 2=9 := by
  rcases right228_phase8_17_3_third_options R h hw a8 b8 with nine|eighteen
  · exact nine
  · omega

end N76RightPhaseEightPair173To20
#print axioms N76RightPhaseEightPair173To20.prefix_orbit_phase8_17_3_to_phase12_2_0
#print axioms N76RightPhaseEightPair173To20.right228_phase8_17_3_to_phase12_2_0
#print axioms N76RightPhaseEightPair173To20.right228_phase8_17_3_third_options
#print axioms N76RightPhaseEightPair173To20.right228_phase8_17_3_third_eq_nine_of_le_ten
