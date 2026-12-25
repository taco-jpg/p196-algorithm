import P196.UniformCapGluing.RightPhaseSixteenFiveToTwentyTwo
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED.
The actual phase16 pair(5,17) has a shared-suffix obstruction that is
not asserted for the two-cell relaxation alone. Original local edges fix
the phase17..20 first two cells. Three actual scalar projections and one
actual aligned pair then force incompatible phase19 reverse carries.
All rows and reverse carries come from one original Right228 R0 family.
The source-only head16=5 trace remains an explicit imported dependency.
No rank certificate, q14, fixed common width or cap-existence claim.
-/
namespace N76RightPhaseSixteenPair517
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseSixteenFiveToTwentyTwo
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

private theorem edge16 (y z : Nat)
    (h : LocalEdge true false 14 5 17 y z) : y=10 ∧ z=13 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 14 5 17 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge17 (y z : Nat)
    (h : LocalEdge false false 10 10 13 y z) :
    y=2 ∧ (z=7 ∨ z=8) := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 10 10 13 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem edge18 (b y z : Nat) (hb : b=7 ∨ b=8) (zu : z≤9)
    (h : LocalEdge true false 2 2 b y z) : b=7 ∧ y=4 ∧ z=9 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 2 b y z h
  rcases hb with rfl|rfl <;> rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hy hz
    omega

private theorem prefix517_trace
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (start : (A (16 : Fin 228) : Nat)=5 ∧ (B (16 : Fin 228) : Nat)=17) :
    ((A (17 : Fin 228) : Nat)=10 ∧ (B (17 : Fin 228) : Nat)=13) ∧
    ((A (18 : Fin 228) : Nat)=2 ∧ (B (18 : Fin 228) : Nat)=7) ∧
    ((A (19 : Fin 228) : Nat)=4 ∧ (B (19 : Fin 228) : Nat)=9) ∧
    (A (20 : Fin 228) : Nat)=8 := by
  obtain ⟨_,_,_,a20,_,_,_,bound19,_⟩ :=
    prefix_orbit_phase16_five_to_phase22_fourteen A B h start.1
  have h16 := h (16 : Fin 228)
  change LocalEdge true false 14 (A 16) (B 16) (A 17) (B 17) at h16
  rw [start.1,start.2] at h16
  have s16 := edge16 _ _ h16
  have h17 := h (17 : Fin 228)
  change LocalEdge false false 10 (A 17) (B 17) (A 18) (B 18) at h17
  rw [s16.1,s16.2] at h17
  have s17 := edge17 _ _ h17
  have h18 := h (18 : Fin 228)
  change LocalEdge true false 2 (A 18) (B 18) (A 19) (B 19) at h18
  rw [s17.1] at h18
  have s18 := edge18 _ _ _ s17.2 bound19 h18
  exact ⟨s16,⟨s17.1,s18.1⟩,⟨s18.2.1,s18.2.2⟩,a20⟩

private theorem shared517_contradiction
    (c16 c17 c18 c19 b20 k16 k17 k18 k19 : Nat)
    (bc16 : c16≤18) (bc17 : c17≤18) (bc18 : c18≤18) (bc19 : c19≤18)
    (bk16 : k16≤1) (bk17 : k17≤1) (bk18 : k18≤1) (bk19 : k19≤1)
    (e16 : highPairValue 17 c16 0 k16=c17)
    (e17 : lowJointValue 13 c17 1 k17=(7,c18))
    (e18 : highPairValue 7 c18 0 k18=c19)
    (e19 : lowJointValue 4 9 0 ((c19+k19)/10)=(8,b20)) : False := by
  have q16bound : (c16+k16)/10≤1 := by omega
  have c17low : 7≤c17 := by
    rcases carry_cases ((c16+k16)/10) q16bound with zero|one
    · simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,zero,
        Nat.reduceMod,Nat.add_zero] at e16
      omega
    · simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,one,
        Nat.reduceMod,Nat.add_zero] at e16
      omega
  have q17bound : (c17+k17)/10≤1 := by omega
  have e17first :
      4+(13+(c17+k17)/10)%10=7 := by
    simpa only [lowJointValue,Prod.fst,Nat.reduceAdd,Nat.reduceMod]
      using congrArg Prod.fst e17
  have q17zero : (c17+k17)/10=0 := by
    rcases carry_cases ((c17+k17)/10) q17bound with zero|one
    · exact zero
    · rw [one] at e17first
      simp only [Nat.reduceAdd,Nat.reduceMod] at e17first
      omega
  have c17plus : c17+k17≤9 := by omega
  have e17second : (c17+1)%10+(c17+k17)%10=c18 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.snd,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg Prod.snd e17
  have c18cases : c18=9 ∨ (15≤c18 ∧ c18≤18) := by
    by_cases nine : c17=9
    · have kzero : k17=0 := by omega
      rw [nine,kzero] at e17second
      simp only [Nat.reduceAdd,Nat.reduceMod] at e17second
      exact Or.inl e17second.symm
    · have leftSmall : c17+1<10 := by omega
      have rightSmall : c17+k17<10 := by omega
      rw [Nat.mod_eq_of_lt leftSmall,Nat.mod_eq_of_lt rightSmall] at e17second
      right
      omega
  have c19large : 13≤c19 := by
    rcases c18cases with nine|large
    · rw [nine] at e18
      rcases carry_cases k18 bk18 with rfl|rfl
      all_goals
        simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.add_zero] at e18
        omega
    · have q18one : (c18+k18)/10=1 := by omega
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.add_zero,q18one,Nat.reduceMod] at e18
      omega
  have q19one : (c19+k19)/10=1 := by omega
  rw [q19one] at e19
  simp [lowJointValue] at e19

/-- The pair(5,17) is impossible for actual original rows. The shared
third cells and their real inward suffix carries are essential; no
impossibility of the independent-port prefix relaxation is asserted. -/
theorem right228_phase16_ne_5_17
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) :
    ¬ (coeff (R 16) 0=5 ∧ coeff (R 16) 1=17) := by
  intro start
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have initial :
      (capA 0 R ret (16 : Fin 228) : Nat)=5 ∧
      (capB 0 R ret (16 : Fin 228) : Nat)=17 := by
    change (R 16).headD 0=5 ∧ (R 16).tail.headD 0=17
    simpa only [coeff_zero,coeff_one] using start
  have rawtrace := prefix517_trace (capA 0 R ret) (capB 0 R ret) orbit initial
  change ((R 17).headD 0=10 ∧ (R 17).tail.headD 0=13) ∧
    ((R 18).headD 0=2 ∧ (R 18).tail.headD 0=7) ∧
    ((R 19).headD 0=4 ∧ (R 19).tail.headD 0=9) ∧
    (R 20).headD 0=8 at rawtrace
  have trace :
      (coeff (R 17) 0=10 ∧ coeff (R 17) 1=13) ∧
      (coeff (R 18) 0=2 ∧ coeff (R 18) 1=7) ∧
      (coeff (R 19) 0=4 ∧ coeff (R 19) 1=9) ∧
      coeff (R 20) 0=8 := by
    simpa only [coeff_zero,coeff_one] using rawtrace
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have cbound (p : Fin 228) : coeff (R p) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h p 2)
  let T16 := (R 16).drop 3
  let T17 := (R 17).drop 3
  let T18 := (R 18).drop 3
  let T19 := (R 19).drop 3
  let k16 := exitCarry T16.reverse (tableFrame 16).highIn
  let k17 := exitCarry T17.reverse (tableFrame 17).highIn
  let k18 := exitCarry T18.reverse (tableFrame 18).highIn
  let k19 := exitCarry T19.reverse (tableFrame 19).highIn
  have bk16 : k16≤1 := actual_suffix_bound R h (16 : Fin 228) 3
  have bk17 : k17≤1 := actual_suffix_bound R h (17 : Fin 228) 3
  have bk18 : k18≤1 := actual_suffix_bound R h (18 : Fin 228) 3
  have bk19 : k19≤1 := actual_suffix_bound R h (19 : Fin 228) 3

  have row16 := split_three (R 16) (hw (16 : Fin 228))
  rw [start.1,start.2] at row16
  change R 16=5::17::coeff (R 16) 2::T16 at row16
  have edge16 := h 16 (by decide)
  change Accept (rightFrame (tableFrame 16) 1 5 10)
    ([14,14]++R 16) ([10,10]++R 17) at edge16
  rw [row16] at edge16
  have e16 := actual_high_value (tableFrame 16) [14,14,5]
    T16 ([10,10]++R 17) 17 (coeff (R 16) 2) 1 5 10 4
    (by rfl) (by rfl) (zlen (17 : Fin 228) 10) edge16
  change highPairValue 17 (coeff (R 16) 2) 0 k16=coeff (R 17) 2 at e16

  have row17 := split_three (R 17) (hw (17 : Fin 228))
  rw [trace.1.1,trace.1.2] at row17
  change R 17=10::13::coeff (R 17) 2::T17 at row17
  have edge17 := h 17 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 1 2)
    ([10,10]++R 17) ([2,2]++R 18) at edge17
  rw [row17] at edge17
  have e17 := actual_low_value (tableFrame 17) [10,10,10]
    T17 ([2,2]++R 18) 13 (coeff (R 17) 2) 1 1 2 3
    (by rfl) (by rfl) (zlen (18 : Fin 228) 2) edge17
  change lowJointValue 13 (coeff (R 17) 2) 1 k17=
    (coeff (R 18) 1,coeff (R 18) 2) at e17
  rw [trace.2.1.2] at e17

  have row18 := split_three (R 18) (hw (18 : Fin 228))
  rw [trace.2.1.1,trace.2.1.2] at row18
  change R 18=2::7::coeff (R 18) 2::T18 at row18
  have edge18 := h 18 (by decide)
  change Accept (rightFrame (tableFrame 18) 0 2 4)
    ([2,2]++R 18) ([4,4]++R 19) at edge18
  rw [row18] at edge18
  have e18 := actual_high_value (tableFrame 18) [2,2,2]
    T18 ([4,4]++R 19) 7 (coeff (R 18) 2) 0 2 4 4
    (by rfl) (by rfl) (zlen (19 : Fin 228) 4) edge18
  change highPairValue 7 (coeff (R 18) 2) 0 k18=coeff (R 19) 2 at e18

  have row19 := split_three (R 19) (hw (19 : Fin 228))
  rw [trace.2.2.1.1,trace.2.2.1.2] at row19
  change R 19=4::9::coeff (R 19) 2::T19 at row19
  have edge19 := h 19 (by decide)
  change Accept (rightFrame (tableFrame 19) 0 4 8)
    ([4,4]++R 19) ([8,8]++R 20) at edge19
  rw [row19] at edge19
  have e19 := actual_low_value (tableFrame 19) [4,4]
    (coeff (R 19) 2::T19) ([8,8]++R 20) 4 9 0 4 8 2
    (by rfl) (by rfl) (by have hz : 4<([8,8]++R (20 : Nat)).length := zlen (20 : Fin 228) 8; omega) edge19
  rw [reverse_exit] at e19
  change lowJointValue 4 9 0 ((coeff (R 19) 2+k19)/10)=
    (coeff (R 20) 0,coeff (R 20) 1) at e19
  rw [trace.2.2.2] at e19
  exact shared517_contradiction
    (coeff (R 16) 2) (coeff (R 17) 2) (coeff (R 18) 2) (coeff (R 19) 2)
    (coeff (R 20) 1) k16 k17 k18 k19
    (cbound 16) (cbound 17) (cbound 18) (cbound 19)
    bk16 bk17 bk18 bk19 e16 e17 e18 e19

end N76RightPhaseSixteenPair517
#print axioms N76RightPhaseSixteenPair517.right228_phase16_ne_5_17
