import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyLowSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenEdges
import Lean.PrivateName

/-! Complete phase24 and phase26 bounds for the actual low phase29 branch.
The full phase23--27 and phase27--31 producers remain first conjuncts.
No phase21 head or unavailable phase29 inverse interface is assumed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoTenFourteenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "low24_scan_normal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_normal_step))

macro "low24_scan_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_upper))

macro "low24_scan_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_lower))

macro "low24_aligned_length" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenEdges
    `UniformCapLeftTailDynamics.fourteen_aligned_length))

macro "low24_phase26_length" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenEdges
    `UniformCapLeftTailDynamics.fourteen_phase26_length))

macro "low24_phase28_length" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenEdges
    `UniformCapLeftTailDynamics.fourteen_phase28_length))

namespace PhaseTwentyFourTwentySixLowBounds

private theorem appended_four_ne_nil (T : List Nat) : T++[4]≠[] := by
  intro h
  have hl := congrArg List.length h
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  omega

private theorem appended_head (T : List Nat) (k : Nat) (hT : T≠[]) :
    (T++[k]).headD 0=T.headD 0 := by
  cases T with
  | nil => exact False.elim (hT rfl)
  | cons a A => rfl

private theorem phase24_first_normal_step
    (D T : List Nat) (y : Nat) (hD : bounded D)
    (hy : 1≤y) (hy10 : y≤10)
    (hmap : phase24Prefix D=(y::T)++[4]) :
    ∃ a A, D=a::A ∧ bounded A ∧ a/10≤1 ∧
      phase36Scan A (a/10) ((a+exitCarry A.reverse 0)%10)=T++[4] ∧
      (a+exitCarry A.reverse 0)%10+a/10=(y-1)+exitCarry A.reverse 0 := by
  have hscan : phase36Scan D 0 (1+exitCarry D.reverse 0)=y::(T++[4]) := hmap
  obtain ⟨a,A,hword,hA,hi,hcut,hstate⟩ :=
    low24_scan_normal D (T++[4]) 0 (1+exitCarry D.reverse 0) 1 y
      hD (by decide) (appended_four_ne_nil T) (by omega) hy (by omega) hscan
  exact ⟨a,A,hword,hA,hi,hcut.symm,hstate⟩

/-- The terminal4 is retained; the remaining target is explicitly nonempty. -/
theorem phase24_low_head_following_upper
    (D T : List Nat) (y : Nat) (hD : bounded D)
    (hy : y=5 ∨ y=7) (hT : T≠[])
    (hmap : phase24Prefix D=(y::T)++[4]) : T.headD 0≤y+9 := by
  have hylo : 1≤y := by rcases hy with rfl|rfl <;> decide
  have hyhi : y≤10 := by rcases hy with rfl|rfl <;> decide
  obtain ⟨a,A,_,hA,_,hcut,hstate⟩ :=
    phase24_first_normal_step D T y hD hylo hyhi hmap
  have hup := low24_scan_upper A (a/10) ((a+exitCarry A.reverse 0)%10)
    (y-1) hA hstate
  rw [hcut,appended_head T 4 hT] at hup
  omega

/-- The next actual coefficient after5,12 is at least7. -/
theorem phase24_five_twelve_following_lower
    (D T : List Nat) (hD : bounded D) (hT : T≠[])
    (hmap : phase24Prefix D=(5::12::T)++[4]) : 7≤T.headD 0 := by
  obtain ⟨a,A,_,hA,hi,hcut,hstate⟩ :=
    phase24_first_normal_step D (12::T) 5 hD (by decide) (by decide) hmap
  have hstate4 :
      (a+exitCarry A.reverse 0)%10+a/10=4+exitCarry A.reverse 0 := hstate
  obtain ⟨b,B,_,_,hj,hcutB,hstateB⟩ :=
    low24_scan_normal A (T++[4]) (a/10) ((a+exitCarry A.reverse 0)%10) 4 12
      hA hi (appended_four_ne_nil T) hstate4 (by decide) (by decide) hcut
  have hlow := low24_scan_lower B ((b+a/10)/10) ((b+exitCarry B.reverse 0)%10)
  rw [← hcutB,appended_head T 4 hT] at hlow
  have hstate8 : (b+exitCarry B.reverse 0)%10+(b+a/10)/10=
      8+exitCarry B.reverse 0 := hstateB
  omega

private theorem phase24_fourteen_defect
    (a i r p : Nat) (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hstate : p+i=4+(a+r)/10) (hhead : 14=(a+i)%10+p) :
    a=9 ∧ i=0 ∧ r=1 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have his : i=0 ∨ i=1 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases his with rfl|rfl <;> rcases hrs with rfl|rfl <;>
    rcases has with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hstate hhead ⊢
  all_goals first | decide | omega

private theorem scan_zero_head_upper (R : List Nat) :
    (phase36Scan R 0 0).headD 0≤9 := by
  cases R with
  | nil => decide
  | cons a A =>
    have hm : a%10≤9 := by
      have h := Nat.mod_lt a (by decide : 0<10)
      omega
    simpa only [phase36_scan_cons,List.headD_cons,Nat.add_zero] using hm

/-- The exceptional14 output forces the next scan to have both inlet and pad0. -/
theorem phase24_five_fourteen_following_upper
    (D T : List Nat) (hD : bounded D) (hT : T≠[])
    (hmap : phase24Prefix D=(5::14::T)++[4]) : T.headD 0≤9 := by
  obtain ⟨a,A,_,hA,hi,hcut,hstate⟩ :=
    phase24_first_normal_step D (14::T) 5 hD (by decide) (by decide) hmap
  obtain ⟨b,B,hword,hb,hB,hj,hr,hhead,hcutB⟩ :=
    low30_scan_step A (T++[4]) (a/10) ((a+exitCarry A.reverse 0)%10) 14
      hA hi (appended_four_ne_nil T) hcut
  have hstate4 :
      (a+exitCarry A.reverse 0)%10+a/10=4+(b+exitCarry B.reverse 0)/10 := by
    simpa only [hword,List.reverse_cons,exit_append,exitCarry] using hstate
  obtain ⟨hb9,hi0,hr1⟩ :=
    phase24_fourteen_defect b (a/10) (exitCarry B.reverse 0)
      ((a+exitCarry A.reverse 0)%10) hb hi hr hstate4 hhead
  have hcut0 : T++[4]=phase36Scan B 0 0 := by
    simpa only [hb9,hi0,hr1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hcutB
  have hup := scan_zero_head_upper B
  rw [← hcut0,appended_head T 4 hT] at hup
  exact hup

private theorem phase26_fifteen_factor (R : List Nat) :
    phase26Prefix (15::R)=5::phase32AfterSecond R 15 1 := by
  simp only [phase26Prefix,phase32AfterSecond,List.reverse_cons,digits_append,digits,exitCarry,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem fifteen_pad_upper (a r : Nat) (hr : r≤1) :
    (a+1)%10+(15+r)%10≤15 := by
  have hrs : r=0 ∨ r=1 := by omega
  have hm : (a+1)%10≤9 := by
    have h := Nat.mod_lt (a+1) (by decide : 0<10)
    omega
  rcases hrs with rfl|rfl <;> simp only [Nat.reduceAdd,Nat.reduceMod] <;> omega

/-- The full phase26 terminal16 remains present in the input equality. -/
theorem phase26_fifteen_following_upper
    (R T : List Nat) (hR : bounded R) (hT : T≠[])
    (hmap : phase26Prefix (15::R)=(5::T)++[16]) : T.headD 0≤15 := by
  have hcut : phase32AfterSecond R 15 1=T++[16] := by
    have h := congrArg List.tail hmap
    simpa only [phase26_fifteen_factor,List.cons_append,List.tail_cons] using h
  have hup : (phase32AfterSecond R 15 1).headD 0≤15 := by
    cases R with
    | nil => decide
    | cons a A =>
      have hr : exitCarry (a::A).reverse 0≤1 :=
        exit_bound (a::A).reverse 0 (by decide)
          (fun x hx => hR x (List.mem_reverse.mp hx))
      have hu := fifteen_pad_upper a (exitCarry (a::A).reverse 0) hr
      simpa only [phase32AfterSecond,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons] using hu
  rw [hcut,appended_head T 16 hT] at hup
  exact hup

private theorem word_of_head (L : List Nat) (a : Nat)
    (hne : L≠[]) (hh : L.headD 0=a) : L=a::L.tail := by
  cases L with
  | nil => exact False.elim (hne rfl)
  | cons b B =>
    have hb : b=a := by simpa only [List.headD_cons] using hh
    simpa only [hb,List.tail_cons]

private theorem three_nonempty_tails (L : List Nat) (h : 3≤L.length) :
    L≠[] ∧ L.tail≠[] ∧ L.tail.tail≠[] := by
  cases L with
  | nil =>
    change 3≤(0:Nat) at h
    omega
  | cons a A =>
    cases A with
    | nil =>
      change 3≤(1:Nat) at h
      omega
    | cons b B =>
      refine ⟨List.cons_ne_nil _ _,List.cons_ne_nil _ _,?_⟩
      intro hz
      change B=[] at hz
      subst B
      change 3≤(2:Nat) at h
      omega

private theorem phase25_ten_state (b c a k : Nat)
    (h : PhaseTwentyFiveHeadState b c a k 10) :
    (b=5 ∧ c=1 ∧ a=1 ∧ k=0) ∨
    (b=7 ∧ c=1 ∧ a=5 ∧ k=1) := by
  simp only [PhaseTwentyFiveHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h
  · exact False.elim ((by decide : (10:Nat)≠9) h.2.2.2.2)
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · exact False.elim ((by decide : (10:Nat)≠14) h.2.2.2.2)
  · exact False.elim ((by decide : (10:Nat)≠9) h.2.2.2.2)
  · exact Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · exact False.elim ((by decide : (10:Nat)≠14) h.2.2.2.2)

abbrev PhaseTwentyFiveLowOpeningFacts (Q : Nat → List Nat) : Prop :=
  3≤(Q 25).length ∧ 3≤(Q 27).length ∧
    (((Q 25).headD 0=5 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
        (Q 27).headD 0=1 ∧ exitCarry (Q 27).tail.reverse 1=0 ∧
        (Q 25).tail.headD 0≤14) ∨
     ((Q 25).headD 0=7 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
        (Q 27).headD 0=5 ∧ exitCarry (Q 27).tail.reverse 1=1 ∧
        (Q 25).tail.headD 0≤16 ∧ (Q 27).tail.headD 0≤15)) ∧
    ((Q 25).headD 0=5 → (Q 25).tail.headD 0=12 →
      7≤(Q 25).tail.tail.headD 0) ∧
    ((Q 25).headD 0=5 → (Q 25).tail.headD 0=14 →
      (Q 25).tail.tail.headD 0≤9)

abbrev PhaseTwentyFourTwentyEightLowTrace
    (Q : Nat → List Nat) (Z : List Nat) : Prop :=
  PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    Q 29=10::6::5::Z ∧
    PhaseTwentyFiveHeadState ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0) ∧
    PhaseTwentyFiveLowOpeningFacts Q

theorem phase24_phase26_actual_low_bounds
    (Q : Nat → List Nat) (Z : List Nat)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h29 : Q 29=10::6::5::Z) : PhaseTwentyFourTwentyEightLowTrace Q Z := by
  have h23Full := h23
  have h27Full := h27
  have hState := phase25_twenty_nine_head_states Q h23 h27
  have hState10 : PhaseTwentyFiveHeadState ((Q 25).headD 0)
      (exitCarry (Q 25).tail.reverse 0) ((Q 27).headD 0)
      (exitCarry (Q 27).tail.reverse 1) 10 := by
    simpa only [h29,List.headD_cons] using hState
  have hRows := phase25_ten_state ((Q 25).headD 0)
    (exitCarry (Q 25).tail.reverse 0) ((Q 27).headD 0)
    (exitCarry (Q 27).tail.reverse 1) hState10
  obtain ⟨h23b,_,h23f,h23r,h23ne,h24word,h24b,h24map,
    h25b,h25f,h25r,h26word,h26b,h26r,h26map,h25ne,h25lo,h25hi,h25four⟩ := h23
  obtain ⟨h27b,_,h27f,h27r,h28word,h28b,h28map,
    h29b,h30word,h29f,h29r,h30b,h30map,h29ne,h29rows⟩ := h27
  have hlen28 : (Q 27).length=(Q 29).length := by
    have hh := congrArg List.length h28map
    rw [low24_phase28_length,h28word,low24_aligned_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] at hh
    omega
  have hlen26 : (Q 25).length=(Q 27).length := by
    have hh := congrArg List.length h26map
    rw [low24_phase26_length,h26word,low24_aligned_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] at hh
    omega
  have hlen29 : 3≤(Q 29).length := by
    simp only [h29,List.length_cons]
    omega
  have hlen27 : 3≤(Q 27).length := by omega
  have hlen25 : 3≤(Q 25).length := by omega
  obtain ⟨_,h25tail,h25tailtail⟩ := three_nonempty_tails (Q 25) hlen25
  obtain ⟨h27ne,h27tail,_⟩ := three_nonempty_tails (Q 27) hlen27
  have hTwelve : (Q 25).headD 0=5 → (Q 25).tail.headD 0=12 →
      7≤(Q 25).tail.tail.headD 0 := by
    intro h5 h12
    have hw0 := word_of_head (Q 25) 5 h25ne h5
    have hw1 := word_of_head (Q 25).tail 12 h25tail h12
    have hw : Q 25=5::12::(Q 25).tail.tail :=
      hw0.trans (congrArg (List.cons 5) hw1)
    have hcut : phase24Prefix (Q 24)=(5::12::(Q 25).tail.tail)++[4] :=
      h24map.trans (congrArg (fun L : List Nat => L++[4]) hw)
    exact phase24_five_twelve_following_lower (Q 24) (Q 25).tail.tail
      h24b h25tailtail hcut
  have hFourteen : (Q 25).headD 0=5 → (Q 25).tail.headD 0=14 →
      (Q 25).tail.tail.headD 0≤9 := by
    intro h5 h14
    have hw0 := word_of_head (Q 25) 5 h25ne h5
    have hw1 := word_of_head (Q 25).tail 14 h25tail h14
    have hw : Q 25=5::14::(Q 25).tail.tail :=
      hw0.trans (congrArg (List.cons 5) hw1)
    have hcut : phase24Prefix (Q 24)=(5::14::(Q 25).tail.tail)++[4] :=
      h24map.trans (congrArg (fun L : List Nat => L++[4]) hw)
    exact phase24_five_fourteen_following_upper (Q 24) (Q 25).tail.tail
      h24b h25tailtail hcut
  refine ⟨h23Full,h27Full,h29,hState,hlen25,hlen27,?_,hTwelve,hFourteen⟩
  rcases hRows with ⟨h5,hc,h1,hk⟩|⟨h7,hc,h5,hk⟩
  · have hw := word_of_head (Q 25) 5 h25ne h5
    have hcut : phase24Prefix (Q 24)=(5::(Q 25).tail)++[4] :=
      h24map.trans (congrArg (fun L : List Nat => L++[4]) hw)
    have hup := phase24_low_head_following_upper (Q 24) (Q 25).tail 5
      h24b (Or.inl rfl) h25tail hcut
    exact Or.inl ⟨h5,hc,h1,hk,hup⟩
  · have hw25 := word_of_head (Q 25) 7 h25ne h7
    have hw27 := word_of_head (Q 27) 5 h27ne h5
    have hcut24 : phase24Prefix (Q 24)=(7::(Q 25).tail)++[4] :=
      h24map.trans (congrArg (fun L : List Nat => L++[4]) hw25)
    have hup25 := phase24_low_head_following_upper (Q 24) (Q 25).tail 7
      h24b (Or.inr rfl) h25tail hcut24
    have h26prefix : Q 26=15::aligned (Q 25).tail 0 0 := by
      calc
        Q 26=aligned (Q 25) 0 0 := h26word
        _=aligned (7::(Q 25).tail) 0 0 :=
          congrArg (fun L : List Nat => aligned L 0 0) hw25
        _=15::aligned (Q 25).tail 0 0 := by
          simp only [aligned_cons,hc,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hR : bounded (aligned (Q 25).tail 0 0) := by
      intro x hx
      exact h26b x (by
        rw [h26prefix]
        exact List.mem_cons_of_mem 15 hx)
    have hcut26 : phase26Prefix (15::aligned (Q 25).tail 0 0)=
        (5::(Q 27).tail)++[16] := by
      rw [← h26prefix]
      exact h26map.trans (congrArg (fun L : List Nat => L++[16]) hw27)
    have hup27 := phase26_fifteen_following_upper
      (aligned (Q 25).tail 0 0) (Q 27).tail hR h27tail hcut26
    exact Or.inr ⟨h7,hc,h5,hk,hup25,hup27⟩

#print axioms phase24_low_head_following_upper
#print axioms phase24_five_twelve_following_lower
#print axioms phase24_five_fourteen_following_upper
#print axioms phase26_fifteen_following_upper
#print axioms phase24_phase26_actual_low_bounds

end PhaseTwentyFourTwentySixLowBounds
end UniformCapLeftTailDynamics
