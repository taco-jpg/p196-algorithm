import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources
import Lean.PrivateName

/-! Complete common phase36 preimages after outputs 8,6,6,8,12.
All residual equalities retain terminal4. The optional next output12/14/16
uses its actual forward inlet and reflected source port. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEighteenPrefix
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixPrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixCommonInverseSources

macro "common36_existing_source_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources.normal_source_state_choices))

private theorem odd_source_state_choices
    (a i r b : Nat) (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hb : b=1 ∨ b=3 ∨ b=5 ∨ b=7 ∨ b=9)
    (hstate : (a+r)%10+(a+i)/10=b+r) :
    (a=b ∨ a=b+9) ∧ (a+i)/10=a/10 := by
  have hiCarry : (a+i)/10≤1 := by omega
  have hrCarry : (a+r)/10≤1 := by omega
  have hiBit : (a+i)/10=0 ∨ (a+i)/10=1 := by omega
  have hrBit : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  rcases hb with h1 | h3 | h5 | h7 | h9
  · subst b
    rcases hiBit with hiBit | hiBit <;>
      rcases hrBit with hrBit | hrBit <;>
      constructor <;> omega
  · exact common36_existing_source_choices a i r b ha hi hr (Or.inl h3) hstate
  · exact common36_existing_source_choices a i r b ha hi hr (Or.inr (Or.inl h5)) hstate
  · subst b
    rcases hiBit with hiBit | hiBit <;>
      rcases hrBit with hrBit | hrBit <;>
      constructor <;> omega
  · subst b
    rcases hiBit with hiBit | hiBit <;>
      rcases hrBit with hrBit | hrBit <;>
      constructor <;> omega

private theorem append_four_ne_nil (D : List Nat) : D++[4]≠[] := by
  intro hn
  have hbad : D.length+1=0 := by
    simpa only [List.length_append,List.length_cons,List.length_nil]
      using congrArg List.length hn
  exact Nat.succ_ne_zero D.length hbad

private theorem selected_next_state (t : Nat)
    (ht : t=12 ∨ t=14 ∨ t=16) :
    ((t-9)=1 ∨ (t-9)=3 ∨ (t-9)=5 ∨ (t-9)=7 ∨ (t-9)=9) ∧
      (t-9)+9=t ∧ 9≤t ∧ t≤18 ∧ 3≤t-9 := by
  rcases ht with rfl | rfl | rfl <;> decide

private theorem empty_terminal_four_contradiction
    (i p b : Nat) (hb : 3≤b) (hs : p+i=b)
    (hh : (4:Nat)=(2+i)+p) : False := by
  omega

/-- A full terminal4 cut with base at least3 cannot have an empty source. -/
theorem phase36_terminal_four_state_ne_nil
    (R D : List Nat) (i p b : Nat) (hb : 3≤b)
    (hstate : p+i=b+exitCarry R.reverse 0)
    (hmap : D++[4]=phase36Scan R i p) : R≠[] := by
  intro hn
  have hs : p+i=b := by
    simpa only [hn,List.reverse_nil,exitCarry,Nat.add_zero] using hstate
  have hh : (4:Nat)=(2+i)+p := by
    simpa only [hn,phase36Scan,digits,exitCarry,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
      using congrArg (fun L : List Nat => L.reverse.headD 0) hmap
  exact empty_terminal_four_contradiction i p b hb hs hh

/-- The five source cells and their complete remaining terminal4 map. -/
theorem phase36_eight_six_six_eight_twelve_source_prefix
    (U T : List Nat) (hU : bounded U)
    (hmap : phase18Prefix U=(8::6::6::8::12::T)++[4]) :
    ∃ (a0 a1 a2 a3 b : Nat) (R : List Nat),
      U=a0::a1::a2::a3::b::R ∧ bounded R ∧ R≠[] ∧
      (a0=5 ∨ a0=14) ∧ (a1=1 ∨ a1=10) ∧
      (a2=5 ∨ a2=14) ∧ (a3=3 ∨ a3=12) ∧ (b=9 ∨ b=18) ∧
      b/10≤1 ∧
      T++[4]=phase36Scan R (b/10) ((b+exitCarry R.reverse 0)%10) ∧
      (b+exitCarry R.reverse 0)%10+b/10=9+exitCarry R.reverse 0 := by
  have hstart : phase36Scan U 0 (3+exitCarry U.reverse 0)=
      8::6::6::8::12::(T++[4]) := by
    simpa only [phase18Prefix,phase36Scan,List.cons_append] using hmap
  obtain ⟨a0,A0,hU0,hA0,hi1,hcut1,hstate1⟩ :=
    prefix36_normal_step U (6::6::8::12::(T++[4])) 0
      (3+exitCarry U.reverse 0) 3 8 hU (by decide)
      (by intro hn; cases hn) (by simp only [Nat.add_zero])
      (by decide) (by decide) hstart
  obtain ⟨a1,A1,hU1,hA1,hi2,hcut2,hstate2⟩ :=
    prefix36_normal_step A0 (6::8::12::(T++[4])) ((a0+0)/10)
      ((a0+exitCarry A0.reverse 0)%10) 5 6 hA0 hi1
      (by intro hn; cases hn) hstate1 (by decide) (by decide) hcut1.symm
  obtain ⟨a2,A2,hU2,hA2,hi3,hcut3,hstate3⟩ :=
    prefix36_normal_step A1 (8::12::(T++[4])) ((a1+(a0+0)/10)/10)
      ((a1+exitCarry A1.reverse 0)%10) 1 6 hA1 hi2
      (by intro hn; cases hn) hstate2 (by decide) (by decide) hcut2.symm
  obtain ⟨a3,A3,hU3,hA3,hi4,hcut4,hstate4⟩ :=
    prefix36_normal_step A2 (12::(T++[4])) ((a2+(a1+(a0+0)/10)/10)/10)
      ((a2+exitCarry A2.reverse 0)%10) 5 8 hA2 hi3
      (by intro hn; cases hn) hstate3 (by decide) (by decide) hcut3.symm
  obtain ⟨b,R,hU4,hR,hi5,hcut5,hstate5⟩ :=
    prefix36_normal_step A3 (T++[4])
      ((a3+(a2+(a1+(a0+0)/10)/10)/10)/10)
      ((a3+exitCarry A3.reverse 0)%10) 3 12 hA3 hi4
      (append_four_ne_nil T) hstate4 (by decide) (by decide) hcut4.symm
  have ha0 : a0≤18 := hU a0 (by rw [hU0]; exact List.mem_cons_self)
  have ha1 : a1≤18 := hA0 a1 (by rw [hU1]; exact List.mem_cons_self)
  have ha2 : a2≤18 := hA1 a2 (by rw [hU2]; exact List.mem_cons_self)
  have ha3 : a3≤18 := hA2 a3 (by rw [hU3]; exact List.mem_cons_self)
  have hb : b≤18 := hA3 b (by rw [hU4]; exact List.mem_cons_self)
  have hr0 : exitCarry A0.reverse 0≤1 := exit_bound A0.reverse 0 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have hr1 : exitCarry A1.reverse 0≤1 := exit_bound A1.reverse 0 (by decide)
    (fun x hx => hA1 x (List.mem_reverse.mp hx))
  have hr2 : exitCarry A2.reverse 0≤1 := exit_bound A2.reverse 0 (by decide)
    (fun x hx => hA2 x (List.mem_reverse.mp hx))
  have hr3 : exitCarry A3.reverse 0≤1 := exit_bound A3.reverse 0 (by decide)
    (fun x hx => hA3 x (List.mem_reverse.mp hx))
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hc0 := odd_source_state_choices a0 0 (exitCarry A0.reverse 0) 5
    ha0 (by decide) hr0 (Or.inr (Or.inr (Or.inl rfl))) hstate1
  have hc1 := odd_source_state_choices a1 ((a0+0)/10)
    (exitCarry A1.reverse 0) 1 ha1 hi1 hr1 (Or.inl rfl) hstate2
  have hc2 := odd_source_state_choices a2 ((a1+(a0+0)/10)/10)
    (exitCarry A2.reverse 0) 5 ha2 hi2 hr2
      (Or.inr (Or.inr (Or.inl rfl))) hstate3
  have hc3 := odd_source_state_choices a3 ((a2+(a1+(a0+0)/10)/10)/10)
    (exitCarry A3.reverse 0) 3 ha3 hi3 hr3 (Or.inr (Or.inl rfl)) hstate4
  have hc4 := odd_source_state_choices b ((a3+(a2+(a1+(a0+0)/10)/10)/10)/10)
    (exitCarry R.reverse 0) 9 hb hi4 hrR
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hstate5
  have hcut : T++[4]=phase36Scan R (b/10) ((b+exitCarry R.reverse 0)%10) := by
    simpa only [hc4.2] using hcut5
  have hRne : R≠[] :=
    phase36_terminal_four_state_ne_nil R T (b/10)
      ((b+exitCarry R.reverse 0)%10) 9 (by decide)
      (by simpa only [hc4.2] using hstate5) hcut
  refine ⟨a0,a1,a2,a3,b,R,?_,hR,hRne,hc0.1,hc1.1,hc2.1,hc3.1,hc4.1,?_,hcut,?_⟩
  · rw [hU0,hU1,hU2,hU3,hU4]
  · simpa only [hc4.2] using hi5
  · simpa only [hc4.2] using hstate5

/-- The next actual output12/14/16 keeps both adjacent source-state
equations and the complete suffix terminal4. -/
theorem phase36_eight_six_six_eight_twelve_continuation_sources
    (U D : List Nat) (t : Nat) (hU : bounded U)
    (ht : t=12 ∨ t=14 ∨ t=16)
    (hmap : phase18Prefix U=(8::6::6::8::12::t::D)++[4]) :
    ∃ (a0 a1 a2 a3 b v : Nat) (R : List Nat),
      U=a0::a1::a2::a3::b::v::R ∧ bounded R ∧ R≠[] ∧
      (a0=5 ∨ a0=14) ∧ (a1=1 ∨ a1=10) ∧
      (a2=5 ∨ a2=14) ∧ (a3=3 ∨ a3=12) ∧ (b=9 ∨ b=18) ∧
      (v=t-9 ∨ v=t) ∧ b/10≤1 ∧ v/10≤1 ∧
      (t::D)++[4]=phase36Scan (v::R) (b/10)
        ((b+exitCarry (v::R).reverse 0)%10) ∧
      (b+exitCarry (v::R).reverse 0)%10+b/10=
        9+exitCarry (v::R).reverse 0 ∧
      D++[4]=phase36Scan R (v/10) ((v+exitCarry R.reverse 0)%10) ∧
      (v+exitCarry R.reverse 0)%10+v/10=(t-9)+exitCarry R.reverse 0 ∧
      (v+b/10)/10=v/10 := by
  obtain ⟨a0,a1,a2,a3,b,S,hUword,hS,hSne,ha0,ha1,ha2,ha3,hb,hbi,hcut,hstate⟩ :=
    phase36_eight_six_six_eight_twelve_source_prefix U (t::D) hU hmap
  have hSelected := selected_next_state t ht
  obtain ⟨v,R,hSword,hR,hvi,hvcut,hvstate⟩ :=
    prefix36_normal_step S (D++[4]) (b/10)
      ((b+exitCarry S.reverse 0)%10) 9 t hS hbi
      (append_four_ne_nil D) hstate hSelected.2.2.1 hSelected.2.2.2.1
      (by simpa only [List.cons_append] using hcut.symm)
  have hv18 : v≤18 := hS v (by rw [hSword]; exact List.mem_cons_self)
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hChoices := odd_source_state_choices v (b/10)
    (exitCarry R.reverse 0) (t-9) hv18 hbi hrR hSelected.1 hvstate
  have hvset : v=t-9 ∨ v=t := by
    simpa only [hSelected.2.1] using hChoices.1
  have hFinal : D++[4]=phase36Scan R (v/10)
      ((v+exitCarry R.reverse 0)%10) := by
    simpa only [hChoices.2] using hvcut
  have hFinalState : (v+exitCarry R.reverse 0)%10+v/10=
      (t-9)+exitCarry R.reverse 0 := by
    simpa only [hChoices.2] using hvstate
  have hRne : R≠[] :=
    phase36_terminal_four_state_ne_nil R D (v/10)
      ((v+exitCarry R.reverse 0)%10) (t-9) hSelected.2.2.2.2
      hFinalState hFinal
  refine ⟨a0,a1,a2,a3,b,v,R,?_,hR,hRne,ha0,ha1,ha2,ha3,hb,hvset,
    hbi,?_,?_,?_,hFinal,hFinalState,hChoices.2⟩
  · simpa only [hSword] using hUword
  · simpa only [hChoices.2] using hvi
  · simpa only [hSword] using hcut
  · simpa only [hSword] using hstate

#print axioms phase36_terminal_four_state_ne_nil
#print axioms phase36_eight_six_six_eight_twelve_source_prefix
#print axioms phase36_eight_six_six_eight_twelve_continuation_sources
end PhaseThirtySixCommonInverseSources
end UniformCapLeftTailDynamics
