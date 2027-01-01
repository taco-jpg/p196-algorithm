import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenFollowingSix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelvePositiveFollowingEight
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete

/-! Complete original C11 positive-port coupling. The same actual
phase46/48/50 history supplies both predecessor cells and every carry.
All ten correlated rows retain the original later record and complete
remaining48 map. The state-zero row is retained, not assumed impossible.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseFortySixFiftyComplete
open PhaseFortyThreeSevenEvenOpening PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyEightTwelvePositiveFollowingEight
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenElevenEarlierResiduals
open PhaseFiftyThreeSeventeenElevenFollowingSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyEightFiftyOriginalElevenPositiveCoupling

abbrev PositiveElevenRow (n v a beta z s x : Nat) : Prop :=
  (n=10 ∧ v=10 ∧ a=9 ∧ beta=1 ∧ z=1 ∧ s=0 ∧ x=4) ∨
  (n=10 ∧ v=10 ∧ a=10 ∧ beta=1 ∧ z=3 ∧ s=0 ∧ x=8) ∨
  (n=10 ∧ v=10 ∧ a=10 ∧ beta=1 ∧ z=3 ∧ s=1 ∧ x=9) ∨
  (n=10 ∧ v=10 ∧ a=11 ∧ beta=1 ∧ z=5 ∧ s=1 ∧ x=4) ∨
  (n=10 ∧ v=10 ∧ a=12 ∧ beta=1 ∧ z=7 ∧ s=1 ∧ x=8) ∨
  (n=10 ∧ v=10 ∧ a=13 ∧ beta=0 ∧ z=8 ∧ s=0 ∧ x=9) ∨
  (n=10 ∧ v=15 ∧ a=9 ∧ beta=0 ∧ z=1 ∧ s=0 ∧ x=4) ∨
  (n=14 ∧ v=12 ∧ a=12 ∧ beta=1 ∧ z=11 ∧ s=0 ∧ x=4) ∨
  (n=14 ∧ v=12 ∧ a=13 ∧ beta=1 ∧ z=13 ∧ s=0 ∧ x=8) ∨
  (n=14 ∧ v=12 ∧ a=13 ∧ beta=1 ∧ z=13 ∧ s=1 ∧ x=9)

private theorem reverse_bit (U : List Nat) (i : Nat)
    (hU : bounded U) (hi : i≤1) : exitCarry U.reverse i≤1 :=
  exit_bound U.reverse i hi (fun x hx => hU x (List.mem_reverse.mp hx))

private theorem positive_first_rows (v r q n : Nat)
    (hv : v≤16) (hr : r≤1) (hq : q≤1)
    (hport : (v+r)/10=1) (hn : n=10 ∨ n=14)
    (hout : (v%10+(v+r)%10+1)%10+8+
      (v%10+(v+r)%10+q)/10=n) :
    (n=10 ∧ v=10 ∧ r=1) ∨
      (n=10 ∧ v=15 ∧ r=0) ∨ (n=14 ∧ v=12 ∧ r=1) := by
  have hvc : v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨
      v=13 ∨ v=14 ∨ v=15 ∨ v=16 := by omega
  have hrc : r=0 ∨ r=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hvc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hrc with rfl|rfl <;> rcases hqc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;> omega

private theorem positive_two_cell_rows
    (n v r a beta theta q z s x k rho : Nat)
    (hfirst : (n=10 ∧ v=10 ∧ r=1) ∨
      (n=10 ∧ v=15 ∧ r=0) ∨ (n=14 ∧ v=12 ∧ r=1))
    (ha : a≤18) (hb : beta≤1) (ht : theta≤1) (hq : q≤1)
    (hs : s≤1) (hk : k≤1) (hx : x=4 ∨ x=8 ∨ x=9)
    (har : (a+beta)/10=r)
    (hlo : v-6≤a+1) (hhi : a≤v-6+10)
    (hqr : ((a+1)%10+(a+beta)%10+theta)/10=q)
    (hhead : z=
      ((a+1)%10+(a+beta)%10+(v%10+(v+r)%10+1)/10)%10+
      (v%10+(v+r)%10+q)%10)
    (hnr : (n=10 ∧ rho=0) ∨ (n=14 ∧ rho=1))
    (h50 : 2*z+1+s=x-1+9*k+20*rho)
    (hbad : ¬(n=14 ∧ z=15 ∧ s=1)) :
    PositiveElevenRow n v a beta z s x := by
  have hbc : beta=0 ∨ beta=1 := by omega
  rcases hfirst with h10|h15|h12
  · rcases h10 with ⟨rfl,rfl,rfl⟩
    have hac : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 := by omega
    rcases hac with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hbc with rfl|rfl <;>
      rcases hx with rfl|rfl|rfl <;>
      simp only [PositiveElevenRow,Nat.reduceAdd,Nat.reduceSub,
        Nat.reduceDiv,Nat.reduceMod] at * <;> omega
  · rcases h15 with ⟨rfl,rfl,rfl⟩
    have hac : a=8 ∨ a=9 := by omega
    rcases hac with rfl|rfl <;> rcases hbc with rfl|rfl <;>
      rcases hx with rfl|rfl|rfl <;>
      simp only [PositiveElevenRow,Nat.reduceAdd,Nat.reduceSub,
        Nat.reduceDiv,Nat.reduceMod] at * <;> omega
  · rcases h12 with ⟨rfl,rfl,rfl⟩
    have hac : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨
        a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by omega
    rcases hac with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hbc with rfl|rfl <;>
      rcases hx with rfl|rfl|rfl <;>
      simp only [PositiveElevenRow,Nat.reduceAdd,Nat.reduceSub,
        Nat.reduceDiv,Nat.reduceMod] at * <;> omega

private theorem literal_state5_excess_impossible
    (T : List Nat) (hT : bounded T)
    (hstate : Terminal16State ((15::T)++[4,10]) 5)
    (hr : exitCarry T.reverse 0=1) : False := by
  have hU : bounded (T++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hT x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> decide
  have hUr : exitCarry (T++[4,10]).reverse 1=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hr
  exact terminal16_excess_reverse_impossible (T++[4,10]) 5
    (by simpa only [List.cons_append,Nat.reduceAdd] using hstate) hU hUr

structure SeventeenElevenPositiveCouplingData
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V : List Nat) : Prop where
  earlier : SeventeenElevenFollowingSixData Q C D E F K R A B X S
  even_opening : SevenEvenOpeningTrace Q
  opening : SevenEightOpeningFacts Q
  word47 : Q 47=16::11::8::W
  canonical47 : W=(Q 47).drop 3
  bounded47 : bounded W
  reverse47 : exitCarry W.reverse 1=1
  forward47 : exitCarry W 0=1
  state47 : Terminal16State (W++[10,13]) 6
  image48_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 1)
  full48 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 0
    (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 0) 2=
      S++[4]
  predecessor : W=v::a::V
  canonical_predecessor : V=(Q 47).drop 5
  bounded_predecessor : bounded V
  forward_predecessor : exitCarry V 1=1
  image_predecessor_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned V 1 1)
  state_predecessor : Terminal16State (V++[10,13]) (a-(v-6))
  rows : PositiveElevenRow (S.headD 0) v a (exitCarry V.reverse 1)
    (S.tail.headD 0) (exitCarry S.tail.tail.reverse 0) (X.tail.headD 0)
  residual48 : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned V 1 1)
    (((a+1)%10+(a+exitCarry V.reverse 1)%10+
      (v%10+(v+exitCarry (a::V).reverse 1)%10+1)/10)/10) 0
    (((a+1)%10+(a+exitCarry V.reverse 1)%10+
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 0)%10)
    2=S.tail.tail++[4]

theorem original_c11_positive_coupled_predecessor
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat)
    (h : SeventeenElevenFollowingSixData Q C D E F K R A B X S)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) :
    ∃ (W : List Nat) (v a : Nat) (V : List Nat),
      SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V := by
  have hReturn : ReturningLeftCap 0 Q :=
    h.earlier.earlier.earlier.earlier.earlier.returning
  have hEight : (Q 49).tail.headD 0=8 := by
    simp only [h.earlier.word49,List.tail_cons,List.headD_cons]
  have hTwelve : (Q 49).tail.tail.headD 0=12 := by
    simp only [h.earlier.word49,List.tail_cons,List.headD_cons]
  have hKeep := returning_phase49_twelve_positive_following_phase47_eight
    Q hReturn hsix hp hk7 hEight hTwelve hFollowing
  let W := (Q 47).drop 3
  have h47 : Q 47=16::11::8::W := hKeep.2.2
  have hWr : exitCarry W.reverse 1=1 := hFollowing
  have hHistory : FortySixFiftyTrace Q :=
    (returning_phase46_fifty_complete Q hReturn).2.2.2.2
  obtain ⟨hEdges,L,h45L,hL,hLNe,hLr,h45r,h46L,
    h46b,h47b,h48b,h49b,h50b,h46map,h47f,h47r,h48Aligned,h48map,
    h49f,h49r,h50Aligned,h50map⟩ := hHistory
  have hW : bounded W := by
    intro x hx
    apply h47b x
    rw [h47]
    exact List.mem_cons_of_mem 16
      (List.mem_cons_of_mem 11 (List.mem_cons_of_mem 8 hx))
  have hWf : exitCarry W 0=1 := by
    simpa only [h47,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h47f
  have hFull46 : paddedScan (Q 46) 1 1
      (6+exitCarry (Q 46).reverse 1) 4=Q 47++[10] := h46map
  have hState47 : Terminal16State (Q 47++[10,13]) 7 := by
    have hs := padded_terminal16_state (Q 46) (Q 47++[10])
      1 1 (6+exitCarry (Q 46).reverse 1) 4 7 h46b
      (by decide) (by decide) (by decide) (by omega) hFull46.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have hSt0 : Terminal16State (16::11::8::(W++[10,13])) 7 := by
    simpa only [h47,List.cons_append] using hState47
  have hSt1 : Terminal16State (11::8::(W++[10,13])) 9 :=
    terminal16_normal_step (11::8::(W++[10,13])) 7 16 hSt0
      (by decide) (by decide)
  have hSt2 : Terminal16State (8::(W++[10,13])) 2 :=
    terminal16_normal_step (8::(W++[10,13])) 9 11 hSt1
      (by decide) (by decide)
  have hStateW : Terminal16State (W++[10,13]) 6 :=
    terminal16_normal_step (W++[10,13]) 2 8 hSt2 (by decide) (by decide)
  let I := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
  have h48 : Q 48=14::3::18::I := by
    simpa only [h47,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hWr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,I] using h48Aligned
  have hI : bounded I := by
    intro x hx
    apply h48b x
    rw [h48]
    exact List.mem_cons_of_mem 14
      (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 18 hx))
  have hIrBit : exitCarry I.reverse 0≤1 := reverse_bit I 0 hI (by decide)
  have h18d : (18+exitCarry I.reverse 0)/10=1 := by omega
  have h18m : (18+exitCarry I.reverse 0)%10=8+exitCarry I.reverse 0 := by omega
  have hFull48 : paddedScan I 1 0 (8+exitCarry I.reverse 0) 2=S++[4] := by
    have hh : paddedScan (Q 48) 1 0 (1+exitCarry (Q 48).reverse 0) 2=
        Q 49++[4] := h48map
    simp only [h48,h.earlier.word49,List.reverse_cons,exit_append,exitCarry,
      h18d,h18m,padded_scan_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,List.cons_append] at hh
    exact (List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).2
  obtain ⟨z,k,hZ,hz,hk,h50,h50next⟩ := h.phase50_next
  let n := S.headD 0
  let x := X.tail.headD 0
  let rho := exitCarry S.tail.reverse 0
  let s := exitCarry S.tail.tail.reverse 0
  have hzHead : S.tail.headD 0=z := by
    simpa only [List.headD_cons] using congrArg (fun T : List Nat => T.headD 0) hZ
  have hT : bounded S.tail.tail := by
    intro y hy
    apply h.earlier.bounded49_following y
    rw [hZ]
    exact List.mem_cons_of_mem z hy
  have hs : s≤1 := reverse_bit S.tail.tail 0 hT (by decide)
  have hx : x=4 ∨ x=8 ∨ x=9 := by
    rcases h.following_cells with h4|h8|h9
    · exact Or.inl (by
        simpa only [x,List.headD_cons] using
          congrArg (fun T : List Nat => T.headD 0) h4.1)
    · exact Or.inr (Or.inl (by
        simpa only [x,List.headD_cons] using
          congrArg (fun T : List Nat => T.headD 0) h8.1))
    · exact Or.inr (Or.inr (by
        simpa only [x,List.headD_cons] using
          congrArg (fun T : List Nat => T.headD 0) h9.1))
  have hSshape : S=n::S.tail := by
    rcases h.earlier.rows50 with h10|h14
    · have hn : n=10 := by
        simpa only [n,List.headD_cons] using
          congrArg (fun T : List Nat => T.headD 0) h10.1
      exact h10.1.trans (congrArg (fun u : Nat => u::S.tail) hn.symm)
    · have hn : n=14 := by
        simpa only [n,List.headD_cons] using
          congrArg (fun T : List Nat => T.headD 0) h14.1
      exact h14.1.trans (congrArg (fun u : Nat => u::S.tail) hn.symm)
  have hRhoState :
      (n=10 ∧ rho=0 ∧ Terminal16State (S.tail++[4,10]) 1) ∨
      (n=14 ∧ rho=1 ∧ Terminal16State (S.tail++[4,10]) 5) := by
    rcases h.earlier.rows50 with h10|h14
    · have hn : n=10 := by
        simpa only [n,List.headD_cons] using
          congrArg (fun T : List Nat => T.headD 0) h10.1
      exact Or.inl ⟨hn,h10.2.1,h10.2.2.1⟩
    · have hn : n=14 := by
        simpa only [n,List.headD_cons] using
          congrArg (fun T : List Nat => T.headD 0) h14.1
      exact Or.inr ⟨hn,h14.2.1,h14.2.2.1⟩
  have hn : n=10 ∨ n=14 := by
    rcases hRhoState with h10|h14
    · exact Or.inl h10.1
    · exact Or.inr h14.1
  have hnr : (n=10 ∧ rho=0) ∨ (n=14 ∧ rho=1) := by
    rcases hRhoState with h10|h14
    · exact Or.inl ⟨h10.1,h10.2.1⟩
    · exact Or.inr ⟨h14.1,h14.2.1⟩
  have hBad : ¬(n=14 ∧ z=15 ∧ s=1) := by
    intro hb
    have hState5 : Terminal16State (S.tail++[4,10]) 5 := by
      rcases hRhoState with h10|h14
      · have hf : False := by omega
        exact False.elim hf
      · exact h14.2.2
    have h15 : Terminal16State ((15::S.tail.tail)++[4,10]) 5 := by
      rw [hZ] at hState5
      simpa only [hb.2.1] using hState5
    exact literal_state5_excess_impossible S.tail.tail hT h15 hb.2.2
  have hLen : W.length=S.length := by
    have hl := congrArg List.length hFull48
    simp only [padded_scan_length,I,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hLenS := congrArg List.length hSshape
  have hLenZ := congrArg List.length hZ
  simp only [List.length_cons] at hLenS hLenZ
  have hWne : W≠[] := by
    intro hw
    have hwl : W.length=0 := by rw [hw]; rfl
    omega
  obtain ⟨v,U,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hU : bounded U := by
    intro y hy
    apply hW y
    rw [hWshape]
    exact List.mem_cons_of_mem v hy
  let r := exitCarry U.reverse 1
  have hr : r≤1 := reverse_bit U 1 hU (by decide)
  have hport : (v+r)/10=1 := by
    simpa only [hWshape,List.reverse_cons,exit_append,exitCarry,r] using hWr
  have hvBounds := terminal16_head_bounds (W++[10,13]) 6 hStateW
  have hv : v≤16 := by
    have hh := hvBounds.2
    simp only [hWshape,List.cons_append,List.headD_cons] at hh
    omega
  let g := v%10+(v+r)%10
  let J := N152CarrySeparation.NeutralRunInverse.aligned U (v/10) 1
  have hIword : I=g::J := by
    simp only [I,hWshape,aligned_cons,Nat.add_zero,g,J,r]
  have hJ : bounded J := by
    intro y hy
    apply hI y
    rw [hIword]
    exact List.mem_cons_of_mem g hy
  let q := exitCarry J.reverse 0
  have hq : q≤1 := reverse_bit J 0 hJ (by decide)
  have hIr : exitCarry I.reverse 0=(g+q)/10 := by
    simp only [hIword,List.reverse_cons,exit_append,exitCarry,q]
  have hCut :
      ((g+1)%10+8+(g+q)/10)::
        paddedScan J ((g+1)/10) 0 ((g+q)%10) 2=S++[4] := by
    have hh := hFull48
    rw [hIr,hIword,padded_scan_cons] at hh
    simpa only [Nat.add_assoc,q] using hh
  have hTargetHead : (S++[4]).headD 0=n := by rw [hSshape]; rfl
  have hOut : (g+1)%10+8+(g+q)/10=n := by
    simpa only [List.headD_cons,hTargetHead] using
      congrArg (fun T : List Nat => T.headD 0) hCut
  have hFirst := positive_first_rows v r q n hv hr hq hport hn
    (by simpa only [g] using hOut)
  have hvNorm : 6≤v ∧ v≤15 := by rcases hFirst with h1|h2|h3 <;> omega
  have hvDiv : v/10=1 := by rcases hFirst with h1|h2|h3 <;> omega
  have hStateU : Terminal16State (U++[10,13]) (v-6) :=
    terminal16_normal_step (U++[10,13]) 6 v
      (by simpa only [hWshape,List.cons_append] using hStateW)
      hvNorm.1 hvNorm.2
  have hTargetTail : (S++[4]).tail=S.tail++[4] := by rw [hSshape]; rfl
  have hAfter : paddedScan J ((g+1)/10) 0 ((g+q)%10) 2=S.tail++[4] := by
    simpa only [List.tail_cons,hTargetTail] using congrArg List.tail hCut
  have hUne : U≠[] := by
    intro hu
    have hl := congrArg List.length hWshape
    simp only [List.length_cons,hu,List.length_nil] at hl
    omega
  obtain ⟨a,V,hUshape⟩ := List.exists_cons_of_ne_nil hUne
  have ha : a≤18 := hU a (by rw [hUshape]; exact List.mem_cons_self)
  have hV : bounded V := by
    intro y hy
    apply hU y
    rw [hUshape]
    exact List.mem_cons_of_mem a hy
  let beta := exitCarry V.reverse 1
  have hBeta : beta≤1 := reverse_bit V 1 hV (by decide)
  have hAr : (a+beta)/10=r := by
    have hh : exitCarry U.reverse 1=r := rfl
    simpa only [hUshape,List.reverse_cons,exit_append,exitCarry,beta] using hh
  have haBounds := terminal16_head_bounds (U++[10,13]) (v-6) hStateU
  have haLow : v-6≤a+1 := by
    simpa only [hUshape,List.cons_append,List.headD_cons] using haBounds.1
  have haHigh : a≤v-6+10 := by
    simpa only [hUshape,List.cons_append,List.headD_cons] using haBounds.2
  let g2 := (a+1)%10+(a+beta)%10
  let M := N152CarrySeparation.NeutralRunInverse.aligned V ((a+1)/10) 1
  have hJword : J=g2::M := by
    simp only [J,hvDiv,hUshape,aligned_cons,g2,M,beta]
  have hM : bounded M := by
    intro y hy
    apply hJ y
    rw [hJword]
    exact List.mem_cons_of_mem g2 hy
  let theta := exitCarry M.reverse 0
  have hTheta : theta≤1 := reverse_bit M 0 hM (by decide)
  have hQr : (g2+theta)/10=q := by
    have hh : exitCarry J.reverse 0=q := rfl
    simpa only [hJword,List.reverse_cons,exit_append,exitCarry,theta] using hh
  have hTargetZHead : (S.tail++[4]).headD 0=z := by rw [hZ]; rfl
  have hZEquation : z=(g2+(g+1)/10)%10+(g+q)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hAfter
    simpa only [hJword,padded_scan_cons,List.headD_cons,hTargetZHead] using hh.symm
  have h50eq : 2*z+1+s=x-1+9*k+20*rho := h50
  have hRows := positive_two_cell_rows n v r a beta theta q z s x k rho
    hFirst ha hBeta hTheta hq hs hk hx hAr haLow haHigh
    (by simpa only [g2] using hQr)
    (by simpa only [g,g2] using hZEquation) hnr h50eq hBad
  have haNorm : v-6≤a ∧ a≤v-6+9 ∧ (a+1)/10=1 := by
    unfold PositiveElevenRow at hRows
    omega
  have hStateV : Terminal16State (V++[10,13]) (a-(v-6)) :=
    terminal16_normal_step (V++[10,13]) (v-6) a
      (by simpa only [hUshape,List.cons_append] using hStateU)
      haNorm.1 haNorm.2.1
  have hMword : M=N152CarrySeparation.NeutralRunInverse.aligned V 1 1 := by
    simp only [M,haNorm.2.2]
  have hForwardV : exitCarry V 1=1 := by
    simpa only [hWshape,hUshape,exitCarry,Nat.add_zero,hvDiv,haNorm.2.2] using hWf
  have hTargetZTail : (S.tail++[4]).tail=S.tail.tail++[4] := by rw [hZ]; rfl
  have hAfterTwo :
      paddedScan M ((g2+(g+1)/10)/10) 0 ((g2+theta)%10) 2=S.tail.tail++[4] := by
    have hh := congrArg List.tail hAfter
    simpa only [hJword,padded_scan_cons,List.tail_cons,hTargetZTail,theta] using hh
  have hWtwo : W=v::a::V := by simpa only [hUshape] using hWshape
  have hCanonicalV : V=(Q 47).drop 5 := by
    rw [h47,hWtwo]
    rfl
  refine ⟨W,v,a,V,
    { earlier := h
      even_opening := hKeep.1
      opening := hKeep.2.1
      word47 := h47
      canonical47 := rfl
      bounded47 := hW
      reverse47 := hWr
      forward47 := hWf
      state47 := hStateW
      image48_bounded := hI
      full48 := hFull48
      predecessor := hWtwo
      canonical_predecessor := hCanonicalV
      bounded_predecessor := hV
      forward_predecessor := hForwardV
      image_predecessor_bounded := by simpa only [hMword] using hM
      state_predecessor := hStateV
      rows := ?_
      residual48 := ?_ }⟩
  · simpa only [n,x,beta,s,hzHead] using hRows
  · have hrWord : exitCarry (a::V).reverse 1=r := by
      simpa only [hUshape] using (show exitCarry U.reverse 1=r from rfl)
    simpa only [g,g2,beta,theta,hMword,hrWord] using hAfterTwo

theorem original_head17_eleven_positive_coupled_predecessor
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hEleven : C.headD 0=11)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) :
    ∃ (X S W : List Nat) (v a : Nat) (V : List Nat),
      SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V := by
  obtain ⟨X,S,hEarlier⟩ :=
    phase53_head17_eleven_following_six Q C D E F K R A B h hEleven
  obtain ⟨W,v,a,V,hNew⟩ :=
    original_c11_positive_coupled_predecessor Q C D E F K R A B X S
      hEarlier hsix hp hk7 hFollowing
  exact ⟨X,S,W,v,a,V,hNew⟩

#print axioms original_c11_positive_coupled_predecessor
#print axioms original_head17_eleven_positive_coupled_predecessor
end PhaseFortyEightFiftyOriginalElevenPositiveCoupling
end UniformCapLeftTailDynamics
