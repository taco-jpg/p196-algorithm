import P196.UniformCapLeftTailDynamics.RootEightLatePrefixHeadExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEnds
import Lean.PrivateName

/-! Pull both surviving phase-eleven last alternatives back along the SAME
phase8/9/10 word chain. Every displayed carry is the exit of its actual
dropLast word. The final consumer uses the full returning-family producer. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open OpeningThirdInternal PhaseEightSixteenPrefix PhaseTenFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace LatePrefixTerminalPullback

macro "lateExistingAlignedNonempty" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightLatePrefixHeadExclusion
    `UniformCapLeftTailDynamics.LatePrefixHeadExclusion.aligned_nonempty))
macro "lateExistingPhase8Nonempty" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightLatePrefixHeadExclusion
    `UniformCapLeftTailDynamics.LatePrefixHeadExclusion.phase8_nonempty))

abbrev LateTerminalDomain (b t a : Nat) : Prop :=
  (b=0 ∧ ((t=0 ∧ a=0) ∨ t=1 ∨ (t=2 ∧ a=1) ∨
    (t=5 ∧ a=1) ∨ (t=6 ∧ a=0) ∨ (t=7 ∧ a=0))) ∨
  (b=1 ∧ (t=2 ∨ t=4 ∨ (t=6 ∧ a=1) ∨
    (t=7 ∧ a=0) ∨ (t=8 ∧ a=1) ∨ (t=9 ∧ a=0)))

private theorem finite_terminal_cases :
    ∀ (b : Fin 2) (t : Fin 19) (a c d e : Fin 2),
      let u := (t.val+a.val)%10+t.val%10
      let v := 4+4*b.val+(u+c.val)/10+u%10
      let r := (v+d.val)%10+(v+1)%10
      let s := (5+9*b.val+(r+e.val)/10)%10+(r+b.val)%10
      (t.val+a.val)/10=0 → (v+d.val)/10=b.val →
      (s=10 ∨ s=12 ∨ s=15 ∨ s=17) →
      LateTerminalDomain b.val t.val a.val := by
  intro b t a c d e
  have hbCases : b.val=0 ∨ b.val=1 := by
    have hh := b.isLt
    omega
  have htCases : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 ∨ t.val=4 ∨ t.val=5 ∨ t.val=6 ∨ t.val=7 ∨ t.val=8 ∨ t.val=9 ∨ t.val=10 ∨ t.val=11 ∨ t.val=12 ∨ t.val=13 ∨ t.val=14 ∨ t.val=15 ∨ t.val=16 ∨ t.val=17 ∨ t.val=18 := by
    have hh := t.isLt
    omega
  have haCases : a.val=0 ∨ a.val=1 := by
    have hh := a.isLt
    omega
  have hcCases : c.val=0 ∨ c.val=1 := by
    have hh := c.isLt
    omega
  have hdCases : d.val=0 ∨ d.val=1 := by
    have hh := d.isLt
    omega
  have heCases : e.val=0 ∨ e.val=1 := by
    have hh := e.isLt
    omega
  rcases hbCases with hb|hb <;>
  rcases htCases with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht <;>
  rcases haCases with ha|ha <;>
  rcases hcCases with hc|hc <;>
  rcases hdCases with hd|hd <;>
  rcases heCases with he|he <;>
  simp_all [LateTerminalDomain]

private theorem last_exit (X : List Nat) (c : Nat) (hne : X≠[]) :
    exitCarry X c=(X.getLastD 0+exitCarry X.dropLast c)/10 := by
  have he := congrArg (fun A : List Nat => exitCarry A c)
    (opening_split_last X hne)
  simpa only [exit_append,exitCarry] using he

/-- A necessary terminal restriction of one complete word chain. -/
theorem shared_terminal_pullback
    (T : List Nat) (b : Nat) (hb : b≤1)
    (hT : bounded T) (hne : T≠[]) (hTf : exitCarry T 0=0)
    (hW : bounded (aligned T 0 0))
    (hL : bounded (phase8Prefix (aligned T 0 0) (4+4*b)))
    (hLf : exitCarry (phase8Prefix (aligned T 0 0) (4+4*b)) 1=b)
    (hR : bounded (aligned (phase8Prefix (aligned T 0 0) (4+4*b)) 1 1))
    (hSend :
      (phase10Prefix (aligned (phase8Prefix (aligned T 0 0) (4+4*b)) 1 1)
        (5+9*b)).getLastD 0=10 ∨
      (phase10Prefix (aligned (phase8Prefix (aligned T 0 0) (4+4*b)) 1 1)
        (5+9*b)).getLastD 0=12 ∨
      (phase10Prefix (aligned (phase8Prefix (aligned T 0 0) (4+4*b)) 1 1)
        (5+9*b)).getLastD 0=15 ∨
      (phase10Prefix (aligned (phase8Prefix (aligned T 0 0) (4+4*b)) 1 1)
        (5+9*b)).getLastD 0=17) :
    LateTerminalDomain b (T.getLastD 0) (exitCarry T.dropLast 0) := by
  let W := aligned T 0 0
  let L := phase8Prefix W (4+4*b)
  let R := aligned L 1 1
  let S := phase10Prefix R (5+9*b)
  change bounded W at hW
  change bounded L at hL
  change exitCarry L 1=b at hLf
  change bounded R at hR
  change S.getLastD 0=10 ∨ S.getLastD 0=12 ∨
    S.getLastD 0=15 ∨ S.getLastD 0=17 at hSend
  have hWne : W≠[] := lateExistingAlignedNonempty T 0 0 hne
  have hLne : L≠[] := lateExistingPhase8Nonempty W (4+4*b) hWne
  have hRne : R≠[] := lateExistingAlignedNonempty L 1 1 hLne
  let t := T.getLastD 0
  let a := exitCarry T.dropLast 0
  let c := exitCarry W.dropLast 1
  let d := exitCarry L.dropLast 1
  let e := exitCarry R.dropLast 0
  have ht : t≤18 := phase12ExistingLastBound T hT hne
  have ha : a≤1 := exit_bound T.dropLast 0 (by decide)
    (phase12ExistingDropBound T hT hne)
  have hc : c≤1 := exit_bound W.dropLast 1 (by decide)
    (phase12ExistingDropBound W hW hWne)
  have hd : d≤1 := exit_bound L.dropLast 1 (by decide)
    (phase12ExistingDropBound L hL hLne)
  have he : e≤1 := exit_bound R.dropLast 0 (by decide)
    (phase12ExistingDropBound R hR hRne)
  have htf : (t+a)/10=0 := (last_exit T 0 hne).symm.trans hTf
  have hu := phase12ExistingAlignedLast T 0 0 hne
  change W.getLastD 0=(t+a)%10+(t+0)%10 at hu
  simp only [Nat.add_zero] at hu
  have hv := phase12ExistingShiftedLast W 1 0
    (4+4*b+exitCarry W 1) (7+exitCarry W.reverse 0) hWne
  change L.getLastD 0=(4+4*b+exitCarry W 1)+(W.getLastD 0+0)%10 at hv
  simp only [Nat.add_zero] at hv
  rw [last_exit W 1 hWne] at hv
  have hr := phase12ExistingAlignedLast L 1 1 hLne
  change R.getLastD 0=(L.getLastD 0+d)%10+(L.getLastD 0+1)%10 at hr
  have hs := phase12ExistingShiftedLast R 0 ((5+9*b+1)/10)
    ((5+9*b+exitCarry R 0)%10)
    (6+exitCarry R.reverse ((5+9*b+1)/10)) hRne
  change S.getLastD 0=(5+9*b+exitCarry R 0)%10+
    (R.getLastD 0+(5+9*b+1)/10)%10 at hs
  have hq : (5+9*b+1)/10=b := by omega
  rw [hq,last_exit R 0 hRne] at hs
  have hlb : (L.getLastD 0+d)/10=b := (last_exit L 1 hLne).symm.trans hLf
  rw [hv,hu] at hlb
  rw [hs,hr,hv,hu] at hSend
  exact finite_terminal_cases ⟨b,by omega⟩ ⟨t,by omega⟩
    ⟨a,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩
    htf hlb hSend

end LatePrefixTerminalPullback

/-- The phase14/15 constraints restrict the same phase-seven tail. -/
theorem returning_shared_late_terminal_domain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (T : List Nat) (b : Nat) (hb : b≤1)
    (hT : bounded T) (hTf : exitCarry T 0=0) (hTr : exitCarry T.reverse 0=1)
    (hW : bounded (aligned T 0 0))
    (hL : bounded (phase8Prefix (aligned T 0 0) (4+4*b)))
    (hLf : exitCarry (phase8Prefix (aligned T 0 0) (4+4*b)) 1=b)
    (hrow10 : Q 10=aligned (phase8Prefix (aligned T 0 0) (4+4*b)) 1 1++
      [5+9*b,14]) :
    LatePrefixTerminalPullback.LateTerminalDomain
      b (T.getLastD 0) (exitCarry T.dropLast 0) := by
  let R := aligned (phase8Prefix (aligned T 0 0) (4+4*b)) 1 1
  let S := phase10Prefix R (5+9*b)
  have hz : 5+9*b=5 ∨ 5+9*b=14 := by omega
  obtain ⟨hR,_,_,_,_,_,_,_,_,_,_,_,_,_,hSends⟩ :=
    returning_phase10_two_sided_prefix Q h R (5+9*b) hz hrow10
  change PhaseElevenEnds S at hSends
  obtain ⟨A,B,_,_,_,hLast⟩ := hSends
  have hSend : S.getLastD 0=10 ∨ S.getLastD 0=12 ∨
      S.getLastD 0=15 ∨ S.getLastD 0=17 := by
    rcases hLast with h10|h12|h15|h17
    · exact Or.inl (by rw [h10.1,List.getLastD_concat])
    · exact Or.inr (Or.inl (by rw [h12.1,List.getLastD_concat]))
    · exact Or.inr (Or.inr (Or.inl (by rw [h15.1,List.getLastD_concat])))
    · exact Or.inr (Or.inr (Or.inr (by rw [h17.1,List.getLastD_concat])))
  have hne : T≠[] := by
    intro hz
    simp [hz,exitCarry] at hTr
  exact LatePrefixTerminalPullback.shared_terminal_pullback
    T b hb hT hne hTf hW hL hLf hR hSend

#print axioms LatePrefixTerminalPullback.shared_terminal_pullback
#print axioms returning_shared_late_terminal_domain
end UniformCapLeftTailDynamics
