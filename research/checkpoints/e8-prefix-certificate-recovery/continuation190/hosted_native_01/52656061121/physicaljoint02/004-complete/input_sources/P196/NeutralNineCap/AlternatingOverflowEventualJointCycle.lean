import P196.NeutralNineCap.AlternatingOverflowSecondCore
import P196.NeutralNineCap.AlternatingOverflowJointPath

/-! The eventual joint cycle follows from an original unbounded
alternating iterPairs orbit, without any normalized-return premise. -/
namespace NeutralNineCap.AlternatingOverflowEventualJointCycle
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteHeadWindow
open NeutralNineCap.AlternatingOverflowSecondCore
open NeutralNineCap.AlternatingOverflowJointStep
open NeutralNineCap.AlternatingOverflowJointRank
open NeutralNineCap.AlternatingOverflowJointPath
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def evenJoint (q : Nat→Nat) (L n : Nat) : Nat×Nat :=
  ((iterPairs q L (2*(n+1))).2 1,(iterPairs q L (2*(n+1))).2 2)

private theorem iterPairs_shift (L : Nat) (q : Nat→Nat) (s t : Nat) :
    iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t=iterPairs q L (s+t) := by
  induction t with
  | zero => simp only [iterPairs,Nat.add_zero]
  | succ t ih =>
    rw [Nat.add_succ]
    exact congrArg (fun z : Nat×(Nat→Nat) =>
      (nextWidth z.2 z.1,nextColumns z.2 z.1)) ih

/-- From actual time16 onward at every even phase, the first coefficient
is8 and the second/third pair follows the exact four-cycle. This is a
necessary consequence of an infinite actual alternating carry history,
not an assertion that such a history or a returning finite row exists. -/
theorem infinite_alternation_eventual_first_three_cycle
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    ∀ n,7≤n →
      (iterPairs q L (2*(n+1))).2 0=8 ∧
      cycle (evenJoint q L n)=true ∧
      evenJoint q L (n+1)=cycleNext (evenJoint q L n) ∧
      evenJoint q L (n+4)=evenJoint q L n := by
  let state := fun n => iterPairs q L (2*(n+1))
  let s := evenJoint q L
  have adm (n : Nat) : Admissible (state n).1 (state n).2 :=
    CarryHistory.iterPairs_admissible q L (2*(n+1)) hAd
  have clockAt (n i : Nat) :
      carry (iterPairs (state n).2 (state n).1 i).2
        (iterPairs (state n).2 (state n).1 i).1=i%2 := by
    change carry (iterPairs (iterPairs q L (2*(n+1))).2
      (iterPairs q L (2*(n+1))).1 i).2
      (iterPairs (iterPairs q L (2*(n+1))).2
        (iterPairs q L (2*(n+1))).1 i).1=i%2
    rw [iterPairs_shift]
    simpa [Nat.add_mod,Nat.mul_mod] using hclock (2*(n+1)+i)
  have headAt (n : Nat) :
      (state n).2 0=8 ∧ nextColumns (state n).2 (state n).1 0=17 ∧
      carry (state n).2 ((state n).1-1)=1 :=
    nine_clock_values_force_initial_pair (state n).1 (state n).2 (adm n)
      (clockAt n 0) (clockAt n 1) (clockAt n 2)
      (clockAt n 3) (clockAt n 4) (clockAt n 5)
      (clockAt n 6) (clockAt n 7) (clockAt n 8)
  have coreAt (n : Nat) : SecondCore ((state n).2 1) :=
    (infinite_alternation_second_core L q hAd hclock n).1
  have lowerSecond (n : Nat) : 10≤(state n).2 1 := by
    have hc := coreAt n
    unfold SecondCore at hc
    omega
  have widthAt (n : Nat) : 3≤(state n).1 := by
    have ha := adm n
    have hh := (headAt n).1
    have hl := lowerSecond n
    by_cases hw : 3≤(state n).1
    · exact hw
    · have casesL : (state n).1=1 ∨ (state n).1=2 := by
        have hp := ha.1
        omega
      rcases casesL with h1|h2
      · have hback := (headAt n).2.2
        have hz : carry (state n).2 ((state n).1-1)=0 := by rw [h1]; rfl
        omega
      · have he := ha.2.2.2.1 0 ha.1
        have hz : (state n).2 0=(state n).2 1 := by
          simpa only [h2,Nat.sub_zero,Nat.reduceSub] using he
        omega
  have hb : BoundedPath s := by
    intro n
    have hn := widthAt n
    exact ⟨(adm n).2.2.1 1 (by omega),(adm n).2.2.1 2 (by omega)⟩
  have hc : CorePath s := by
    intro n
    have hn := coreAt n
    change core ((state n).2 1)=true
    rcases hn with h|h|h|h <;> simp [core,h]
  have hs : StepPath s := by
    intro n
    let S := state n
    let Q := nextColumns S.2 S.1
    have hS : Admissible S.1 S.2 := adm n
    have hL : 3≤S.1 := widthAt n
    have hf : carry S.2 S.1=0 := clockAt n 0
    have hw : nextWidth S.2 S.1=S.1 := by simp only [nextWidth,hf,ite_true]
    have hg : carry Q S.1=1 := by
      have h1 := clockAt n 1
      change carry Q (nextWidth S.2 S.1)=1 at h1
      simpa only [hw] using h1
    have hQ : Admissible S.1 Q := by
      simpa only [hw] using NormalizationBridge.admissible_next S.2 S.1 hS
    have hu := carry_bounded S.2 S.1 hS.2.2.1 (S.1-3) (by omega)
    have hv := carry_bounded Q S.1 hQ.2.2.1 (S.1-3) (by omega)
    let u : Fin 2 := ⟨carry S.2 (S.1-3),by omega⟩
    let v : Fin 2 := ⟨carry Q (S.1-3),by omega⟩
    have hj := actual_pair_joint_step S.1 S.2 hS
      (headAt n).1 (lowerSecond n) (headAt n).2.2 hf hg
    have ht : 2*(n+1)+2=2*((n+1)+1) := by omega
    have he : iterPairs S.2 S.1 2=state (n+1) := by
      simpa only [ht] using iterPairs_shift L q (2*(n+1)) 2
    have hp := congrArg (fun z : Nat×(Nat→Nat) => (z.2 1,z.2 2)) he
    have hnext : s (n+1)=
        (nextColumns (nextColumns S.2 S.1) S.1 1,
          nextColumns (nextColumns S.2 S.1) S.1 2) := by
      simpa only [iterPairs,hw] using hp.symm
    exact ⟨u,v,hnext.trans hj⟩
  have result := joint_path_eventual_four_cycle s hb hc hs
  intro n hn
  exact ⟨(headAt n).1,result n hn⟩

#print axioms infinite_alternation_eventual_first_three_cycle
end NeutralNineCap.AlternatingOverflowEventualJointCycle
