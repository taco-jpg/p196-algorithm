import P196.NeutralNineCap.AlternatingOverflowFiniteJointPath
import P196.NeutralNineCap.AlternatingOverflowEventualJointCycle
import Lean.PrivateName

/-! The original finite carry prefix supplies a finite joint path.
Only accepted finite head/core and actual transition theorems are used.
No carry value beyond the stated horizon is assumed. -/
namespace NeutralNineCap.AlternatingOverflowFiniteFirstThree
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteHeadWindow
open NeutralNineCap.AlternatingOverflowSecondCore
open NeutralNineCap.AlternatingOverflowJointStep
open NeutralNineCap.AlternatingOverflowJointRank
open NeutralNineCap.AlternatingOverflowEventualJointCycle
open NeutralNineCap.AlternatingOverflowFiniteJointPath
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Reuse the unchanged original shift identity under its canonical module. -/
macro "originalIterPairsShift" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.AlternatingOverflowEventualJointCycle
    `NeutralNineCap.AlternatingOverflowEventualJointCycle.iterPairs_shift))

/-- A prefix of 2*N+55 actual alternating clocks supplies all original
joint states through N, all transitions before N, and their exact heads. -/
theorem finite_alternation_joint_data
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (N : Nat)
    (hclock : ∀ i,i<2*N+55→
      carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    (∀ i,i≤N→(evenJoint q L i).1≤18 ∧ (evenJoint q L i).2≤18) ∧
    (∀ i,i≤N→core (evenJoint q L i).1=true) ∧
    (∀ i,i<N→∃ u v : Fin 2,
      evenJoint q L (i+1)=jointStep (evenJoint q L i).1
        (evenJoint q L i).2 u.val v.val) ∧
    (∀ i,i≤N→
      let S:=iterPairs q L (2*(i+1))
      S.2 0=8 ∧ nextColumns S.2 S.1 0=17 ∧ carry S.2 (S.1-1)=1) := by
  let state:=fun i => iterPairs q L (2*(i+1))
  have adm (i : Nat) : Admissible (state i).1 (state i).2 :=
    CarryHistory.iterPairs_admissible q L (2*(i+1)) hAd
  have clockAt (i k : Nat) (hi : i≤N) (hk : k<9) :
      carry (iterPairs (state i).2 (state i).1 k).2
        (iterPairs (state i).2 (state i).1 k).1=k%2 := by
    change carry (iterPairs (iterPairs q L (2*(i+1))).2
      (iterPairs q L (2*(i+1))).1 k).2
      (iterPairs (iterPairs q L (2*(i+1))).2
        (iterPairs q L (2*(i+1))).1 k).1=k%2
    rw [originalIterPairsShift]
    have h:=hclock (2*(i+1)+k) (by omega)
    simpa [Nat.add_mod,Nat.mul_mod] using h
  have headAt (i : Nat) (hi : i≤N) :
      (state i).2 0=8 ∧ nextColumns (state i).2 (state i).1 0=17 ∧
      carry (state i).2 ((state i).1-1)=1 :=
    nine_clock_values_force_initial_pair (state i).1 (state i).2 (adm i)
      (clockAt i 0 hi (by decide)) (clockAt i 1 hi (by decide))
      (clockAt i 2 hi (by decide)) (clockAt i 3 hi (by decide))
      (clockAt i 4 hi (by decide)) (clockAt i 5 hi (by decide))
      (clockAt i 6 hi (by decide)) (clockAt i 7 hi (by decide))
      (clockAt i 8 hi (by decide))
  have coreAt (i : Nat) (hi : i≤N) : SecondCore ((state i).2 1) := by
    have hc:=fifty_five_clocks_force_core_pair
      (iterPairs q L (2*i)).1 (iterPairs q L (2*i)).2
      (CarryHistory.iterPairs_admissible q L (2*i) hAd) (by
        intro k hk
        rw [originalIterPairsShift]
        have h:=hclock (2*i+k) (by omega)
        simpa [Nat.add_mod,Nat.mul_mod] using h)
    have ht : 2*i+2=2*(i+1) := by omega
    simpa only [originalIterPairsShift,ht] using hc.1
  have lowerSecond (i : Nat) (hi : i≤N) : 10≤(state i).2 1 := by
    have hc:=coreAt i hi
    unfold SecondCore at hc
    omega
  have widthAt (i : Nat) (hi : i≤N) : 3≤(state i).1 := by
    have ha:=adm i
    have hh:=(headAt i hi).1
    have hl:=lowerSecond i hi
    by_cases hw : 3≤(state i).1
    · exact hw
    · have casesL : (state i).1=1 ∨ (state i).1=2 := by
        have hp:=ha.1
        omega
      rcases casesL with h1|h2
      · have hback:=(headAt i hi).2.2
        have hz : carry (state i).2 ((state i).1-1)=0 := by rw [h1];rfl
        omega
      · have he:=ha.2.2.2.1 0 ha.1
        have hz : (state i).2 0=(state i).2 1 := by
          simpa only [h2,Nat.sub_zero,Nat.reduceSub] using he
        omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hw:=widthAt i hi
    exact ⟨(adm i).2.2.1 1 (by omega),(adm i).2.2.1 2 (by omega)⟩
  · intro i hi
    have hn:=coreAt i hi
    change core ((state i).2 1)=true
    rcases hn with h|h|h|h <;> simp [core,h]
  · intro i hi
    let S:=state i
    let Q:=nextColumns S.2 S.1
    have hS : Admissible S.1 S.2 := adm i
    have hL : 3≤S.1 := widthAt i (by omega)
    have hf : carry S.2 S.1=0 := clockAt i 0 (by omega) (by decide)
    have hw : nextWidth S.2 S.1=S.1 := by simp only [nextWidth,hf,ite_true]
    have hg : carry Q S.1=1 := by
      have h1:=clockAt i 1 (by omega) (by decide)
      change carry Q (nextWidth S.2 S.1)=1 at h1
      simpa only [hw] using h1
    have hQ : Admissible S.1 Q := by
      simpa only [hw] using NormalizationBridge.admissible_next S.2 S.1 hS
    have hu:=carry_bounded S.2 S.1 hS.2.2.1 (S.1-3) (by omega)
    have hv:=carry_bounded Q S.1 hQ.2.2.1 (S.1-3) (by omega)
    let u : Fin 2 := ⟨carry S.2 (S.1-3),by omega⟩
    let v : Fin 2 := ⟨carry Q (S.1-3),by omega⟩
    have hj:=actual_pair_joint_step S.1 S.2 hS
      (headAt i (by omega)).1 (lowerSecond i (by omega))
      (headAt i (by omega)).2.2 hf hg
    have ht : 2*(i+1)+2=2*((i+1)+1) := by omega
    have he : iterPairs S.2 S.1 2=state (i+1) := by
      simpa only [ht] using originalIterPairsShift L q (2*(i+1)) 2
    have hp:=congrArg (fun z : Nat×(Nat→Nat) => (z.2 1,z.2 2)) he
    have hnext : evenJoint q L (i+1)=
        (nextColumns (nextColumns S.2 S.1) S.1 1,
          nextColumns (nextColumns S.2 S.1) S.1 2) := by
      simpa only [iterPairs,hw] using hp.symm
    exact ⟨u,v,hnext.trans hj⟩
  · exact headAt

/-- A finite actual clock window forces the exact original joint cycle
and its successor on every indicated interior pair. -/
theorem finite_alternation_first_three_cycle
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (N : Nat)
    (hclock : ∀ i,i<2*N+55→
      carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) (hN : n+8≤N) :
    (iterPairs q L (2*(n+1))).2 0=8 ∧
      cycle (evenJoint q L n)=true ∧
      evenJoint q L (n+1)=cycleNext (evenJoint q L n) := by
  have hd:=finite_alternation_joint_data L q hAd N hclock
  have hc:=finite_joint_path_cycle_successor (evenJoint q L) N
    hd.1 hd.2.1 hd.2.2.1 n hn hN
  exact ⟨(hd.2.2.2 n (by omega)).1,hc⟩

#print axioms finite_alternation_joint_data
#print axioms finite_alternation_first_three_cycle
end NeutralNineCap.AlternatingOverflowFiniteFirstThree
