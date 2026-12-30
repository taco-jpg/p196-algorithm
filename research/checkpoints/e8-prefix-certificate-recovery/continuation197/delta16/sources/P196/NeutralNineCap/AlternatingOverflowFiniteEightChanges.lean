import P196.NeutralNineCap.AlternatingOverflowFiniteFirstThree
import P196.NeutralNineCap.AlternatingOverflowFiniteWidth
import P196.NeutralNineCap.AlternatingOverflowFifthPhysicalBridge
import P196.NeutralNineCap.AlternatingOverflowFifthPath

/-! Eight actual adjacent changes from a finite original carry window. -/
namespace NeutralNineCap.AlternatingOverflowFiniteEightChanges
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowJointRank
open NeutralNineCap.AlternatingOverflowEventualJointCycle
open NeutralNineCap.AlternatingOverflowFiniteFirstThree
open NeutralNineCap.AlternatingOverflowFiniteWidth
open NeutralNineCap.AlternatingOverflowFifthRank
open NeutralNineCap.AlternatingOverflowFifthPhysicalBridge
open NeutralNineCap.AlternatingOverflowFifthPath
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem cycle_has_phase (s : Nat×Nat) (hc : cycle s=true) :
    ∃ p : Fin 4,s=(phaseA p.val,phaseX p.val) := by
  simp only [cycle,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with ((⟨ha,hx⟩|⟨ha,hx⟩)|⟨ha,hx⟩)|⟨ha,hx⟩
  · exact ⟨0,Prod.ext ha hx⟩
  · exact ⟨1,Prod.ext ha hx⟩
  · exact ⟨2,Prod.ext ha hx⟩
  · exact ⟨3,Prod.ext ha hx⟩

/-- Only the new four-input phase encoding is evaluated here. -/
private theorem phase_cycle_next :
    ∀ p : Fin 4,
      cycleNext (phaseA p.val,phaseX p.val)=
        (phaseA (nextPhase p.val),phaseX (nextPhase p.val)) := by
  decide +kernel

/-- Seven actual even rows suffice for four consecutive prefix changes.
Only the original carry values at offsets0 through94 are assumed. -/
theorem ninety_five_clocks_force_four_prefix_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<95→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    ∃ j,j≤6 ∧ FourPrefixChanges (iterPairs q L (2*((7+j)+1))).2 := by
  let S:=fun i => iterPairs q L (2*((7+i)+1))
  have hd:=finite_alternation_joint_data L q hAd 20 hclock
  have hc (i : Nat) (hi : i≤5) :
      (S i).2 0=8 ∧ cycle (evenJoint q L (7+i))=true ∧
      evenJoint q L ((7+i)+1)=cycleNext (evenJoint q L (7+i)) :=
    finite_alternation_first_three_cycle L q hAd 20 hclock (7+i)
      (by omega) (by omega)
  obtain ⟨p0,hp0⟩:=cycle_has_phase (evenJoint q L 7) (hc 0 (by decide)).2.1
  let p : Nat→Fin 4 := fun i => ⟨(p0.val+i)%4,Nat.mod_lt _ (by decide)⟩
  have hphaseStep (i : Nat) : (p (i+1)).val=nextPhase (p i).val := by
    dsimp [p,nextPhase]
    omega
  have hphase : ∀ i,i≤6→
      evenJoint q L (7+i)=(phaseA (p i).val,phaseX (p i).val) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [p,Nat.add_zero,Nat.mod_eq_of_lt p0.isLt] using hp0
    | succ i ih =>
      intro hi
      have hp:=ih (by omega)
      have hs:=(hc i (by omega)).2.2
      have he : evenJoint q L (7+(i+1))=
          cycleNext (evenJoint q L (7+i)) := by
        simpa only [Nat.add_assoc] using hs
      calc
        evenJoint q L (7+(i+1))=cycleNext (evenJoint q L (7+i)) := he
        _=cycleNext (phaseA (p i).val,phaseX (p i).val) := congrArg cycleNext hp
        _=(phaseA (nextPhase (p i).val),phaseX (nextPhase (p i).val)) :=
          phase_cycle_next (p i)
        _=(phaseA (p (i+1)).val,phaseX (p (i+1)).val) := by rw [hphaseStep]
  have adm (i : Nat) : Admissible (S i).1 (S i).2 :=
    CarryHistory.iterPairs_admissible q L (2*((7+i)+1)) hAd
  have width (i : Nat) (hi : i≤6) : (S i).1=L+(7+i)+1 := by
    have hw:=finite_alternation_width L q 95 hclock (2*((7+i)+1)) (by omega)
    change (S i).1=L+2*((7+i)+1)/2 at hw
    omega
  have wide (i : Nat) (hi : i≤6) : 9≤(S i).1 := by
    have hw:=width i hi
    have hL:=hAd.1
    omega
  let y:=fun i => (S i).2 3
  let z:=fun i => (S i).2 4
  have bound (i : Nat) (hi : i≤6) : y i≤18 ∧ z i≤18 := by
    have hw:=wide i hi
    exact ⟨(adm i).2.2.1 3 (by omega),(adm i).2.2.1 4 (by omega)⟩
  have step : ∀ i,i<6→∃ u v : Fin 2,
      (p (i+1)).val=nextPhase (p i).val ∧
      y (i+1)=nextFourth (p i).val (y i) (z i) u.val v.val ∧
      z (i+1)=nextFifth (p i).val (y i) (z i) u.val v.val ∧
      jointCompatible (p i).val (y i) (z i) u.val v.val=true := by
    intro i hi
    let Q:=nextColumns (S i).2 (S i).1
    have hwS:=wide i (by omega)
    have localClock (k : Nat) (hk : k<2) :
        carry (iterPairs (S i).2 (S i).1 k).2
          (iterPairs (S i).2 (S i).1 k).1=k%2 := by
      change carry (iterPairs (iterPairs q L (2*((7+i)+1))).2
        (iterPairs q L (2*((7+i)+1))).1 k).2
        (iterPairs (iterPairs q L (2*((7+i)+1))).2
          (iterPairs q L (2*((7+i)+1))).1 k).1=k%2
      rw [originalIterPairsShift]
      have hh:=hclock (2*((7+i)+1)+k) (by omega)
      simpa [Nat.add_mod,Nat.mul_mod] using hh
    have hf : carry (S i).2 (S i).1=0 := localClock 0 (by decide)
    have hw : nextWidth (S i).2 (S i).1=(S i).1 := by
      simp only [nextWidth,hf,ite_true]
    have hg : carry Q (S i).1=1 := by
      have hh:=localClock 1 (by decide)
      change carry Q (nextWidth (S i).2 (S i).1)=1 at hh
      simpa only [hw] using hh
    have hp : iterPairs (S i).2 (S i).1 2=S (i+1) := by
      have ht : 2*((7+i)+1)+2=2*((7+(i+1))+1) := by omega
      simpa only [ht] using originalIterPairsShift L q (2*((7+i)+1)) 2
    have hcell (k : Nat) :
        nextColumns Q (S i).1 k=(S (i+1)).2 k := by
      have hh:=congrArg (fun a : Nat×(Nat→Nat) => a.2 k) hp
      simpa only [iterPairs,hw] using hh
    have hnow:=hphase i (by omega)
    change ((S i).2 1,(S i).2 2)=
      (phaseA (p i).val,phaseX (p i).val) at hnow
    have hA : (S i).2 1=phaseA (p i).val := congrArg Prod.fst hnow
    have hX : (S i).2 2=phaseX (p i).val := congrArg Prod.snd hnow
    have hn:=hphase (i+1) (by omega)
    change ((S (i+1)).2 1,(S (i+1)).2 2)=
      (phaseA (p (i+1)).val,phaseX (p (i+1)).val) at hn
    rw [hphaseStep] at hn
    have hnext : (nextColumns Q (S i).1 1,nextColumns Q (S i).1 2)=
        (phaseA (nextPhase (p i).val),phaseX (nextPhase (p i).val)) :=
      (Prod.ext (hcell 1) (hcell 2)).trans hn
    have hhead:=(hd.2.2.2 (7+i) (by omega)).1
    have hback:=(hd.2.2.2 (7+i) (by omega)).2.2
    let u:=carry (S i).2 ((S i).1-5)
    let v:=carry Q ((S i).1-5)
    have hb:=actual_pair_fifth_compatible (S i).1 (S i).2 (adm i)
      (by omega) hhead (p i) hA hX hback hf hg hnext
    change u≤1 ∧ v≤1 ∧
      jointCompatible (p i).val (y i) (z i) u v=true ∧
      nextColumns Q (S i).1 3=nextFourth (p i).val (y i) (z i) u v ∧
      nextColumns Q (S i).1 4=nextFifth (p i).val (y i) (z i) u v at hb
    have hu:=hb.1
    have hv:=hb.2.1
    have hy : y (i+1)=nextFourth (p i).val (y i) (z i) u v :=
      (hcell 3).symm.trans hb.2.2.2.1
    have hz : z (i+1)=nextFifth (p i).val (y i) (z i) u v :=
      (hcell 4).symm.trans hb.2.2.2.2
    exact ⟨⟨u,by omega⟩,⟨v,by omega⟩,hphaseStep i,hy,hz,hb.2.2.1⟩
  obtain ⟨i,hi,hgood⟩:=seven_states_force_four_changes p y z bound step
  have hhead:=(hd.2.2.2 (7+i) (by omega)).1
  have hph:=hphase i hi
  change ((S i).2 1,(S i).2 2)=
    (phaseA (p i).val,phaseX (p i).val) at hph
  have hA : (S i).2 1=phaseA (p i).val := congrArg Prod.fst hph
  have hX : (S i).2 2=phaseX (p i).val := congrArg Prod.snd hph
  exact ⟨i,hi,phase_four_changes_give_prefix (S i).2 (p i) (y i) (z i)
    hhead hA hX rfl rfl hgood⟩

/-- Original symmetry gives eight strictly ordered in-width changes
in one of the seven rows at times16,18,20,22,24,26,28. -/
theorem ninety_five_clocks_force_eight_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<95→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    ∃ j,j≤6 ∧
      EightChangeIndices (iterPairs q L (2*((7+j)+1))).1
        (iterPairs q L (2*((7+j)+1))).2 := by
  obtain ⟨j,hj,hc⟩:=ninety_five_clocks_force_four_prefix_changes L q hAd hclock
  have hw:=finite_alternation_width L q 95 hclock (2*((7+j)+1)) (by omega)
  have hL:=hAd.1
  have hW : 9≤(iterPairs q L (2*((7+j)+1))).1 := by omega
  have had:=CarryHistory.iterPairs_admissible q L (2*((7+j)+1)) hAd
  exact ⟨j,hj,four_prefix_changes_give_eight _ _ had hW hc⟩

#print axioms ninety_five_clocks_force_four_prefix_changes
#print axioms ninety_five_clocks_force_eight_changes
end NeutralNineCap.AlternatingOverflowFiniteEightChanges
