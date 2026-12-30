import P196.NeutralNineCap.AlternatingOverflowFiniteFirstThree
import P196.NeutralNineCap.AlternatingOverflowFiniteWidth
import P196.NeutralNineCap.AlternatingOverflowFiniteFourthBridge
import P196.NeutralNineCap.AlternatingOverflowSixChanges

/-! Six actual adjacent changes forced by a finite alternating clock.
The entire argument is confined to the original ninety-one clock values.
No infinite extension, stock bound, stable band, or return is assumed. -/
namespace NeutralNineCap.AlternatingOverflowFiniteSixChanges
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowJointRank
open NeutralNineCap.AlternatingOverflowEventualJointCycle
open NeutralNineCap.AlternatingOverflowFiniteFirstThree
open NeutralNineCap.AlternatingOverflowFiniteWidth
open NeutralNineCap.AlternatingOverflowFiniteFourthBridge
open NeutralNineCap.AlternatingOverflowPrefixChanges
open NeutralNineCap.AlternatingOverflowSixChanges
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- One of the original rows at times16,18,20,22,24 has three
consecutive prefix changes, from a finite clock prefix alone. -/
theorem ninety_one_clocks_force_three_prefix_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<91→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    ∃ j,j≤4 ∧ ThreePrefixChanges (iterPairs q L (2*((7+j)+1))).2 := by
  have hd:=finite_alternation_joint_data L q hAd 18 hclock
  have hc (n : Nat) (hn : 7≤n) (h10 : n≤10) :
      (iterPairs q L (2*(n+1))).2 0=8 ∧
      cycle (evenJoint q L n)=true ∧
      evenJoint q L (n+1)=cycleNext (evenJoint q L n) :=
    finite_alternation_first_three_cycle L q hAd 18 hclock n hn (by omega)
  have h7:=hc 7 (by decide) (by decide)
  have h8:=hc 8 (by decide) (by decide)
  have h9:=hc 9 (by decide) (by decide)
  have e7 : evenJoint q L 8=cycleNext (evenJoint q L 7) := h7.2.2
  have e8 : evenJoint q L 9=cycleNext (evenJoint q L 8) := h8.2.2
  have e9 : evenJoint q L 10=cycleNext (evenJoint q L 9) := h9.2.2
  have hphaseWithin : ∃ j,j≤3 ∧ evenJoint q L (7+j)=(12,9) := by
    have hh:=h7.2.1
    simp only [cycle,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
    rcases hh with ((⟨ha,hx⟩ | ⟨ha,hx⟩) | ⟨ha,hx⟩) | ⟨ha,hx⟩
    · exact ⟨0,by decide,Prod.ext ha hx⟩
    · refine ⟨3,by decide,?_⟩
      have he : evenJoint q L 7=(13,5) := Prod.ext ha hx
      change evenJoint q L 10=(12,9)
      rw [e9,e8,e7,he]
      rfl
    · refine ⟨2,by decide,?_⟩
      have he : evenJoint q L 7=(14,8) := Prod.ext ha hx
      change evenJoint q L 9=(12,9)
      rw [e8,e7,he]
      rfl
    · refine ⟨1,by decide,?_⟩
      have he : evenJoint q L 7=(16,16) := Prod.ext ha hx
      change evenJoint q L 8=(12,9)
      rw [e7,he]
      rfl
  obtain ⟨j,hj,hphase⟩:=hphaseWithin
  let n:=7+j
  let S:=iterPairs q L (2*(n+1))
  let R:=iterPairs q L (2*(n+2))
  let Q:=nextColumns S.2 S.1
  have hn : 7≤n := by dsimp [n];omega
  have h10 : n≤10 := by dsimp [n];omega
  have hnow:=hd.2.2.2 n (by omega)
  have h0 : S.2 0=8 := hnow.1
  have hback : carry S.2 (S.1-1)=1 := hnow.2.2
  change (S.2 1,S.2 2)=(12,9) at hphase
  have h1 : S.2 1=12 := congrArg Prod.fst hphase
  have h2 : S.2 2=9 := congrArg Prod.snd hphase
  by_cases h3 : S.2 3=9
  · have hS : Admissible S.1 S.2 :=
      CarryHistory.iterPairs_admissible q L (2*(n+1)) hAd
    have hwS : S.1=L+n+1 := by
      have hw:=finite_alternation_width L q 91 hclock (2*(n+1)) (by omega)
      change S.1=L+2*(n+1)/2 at hw
      omega
    have hL := hAd.1
    have hW : 4≤S.1 := by omega
    have localClock (k : Nat) (hk : k<2) :
        carry (iterPairs S.2 S.1 k).2 (iterPairs S.2 S.1 k).1=k%2 := by
      change carry (iterPairs (iterPairs q L (2*(n+1))).2
        (iterPairs q L (2*(n+1))).1 k).2
        (iterPairs (iterPairs q L (2*(n+1))).2
          (iterPairs q L (2*(n+1))).1 k).1=k%2
      rw [originalIterPairsShift]
      have hh:=hclock (2*(n+1)+k) (by omega)
      simpa [Nat.add_mod,Nat.mul_mod] using hh
    have hf : carry S.2 S.1=0 := localClock 0 (by decide)
    have hw : nextWidth S.2 S.1=S.1 := by simp only [nextWidth,hf,ite_true]
    have hg : carry Q S.1=1 := by
      have hh:=localClock 1 (by decide)
      change carry Q (nextWidth S.2 S.1)=1 at hh
      simpa only [hw] using hh
    have hp : iterPairs S.2 S.1 2=R := by
      have ht : 2*(n+1)+2=2*(n+2) := by omega
      simpa only [ht] using originalIterPairsShift L q (2*(n+1)) 2
    have hcell (k : Nat) : nextColumns Q S.1 k=R.2 k := by
      have hh:=congrArg (fun z : Nat×(Nat→Nat) => z.2 k) hp
      simpa only [iterPairs,hw] using hh
    have hrpair : (R.2 1,R.2 2)=(13,5) := by
      have hh:=(hc n hn h10).2.2
      change (R.2 1,R.2 2)=cycleNext (S.2 1,S.2 2) at hh
      rw [h1,h2] at hh
      exact hh
    have hrawpair : (nextColumns Q S.1 1,nextColumns Q S.1 2)=(13,5) :=
      (Prod.ext (hcell 1) (hcell 2)).trans hrpair
    have hrawzero:=actual_phase_twelve_repeat_nine_next_zero
      S.1 S.2 hS hW h0 h1 h2 h3 hback hf hg hrawpair
    have hr3 : R.2 3=0 := (hcell 3).symm.trans hrawzero
    have hr0 : R.2 0=8 := by
      have hh:=(hd.2.2.2 (n+1) (by omega)).1
      simpa only [Nat.add_assoc,Nat.reduceAdd] using hh
    have hr1 : R.2 1=13 := congrArg Prod.fst hrpair
    have hr2 : R.2 2=5 := congrArg Prod.snd hrpair
    have hr : ThreePrefixChanges R.2 := by
      unfold ThreePrefixChanges
      omega
    refine ⟨j+1,by omega,?_⟩
    simpa only [R,n,Nat.add_assoc,Nat.reduceAdd] using hr
  · refine ⟨j,by omega,?_⟩
    change ThreePrefixChanges S.2
    unfold ThreePrefixChanges
    omega

/-- The same finite clock prefix forces six strictly ordered in-width
adjacent changes in one of those five original rows. The reflection lemma
and all actual admissibility facts are reused without any stock premise. -/
theorem ninety_one_clocks_force_six_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<91→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    ∃ j,j≤4 ∧
      SixChangeIndices (iterPairs q L (2*((7+j)+1))).1
        (iterPairs q L (2*((7+j)+1))).2 := by
  obtain ⟨j,hj,hc⟩:=ninety_one_clocks_force_three_prefix_changes L q hAd hclock
  have hw:=finite_alternation_width L q 91 hclock (2*((7+j)+1)) (by omega)
  have hL:=hAd.1
  have hW : 7≤(iterPairs q L (2*((7+j)+1))).1 := by omega
  have had:=CarryHistory.iterPairs_admissible q L (2*((7+j)+1)) hAd
  exact ⟨j,hj,three_prefix_changes_give_six _ _ had hW hc⟩

#print axioms ninety_one_clocks_force_three_prefix_changes
#print axioms ninety_one_clocks_force_six_changes
end NeutralNineCap.AlternatingOverflowFiniteSixChanges
