import P196.NeutralNineCap.AlternatingOverflowFifthRank

/-! A finite path consequence of the fifth-lift certificate.
The six transitions keep their original phase and coefficient formulas.
Natural coordinates need bounds only on the seven displayed states.
No graph table is evaluated here, and no physical path is invented. -/
namespace NeutralNineCap.AlternatingOverflowFifthPath
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFifthRank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Six exact witnessed edges give seven states. If every state lacked
four prefix changes, their ranks would make six strict descents from a
value at most five. No transition after index five is used. -/
theorem seven_states_force_four_changes
    (p : Nat→Fin 4) (y z : Nat→Nat)
    (hb : ∀ i,i≤6→y i≤18 ∧ z i≤18)
    (hstep : ∀ i,i<6→∃ u v : Fin 2,
      (p (i+1)).val=nextPhase (p i).val ∧
      y (i+1)=nextFourth (p i).val (y i) (z i) u.val v.val ∧
      z (i+1)=nextFifth (p i).val (y i) (z i) u.val v.val ∧
      jointCompatible (p i).val (y i) (z i) u.val v.val=true) :
    ∃ i,i≤6 ∧ fourChanges (p i).val (y i) (z i)=true := by
  by_cases hex : ∃ i,i≤6 ∧ fourChanges (p i).val (y i) (z i)=true
  · exact hex
  · exfalso
    have hbad (i : Nat) (hi : i≤6) :
        fourChanges (p i).val (y i) (z i)=false := by
      cases hbit : fourChanges (p i).val (y i) (z i) with
      | false => rfl
      | true => exact False.elim (hex ⟨i,hi,hbit⟩)
    have hdesc (i : Nat) (hi : i<6) :
        badRank (p (i+1)).val (y (i+1)) (z (i+1)) <
          badRank (p i).val (y i) (z i) := by
      obtain ⟨u,v,hp,hy,hz,hjoint⟩:=hstep i hi
      have hy19 : y i<19 := by have h:=(hb i (by omega)).1;omega
      have hz19 : z i<19 := by have h:=(hb i (by omega)).2;omega
      have hcert:=(finite_fifth_lift_rank (p i) ⟨y i,hy19⟩ ⟨z i,hz19⟩ u v).2 hjoint
      dsimp only at hcert
      have hnext :
          fourChanges (nextPhase (p i).val)
            (nextFourth (p i).val (y i) (z i) u.val v.val)
            (nextFifth (p i).val (y i) (z i) u.val v.val)=false := by
        simpa only [hp,hy,hz] using hbad (i+1) (by omega)
      have hd:=hcert.2.2 (hbad i (by omega)) hnext
      simpa only [hp,hy,hz] using hd
    have descend (k : Nat) : k≤6 →
        badRank (p k).val (y k) (z k)+k ≤ badRank (p 0).val (y 0) (z 0) := by
      induction k with
      | zero =>
        intro _
        simpa only [Nat.add_zero] using Nat.le_refl (badRank (p 0).val (y 0) (z 0))
      | succ k ih =>
        intro hk
        have hprev:=ih (by omega)
        have hd:=hdesc k (by omega)
        omega
    have hd:=descend 6 (by omega)
    have hy0 : y 0<19 := by have h:=(hb 0 (by omega)).1;omega
    have hz0 : z 0<19 := by have h:=(hb 0 (by omega)).2;omega
    have hr:=(finite_fifth_lift_rank (p 0) ⟨y 0,hy0⟩ ⟨z 0,hz0⟩
      (0 : Fin 2) (0 : Fin 2)).1
    omega

def FourPrefixChanges (q : Nat→Nat) : Prop :=
  q 0≠q 1 ∧ q 1≠q 2 ∧ q 2≠q 3 ∧ q 3≠q 4

/-- Eight ordered in-width adjacent changes in one coefficient row. -/
def EightChangeIndices (W : Nat) (q : Nat→Nat) : Prop :=
  ∃ a b c d e f g h : Nat,
    a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g<h ∧ h+1<W ∧
    q a≠q (a+1) ∧ q b≠q (b+1) ∧ q c≠q (c+1) ∧ q d≠q (d+1) ∧
    q e≠q (e+1) ∧ q f≠q (f+1) ∧ q g≠q (g+1) ∧ q h≠q (h+1)

/-- The phase's head is eight and its second coefficient is one of
twelve, thirteen, fourteen or sixteen. Thus the rank predicate supplies
the remaining three differences of the same five-coefficient prefix. -/
theorem phase_four_changes_give_prefix
    (q : Nat→Nat) (p : Fin 4) (y z : Nat)
    (hhead : q 0=8) (ha : q 1=phaseA p.val) (hx : q 2=phaseX p.val)
    (hy : q 3=y) (hz : q 4=z)
    (hc : fourChanges p.val y z=true) :
    FourPrefixChanges q := by
  have h0 : 8≠phaseA p.val := by
    unfold phaseA
    split
    · omega
    · split
      · omega
      · split <;> omega
  have h1 : phaseA p.val≠phaseX p.val := by
    intro he
    simp [fourChanges,he] at hc
  have h2 : phaseX p.val≠y := by
    intro he
    simp [fourChanges,he] at hc
  have h3 : y≠z := by
    intro he
    simp [fourChanges,he] at hc
  simpa only [FourPrefixChanges,hhead,ha,hx,hy,hz] using
    And.intro h0 (And.intro h1 (And.intro h2 h3))

/-- Original symmetry reflects the four prefix changes to four
disjoint positions at the opposite end of the same row. Width nine
suffices, including at the two middle neighboring positions. -/
theorem four_prefix_changes_give_eight
    (W : Nat) (q : Nat→Nat) (hAd : Admissible W q)
    (hW : 9≤W) (hc : FourPrefixChanges q) :
    EightChangeIndices W q := by
  have h0 : q (W-1)=q 0 := by
    simpa only [Nat.sub_zero] using (hAd.2.2.2.1 0 (by omega)).symm
  have h1 : q (W-2)=q 1 := by
    simpa only [show W-1-1=W-2 by omega] using (hAd.2.2.2.1 1 (by omega)).symm
  have h2 : q (W-3)=q 2 := by
    simpa only [show W-1-2=W-3 by omega] using (hAd.2.2.2.1 2 (by omega)).symm
  have h3 : q (W-4)=q 3 := by
    simpa only [show W-1-3=W-4 by omega] using (hAd.2.2.2.1 3 (by omega)).symm
  have h4 : q (W-5)=q 4 := by
    simpa only [show W-1-4=W-5 by omega] using (hAd.2.2.2.1 4 (by omega)).symm
  have e4 : W-5+1=W-4 := by omega
  have e3 : W-4+1=W-3 := by omega
  have e2 : W-3+1=W-2 := by omega
  have e1 : W-2+1=W-1 := by omega
  unfold FourPrefixChanges at hc
  refine ⟨0,1,2,3,W-5,W-4,W-3,W-2,?_⟩
  simp only [Nat.reduceAdd,e4,e3,e2,e1]
  omega

#print axioms seven_states_force_four_changes
#print axioms phase_four_changes_give_prefix
#print axioms four_prefix_changes_give_eight
end NeutralNineCap.AlternatingOverflowFifthPath
