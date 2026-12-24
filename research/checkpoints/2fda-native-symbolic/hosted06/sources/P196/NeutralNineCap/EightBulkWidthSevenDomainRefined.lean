import P196.NeutralNineCap.EightBulkWidthSevenDomain
import P196.NeutralNineCap.EightBulkTenSuffixTransport
import P196.NeutralNineCap.EightBulkZeroFourteenTenTail

/-! Refine the already checked width-seven domain by the accepted complete
opening-window transport and actual later-crop predecessor constraints.
This source introduces no enumeration and leaves the original Domain intact.
The genuine returned family is unchanged in both penultimate branches. -/
namespace NeutralNineCap.EightBulkWidthSevenDomainRefined

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkMass

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem zero_one_impossible (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (b c : Nat) (hroot : R 0=[0,b,c,0,1,1,4])
    (hf : EightBulkWidthSevenDomain.rootFilter b c 0 1 1) : False := by
  have ht := EightBulkMatchedSixTail.returning_full_five_tail_gate k R hk h
    (word 0++[0,b]) c (by
      simp only [hroot,List.append_assoc,List.cons_append,List.nil_append])
  have hc9 := ht.1
  subst c
  rcases hf with ⟨hb,_,_,_,_,_,_,hmod,_⟩
  have hb_cases : b=1 ∨ b=12 := by omega
  rcases hb_cases with hb1 | hb12
  · subst b
    have hz : exitCarry (word 0++[0,1]) 1=0 := by decide
    have hc := ht.2
    omega
  · subst b
    have he : word 0++R 0=word 0++[0,10+2,9,0,1,1,4] :=
      congrArg (fun Q => word 0++Q) hroot
    have hp := EightBulkCorridorPredecessors.root_two_prefix_ranges
      k R hk h (word 0) 0 2 (by decide) he
    have hbad := hp.2.1 rfl
    omega

private theorem zero_ten_impossible (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (b c : Nat) (hroot : R 0=[0,b,c,0,1,10,4])
    (hf : EightBulkWidthSevenDomain.rootFilter b c 0 1 10) : False := by
  have ht := EightBulkTenSuffixTransport.returning_full_ten_five_tail_gate
    k R hk h (word 0++[0,b]) c (by
      simp only [hroot,List.append_assoc,List.cons_append,List.nil_append])
  have hc9 := ht.1
  subst c
  rcases hf with ⟨hb,_,_,_,_,_,_,hmod,_⟩
  have hb_cases : b=3 ∨ b=14 := by omega
  rcases hb_cases with hb3 | hb14
  · subst b
    have hz : exitCarry (word 0++[0,3]) 1=0 := by decide
    have hc := ht.2
    omega
  · subst b
    exact EightBulkZeroFourteenTenTail.returning_cap_not_zero_fourteen_ten_tail
      k R hk h [] hroot

/-- The fourth-from-last zero is excluded in both penultimate branches
when the third-from-last coefficient is one. -/
def rootFilter (b c d e x : Nat) : Prop :=
  EightBulkWidthSevenDomain.rootFilter b c d e x ∧
    (e=1 → d∈[4,5,13,14])

theorem returning_width_seven_root (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hW : (R 0).length=7) :
    ∃ b c d e x, R 0=[0,b,c,d,e,x,4] ∧ rootFilter b c d e x := by
  obtain ⟨b,c,d,e,x,hroot,hf⟩ :=
    EightBulkWidthSevenDomain.returning_width_seven_root k R hk h hW
  refine ⟨b,c,d,e,x,hroot,hf,?_⟩
  intro he
  subst e
  have old := hf
  rcases old with ⟨_,_,_,_,_,_,hx,_,h114⟩
  have hd_options : d∈[0,4,5,13,14] := by
    rcases hx with hx1 | hx10
    · exact h114 rfl hx1
    · subst x
      exact EightBulkTenSuffixTransport.returning_full_ten_fourth_options
        k R hk h (word 0++[0,b,c]) d (by
          simp only [hroot,List.append_assoc,List.cons_append,List.nil_append])
  have hd0 : d≠0 := by
    intro hd
    subst d
    rcases hx with hx1 | hx10
    · subst x
      exact zero_one_impossible k R hk h b c hroot hf
    · subst x
      exact zero_ten_impossible k R hk h b c hroot hf
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd_options ⊢
  omega

#print axioms returning_width_seven_root
end NeutralNineCap.EightBulkWidthSevenDomainRefined
