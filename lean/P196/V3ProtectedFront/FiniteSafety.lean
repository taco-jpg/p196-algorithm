import P196.V3ProtectedFront.ExactContact
import P196.V3ProtectedFront.Safety
import P196.V3ProtectedFront.AfterContact

/-! Nonpalindromicity of the same ordinary orbit throughout the proved
protected interval, including its exact contact integer. This is finite. -/
namespace V3ProtectedFront.FiniteSafety
open Agent120.Neutral (orbit IsPal)
open V3ProtectedFront.Observation V3ProtectedFront.Horizon
open V3ProtectedFront.ExactContact V3ProtectedFront.Safety
set_option Elab.async false

theorem original_nonpal_through_contact
    (neutral a inner : Nat) (c : Fin 2) (T : Nat)
    (hT : T≤88*(a+1)+79) :
    ¬IsPal 10 (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) T) := by
  by_cases ht : T<88*(a+1)+79
  · obtain ⟨q,s,p,hv,hcert,hphase,hbalance⟩ :=
      original_reached_before_contact neutral a inner c T ht
    exact view_nonpal _ q s hv
  · have he : T=88*(a+1)+79 := by omega
    rw [he]
    obtain ⟨E,hframe⟩ := original_exact_boundary_frame neutral a inner c
    exact contact_nonpal _ E hframe


/-- The complete actual contact frame remains nonpalindromic for the
eight subsequent ordinary steps, even when the old cap has changed. -/
theorem contact_safe_eight (N : Nat) (C : List Nat) (hN : 0<N)
    (hf : Window.sourceWord N=P8SharpShield.frame AfterContact.initialPrefix C)
    (t : Nat) (ht : t≤8) : ¬IsPal 10 (orbit 10 N t) := by
  have hC : ∀ v∈C,v≤18 := P8SharpShield.frame_inner_bound AfterContact.initialPrefix C
    (by rw [←hf]; exact source_bounded N hN)
  obtain ⟨P,hP,D,hD,hw⟩ := AfterContact.prefix_iterates C hC t ht
  rw [←hf,AfterContact.word_iter_actual] at hw
  obtain ⟨v,hv,hodd⟩ := AfterContact.level_has_odd t P ht hP
  apply source_odd_nonpal (orbit 10 N t) v _ hodd
  rw [hw]
  simp only [P8SharpShield.frame,List.mem_append]
  exact Or.inl (Or.inl hv)

theorem original_nonpal_through_cap_change
    (neutral a inner : Nat) (c : Fin 2) (T : Nat)
    (hT : T≤88*(a+1)+87) :
    ¬IsPal 10 (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) T) := by
  by_cases ht : T≤88*(a+1)+79
  · exact original_nonpal_through_contact neutral a inner c T ht
  · obtain ⟨C,hC⟩ := original_exact_boundary_frame neutral a inner c
    have hN := MultiCounterJunction.NoGo.orbit_pos 10
      (SourceCapture.originalValue neutral (a+1) inner c)
      (SourceCapture.original_value_positive neutral (a+1) inner c)
      (88*(a+1)+79)
    have hs : (88*(a+1)+79)+(T-(88*(a+1)+79))=T := by omega
    rw [←hs,Agent120.Neutral.orbit_add]
    exact contact_safe_eight _ C hN hC _ (by omega)

#print axioms original_nonpal_through_contact
#print axioms contact_safe_eight
#print axioms original_nonpal_through_cap_change
end V3ProtectedFront.FiniteSafety
