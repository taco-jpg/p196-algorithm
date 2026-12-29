import ImageWalk
import TypedGenerator
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
open Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
variable {N K : Nat}
def Includes (M : DFA N) (P : DFA K) : Prop := ∀ w, M.accepts w → P.accepts w
theorem seed_image (M : DFA N) : (image M).accepts ⟨[7],some 18⟩ :=
  (exact_image M _).2 (Or.inl rfl)
theorem image_mono {M : DFA N} {P : DFA K} (h : Includes M P) :
    Includes (image M) (image P) := by
  intro w hw
  rw [exact_image] at hw ⊢
  rcases hw with hs | ⟨u,hu,hl⟩
  · exact Or.inl hs
  · exact Or.inr ⟨u,h u hu,hl⟩
theorem image_inclusion (M : DFA N) :
    Includes (image M) M ↔ Closed M ∧ M.accepts ⟨[7],some 18⟩ := by
  constructor
  · intro h
    refine ⟨?_,h _ (seed_image M)⟩
    intro L q ha hm
    apply h
    apply (exact_image M _).2
    exact Or.inr ⟨_,hm,⟨L,q,ha,rfl,rfl⟩⟩
  · rintro ⟨hc,hs⟩ w hw
    rcases (exact_image M w).1 hw with rfl | ⟨u,hu,L,q,ha,h1,h2⟩
    · exact hs
    · rw [←h2]
      apply hc L q ha
      rwa [h1]
theorem image_closed (M : DFA N) :
    Closed (image M) ↔ Includes (image (image M)) (image M) := by
  rw [image_inclusion]
  exact ⟨fun h => ⟨h,seed_image M⟩,And.left⟩
theorem image_safe (M : DFA N) (h : Includes (image M) M) (hs : Safe M) :
    Safe (image M) := by
  intro L q ha hm
  exact hs L q ha (h _ hm)
theorem image_renewal_decodes (M : DFA N)
    (hr : Includes (image (image M)) (image M)) (hs : Safe (image M)) :
    HasCertificate (count N) :=
  (NativeEncodingCompleteness.exists_boolean_certificate_iff).mp
    ⟨image M,(image_closed M).2 hr,hs,seed_image M⟩
theorem image_renewal_decimal (M : DFA N)
    (hr : Includes (image (image M)) (image M)) (hs : Safe (image M)) :
    Lychrel196.Decimal196Conjecture := by
  obtain ⟨B,r,s,h⟩ := image_renewal_decodes M hr hs
  exact checkBooleanCertificate196_sound B r s h
#print axioms seed_image
#print axioms image_mono
#print axioms image_inclusion
#print axioms image_closed
#print axioms image_safe
#print axioms image_renewal_decodes
#print axioms image_renewal_decimal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
