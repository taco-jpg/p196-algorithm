import P196.V3ProtectedFront.Observation
import P196.Agent101NonpalindromicFibers.Agent101PalindromeFibers

/-! Safety of the observed ordinary integer, without shifting to the value
of its pairword. The parity implication is reused from Agent101. -/
namespace V3ProtectedFront.Safety
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.Observation
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false

/-- The existing even-column theorem applied to the actual pairword. -/
theorem source_odd_nonpal (N v : Nat) (hv : v∈sourceWord N)
    (hodd : v%2=1) : ¬ IsPal 10 N := by
  intro hp
  have heven := Agent101.even_digitPairSums_of_reverse_eq
    (digits 10 N) hp.symm v hv
  omega

/-- An actual pairword retaining a rec0 cap belongs to a nonpalindromic
ordinary integer. No tile reserve or next-step assertion is needed. -/
theorem cap_frame_nonpal (N : Nat) (p : Fin 8) (A E : List Nat)
    (hframe : sourceWord N = frame (cap p ++ A) E) :
    ¬ IsPal 10 N := by
  obtain ⟨v,hv,hodd⟩ := cap_has_odd p
  apply source_odd_nonpal N v ?_ hodd
  rw [hframe]
  simp only [frame,List.mem_append]
  exact Or.inl (Or.inl (Or.inl hv))

theorem view_nonpal (N q : Nat) (s : State) (hv : View N q s) :
    ¬ IsPal 10 N := by
  obtain ⟨E,he⟩ := hv
  apply cap_frame_nonpal N s.phase
    (rp (tile s.phase) q ++
      (tile s.phase).take (start s).val ++ sourceWindow s) E
  simpa only [observedPrefix,outerPrefix,List.append_assoc] using he

/-- Contact is still nonpalindromic: the literal cap remains in the
actual pairword even though two clean padding cells no longer fit. -/
theorem contact_nonpal (N : Nat) (E : List Nat)
    (hframe : sourceWord N = frame (cap (4 : Fin 8) ++ [1,9]) E) :
    ¬ IsPal 10 N :=
  cap_frame_nonpal N (4 : Fin 8) [1,9] E hframe

theorem original_nonpal (neutral a inner : Nat) (c : Fin 2) :
    ¬ IsPal 10 (SourceCapture.originalValue neutral (a+1) inner c) :=
  view_nonpal _ (a+1) (initialState c)
    (original_source_view neutral a inner c).1

#print axioms source_odd_nonpal
#print axioms cap_frame_nonpal
#print axioms view_nonpal
#print axioms contact_nonpal
#print axioms original_nonpal
end V3ProtectedFront.Safety
