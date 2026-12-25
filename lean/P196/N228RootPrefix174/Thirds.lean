import P196.N228RootPrefix174.ThirdChecks.Third09
import P196.N228RootPrefix174.ThirdChecks.Third10
import P196.N228RootPrefix174.ThirdChecks.Third11
import P196.N228RootPrefix174.ThirdChecks.Third12
import P196.N228RootPrefix174.ThirdChecks.Third16
import P196.N228RootPrefix174.ThirdChecks.Third17
import P196.N228RootPrefix174.ThirdChecks.Third18
import P196.N228ClosingPrefix174.First228

namespace N228RootPrefix174
open N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def forbiddenClosedThirds : List Nat := [9,10,11,12,17,18]
def remainingClosedThirds : List Nat := [13,14,15,16]

theorem closed_third_cover : ∀ z : Fin 19, 9≤z.val →
    z.val ∈ forbiddenClosedThirds ∨ z.val ∈ remainingClosedThirds := by
  decide +kernel

theorem forbidden_third_exhausted (z : Nat)
    (hz : z ∈ forbiddenClosedThirds) : layers [[17,4,z]] 45 = [] := by
  simp only [forbiddenClosedThirds,List.mem_cons,List.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | hnil
  · exact third09_exhausted
  · exact third10_exhausted
  · exact third11_exhausted
  · exact third12_exhausted
  · exact third17_exhausted
  · exact third18_exhausted
  · exact False.elim (List.not_mem_nil hnil)

/-- The same finite physical suffix is transported along the original
45 opening edges of each independently indexed lap. -/
theorem first228_no_forbidden_third (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z : Nat) (T : List Nat)
    (hz : z ∈ forbiddenClosedThirds) :
    Q (76*k.val) ≠ [17,4,z]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  have hp : HasPrefix [[17,4,z]] ((fun i => Q (76*k.val+i)) 0) :=
    ⟨[17,4,z],by simp,T,by simpa only [Nat.add_zero] using hroot⟩
  have hn := layers_sound 45 [[17,4,z]] (fun i => Q (76*k.val+i)) hp
    (fun t ht => geometry45 ⟨t,ht⟩)
    (fun t ht => high45 ⟨t,ht⟩) (by
      intro i hi
      have ht : 76*k.val+i < 228 := by omega
      have ht' : 76*k.val+i+1 < 228 := by omega
      have hm : (76*k.val+i)%76=i := by omega
      have hz' : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
      have he := hl (76*k.val+i) ht
      simpa only [hm,Nat.mod_eq_of_lt ht,hz'] using he)
  rw [forbidden_third_exhausted z hz] at hn
  obtain ⟨P,hP,_,_⟩ := hn
  exact List.not_mem_nil hP

/-- Incoming physical carries and the opening certificate leave only
13,14,15,16. This statement does not assert any surviving word exists. -/
theorem first228_third_mem (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,z]++T) :
    z ∈ remainingClosedThirds := by
  have hlo := N228ClosingPrefix174.first228_prefix174_third_ge_nine Q h k z T hroot
  have hl := (literal_first228_iff_original Q).mpr h
  have hk : 76*k.val<228 := by omega
  have he := hl (76*k.val) hk
  have hhi : z≤18 := he.1 z (by
    simpa only [Nat.mod_eq_of_lt hk,hroot] using
      (show z ∈ [17,4,z]++T from by simp))
  rcases closed_third_cover ⟨z,by omega⟩ hlo with hf | hg
  · exact False.elim (first228_no_forbidden_third Q h k z T hf hroot)
  · exact hg

/-- No width premise: the checked closing pair supplies the physical third. -/
theorem first228_prefix174_third_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::4::T) :
    ∃ z U, T=z::U ∧ z ∈ remainingClosedThirds := by
  obtain ⟨z,U,hT,_⟩ := N228ClosingPrefix174.first228_prefix174_shape Q h k T hroot
  refine ⟨z,U,hT,?_⟩
  exact first228_third_mem Q h k z U (by simpa only [hT] using hroot)

#print axioms closed_third_cover
#print axioms forbidden_third_exhausted
#print axioms first228_no_forbidden_third
#print axioms first228_third_mem
#print axioms first228_prefix174_third_shape
end N228RootPrefix174
