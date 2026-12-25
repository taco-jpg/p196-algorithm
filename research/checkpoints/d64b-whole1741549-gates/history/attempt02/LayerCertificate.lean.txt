import P196.N228RootPrefix17415.Engine

namespace N228RootPrefix17415.LayerCertificate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Check every actual Engine candidate against a recorded target family. -/
def check (t : Nat) (S T : List (List Nat)) : Bool :=
  S.all (fun P => (candidates (tableFrame t) P).all (fun U => decide (U ∈ T)))

-- Exact private membership-reflection proof from the checked LayerSplit module.
private theorem eraseDups_loop_reflects_mem
    {α : Type} [BEq α] (x : α) (as : List α) :
    ∀ bs : List α, x ∈ List.eraseDups.loop as bs → x ∈ as ∨ x ∈ bs := by
  induction as with
  | nil =>
      intro bs h
      have hb : x ∈ bs := by
        simpa only [List.eraseDups.loop, List.mem_reverse] using h
      exact Or.inr hb
  | cons a as ih =>
      intro bs h
      cases e : bs.elem a with
      | false =>
          rw [List.eraseDups.loop, e] at h
          rcases ih (a :: bs) h with ht | hb
          · exact Or.inl (List.mem_cons_of_mem a ht)
          · rcases List.mem_cons.mp hb with hxa | hb
            · exact Or.inl (List.mem_cons.mpr (Or.inl hxa))
            · exact Or.inr hb
      | true =>
          rw [List.eraseDups.loop, e] at h
          rcases ih bs h with ht | hb
          · exact Or.inl (List.mem_cons_of_mem a ht)
          · exact Or.inr hb

private theorem eraseDups_reflects_mem
    {α : Type} [BEq α] {x : α} {as : List α}
    (h : x ∈ as.eraseDups) : x ∈ as := by
  rcases eraseDups_loop_reflects_mem x as [] h with ha | hn
  · exact ha
  · exact False.elim (List.not_mem_nil hn)


/-- Combine checked source blocks without evaluating the concatenation. -/
theorem check_append (t : Nat) (A B T : List (List Nat))
    (ha : check t A T = true) (hb : check t B T = true) :
    check t (A ++ B) T = true := by
  unfold check at *
  rw [List.all_append]
  exact Bool.and_eq_true.mpr ⟨ha,hb⟩

/-- The original advance cannot leave a checked target cover. -/
theorem transfer (t : Nat) (S A B : List (List Nat))
    (hcover : ∀ P, P ∈ S → P ∈ A) (hc : check t A B = true)
    (U : List Nat) (hU : U ∈ advance (tableFrame t) S) : U ∈ B := by
  change U ∈ (S.flatMap (candidates (tableFrame t))).eraseDups at hU
  obtain ⟨P,hP,hUP⟩ := List.mem_flatMap.mp (eraseDups_reflects_mem hU)
  have hpc := List.all_eq_true.mp hc P (hcover P hP)
  exact of_decide_eq_true (List.all_eq_true.mp hpc U hUP)

/-- A checked step extends a cover of the unchanged original layers. -/
theorem cover_succ (S : List (List Nat)) (t : Nat) (A B : List (List Nat))
    (hcover : ∀ P, P ∈ layers S t → P ∈ A) (hc : check t A B = true) :
    ∀ U, U ∈ layers S (t+1) → U ∈ B := by
  intro U hU
  exact transfer t (layers S t) A B hcover hc U hU

#print axioms check_append
#print axioms transfer
#print axioms cover_succ
end N228RootPrefix17415.LayerCertificate
