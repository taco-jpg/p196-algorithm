import P196.Boundaries.Seam152.CarrySeparation.ShortRenewalGate

namespace N228IndexedPrefixCertificate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Check a proposed target index, computing the actual prefix only once. -/
def choiceCheck (f : Frame) (D : List (List Nat)) (P : List Nat)
    (b i : Nat) : Bool :=
  if prefixOK f P b = true then
    if hi : i < D.length then
      let U := D.get ⟨i,hi⟩
      decide (f.targetLeft.length+U.length ≤ P.length ∧
        (prefixFrame f P b).take (f.targetLeft.length+U.length) = f.targetLeft++U)
    else false
  else true

def check (f : Frame) (D : List (List Nat)) :
    List (List Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | P::S, (i,j)::I =>
      (choiceCheck f D P 0 i && choiceCheck f D P 1 j) && check f D S I
  | _, _ => false

theorem choice_sound (f : Frame) (D : List (List Nat)) (P : List Nat)
    (b i : Nat) (h : choiceCheck f D P b i = true) :
    (!prefixOK f P b || D.any (fun U => decide
      (f.targetLeft.length+U.length ≤ P.length ∧
       (prefixFrame f P b).take (f.targetLeft.length+U.length) = f.targetLeft++U))) = true := by
  cases hp : prefixOK f P b with
  | false => simp [hp]
  | true =>
      by_cases hi : i < D.length
      · have hc : decide (f.targetLeft.length+(D.get ⟨i,hi⟩).length ≤ P.length ∧
            (prefixFrame f P b).take (f.targetLeft.length+(D.get ⟨i,hi⟩).length) =
              f.targetLeft++D.get ⟨i,hi⟩) = true := by
          simpa only [choiceCheck,hp,ite_true,dif_pos hi] using h
        simp only [hp,Bool.not_true,Bool.false_or]
        exact List.any_eq_true.mpr ⟨D.get ⟨i,hi⟩,List.get_mem D ⟨i,hi⟩,hc⟩
      · simp [choiceCheck,hp,hi] at h

/-- A checked index certificate implies the unchanged original step checker. -/
theorem sound (f : Frame) (D S : List (List Nat)) (I : List (Nat × Nat))
    (h : check f D S I = true) : stepCheck f S D = true := by
  induction S generalizing I with
  | nil => rfl
  | cons P S ih =>
      cases I with
      | nil => simp [check] at h
      | cons ij I =>
          rcases ij with ⟨i,j⟩
          have hs : (choiceCheck f D P 0 i = true ∧ choiceCheck f D P 1 j = true) ∧
              check f D S I = true := by
            simpa only [check,Bool.and_eq_true] using h
          have h0 := choice_sound f D P 0 i hs.1.1
          have h1 := choice_sound f D P 1 j hs.1.2
          have ht := ih I hs.2
          simpa only [stepCheck,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
            using And.intro (And.intro h0 h1) ht

theorem indexed_transfer (f : Frame) (S D : List (List Nat))
    (I : List (Nat × Nat)) (Q Z : List Nat)
    (geom : Geometry f) (hi : f.highIn ≤ 1)
    (lens : S.all (fun P => decide (f.targetLeft.length ≤ P.length)) = true)
    (cert : check f D S I = true) (hp : HasPrefix S Q) (h : Accept f Q Z) :
    HasPrefix D Z :=
  transfer f S D Q Z geom hi lens (sound f D S I cert) hp h

#print axioms sound
#print axioms indexed_transfer
end N228IndexedPrefixCertificate
