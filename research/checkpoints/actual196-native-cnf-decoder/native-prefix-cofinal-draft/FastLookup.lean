import CofinalNodeData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Block indexing follows from ordinary list append indexing. No
    untrusted executable equality or new axiom. -/
theorem flatten_block_get {A : Type} (B : Nat) (r : Nat) (hr : r<B)
    (q : Nat) (blocks : List (List A)) (hlen : ∀ l∈blocks, l.length=B) :
    blocks.flatten[B*q+r]? = (blocks[q]?).bind (fun l => l[r]?) := by
  induction q generalizing blocks with
  | zero =>
    cases blocks with
    | nil => simp
    | cons b bs =>
      have hb := hlen b (by simp)
      simp only [Nat.mul_zero,Nat.zero_add,List.flatten_cons,List.getElem?_cons_zero,Option.bind_some]
      exact List.getElem?_append_left (by omega)
  | succ q ih =>
    cases blocks with
    | nil => simp
    | cons b bs =>
      have hb := hlen b (by simp)
      have hle : b.length ≤ B*(q+1)+r := by rw [hb,Nat.mul_succ]; omega
      have he : B*(q+1)+r-b.length = B*q+r := by rw [hb,Nat.mul_succ]; omega
      rw [List.flatten_cons,List.getElem?_append_right hle,he]
      change bs.flatten[B*q+r]? = (bs[q]?).bind (fun l => l[r]?)
      exact ih bs (fun l hl => hlen l (by simp [hl]))

def fastLookup {A : Type} [Inhabited A] (B : Nat) (blocks : List (List A)) (i : Nat) : A :=
  ((blocks[i/B]?).bind (fun l => l[i%B]?)).getD default

theorem fastLookup_flatten {A : Type} [Inhabited A] (B : Nat) (hB : 0<B)
    (blocks : List (List A)) (hlen : ∀ l∈blocks, l.length=B) (i : Nat) :
    fastLookup B blocks i = blocks.flatten[i]! := by
  have h := flatten_block_get B (i%B) (Nat.mod_lt _ hB) (i/B) blocks hlen
  rw [Nat.div_add_mod] at h
  unfold fastLookup
  rw [←h,List.getElem!_eq_getElem?_getD]

theorem fastLookup_old_array {A : Type} [Inhabited A] (B : Nat) (hB : 0<B)
    (blocks : List (List A)) (hlen : ∀ l∈blocks, l.length=B)
    (old : Array A) (padding : List A) (hflat : blocks.flatten = old.toList++padding)
    (i : Nat) (hi : i<old.size) :
    fastLookup B blocks i = old[i]! := by
  rw [fastLookup_flatten B hB blocks hlen,hflat,List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi),Array.getElem?_toList]
  rw [getElem!_def]
  cases old[i]? <;> rfl

#print axioms flatten_block_get
#print axioms fastLookup_flatten
#print axioms fastLookup_old_array
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
