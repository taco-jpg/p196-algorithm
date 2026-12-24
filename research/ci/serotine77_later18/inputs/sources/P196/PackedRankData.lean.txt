import P196.FiniteRankCertificate

/-! Pure kernel-readable pages and Boolean certificate adapters.
Data functions remain arbitrary until their concrete checks are proved.
No saved graph completeness or native computation is assumed. -/
namespace P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false

inductive Pages where
  | leaf (index value : Nat)
  | split (pivot : Nat) (left right : Pages)

def page : Pages → Nat → Nat
  | .leaf key value, i => if i=key then value else 0
  | .split pivot left right, i =>
      if i<pivot then page left i else page right i

/-- Sixteen little-endian entries per page, reduced in the kernel. -/
def read (bits : Nat) (pages : Pages) (i : Nat) : Nat :=
  (page pages (i/16) / 2^(bits*(i%16))) % 2^bits

def rangeCheck (f : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun j => f (start+j))

def ValidRange (f : Nat → Bool) (start count : Nat) : Prop :=
  ∀ i, start≤i → i<start+count → f i=true

theorem rangeCheck_sound (f : Nat → Bool) (start count : Nat)
    (h : rangeCheck f start count=true) : ValidRange f start count := by
  intro i hlo hhi
  have hsub : i-start<count := by omega
  have hx := List.all_eq_true.mp h (i-start) (List.mem_range.mpr hsub)
  have he : start+(i-start)=i := by omega
  simpa only [he] using hx

/-- Balanced assembly does not re-evaluate earlier literal blocks. -/
theorem ValidRange.join (f : Nat → Bool) (start left right : Nat)
    (hl : ValidRange f start left)
    (hr : ValidRange f (start+left) right) :
    ValidRange f start (left+right) := by
  intro i hlo hhi
  by_cases hi : i<start+left
  · exact hl i hlo hi
  · exact hr i (by omega) (by omega)

theorem ValidRange.fin {n : Nat} (f : Nat → Bool)
    (h : ValidRange f 0 n) : ∀ i : Fin n, f i.val=true := by
  intro i
  exact h i.val (Nat.zero_le _) (by simpa only [Nat.zero_add] using i.isLt)

def zeroCheck {n k : Nat} (rank : Fin n → Nat) (kept : Fin k → Fin n)
    (lookup : Fin n → Option (Fin k)) (i : Fin n) : Bool :=
  if rank i=0 then
    match lookup i with
    | none => false
    | some j => decide (kept j=i)
  else true

theorem zero_cover {n k : Nat} (rank : Fin n → Nat) (kept : Fin k → Fin n)
    (lookup : Fin n → Option (Fin k))
    (h : ∀ i, zeroCheck rank kept lookup i=true) :
    ∀ i, rank i=0 → ∃ j, kept j=i := by
  intro i hi
  have hc := h i
  cases hl : lookup i with
  | none => simp [zeroCheck,hi,hl] at hc
  | some j => exact ⟨j,by simpa [zeroCheck,hi,hl] using hc⟩

def inverseCheck {n k : Nat} (kept : Fin k → Fin n)
    (lookup : Fin n → Option (Fin k)) (j : Fin k) : Bool :=
  decide (lookup (kept j)=some j)

theorem lookup_inverse {n k : Nat} (kept : Fin k → Fin n)
    (lookup : Fin n → Option (Fin k))
    (h : ∀ j, inverseCheck kept lookup j=true) :
    ∀ j, lookup (kept j)=some j := by
  intro j
  exact of_decide_eq_true (h j)

#print axioms rangeCheck_sound
#print axioms ValidRange.join
#print axioms ValidRange.fin
#print axioms zero_cover
#print axioms lookup_inverse
end P196.PackedRankData
