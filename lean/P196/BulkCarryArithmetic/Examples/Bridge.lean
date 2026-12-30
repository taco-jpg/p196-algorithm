import P196.BulkCarryArithmetic.MixedCarries.Basic

/-! Finite cyclic carry tables lifted to the existing actual integer-indexed
schoolbook bulk relation. No transition recurrence is assumed. -/

namespace PaperBulkExamples

open PaperBulkFixedPoints PaperMixedCarries

def index (p : Nat) (i : Int) : Nat := (i % (p : Int)).toNat

def row (p : Nat) (w : List Nat) : Row := fun i => w.getD (index p i) 0

theorem index_lt (p : Nat) (hp : 0 < p) (i : Int) : index p i < p := by
  have h0 := Int.emod_nonneg i (show (p : Int) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos i (show (0 : Int) < p by omega)
  unfold index
  omega

theorem index_period (p : Nat) (i : Int) : index p (i + (p : Int)) = index p i := by
  simp [index,Int.add_emod]

theorem index_add (p : Nat) (hp : 0 < p) (i : Int) (n : Nat) :
    index p (i + (n : Int)) = (index p i + n) % p := by
  have h0 := Int.emod_nonneg i (show (p : Int) ≠ 0 by omega)
  have h1 := Int.emod_nonneg (i + (n : Int)) (show (p : Int) ≠ 0 by omega)
  have he : (index p i : Int) = i % (p : Int) := by
    simp [index,Int.toNat_of_nonneg h0]
  apply Int.ofNat_inj.mp
  change (((i + (n : Int)) % (p : Int)).toNat : Int) = ((index p i + n) % p : Nat)
  rw [Int.toNat_of_nonneg h1,Int.ofNat_emod,Int.natCast_add,he]
  simp [Int.add_emod]

theorem index_prev (p : Nat) (hp : 0 < p) (i : Int) :
    index p (i - 1) = (index p i + p - 1) % p := by
  have he : i - 1 + (p : Int) = i + ((p - 1 : Nat) : Int) := by omega
  calc
    _ = index p (i - 1 + (p : Int)) := (index_period p (i-1)).symm
    _ = index p (i + ((p-1 : Nat) : Int)) := by rw [he]
    _ = (index p i + (p-1)) % p := index_add p hp i (p-1)
    _ = _ := by congr 1; omega

theorem index_next (p : Nat) (hp : 0 < p) (i : Int) :
    index p (i + 1) = (index p i + 1) % p := by
  simpa using index_add p hp i 1

def LocalCheck (p : Nat) (g : Bool) (q v c h : List Nat) : Prop :=
  ∀ j : Fin p,
    q.getD j 0 ≤ 18 ∧ c.getD j 0 ≤ 1 ∧ h.getD j 0 ≤ 1 ∧
    c.getD ((j.val+1)%p) 0 = (q.getD j 0+c.getD j 0)/10 ∧
    h.getD j 0 = (q.getD j 0+h.getD ((j.val+1)%p) 0)/10 ∧
    v.getD j 0 = (q.getD j 0+c.getD j 0)%10 +
      (if g then (q.getD ((j.val+p-1)%p) 0+h.getD j 0)%10
       else (q.getD j 0+h.getD ((j.val+1)%p) 0)%10)

theorem checked_step (p : Nat) (hp : 0 < p) (g : Bool) (q v c h : List Nat)
    (hc : LocalCheck p g q v c h) :
    CyclicStep p g (row p q) (row p v) (row p c) (row p h) := by
  have data (i : Int) := hc ⟨index p i,index_lt p hp i⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hp,?_,?_,?_⟩
  · intro i; exact (data i).1
  · intro i; exact (data i).2.1
  · intro i; exact (data i).2.2.1
  · intro i
    simpa only [row,index_next p hp i] using (data i).2.2.2.1
  · intro i
    simpa only [row,index_next p hp i] using (data i).2.2.2.2.1
  · intro i
    have hi := (data i).2.2.2.2.2
    cases g <;>
      simpa only [lowerDigit,upperDigit,row,Bool.false_eq_true,↓reduceIte,
        Int.sub_add_cancel,index_next p hp i,index_prev p hp i] using hi
  all_goals intro i; simp only [row,index_period]

end PaperBulkExamples
