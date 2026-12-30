import P196.CarryArithmetic.PhysicalModulo101.Carry
import P196.CarryArithmetic.PhysicalModulo101.Insertion

/-! Actual binary carry reset through repeated three-symbol blocks,
with the geometric source sum used in the five-copy delta theorem. -/

namespace PaperPhysical101

open Agent120.Neutral PaperBulkLinearCharges MovingCorridorFlux

def beta (U : List Nat) : Nat := (norm 10 U 0).2
def Resets (U : List Nat) : Prop := (norm 10 U 0).2=(norm 10 U 1).2

instance (U : List Nat) : Decidable (Resets U) := by unfold Resets; infer_instance

theorem beta_bound (U : List Nat) (hU : ∀ a∈U,a≤18) : beta U≤1 :=
  norm_carry_le_one 10 (by decide) U 0 hU (by decide)

theorem reset_at (U : List Nat) (hr : Resets U) (c : Nat) (hc : c≤1) :
    (norm 10 U c).2=beta U := by
  have hh : c=0 ∨ c=1 := by omega
  rcases hh with rfl|rfl
  · rfl
  · exact hr.symm

theorem copies_carry_steady (U : List Nat) (hU : ∀ a∈U,a≤18) (hr : Resets U) (k : Nat) :
    (norm 10 (copies U k) (beta U)).2=beta U := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies_succ,norm_append,reset_at U hr (beta U) (beta_bound U hU)]
    exact ih

theorem copies_carry (U : List Nat) (hU : ∀ a∈U,a≤18) (hr : Resets U)
    (k c : Nat) (hk : 0<k) (hc : c≤1) :
    (norm 10 (copies U k) c).2=beta U := by
  cases k with
  | zero => omega
  | succ k =>
    rw [copies_succ,norm_append,reset_at U hr c hc]
    exact copies_carry_steady U hU hr k

def geom : Nat→Int
  | 0 => 0
  | k+1 => geom k+10^k

theorem geom_sum (k : Nat) : geom k=prefixSum (fun j=>(10:Int)^j) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [geom,prefixSum,ih]

theorem geom_head (k : Nat) : geom (k+1)=1+10*geom k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [geom,Int.pow_succ] at ih ⊢
    omega

theorem geom_add (k l : Nat) : geom (k+l)=geom k+10^k*geom l := by
  induction l with
  | zero => simp [geom]
  | succ l ih =>
    change geom (k+l)+10^(k+l)=geom k+10^k*(geom l+10^l)
    rw [ih,int_pow_add,Int.mul_add]
    omega

theorem geom_telescoping (k : Nat) : 9*geom k=10^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [geom,Int.pow_succ]
    omega

theorem geom_five_shift (k : Nat) : Eq101 (geom (k+5)) (geom k+10^k) := by
  rw [geom_add]
  have h : Eq101 (geom 5) 1 := by decide
  simpa only [Int.mul_one] using (Cong.refl 101 (geom k)).add (h.mul_left (10^k))

theorem geom_right_delta (k : Nat) :
    Eq101 (10*(geom (k+5)-1)-(geom k-1)) (1-2*geom k) := by
  have h := (((geom_five_shift k).sub (Cong.refl 101 1)).mul_left 10).sub
    (Cong.refl 101 (geom k-1))
  apply h.trans
  have hh := geom_telescoping k
  unfold Cong
  exact ⟨geom k,by omega⟩

theorem source_copies_steady (U : List Nat) (hU : ∀ a∈U,a≤18) (hr : Resets U)
    (hl : U.length=3) (k : Nat) :
    Eq101 (carrySource (copies U k) (beta U)) (geom k*carrySource U (beta U)) := by
  induction k with
  | zero => simp only [copies,LatticeBand.rp,carrySource,geom,Int.zero_mul]; exact Cong.refl _ _
  | succ k ih =>
    rw [copies_succ,carrySource_append,reset_at U hr (beta U) (beta_bound U hU),hl]
    have hp : Eq101 ((-10:Int)^3) 10 := by decide
    have hh := (Cong.refl 101 (carrySource U (beta U))).add (cong_mul hp ih)
    apply hh.trans
    apply cong_of_eq
    rw [geom_head,Int.add_mul,Int.one_mul,Int.mul_assoc]

theorem source_copies_first (U : List Nat) (hU : ∀ a∈U,a≤18) (hr : Resets U)
    (hl : U.length=3) (k c : Nat) (hk : 0<k) (hc : c≤1) :
    Eq101 (carrySource (copies U k) c)
      (carrySource U c+(geom k-1)*carrySource U (beta U)) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [copies_succ,carrySource_append,reset_at U hr c hc,hl]
    have hp : Eq101 ((-10:Int)^3) 10 := by decide
    have hh := (Cong.refl 101 (carrySource U c)).add
      (cong_mul hp (source_copies_steady U hU hr hl k))
    apply hh.trans
    apply cong_of_eq
    rw [geom_head,show 1+10*geom k-1=10*geom k by omega,Int.mul_assoc]

theorem source_five_new (U : List Nat) (hU : ∀ a∈U,a≤18) (hr : Resets U)
    (hl : U.length=3) (k c : Nat) (hk : 0<k) (hc : c≤1) :
    Eq101 (carrySource (copies U (k+5)) c-carrySource (copies U k) c)
      ((-10)^(3*k)*carrySource U (beta U)) := by
  rw [copies_add,carrySource_append,copies_carry U hU hr k c hk hc,copies_length,hl]
  have hg : Eq101 (geom 5) 1 := by decide
  have hs := (source_copies_steady U hU hr hl 5).trans
    (by simpa only [Int.one_mul] using hg.mul_right (carrySource U (beta U)))
  have h := hs.mul_left ((-10)^(3*k))
  exact (cong_of_eq (by omega)).trans h

theorem power_shift_fifteen (s : Nat) : Eq101 ((-10:Int)^(s+15)) (10*(-10)^s) := by
  rw [int_pow_add]
  have h : Eq101 ((-10:Int)^15) 10 := by decide +kernel
  simpa only [Int.mul_comm] using h.mul_left ((-10)^s)

theorem power_shift_thirty (s : Nat) : Eq101 ((-10:Int)^(s+30)) (-((-10)^s)) := by
  rw [int_pow_add]
  have h : Eq101 ((-10:Int)^30) (-1) := by decide +kernel
  simpa only [Int.mul_neg,Int.mul_one] using h.mul_left ((-10)^s)

def motif (a : Fin 10) (r : Fin 3) : List Nat :=
  if r.val=0 then [9,2*a.val,18-2*a.val]
  else if r.val=1 then [2*a.val,18-2*a.val,9]
  else [18-2*a.val,9,2*a.val]

theorem motif_facts : ∀ a : Fin 10,∀ r : Fin 3,
    (motif a r).length=3 ∧ (∀ x∈motif a r,x≤18) ∧
    (motif a r).sum=27 ∧ Resets (motif a r) ∧ Resets (motif a r).reverse := by
  decide +kernel

theorem motif_distinct : ∀ a b : Fin 10,∀ r s : Fin 3,
    (motif a r=motif b s ↔ a=b ∧ r=s) := by decide +kernel

end PaperPhysical101
