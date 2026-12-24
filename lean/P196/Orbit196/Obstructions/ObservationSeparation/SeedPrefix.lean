import P196.Boundaries.Seam76.CycleLift.Assembly

/-! Canonical decimal normalization of the fixed N76/N228 seed exterior.
The raw template coefficients are not asserted to be the seed's actual
mirror digit sums. This file bridges those two notions exactly. -/
namespace Orbit196N228Separation
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rawRoot : List Nat := rootHeads.getD 0 []
def normalizedRoot : List Nat := rootHeads.getD 1 []

private theorem root_low_bound : (norm 10 rawRoot 0).2 ≤ 1 := by decide
private theorem root_length : rawRoot.length=39 := by decide

private theorem root_normalization_data : ∀ b : Fin 2,
    (norm 10 rawRoot.reverse b.val).2=1 ∧
    List.zipWith (·+·) (norm 10 rawRoot 0).1
      (([1]++(norm 10 rawRoot.reverse b.val).1.reverse).take 39) = normalizedRoot := by
  decide +kernel

private theorem pair_prefix (L M R : List Nat) (n : Nat)
    (hL : L.length=n) (hR : n≤([1]++R.reverse).length) :
    (pairs (L++M++R++[1])).take n =
      List.zipWith (·+·) L (([1]++R.reverse).take n) := by
  unfold pairs
  rw [List.take_zipWith]
  have hl : (L++M++R++[1]).take n=L := by
    rw [List.append_assoc,List.append_assoc,List.take_append_of_le_length (by omega)]
    exact List.take_of_length_le (by omega)
  have hr : (L++M++R++[1]).reverse.take n=([1]++R.reverse).take n := by
    have hrev : (L++M++R++[1]).reverse =
        ([1]++R.reverse)++(M.reverse++L.reverse) := by
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.append_assoc]
    rw [hrev,List.take_append_of_le_length hR]
  rw [hl,hr]

/-- Every bounded middle between the original fixed exterior and its reverse
has exactly the phase-one actual mirror-digit prefix after normalization.
No seam acceptance, symmetry of the middle, or return witness is assumed. -/
theorem bounded_middle_normalized_prefix (M : List Nat)
    (hM : ∀ x ∈ M, x≤18) :
    (pairs (digits 10 (val 10 (rawRoot++M++rawRoot.reverse)))).take 39 = normalizedRoot := by
  let b := (norm 10 M (norm 10 rawRoot 0).2).2
  have hb : b≤1 := norm_carry_le_one 10 (by decide) M _ hM root_low_bound
  obtain ⟨hcarry,hprefix⟩ := root_normalization_data ⟨b,by omega⟩
  let L := (norm 10 rawRoot 0).1
  let N := (norm 10 M (norm 10 rawRoot 0).2).1
  let R := (norm 10 rawRoot.reverse b).1
  have hn : norm 10 (rawRoot++M++rawRoot.reverse) 0=(L++N++R,1) := by
    rw [norm_append,norm_append]
    change (L++N++R,(norm 10 rawRoot.reverse b).2)=(L++N++R,1)
    rw [hcarry]
  have hd := digits_of_norm 10 (by decide) _ _ 1 hn (by decide) (by omega)
  simp only [Nat.one_ne_zero,↓reduceIte] at hd
  rw [hd,pair_prefix L N R 39]
  · exact hprefix
  · simp only [L,norm_length,root_length]
  · simp only [R,List.length_append,List.length_cons,List.length_nil,List.length_reverse,
      norm_length,root_length]
    decide

def seedMiddle (Q : Nat → List Nat) (a k : Nat) : List Nat :=
  let p := pieces 0
  rp p.U a ++ (junction p (Q 0) ++ (rp p.V k ++ (p.C ++
    (rp p.V.reverse k ++ ((junction p (Q 0)).reverse ++ rp p.U.reverse a)))))

theorem seed_raw_form (Q : Nat → List Nat) (a k : Nat) :
    N76CycleLift.seed Q a k =
      val 10 (rawRoot++seedMiddle Q a k++rawRoot.reverse) := by
  simp only [N76CycleLift.seed,word,mwtm,seedMiddle,List.append_assoc]
  rfl

private theorem bound_rp (A : List Nat) (hA : ∀ x ∈ A, x≤18) (n : Nat) :
    ∀ x ∈ rp A n, x≤18 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    simp only [rp_succ,List.mem_append] at hx
    exact hx.elim (hA x) (ih x)

theorem seed_middle_bound (Q : Nat → List Nat) (a k : Nat)
    (hQ : ∀ x ∈ Q 0, x≤18) : ∀ x ∈ seedMiddle Q a k, x≤18 := by
  have hU : ∀ x ∈ (pieces 0).U, x≤18 := by decide
  have hV : ∀ x ∈ (pieces 0).V, x≤18 := by decide
  have hC : ∀ x ∈ (pieces 0).C, x≤18 := by decide
  have hl : (pieces 0).left=[] := by decide
  have hr : (pieces 0).right=[] := by decide
  have hj : junction (pieces 0) (Q 0)=Q 0 := by simp [junction,hl,hr]
  have hUr : ∀ x ∈ (pieces 0).U.reverse, x≤18 :=
    fun x hx => hU x (List.mem_reverse.mp hx)
  have hVr : ∀ x ∈ (pieces 0).V.reverse, x≤18 :=
    fun x hx => hV x (List.mem_reverse.mp hx)
  intro x hx
  simp only [seedMiddle,List.mem_append,hj,List.mem_reverse] at hx
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · exact bound_rp _ hU a x hx
  · exact hQ x hx
  · exact bound_rp _ hV k x hx
  · exact hC x hx
  · exact bound_rp _ hVr k x hx
  · exact hQ x hx
  · exact bound_rp _ hUr a x hx

/-- Actual mirrored canonical decimal digits of every bounded-seam seed
have the phase-one root prefix. The raw phase-zero exterior is normalized
before the ordinary prefix abstraction is applied. -/
theorem seed_normalized_prefix (Q : Nat → List Nat) (a k : Nat)
    (hQ : ∀ x ∈ Q 0, x≤18) :
    (pairs (digits 10 (N76CycleLift.seed Q a k))).take 39=normalizedRoot := by
  rw [seed_raw_form]
  exact bounded_middle_normalized_prefix _ (seed_middle_bound Q a k hQ)

#print axioms bounded_middle_normalized_prefix
#print axioms seed_raw_form
#print axioms seed_middle_bound
#print axioms seed_normalized_prefix
end Orbit196N228Separation
