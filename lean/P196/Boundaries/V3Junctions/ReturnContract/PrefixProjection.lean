import P196.Boundaries.V3Junctions.JunctionTail.EvenSplice

/-! Existing generic actual-junction prefix projection, extracted from the
private prefix controls. The old candidate itinerary is not included. -/
namespace V3ReturnContract.PrefixProjection
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def pairExit (x y e : Nat) : Nat := (x + (y + e) / 10) / 10

def pairImage (t x y e : Nat) : List Nat :=
  let c := mwcU 10 (B t) (U t)
  let l := (x + c) / 10
  let r := (y + e) / 10
  if t % 2 = 0 then
    [(x + c) % 10 + (norm 10 (U t).reverse (pairExit x y e)).1.headD 0,
     (y + l) % 10 + (x + r) % 10]
  else
    [(x + c) % 10 + (x + r) % 10, (y + l) % 10 + (y + e) % 10]

def pairLeftPort (t x y e : Nat) : List Nat :=
  if t % 2 = 0 then evenLeftPort t (pairExit x y e)
  else leftPort t (pairExit x y e)

theorem actual_exit (t x y : Nat) (A : List Nat)
    (hJ : ∀ v ∈ x :: y :: A, v ≤ 18) :
    mweJb 10 (B t) (U t) (x :: y :: A) (V t) (C t) =
      pairExit x y (norm 10 A.reverse (rightCarry t)).2 := by
  unfold mweJb
  rw [right_carry t (x :: y :: A) hJ]
  simp [List.reverse_cons, norm_append, norm_cons, norm_nil, pairExit]

private theorem odd_middle_prefix (t x y : Nat) (A : List Nat) (ht : t % 2 = 1) :
    (oddMiddle t (x :: y :: A)).take 2 =
      pairImage t x y (norm 10 A.reverse (rightCarry t)).2 := by
  simp [oddMiddle, pairImage, ht, List.reverse_cons, List.reverse_append,
    norm_append, norm_cons, norm_nil, List.zipWith_cons_cons]

private theorem take22_of_parts (L M R : List Nat)
    (hl : L.length = 20) (hm : 2 ≤ M.length) :
    (L ++ (M ++ R)).take 22 = L ++ M.take 2 := by
  have h : 22 = L.length + 2 := by omega
  rw [h, List.take_append, List.take_append_of_le_length hm]

theorem raw_prefix22 (t x y : Nat) (A : List Nat)
    (hJ : ∀ v ∈ x :: y :: A, v ≤ 18) :
    (mwNextJ 10 (B t) (U t) (x :: y :: A) (V t) (C t)).take 22 =
      pairLeftPort t x y (norm 10 A.reverse (rightCarry t)).2 ++
        pairImage t x y (norm 10 A.reverse (rightCarry t)).2 := by
  have hyp := background_hyp t (x :: y :: A) hJ
  have he := actual_exit t x y A hJ
  by_cases ht : t % 2 = 0
  · have hl := even_left_port t
      (mweJb 10 (B t) (U t) (x :: y :: A) (V t) (C t)) ht hyp.eJb_le
    rcases List.eq_nil_or_concat A with hA | ⟨Z, z, hA⟩
    · subst A
      have hraw := even_raw t [x] y ht (by simpa using hJ)
      simp only [List.cons_append, List.nil_append] at hraw
      have hml : 2 ≤ (evenMiddle t [x] y).length := by
        simp [evenMiddle, norm_length]
      have hll : (evenLeftPort t
          (mweJb 10 (B t) (U t) [x,y] (V t) (C t))).length = 20 := by
        rw [hl]
        exact (background_sizes (t + 1)).1
      rw [hraw, take22_of_parts _ _ _ hll hml]
      simp only [pairLeftPort, ht, if_true, he]
      congr 1
      simp [evenMiddle, pairImage, ht, he, norm_cons, norm_nil, pairExit]
    · simp only [List.concat_eq_append] at hA
      subst A
      have hraw := even_raw t (x :: y :: Z) z ht (by simpa using hJ)
      simp only [List.cons_append, List.nil_append] at hraw
      have hml : 2 ≤ (evenMiddle t (x :: y :: Z) z).length := by
        simp [evenMiddle, norm_length, Nat.add_comm]
        omega
      have hll : (evenLeftPort t
          (mweJb 10 (B t) (U t) (x :: y :: (Z ++ [z])) (V t) (C t))).length = 20 := by
        rw [hl]
        exact (background_sizes (t + 1)).1
      rw [hraw, take22_of_parts _ _ _ hll hml]
      simp only [pairLeftPort, ht, if_true, he]
      congr 1
      simp [evenMiddle, pairImage, ht, he, List.reverse_append,
        List.reverse_cons, norm_append, norm_cons, norm_nil, pairExit]
  · have ht1 : t % 2 = 1 := by omega
    rw [odd_raw t (x :: y :: A) ht1 hJ]
    have hll : (leftPort t
        (mweJb 10 (B t) (U t) (x :: y :: A) (V t) (C t))).length = 20 := by
      simp [leftPort, length_mwYU, norm_length, (background_sizes t).1]
    have hml : 2 ≤ (oddMiddle t (x :: y :: A)).length := by
      simp [oddMiddle, norm_length]
    rw [take22_of_parts _ _ _ hll hml, odd_middle_prefix t x y A ht1]
    simp [pairLeftPort, ht, he]

#print axioms actual_exit
#print axioms raw_prefix22
end V3ReturnContract.PrefixProjection
