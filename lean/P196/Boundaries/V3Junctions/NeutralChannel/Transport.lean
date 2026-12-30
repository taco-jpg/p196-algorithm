import P196.Boundaries.V3Junctions.JunctionTail.EvenSplice

/-! Complete neutral-channel transport for the original W20/V3 junction.
The two channel inlets are actual normalization exits. No accepted edge,
returned cap, or decimal orbit is assumed or asserted by these identities. -/
namespace V3NeutralChannel
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def word (A : List Nat) (q : Nat) (R : List Nat) : List Nat :=
  A ++ (List.replicate q 9 ++ R)

def lowCarry (t : Nat) (A : List Nat) : Nat :=
  (norm 10 A (mwcU 10 (B t) (U t))).2

def highCarry (t : Nat) (R : List Nat) : Nat :=
  (norm 10 R.reverse (rightCarry t)).2

def leftOdd (t : Nat) (A : List Nat) (d : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 A (mwcU 10 (B t) (U t))).1
    (norm 10 A.reverse d).1.reverse

def capOdd (t : Nat) (R : List Nat) (e : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 R e).1
    (norm 10 R.reverse (rightCarry t)).1.reverse

def leftEven (t : Nat) (A : List Nat) (e d : Nat) : List Nat :=
  List.zipWith (· + ·)
    ((norm 10 A (mwcU 10 (B t) (U t))).1 ++ [9 * (1 - e)])
    ((norm 10 (U t).reverse (norm 10 A.reverse d).2).1.headD 0 ::
      (norm 10 A.reverse d).1.reverse)

def capEven (t : Nat) (R : List Nat) (x e d : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 (R ++ [x]) e).1
    (9 * (1 - d) :: (norm 10 R.reverse ((x + rightCarry t) / 10)).1.reverse)

private theorem neutral_norm (q e : Nat) (he : e ≤ 1) :
    norm 10 (List.replicate q 9) e = (List.replicate q (9 * (1 - e)), e) :=
  norm_replicate_neutral 10 (by decide) q e he

private theorem neutral_zip (q e d : Nat) (he : e ≤ 1) (hd : d ≤ 1)
    (hop : e + d = 1) :
    List.zipWith (· + ·) (List.replicate q (9 * (1 - e)))
      (List.replicate q (9 * (1 - d))) = List.replicate q 9 := by
  rcases (by omega : e = 0 ∧ d = 1 ∨ e = 1 ∧ d = 0) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp [List.zipWith_replicate]

theorem low_normalization (t : Nat) (A R : List Nat) (q e : Nat)
    (he : e ≤ 1) (hlo : lowCarry t A = e) :
    norm 10 (word A q R) (mwcU 10 (B t) (U t)) =
      ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
        (List.replicate q (9 * (1 - e)) ++ (norm 10 R e).1),
       (norm 10 R e).2) := by
  change (norm 10 A (mwcU 10 (B t) (U t))).2 = e at hlo
  simp only [word, norm_append]
  simp only [hlo, neutral_norm q e he]

theorem high_normalization (t : Nat) (A R : List Nat) (q d : Nat)
    (hd : d ≤ 1) (hhi : highCarry t R = d) :
    norm 10 (word A q R).reverse (rightCarry t) =
      ((norm 10 R.reverse (rightCarry t)).1 ++
        (List.replicate q (9 * (1 - d)) ++ (norm 10 A.reverse d).1),
       (norm 10 A.reverse d).2) := by
  change (norm 10 R.reverse (rightCarry t)).2 = d at hhi
  simp only [word, List.reverse_append, List.reverse_replicate, norm_append]
  simp only [hhi, neutral_norm q d hd]
  simp only [List.append_assoc]

theorem odd_middle (t : Nat) (A R : List Nat) (q e d : Nat)
    (he : e ≤ 1) (hd : d ≤ 1) (hlo : lowCarry t A = e)
    (hhi : highCarry t R = d) (hop : e + d = 1) :
    oddMiddle t (word A q R) =
      leftOdd t A d ++ (List.replicate q 9 ++ capOdd t R e) := by
  unfold oddMiddle
  rw [low_normalization t A R q e he hlo, high_normalization t A R q d hd hhi]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [List.zipWith_append (by simp [norm_length]),
    List.zipWith_append (by simp)]
  rw [neutral_zip q e d he hd hop]
  rfl

theorem junction_exits (t : Nat) (A R : List Nat) (q e d : Nat)
    (he : e ≤ 1) (hd : d ≤ 1) (hlo : lowCarry t A = e)
    (hhi : highCarry t R = d) (hJ : ∀ x ∈ word A q R, x ≤ 18) :
    mweJ 10 (B t) (U t) (word A q R) = (norm 10 R e).2 ∧
    mweJb 10 (B t) (U t) (word A q R) (V t) (C t) =
      (norm 10 A.reverse d).2 := by
  constructor
  · have h := congrArg (fun p : List Nat × Nat => p.2)
      (low_normalization t A R q e he hlo)
    exact h
  · unfold mweJb
    rw [right_carry t (word A q R) hJ]
    have h := congrArg (fun p : List Nat × Nat => p.2)
      (high_normalization t A R q d hd hhi)
    exact h

theorem odd_raw_channel (t : Nat) (A R : List Nat) (q e d : Nat)
    (ht : t % 2 = 1) (he : e ≤ 1) (hd : d ≤ 1)
    (hlo : lowCarry t A = e) (hhi : highCarry t R = d) (hop : e + d = 1)
    (hJ : ∀ x ∈ word A q R, x ≤ 18) :
    mwNextJ 10 (B t) (U t) (word A q R) (V t) (C t) =
      leftPort t (norm 10 A.reverse d).2 ++
        (leftOdd t A d ++ (List.replicate q 9 ++
          (capOdd t R e ++ rightPort t (norm 10 R e).2))) := by
  have hx := junction_exits t A R q e d he hd hlo hhi hJ
  rw [odd_raw t (word A q R) ht hJ, hx.1, hx.2,
    odd_middle t A R q e d he hd hlo hhi hop]
  simp only [List.append_assoc]

private theorem shifted_zip (L H R S : List Nat) (q a b z : Nat)
    (hlen : L.length = H.length) :
    List.zipWith (· + ·) (L ++ (List.replicate (q + 1) a ++ R))
      (z :: (H ++ (List.replicate (q + 1) b ++ S))) =
      List.zipWith (· + ·) (L ++ [a]) (z :: H) ++
        (List.replicate q (a + b) ++ List.zipWith (· + ·) R (b :: S)) := by
  have hl : L ++ (List.replicate (q + 1) a ++ R) =
      (L ++ [a]) ++ (List.replicate q a ++ R) := by
    simp only [List.replicate_succ, List.cons_append, List.singleton_append,
      List.append_assoc, List.nil_append]
  have hh : z :: (H ++ (List.replicate (q + 1) b ++ S)) =
      (z :: H) ++ (List.replicate q b ++ (b :: S)) := by
    rw [List.replicate_succ']
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  rw [hl, hh, List.zipWith_append (by simp [hlen]),
    List.zipWith_append (by simp)]
  simp only [List.zipWith_replicate, Nat.min_self]

theorem even_middle (t : Nat) (A R : List Nat) (q x e d : Nat)
    (he : e ≤ 1) (hd : d ≤ 1) (hlo : lowCarry t A = e)
    (hhi : highCarry t (R ++ [x]) = d) (hop : e + d = 1)
    (hJ : ∀ y ∈ word A (q + 1) (R ++ [x]), y ≤ 18) :
    evenMiddle t (word A (q + 1) R) x =
      leftEven t A e d ++ (List.replicate q 9 ++ capEven t R x e d) := by
  have hw : word A (q + 1) R ++ [x] = word A (q + 1) (R ++ [x]) := by
    simp only [word, List.append_assoc]
  have hx := junction_exits t A (R ++ [x]) (q + 1) e d he hd hlo hhi hJ
  have hri : (norm 10 R.reverse ((x + rightCarry t) / 10)).2 = d := by
    simpa only [highCarry, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, norm_cons] using hhi
  have hr : norm 10 (word A (q + 1) R).reverse ((x + rightCarry t) / 10) =
      ((norm 10 R.reverse ((x + rightCarry t) / 10)).1 ++
        (List.replicate (q + 1) (9 * (1 - d)) ++ (norm 10 A.reverse d).1),
       (norm 10 A.reverse d).2) := by
    simp only [word, List.reverse_append, List.reverse_replicate, norm_append,
      hri, neutral_norm (q + 1) d hd, List.append_assoc]
  unfold evenMiddle
  rw [hw, hx.2, low_normalization t A (R ++ [x]) (q + 1) e he hlo, hr]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [shifted_zip _ _ _ _ q (9 * (1 - e)) (9 * (1 - d)) _
    (by simp [norm_length])]
  have hsum : 9 * (1 - e) + 9 * (1 - d) = 9 := by omega
  rw [hsum]
  rfl

theorem even_raw_channel (t : Nat) (A R : List Nat) (q x e d : Nat)
    (ht : t % 2 = 0) (he : e ≤ 1) (hd : d ≤ 1)
    (hlo : lowCarry t A = e) (hhi : highCarry t (R ++ [x]) = d)
    (hop : e + d = 1)
    (hJ : ∀ y ∈ word A (q + 1) (R ++ [x]), y ≤ 18) :
    mwNextJ 10 (B t) (U t) (word A (q + 1) (R ++ [x])) (V t) (C t) =
      U (t + 1) ++ (leftEven t A e d ++ (List.replicate q 9 ++
        (capEven t R x e d ++ evenRightPort t x (norm 10 R e).2))) := by
  have hw : word A (q + 1) R ++ [x] = word A (q + 1) (R ++ [x]) := by
    simp only [word, List.append_assoc]
  have hJ' : ∀ y ∈ word A (q + 1) R ++ [x], y ≤ 18 := by
    simpa only [hw] using hJ
  have hg := even_raw t (word A (q + 1) R) x ht hJ'
  rw [hw] at hg
  have hl := even_left_port t
    (mweJb 10 (B t) (U t) (word A (q + 1) (R ++ [x])) (V t) (C t))
    ht (background_hyp t _ hJ).eJb_le
  have hc := congrArg (fun p : List Nat × Nat => p.2)
    (low_normalization t A R (q + 1) e he hlo)
  change (norm 10 (word A (q + 1) R) (mwcU 10 (B t) (U t))).2 = (norm 10 R e).2 at hc
  rw [hg, hl, even_middle t A R q x e d he hd hlo hhi hop hJ, hc]
  simp only [List.append_assoc]

#print axioms low_normalization
#print axioms high_normalization
#print axioms odd_middle
#print axioms junction_exits
#print axioms odd_raw_channel
#print axioms even_middle
#print axioms even_raw_channel
end V3NeutralChannel
