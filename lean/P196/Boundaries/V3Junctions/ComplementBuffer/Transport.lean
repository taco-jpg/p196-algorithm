import P196.Boundaries.V3Junctions.NeutralChannel.RightCap
import P196.DigitCarry.Normalization.CarryCentralizer.Words
import P196.Boundaries.V3Junctions.MovingRecharge.Converter

/-! Actual complementary cap transport for the W20/V3 interface.
The all-length normalization symmetry is imported from PaperCarryCentralizer.
The upstream carry is the computed exit of the full finite prefix. Its
preservation at the next phase is not assumed to follow automatically. -/
namespace V3ComplementBuffer.Transport
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def flip (b : Nat) (P : List Nat) : List Nat := P.map (fun x => b-x)
def dual (P : List Nat) : List Nat := flip 18 P.reverse
def exitLow (t : Nat) (R : List Nat) : Nat := (norm 10 R (capIn t R)).2

def oddPrefix (t : Nat) (P R : List Nat) : List Nat :=
  leftOdd t P (1-exitLow t R)

def evenPrefix (t : Nat) (P S : List Nat) (x : Nat) : List Nat :=
  List.zipWith (· + ·)
    ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
      [(18-x+lowCarry t P)%10])
    ((norm 10 (U t).reverse (norm 10 P.reverse (1-exitLow t (S++[x]))).2).1.headD 0 ::
      (norm 10 P.reverse (1-exitLow t (S++[x]))).1.reverse)

private theorem flip_reverse (b : Nat) (P : List Nat) :
    (flip b P).reverse = flip b P.reverse := by simp [flip]

private theorem dual_reverse (P : List Nat) : (dual P).reverse = flip 18 P := by
  simp [dual,flip]

private theorem norm_flip (P : List Nat) (c : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hc : c ≤ 1) :
    norm 10 (flip 18 P) (1-c) =
      (flip 9 (norm 10 P c).1, 1-(norm 10 P c).2) := by
  simpa only [flip] using P196.PaperCarryCentralizer.norm_complement
    (b := 10) (by decide) P c hP hc

private theorem high_le (t : Nat) (R : List Nat)
    (hR : ∀ v ∈ R, v ≤ 18) : highCarry t R ≤ 1 :=
  norm_carry_le_one 10 (by decide) R.reverse (rightCarry t)
    (by simpa only [List.mem_reverse] using hR) (rightCarry_le t)

private theorem digit_bound (P : List Nat) (c : Nat) :
    ∀ v ∈ (norm 10 P c).1, v ≤ 9 := by
  intro v hv
  have h := norm_digit_lt 10 (by decide) P c v hv
  omega

private theorem zip_comm (X Y : List Nat) :
    List.zipWith (· + ·) X Y = List.zipWith (· + ·) Y X := by
  induction X generalizing Y with
  | nil => simp
  | cons x X ih =>
    cases Y with
    | nil => simp
    | cons y Y => simp [List.zipWith_cons_cons,Nat.add_comm,ih]

private theorem flip_zip (X Y : List Nat)
    (hX : ∀ v ∈ X, v ≤ 9) (hY : ∀ v ∈ Y, v ≤ 9) :
    flip 18 (List.zipWith (· + ·) X Y) =
      List.zipWith (· + ·) (flip 9 X) (flip 9 Y) := by
  induction X generalizing Y with
  | nil => simp [flip]
  | cons x X ih =>
    cases Y with
    | nil => simp [flip]
    | cons y Y =>
      have hx := hX x (by simp)
      have hy := hY y (by simp)
      have hs : 18-(x+y)=(9-x)+(9-y) := by omega
      have hXt : ∀ v ∈ X, v ≤ 9 := by intro v hv; exact hX v (by simp [hv])
      have hYt : ∀ v ∈ Y, v ≤ 9 := by intro v hv; exact hY v (by simp [hv])
      simpa only [flip,List.map_cons,List.zipWith_cons_cons,hs] using
        congrArg (List.cons ((9-x)+(9-y))) (ih Y hXt hYt)

private theorem dual_zip (X Y : List Nat)
    (hX : ∀ v ∈ X, v ≤ 9) (hY : ∀ v ∈ Y, v ≤ 9)
    (hlen : X.length=Y.length) :
    dual (List.zipWith (· + ·) X Y.reverse) =
      List.zipWith (· + ·) (flip 9 Y) (flip 9 X).reverse := by
  unfold dual
  rw [List.reverse_zipWith (by simpa using hlen),List.reverse_reverse,
    flip_zip X.reverse Y (by simpa only [List.mem_reverse] using hX) hY,
    zip_comm,← flip_reverse]

/-- Complete low and high normalizations of the literal complementary cap.
The required prefix exit is actual, not an independently selected bit. -/
theorem normalizations (t : Nat) (P R : List Nat)
    (hR : ∀ v ∈ R, v ≤ 18)
    (hp : lowCarry t P=1-rightCarry t) :
    norm 10 (P++dual R) (mwcU 10 (B t) (U t)) =
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        flip 9 (norm 10 R.reverse (rightCarry t)).1, capIn t R) ∧
    norm 10 (P++dual R).reverse (highCarry t R) =
      (flip 9 (norm 10 R (capIn t R)).1 ++
        (norm 10 P.reverse (1-exitLow t R)).1,
       (norm 10 P.reverse (1-exitLow t R)).2) := by
  have hr := norm_flip R.reverse (rightCarry t)
    (by simpa only [List.mem_reverse] using hR) (rightCarry_le t)
  have hd := high_le t R hR
  have he : capIn t R ≤ 1 := by unfold capIn; omega
  have hde : 1-capIn t R=highCarry t R := by unfold capIn; omega
  have hl := norm_flip R (capIn t R) hR he
  rw [hde] at hl
  constructor
  · change (norm 10 P (mwcU 10 (B t) (U t))).2 = 1-rightCarry t at hp
    rw [norm_append,hp]
    simpa only [dual,hr,capIn,highCarry] using rfl
  · simp only [List.reverse_append,dual_reverse,norm_append,hl,exitLow]

theorem actual_opposition (t : Nat) (P R : List Nat)
    (hR : ∀ v ∈ R, v ≤ 18)
    (hp : lowCarry t P=1-rightCarry t) :
    lowCarry t (P++dual R) + highCarry t R=1 := by
  have h := congrArg (fun z : List Nat × Nat => z.2) (normalizations t P R hR hp).1
  have hd := high_le t R hR
  change lowCarry t (P++dual R)=capIn t R at h
  rw [h]
  unfold capIn
  omega

private theorem odd_tail (t : Nat) (R : List Nat) :
    dual (capOdd t R (capIn t R)) =
      List.zipWith (· + ·) (flip 9 (norm 10 R.reverse (rightCarry t)).1)
        (flip 9 (norm 10 R (capIn t R)).1).reverse := by
  exact dual_zip _ _ (digit_bound _ _) (digit_bound _ _)
    (by simp [norm_length])

/-- The whole odd LEFT operator retains the complementary computed RIGHT
cap. The next prefix exit remains an explicit closure obligation. -/
theorem odd_transport (t : Nat) (P R : List Nat)
    (ht : t%2=1) (hR : ∀ v ∈ R, v ≤ 18)
    (hp : lowCarry t P=1-rightCarry t) :
    leftOdd t (P++dual R) (highCarry t R) =
      oddPrefix t P R ++ dual (capNext t R) := by
  have hn := normalizations t P R hR hp
  unfold leftOdd
  rw [hn.1,hn.2]
  simp only [List.reverse_append]
  rw [List.zipWith_append (by simp [norm_length]),← odd_tail]
  simp only [oddPrefix,leftOdd,capNext,ht,if_true]

private theorem even_tail (t : Nat) (S : List Nat) (x e d : Nat) (hd : d≤1) :
    dual (capEven t S x e d) =
      List.zipWith (· + ·)
        (flip 9 (norm 10 S.reverse ((x+rightCarry t)/10)).1 ++ [9*d])
        (flip 9 (norm 10 (S++[x]) e).1).reverse := by
  let H := (norm 10 S.reverse ((x+rightCarry t)/10)).1
  have hY : ∀ v ∈ H ++ [9*(1-d)], v≤9 := by
    intro v hv
    simp only [List.mem_append,List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact digit_bound _ _ v hv
    · omega
  have hw : 9-9*(1-d)=9*d := by omega
  have hz := dual_zip (norm 10 (S++[x]) e).1 (H++[9*(1-d)])
    (digit_bound _ _) hY (by simp [H,norm_length])
  simpa only [capEven,H,flip,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.map_append,List.map_cons,List.map_nil,
    hw,List.reverse_reverse] using hz

/-- Exact even transport of an arbitrary nonempty complementary cap.
The prefix formula retains the actual RIGHT low exit and every finite prefix
coefficient, including its new boundary coefficient. -/
theorem even_transport (t : Nat) (P S : List Nat) (x : Nat)
    (ht : t%2=0) (hR : ∀ v ∈ S++[x], v≤18)
    (hp : lowCarry t P=1-rightCarry t) :
    leftEven t (P++dual (S++[x])) (capIn t (S++[x])) (highCarry t (S++[x])) =
      evenPrefix t P S x ++ dual (capNext t (S++[x])) := by
  have hn := normalizations t P (S++[x]) hR hp
  have hd := high_le t (S++[x]) hR
  have hde : 1-capIn t (S++[x])=highCarry t (S++[x]) := by unfold capIn; omega
  have hx := hR x (by simp)
  have hcol := congrArg Prod.fst
    (P196.PaperCarryCentralizer.complement_column
      (b:=10) (p:=x) (c:=rightCarry t) (by decide) hx (rightCarry_le t))
  have hc : (18-x+lowCarry t P)%10=9-(x+rightCarry t)%10 := by
    rw [hp]
    exact hcol
  have hr : flip 9 (norm 10 (S++[x]).reverse (rightCarry t)).1 =
      [9-(x+rightCarry t)%10] ++
        flip 9 (norm 10 S.reverse ((x+rightCarry t)/10)).1 := by
    simp [flip,List.reverse_append,List.reverse_cons,norm_cons]
  have hl :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        flip 9 (norm 10 (S++[x]).reverse (rightCarry t)).1) ++
          [9*(1-capIn t (S++[x]))] =
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++ [(18-x+lowCarry t P)%10]) ++
        (flip 9 (norm 10 S.reverse ((x+rightCarry t)/10)).1 ++
          [9*highCarry t (S++[x])]) := by
    rw [hr,hde,hc]
    simp only [List.append_assoc]
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++ [(18-x+lowCarry t P)%10]).length =
      ((norm 10 (U t).reverse (norm 10 P.reverse (1-exitLow t (S++[x]))).2).1.headD 0 ::
        (norm 10 P.reverse (1-exitLow t (S++[x]))).1.reverse).length := by
    simp [norm_length,Nat.add_comm]
  have hcap : capNext t (S++[x]) =
      capEven t S x (capIn t (S++[x])) (highCarry t (S++[x])) := by
    have ho : ¬t%2=1 := by omega
    simp [capNext,ho]
  unfold leftEven
  rw [hn.1,hn.2]
  rw [hl]
  simp only [List.reverse_append]
  change List.zipWith (· + ·)
      (((norm 10 P (mwcU 10 (B t) (U t))).1 ++ [(18-x+lowCarry t P)%10]) ++
        (flip 9 (norm 10 S.reverse ((x+rightCarry t)/10)).1 ++
          [9*highCarry t (S++[x])]))
      (((norm 10 (U t).reverse (norm 10 P.reverse (1-exitLow t (S++[x]))).2).1.headD 0 ::
        (norm 10 P.reverse (1-exitLow t (S++[x]))).1.reverse) ++
          (flip 9 (norm 10 (S++[x]) (capIn t (S++[x]))).1).reverse) = _
  rw [List.zipWith_append hlen,← even_tail t S x _ _ hd,hcap]
  rfl

private theorem source_bounded (P R : List Nat) (hP : ∀ v ∈ P, v≤18) :
    ∀ v ∈ P++dual R, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hP v hv
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    omega

/-- Whole original odd junction output for the correlated source. Both
physical outer ports are retained, so this does not silently accept an edge. -/
theorem odd_raw_correlated (t q : Nat) (P R : List Nat)
    (ht : t%2=1) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hp : lowCarry t P=1-rightCarry t) :
    mwNextJ 10 (B t) (U t) (word (P++dual R) q R) (V t) (C t) =
      leftPort t (norm 10 P.reverse (1-exitLow t R)).2 ++
        (word (oddPrefix t P R++dual (capNext t R)) q (capNext t R) ++ capPort t R) := by
  have hj := V3MovingRecharge.word_bound (P++dual R) R q (source_bounded P R hP) hR
  have h := cap_odd_transport t (P++dual R) R q ht hj (actual_opposition t P R hR hp)
  have hh := congrArg (fun z : List Nat × Nat => z.2) (normalizations t P R hR hp).2
  dsimp only at hh
  rw [hh,odd_transport t P R ht hR hp] at h
  simpa only [word,List.append_assoc] using h

/-- Whole original even junction output, retaining the actual complete
RIGHT port and the new finite upstream prefix. -/
theorem even_raw_correlated (t q : Nat) (P S : List Nat) (x : Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ S++[x], v≤18)
    (hp : lowCarry t P=1-rightCarry t) :
    mwNextJ 10 (B t) (U t) (word (P++dual (S++[x])) (q+1) (S++[x])) (V t) (C t) =
      U (t+1) ++
        (word (evenPrefix t P S x++dual (capNext t (S++[x]))) q (capNext t (S++[x])) ++
          capPort t (S++[x])) := by
  have hj := V3MovingRecharge.word_bound (P++dual (S++[x])) (S++[x]) (q+1)
    (source_bounded P (S++[x]) hP) hR
  have h := cap_even_transport t (P++dual (S++[x])) S q x ht hj
    (actual_opposition t P (S++[x]) hR hp)
  rw [even_transport t P S x ht hR hp] at h
  simpa only [word,List.append_assoc] using h

#print axioms normalizations
#print axioms actual_opposition
#print axioms odd_transport
#print axioms even_transport
#print axioms odd_raw_correlated
#print axioms even_raw_correlated
end V3ComplementBuffer.Transport
