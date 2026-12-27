import P196.Actual196BSecondNongrowingRootOneLowSixthTen

/-!
The surviving growing predecessor below [7,9,4,10,u] keeps its fifth
coefficient and its terminal reverse carry. Five genuine earlier rows
force its first three binary ports to be 1,1,0. Every predecessor is
obtained from the same canonical row, with all forward columns retained.
No inverse evaluator, graph census, or reachability assumption is used.
-/
namespace Actual196BSecondNongrowingRootOneLowSixthTenFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowSixthTen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Exact constructor destructors are attributed to the private SixthTen helpers. -/
private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem segment_congr
    (f g : Nat → Nat) (start n : Nat)
    (h : ∀ i, start ≤ i → i < start+n → f i = g i) :
    segment f start n = segment g start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
      change f start :: segment f (start+1) n =
        g start :: segment g (start+1) n
      have hhead := h start (Nat.le_refl start) (by omega)
      have htail := ih (start+1) (by
        intro i hlo hhi
        exact h i (by omega) (by omega))
      rw [hhead,htail]

private theorem image_prefix
    (n : Nat) (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : n ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) n = wordPrefix (columnSum d L) n := by
  apply segment_congr
  intro i _hlo hhi
  exact hcols i (by omega)

private theorem nongrowing_prefix
    (n : Nat) (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : n ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) n = p) :
    NoOverflow p (wordPrefix q n) 0 0 := by
  have h := actual_noOverflow q K 0 n ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) n) (wordPrefix q n) 0 0 at h
  rw [hp] at h
  exact h

private theorem actual_prefix_impossible
    (n : Nat) (hn : 0 < n) (p : List Nat)
    (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : n+1 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) n = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : n ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K n
    (canonical_admissible _ _ _ he) hn hK
  rw [image_prefix n (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

private theorem actual_nongrowing_previous
    (n : Nat) (p r : List Nat)
    (mode : ∀ q K, Admissible K q → n ≤ K →
      wordPrefix (nextColumns q K) n = p → DecimalDigits.carry q K = 0)
    (shape : ∀ s, NoOverflow p s 0 0 → s = r)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : n+1 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) n = p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) n = r := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : n ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_prefix n q K L d (by omega) hcols).trans hp
  have ho := mode q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := shape _ (nongrowing_prefix n q K p ha hK ho hip)
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/- Including zero and eighteen is needed in the forced nongrowing chains. -/
private theorem nongrowing_balance_away_nine
    (v a x y z : Nat) (ha : a < 19) (hx : x < 2) (hz : z < 2)
    (hc : SevenColumn.carry a z = y)
    (he : v = lowDigit a x + lowDigit a z) (hne : v ≠ 9) :
    SevenColumn.carry a x = y ∧ 2*a+x+z = v+20*y := by
  by_cases ha9 : a = 9
  · subst a
    have hx' : x = 0 ∨ x = 1 := by omega
    have hz' : z = 0 ∨ z = 1 := by omega
    rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
      constructor <;> omega
  · by_cases hsmall : a < 9
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      constructor <;> omega
    · have hlarge : 10 ≤ a := by omega
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      constructor <;> omega

private theorem nongrowing_unique_away_nine (p : List Nat) :
    ∀ (s1 s2 : List Nat) (x y : Nat),
      (∀ v, v ∈ p → v ≠ 9) → x < 2 → y < 2 →
      NoOverflow p s1 x y → NoOverflow p s2 x y → s1 = s2 := by
  induction p with
  | nil =>
      intro s1 s2 x y _hp _hx _hy h1 h2
      cases h1
      cases h2
      rfl
  | cons v p ih =>
      intro s1 s2 x y hp hx hy h1 h2
      obtain ⟨a,z,r1,hs1,ha,hz,hc1,he1,tail1⟩ := nongrowing_uncons h1
      obtain ⟨b,w,r2,hs2,hb,hw,hc2,he2,tail2⟩ := nongrowing_uncons h2
      have hne : v ≠ 9 := hp v (by simp)
      obtain ⟨hlow1,hbal1⟩ :=
        nongrowing_balance_away_nine v a x y z ha hx hz hc1 he1 hne
      obtain ⟨hlow2,hbal2⟩ :=
        nongrowing_balance_away_nine v b x y w hb hx hw hc2 he2 hne
      have hab : a = b := by omega
      have hzw : z = w := by omega
      have htail : ∀ u, u ∈ p → u ≠ 9 := by
        intro u hu
        exact hp u (by simp only [List.mem_cons]; exact Or.inr hu)
      rw [hlow1] at tail1
      rw [hlow2,← hzw] at tail2
      have hr := ih r1 r2 y z htail hy hz tail1 tail2
      rw [hs1,hs2,hab,hr]

/- Local exact copy of LowFifthZeroBranch.growing_pair_bounds. Imported private
   declarations are not available outside their defining source module. -/
private theorem growing_pair_bounds
    (q : Nat → Nat) (K v w : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (ho : DecimalDigits.carry q K = 1)
    (h0 : nextColumns q K 0 = v) (h1 : nextColumns q K 1 = w) :
    v ≤ w+1 ∧ w ≤ v+10 := by
  have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail [nextColumns q K 1] [q 1]
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← h0]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hlow : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  rw [h1,hzero,hlow] at htail
  obtain ⟨a,z1,_r,_hs,_ha,hz1,hy1,hv,_tail⟩ := overflow_uncons htail
  exact growing_output_bounds v 1 w a z1 (by decide) hz1 hy1 hv

private theorem forward_small_second_nongrowing
    (q : Nat → Nat) (K v w : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (hv1 : 1 ≤ v) (hv9 : v ≤ 9) (hsmall : w+1 < v)
    (h0 : nextColumns q K 0 = v) (h1 : nextColumns q K 1 = w) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hb := growing_pair_bounds q K v w ha hK hv1 hv9 ho1 h0 h1
    omega

private theorem two_one_small_tail_impossible
    (u : Nat) (hu : u < 9) (s : List Nat)
    (h : OverflowTail [1,u] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨_hp,hport1,heq1,hlow1⟩ :=
    growing_minus_one_balance 2 1 a1 z1
      (by decide) (by decide) ha1 hz1 hy1 hv1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hport2 : z2 = 0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hport2] at hv2
  simp only [SevenColumn.lowDigit] at hv2
  omega

private theorem forward_two_one_small_nongrowing
    (q : Nat → Nat) (K u : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K) (hu : u < 9)
    (h0 : nextColumns q K 0 = 2)
    (h1 : nextColumns q K 1 = 1)
    (h2 : nextColumns q K 2 = u) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 2 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail [nextColumns q K 1,nextColumns q K 2] [q 1,q 2]
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : 2 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← h0]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = 11 := by
      change 11 = q 0 at heq
      exact heq.symm
    rw [h1,h2,hzero] at htail
    exact False.elim (two_one_small_tail_impossible u hu _ htail)

private theorem one_zero_small_impossible
    (u : Nat) (hu : u < 9) (s : List Nat)
    (h : LongCompatible [1,0,u] s) : False := by
  cases h with
  | noOverflow hpositive hno =>
      cases hno with
      | cons _ha _hz hy hv _tail =>
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
          omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [0,u] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨_hp,hport1,heq1,hlow1⟩ :=
        growing_minus_one_balance 1 1 a1 z1
          (by decide) (by decide) ha1 hz1 hy1 hv1
      rw [hlow1,heq1,hport1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
      have hport2 : z2 = 0 := by
        simp only [SevenColumn.carry] at hy2
        omega
      rw [hport2] at hv2
      simp only [SevenColumn.lowDigit] at hv2
      omega

private theorem one_zero_thirteen_seventeen_impossible
    (s : List Nat) (h : LongCompatible [1,0,13,17] s) : False := by
  cases h with
  | noOverflow hpositive hno =>
      cases hno with
      | cons _ha _hz hy hv _tail =>
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
          omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [0,13,17] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨_hp,hport1,heq1,hlow1⟩ :=
        growing_minus_one_balance 1 1 a1 z1
          (by decide) (by decide) ha1 hz1 hy1 hv1
      rw [hlow1,heq1,hport1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      have hport2 : z2 = 0 := by
        simp only [SevenColumn.carry] at hy2
        omega
      have heq2 : a2 = 3 := by
        rw [hport2] at hv2 hrev2
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv2 hrev2
        omega
      have hlow2 : SevenColumn.carry a2 1 = 0 := by rw [heq2]; decide
      rw [hlow2,heq2,hport2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hb := growing_output_bounds 3 0 17 a3 z3 (by decide) hz3 hy3 hv3
      omega

private theorem four_two_seventeen_eighteen_impossible
    (s : List Nat) (h : LongCompatible [4,2,17,18] s) : False := by
  cases h with
  | noOverflow _hpositive hno =>
      obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons hno
      obtain ⟨hlow0,hbal0⟩ :=
        nongrowing_balance_away_nine 4 a0 0 0 z0 ha0 (by decide) hz0 hy0 hv0 (by decide)
      have hport0 : z0 = 0 := by omega
      rw [hlow0,hport0] at tail0
      obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
      obtain ⟨hlow1,hbal1⟩ :=
        nongrowing_balance_away_nine 2 a1 0 0 z1 ha1 (by decide) hz1 hy1 hv1 (by decide)
      have hport1 : z1 = 0 := by omega
      rw [hlow1,hport1] at tail1
      obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
      obtain ⟨hlow2,hbal2⟩ :=
        nongrowing_balance_away_nine 17 a2 0 0 z2 ha2 (by decide) hz2 hy2 hv2 (by decide)
      have hport2 : z2 = 1 := by omega
      rw [hlow2,hport2] at tail2
      obtain ⟨a3,z3,_s4,_hs3,ha3,hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
      obtain ⟨_hlow3,hbal3⟩ :=
        nongrowing_balance_away_nine 18 a3 0 1 z3 ha3 (by decide) hz3 hy3 hv3 (by decide)
      omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [2,17,18] _ 13 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons tail0
      have hb := growing_output_bounds 4 1 2 a1 z1 (by decide) hz1 hy1 hv1
      omega

private theorem witness_sixteen_two (b : Nat) (hb : b ≤ 1) :
    NoOverflow [16,2,2+9*b] [8,1,1+4*b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_sixteen_two (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [16,2,2+9*b] s 0 0) :
    s = [8,1,1+4*b] := by
  have hsafe : ∀ v, v ∈ [16,2,2+9*b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [16,2,2+9*b] s [8,1,1+4*b] 0 0
    hsafe (by decide) (by decide) h (witness_sixteen_two b hb)

private theorem mode_sixteen_two (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (_hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [16,2,2+9*b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 16 at h0
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

private theorem witness_eight_one (b : Nat) (hb : b ≤ 1) :
    NoOverflow [8,1,1+4*b] [4,0,10+2*b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_eight_one (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [8,1,1+4*b] s 0 0) :
    s = [4,0,10+2*b] := by
  have hsafe : ∀ v, v ∈ [8,1,1+4*b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [8,1,1+4*b] s [4,0,10+2*b] 0 0
    hsafe (by decide) (by decide) h (witness_eight_one b hb)

private theorem mode_eight_one (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [8,1,1+4*b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 8 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change nextColumns q K 1 = 1 at h1
  exact forward_small_second_nongrowing q K 8 1 ha (by omega)
    (by decide) (by decide) (by omega) h0 h1

private theorem witness_four_zero (b : Nat) (hb : b ≤ 1) :
    NoOverflow [4,0,10+2*b] [2,0,5+b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_four_zero (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [4,0,10+2*b] s 0 0) :
    s = [2,0,5+b] := by
  have hsafe : ∀ v, v ∈ [4,0,10+2*b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [4,0,10+2*b] s [2,0,5+b] 0 0
    hsafe (by decide) (by decide) h (witness_four_zero b hb)

private theorem mode_four_zero (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [4,0,10+2*b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 4 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change nextColumns q K 1 = 0 at h1
  exact forward_small_second_nongrowing q K 4 0 ha (by omega)
    (by decide) (by decide) (by omega) h0 h1

private theorem witness_two_zero (b : Nat) (hb : b ≤ 1) :
    NoOverflow [2,0,5+b] [1,0,2+b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_two_zero (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [2,0,5+b] s 0 0) :
    s = [1,0,2+b] := by
  have hsafe : ∀ v, v ∈ [2,0,5+b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [2,0,5+b] s [1,0,2+b] 0 0
    hsafe (by decide) (by decide) h (witness_two_zero b hb)

private theorem mode_two_zero (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [2,0,5+b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 2 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change nextColumns q K 1 = 0 at h1
  exact forward_small_second_nongrowing q K 2 0 ha (by omega)
    (by decide) (by decide) (by omega) h0 h1

private theorem witness_sixteen_eleven_two (b : Nat) (hb : b ≤ 1) :
    NoOverflow [16,11,2,8+9*b] [8,5,11,3+5*b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_sixteen_eleven_two (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [16,11,2,8+9*b] s 0 0) :
    s = [8,5,11,3+5*b] := by
  have hsafe : ∀ v, v ∈ [16,11,2,8+9*b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [16,11,2,8+9*b] s [8,5,11,3+5*b] 0 0
    hsafe (by decide) (by decide) h (witness_sixteen_eleven_two b hb)

private theorem mode_sixteen_eleven_two (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (_hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [16,11,2,8+9*b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 16 at h0
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

private theorem witness_eight_five_eleven (b : Nat) (hb : b ≤ 1) :
    NoOverflow [8,5,11,3+5*b] [4,2,15,11+2*b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_eight_five_eleven (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [8,5,11,3+5*b] s 0 0) :
    s = [4,2,15,11+2*b] := by
  have hsafe : ∀ v, v ∈ [8,5,11,3+5*b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [8,5,11,3+5*b] s [4,2,15,11+2*b] 0 0
    hsafe (by decide) (by decide) h (witness_eight_five_eleven b hb)

private theorem mode_eight_five_eleven (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [8,5,11,3+5*b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 8 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change nextColumns q K 1 = 5 at h1
  exact forward_small_second_nongrowing q K 8 5 ha (by omega)
    (by decide) (by decide) (by omega) h0 h1

private theorem witness_four_two_fifteen (b : Nat) (hb : b ≤ 1) :
    NoOverflow [4,2,15,11+2*b] [2,1,7,15+b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_four_two_fifteen (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [4,2,15,11+2*b] s 0 0) :
    s = [2,1,7,15+b] := by
  have hsafe : ∀ v, v ∈ [4,2,15,11+2*b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [4,2,15,11+2*b] s [2,1,7,15+b] 0 0
    hsafe (by decide) (by decide) h (witness_four_two_fifteen b hb)

private theorem mode_four_two_fifteen (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [4,2,15,11+2*b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 4 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change nextColumns q K 1 = 2 at h1
  exact forward_small_second_nongrowing q K 4 2 ha (by omega)
    (by decide) (by decide) (by omega) h0 h1

private theorem witness_two_one_seven (b : Nat) (hb : b ≤ 1) :
    NoOverflow [2,1,7,15+b] [1,0,13,17] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)
  · refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_two_one_seven (b : Nat) (hb : b ≤ 1)
    (s : List Nat) (h : NoOverflow [2,1,7,15+b] s 0 0) :
    s = [1,0,13,17] := by
  have hsafe : ∀ v, v ∈ [2,1,7,15+b] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [2,1,7,15+b] s [1,0,13,17] 0 0
    hsafe (by decide) (by decide) h (witness_two_one_seven b hb)

private theorem mode_two_one_seven (b : Nat) (_hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [2,1,7,15+b]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 2 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change nextColumns q K 1 = 1 at h1
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  change nextColumns q K 2 = 7 at h2
  exact forward_two_one_small_nongrowing q K 7 ha (by omega) (by decide) h0 h1 h2

private theorem witness_sixteen_all_one :
    NoOverflow [16,11,11,17] [8,5,15,18] 0 0 := by
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_sixteen_all_one
    (s : List Nat) (h : NoOverflow [16,11,11,17] s 0 0) :
    s = [8,5,15,18] := by
  have hsafe : ∀ v, v ∈ [16,11,11,17] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [16,11,11,17] s [8,5,15,18] 0 0
    hsafe (by decide) (by decide) h (witness_sixteen_all_one)

private theorem mode_sixteen_all_one
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (_hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [16,11,11,17]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 16 at h0
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

private theorem witness_eight_five_fifteen_eighteen :
    NoOverflow [8,5,15,18] [4,2,17,18] 0 0 := by
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem source_eight_five_fifteen_eighteen
    (s : List Nat) (h : NoOverflow [8,5,15,18] s 0 0) :
    s = [4,2,17,18] := by
  have hsafe : ∀ v, v ∈ [8,5,15,18] → v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  exact nongrowing_unique_away_nine [8,5,15,18] s [4,2,17,18] 0 0
    hsafe (by decide) (by decide) h (witness_eight_five_fifteen_eighteen)

private theorem mode_eight_five_fifteen_eighteen
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [8,5,15,18]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 8 at h0
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change nextColumns q K 1 = 5 at h1
  exact forward_small_second_nongrowing q K 8 5 ha (by omega)
    (by decide) (by decide) (by omega) h0 h1

private theorem actual_sixteen_two_impossible
    (b t L : Nat) (d : Nat → Nat)
    (hb : b ≤ 1) (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [16,2,2+9*b]) : False := by
  obtain ⟨e1,K1,he1,hK1,_hw1,_hcols1,_ho1,hp1⟩ :=
    actual_nongrowing_previous 3 [16,2,2+9*b] [8,1,1+4*b]
      (mode_sixteen_two b hb) (source_sixteen_two b hb)
      t L d (by omega) (by omega) hd hp
  obtain ⟨e2,K2,he2raw,hK2,_hw2,_hcols2,_ho2,hp2⟩ :=
    actual_nongrowing_previous 3 [8,1,1+4*b] [4,0,10+2*b]
      (mode_eight_one b hb) (source_eight_one b hb)
      (t-1) K1 e1 (by omega) (by omega) he1 hp1
  have htime2 : (t-1)-1 = t-2 := by omega
  have he2 : Canonical (orbit 196 (t-2)) e2 K2 := by
    simpa only [htime2] using he2raw
  obtain ⟨e3,K3,he3raw,hK3,_hw3,_hcols3,_ho3,hp3⟩ :=
    actual_nongrowing_previous 3 [4,0,10+2*b] [2,0,5+b]
      (mode_four_zero b hb) (source_four_zero b hb)
      (t-2) K2 e2 (by omega) (by omega) he2 hp2
  have htime3 : (t-2)-1 = t-3 := by omega
  have he3 : Canonical (orbit 196 (t-3)) e3 K3 := by
    simpa only [htime3] using he3raw
  obtain ⟨e4,K4,he4raw,hK4,_hw4,_hcols4,_ho4,hp4⟩ :=
    actual_nongrowing_previous 3 [2,0,5+b] [1,0,2+b]
      (mode_two_zero b hb) (source_two_zero b hb)
      (t-3) K3 e3 (by omega) (by omega) he3 hp3
  have htime4 : (t-3)-1 = t-4 := by omega
  have he4 : Canonical (orbit 196 (t-4)) e4 K4 := by
    simpa only [htime4] using he4raw
  exact actual_prefix_impossible 3 (by decide) [1,0,2+b]
    (one_zero_small_impossible (2+b) (by omega)) (t-4) K4 e4
    (by omega) (by omega) he4 hp4

private theorem actual_sixteen_eleven_two_impossible
    (b t L : Nat) (d : Nat → Nat)
    (hb : b ≤ 1) (ht : 5 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,11,2,8+9*b]) : False := by
  obtain ⟨e1,K1,he1,hK1,_hw1,_hcols1,_ho1,hp1⟩ :=
    actual_nongrowing_previous 4 [16,11,2,8+9*b] [8,5,11,3+5*b]
      (mode_sixteen_eleven_two b hb) (source_sixteen_eleven_two b hb)
      t L d (by omega) (by omega) hd hp
  obtain ⟨e2,K2,he2raw,hK2,_hw2,_hcols2,_ho2,hp2⟩ :=
    actual_nongrowing_previous 4 [8,5,11,3+5*b] [4,2,15,11+2*b]
      (mode_eight_five_eleven b hb) (source_eight_five_eleven b hb)
      (t-1) K1 e1 (by omega) (by omega) he1 hp1
  have htime2 : (t-1)-1 = t-2 := by omega
  have he2 : Canonical (orbit 196 (t-2)) e2 K2 := by
    simpa only [htime2] using he2raw
  obtain ⟨e3,K3,he3raw,hK3,_hw3,_hcols3,_ho3,hp3⟩ :=
    actual_nongrowing_previous 4 [4,2,15,11+2*b] [2,1,7,15+b]
      (mode_four_two_fifteen b hb) (source_four_two_fifteen b hb)
      (t-2) K2 e2 (by omega) (by omega) he2 hp2
  have htime3 : (t-2)-1 = t-3 := by omega
  have he3 : Canonical (orbit 196 (t-3)) e3 K3 := by
    simpa only [htime3] using he3raw
  obtain ⟨e4,K4,he4raw,hK4,_hw4,_hcols4,_ho4,hp4⟩ :=
    actual_nongrowing_previous 4 [2,1,7,15+b] [1,0,13,17]
      (mode_two_one_seven b hb) (source_two_one_seven b hb)
      (t-3) K3 e3 (by omega) (by omega) he3 hp3
  have htime4 : (t-3)-1 = t-4 := by omega
  have he4 : Canonical (orbit 196 (t-4)) e4 K4 := by
    simpa only [htime4] using he4raw
  exact actual_prefix_impossible 4 (by decide) [1,0,13,17]
    one_zero_thirteen_seventeen_impossible (t-4) K4 e4
    (by omega) (by omega) he4 hp4

private theorem actual_sixteen_all_one_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,11,11,17]) : False := by
  obtain ⟨e1,K1,he1,hK1,_hw1,_hcols1,_ho1,hp1⟩ :=
    actual_nongrowing_previous 4 [16,11,11,17] [8,5,15,18]
      (mode_sixteen_all_one) (source_sixteen_all_one)
      t L d (by omega) (by omega) hd hp
  obtain ⟨e2,K2,he2raw,hK2,_hw2,_hcols2,_ho2,hp2⟩ :=
    actual_nongrowing_previous 4 [8,5,15,18] [4,2,17,18]
      (mode_eight_five_fifteen_eighteen) (source_eight_five_fifteen_eighteen)
      (t-1) K1 e1 (by omega) (by omega) he1 hp1
  have htime2 : (t-1)-1 = t-2 := by omega
  have he2 : Canonical (orbit 196 (t-2)) e2 K2 := by
    simpa only [htime2] using he2raw
  exact actual_prefix_impossible 4 (by decide) [4,2,17,18]
    four_two_seventeen_eighteen_impossible (t-2) K2 e2
    (by omega) (by omega) he2 hp2

private theorem asymmetric_four_width
    (q : Nat → Nat) (L a b c d : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hne : a ≠ d)
    (hp : wordPrefix q 4 = [a,b,c,d]) : 5 ≤ L := by
  by_cases heq : L = 4
  · have hsym := ha.2.2.2.1 0 ha.1
    rw [heq] at hsym
    change q 0 = q 3 at hsym
    have h0 := congrArg (fun w : List Nat => w.headD 0) hp
    have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
    change q 0 = a at h0
    change q 3 = d at h3
    omega
  · omega

/-- Five genuine earlier rows force the three retained ports to be 1,1,0. -/
theorem actual_sixteen_binary_ports
    (r1 r2 r3 t L : Nat) (d : Nat → Nat)
    (hr1 : r1 ≤ 1) (hr2 : r2 ≤ 1) (hr3 : r3 ≤ 1)
    (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [16,2+9*r1,2+9*r2,8+9*r3]) :
    r1 = 1 ∧ r2 = 1 ∧ r3 = 0 := by
  have hwide : 5 ≤ L := asymmetric_four_width
    (columnSum d L) L 16 (2+9*r1) (2+9*r2) (8+9*r3)
    (canonical_admissible _ _ _ hd) hL (by omega) hp
  have h1 : r1 = 1 := by
    by_cases hz : r1 = 0
    · have hshort := congrArg (fun w : List Nat => w.take 3) hp
      change wordPrefix (columnSum d L) 3 = [16,2+9*r1,2+9*r2] at hshort
      have hsmall : wordPrefix (columnSum d L) 3 = [16,2,2+9*r2] := by
        simpa only [hz] using hshort
      exact False.elim (actual_sixteen_two_impossible r2 t L d hr2 ht hL hd hsmall)
    · omega
  have h2 : r2 = 1 := by
    by_cases hz : r2 = 0
    · have hsmall : wordPrefix (columnSum d L) 4 = [16,11,2,8+9*r3] := by
        simpa only [h1,hz] using hp
      exact False.elim
        (actual_sixteen_eleven_two_impossible r3 t L d hr3 ht hwide hd hsmall)
    · omega
  have h3 : r3 = 0 := by
    by_cases hone : r3 = 1
    · have hbad : wordPrefix (columnSum d L) 4 = [16,11,11,17] := by
        simpa only [h1,h2,hone] using hp
      exact False.elim (actual_sixteen_all_one_impossible t L d (by omega) hwide hd hbad)
    · omega
  exact ⟨h1,h2,h3⟩

/- The upper boundary B=9 retains its terminal reverse port. -/
private theorem eight_fifth_balance
    (u p a z r : Nat)
    (hu0 : 10 ≤ u) (hu1 : u ≤ 17)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (8+9*p) z = p)
    (hv : u = lowDigit a p + lowDigit (8+9*p) z)
    (hreverse : SevenColumn.carry a r = z) :
    a = u-8+9*z ∧ SevenColumn.carry a p = z ∧
      (u = 17 → p ≤ z) ∧ (u = 17 → z = 0 → r = 0) := by
  by_cases htop : u = 17
  · subst u
    have hp' : p = 0 ∨ p = 1 := by omega
    have hz' : z = 0 ∨ z = 1 := by omega
    have hr' : r = 0 ∨ r = 1 := by omega
    have heq : a = 9+9*z := by
      rcases hp' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        rcases hr' with rfl | rfl <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
    have hpz : p ≤ z := by
      rcases hp' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        rcases hr' with rfl | rfl <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
    have hlow : SevenColumn.carry a p = z := by
      rw [heq]
      rcases hp' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        simp only [SevenColumn.carry] <;> omega
    have hterminal : z = 0 → r = 0 := by
      intro hz0
      rw [hz0] at heq hreverse
      have ha9 : a = 9 := by simpa using heq
      rw [ha9] at hreverse
      simp only [SevenColumn.carry] at hreverse
      omega
    exact ⟨heq,hlow,by intro _h; exact hpz,by intro _h; exact hterminal⟩
  · have hB : 1 ≤ u-8 := by omega
    have hB8 : u-8 ≤ 8 := by omega
    have hu : 8+(u-8) = u := by omega
    have hv' : 8+(u-8) = lowDigit a p + lowDigit (8+9*p) z := by
      simpa only [hu] using hv
    obtain ⟨heq,hlow⟩ :=
      growing_source_balance 8 (u-8) p a z r
        hB hB8 hp ha hz hr hy hv' hreverse
    exact ⟨heq,hlow,by intro h; exact False.elim (htop h),
      by intro h; exact False.elim (htop h)⟩

/-- A fifth growing coefficient is retained with the SAME terminal carry witness. -/
theorem seven_nine_four_ten_fifth_growing_sources
    (u : Nat) (hu0 : 10 ≤ u) (hu1 : u ≤ 17) (s : List Nat)
    (h : OverflowTail [9,4,10,u] s 16 1 1) :
    ∃ r1 r2 r3 r4 z,
      r1 ≤ 1 ∧ r2 ≤ 1 ∧ r3 ≤ 1 ∧ r4 ≤ 1 ∧ z < 2 ∧
      s = [2+9*r1,2+9*r2,8+9*r3,u-8+9*r4] ∧
      SevenColumn.carry (u-8+9*r4) z = r4 ∧
      (u = 17 → r3 ≤ r4) ∧ (u = 17 → r4 = 0 → z = 0) := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 7 2 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 2 2 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 2 8 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  obtain ⟨heq4,_hlow4,hbound,hterminal⟩ :=
    eight_fifth_balance u z3 a4 z4 r4 hu0 hu1 hz3 ha4 hz4 hr4 hy4 hv4 hrev4
  have hreverse : SevenColumn.carry (u-8+9*z4) r4 = z4 := by
    rw [← heq4]
    exact hrev4
  cases tail4
  refine ⟨z1,z2,z3,z4,r4,by omega,by omega,by omega,by omega,hr4,?_,
    hreverse,hbound,hterminal⟩
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]

/-- The five-column shape is extracted from the supplied growing forward source. -/
theorem seven_nine_four_ten_fifth_forward_shape
    (u : Nat) (hu0 : 10 ≤ u) (hu1 : u ≤ 17)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [7,9,4,10,u]) :
    ∃ r1 r2 r3 r4 z,
      r1 ≤ 1 ∧ r2 ≤ 1 ∧ r3 ≤ 1 ∧ r4 ≤ 1 ∧ z < 2 ∧
      wordPrefix q 5 = [16,2+9*r1,2+9*r2,8+9*r3,u-8+9*r4] ∧
      SevenColumn.carry (u-8+9*r4) z = r4 ∧
      (u = 17 → r3 ≤ r4) ∧ (u = 17 → r4 = 0 → z = 0) := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 7 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 7 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 16 := by
    change 16 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [9,4,10,u] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨r1,r2,r3,r4,w,hr1,hr2,hr3,hr4,hw,hsource,hreverse,hbound,hterminal⟩ :=
    seven_nine_four_ten_fifth_growing_sources u hu0 hu1 _ htail
  refine ⟨r1,r2,r3,r4,w,hr1,hr2,hr3,hr4,hw,?_,hreverse,hbound,hterminal⟩
  change q 0 :: segment q 1 4 = [16,2+9*r1,2+9*r2,8+9*r3,u-8+9*r4]
  rw [hzero,hsource]

/-- A genuine predecessor retains the fifth coefficient after the three ports are forced. -/
theorem actual_seven_nine_four_ten_fifth_transport
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 6 ≤ L) (hu0 : 10 ≤ u) (hu1 : u ≤ 17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,9,4,10,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ r z, r ≤ 1 ∧ z < 2 ∧
        wordPrefix (columnSum e K) 5 = [16,11,11,8,u-8+9*r] ∧
        SevenColumn.carry (u-8+9*r) z = r ∧
        (u = 17 → r = 0 → z = 0) := by
  have hp4 := congrArg (fun w : List Nat => w.take 4) hp
  change wordPrefix (columnSum d L) 4 = [7,9,4,10] at hp4
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_seven_nine_four_ten_growing_predecessor
      t L d (by omega) (by omega) hd hp4
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_prefix 5 (columnSum e K) K L d (by omega) hcols).trans hp
  obtain ⟨r1,r2,r3,r4,z,hr1,hr2,hr3,hr4,hz,hsource,hreverse,_hbound,hterminal⟩ :=
    seven_nine_four_ten_fifth_forward_shape u hu0 hu1 (columnSum e K) K
      (canonical_admissible _ _ _ he) (by omega) ho hip
  have hs4 := congrArg (fun w : List Nat => w.take 4) hsource
  change wordPrefix (columnSum e K) 4 =
    [16,2+9*r1,2+9*r2,8+9*r3] at hs4
  obtain ⟨h1,h2,h3⟩ := actual_sixteen_binary_ports
    r1 r2 r3 (t-1) K e hr1 hr2 hr3 (by omega) (by omega) he hs4
  refine ⟨e,K,he,hKeq,hwidth,hcols,ho,r4,z,hr4,hz,?_,hreverse,hterminal⟩
  simpa only [h1,h2,h3] using hsource

#print axioms actual_sixteen_binary_ports
#print axioms seven_nine_four_ten_fifth_growing_sources
#print axioms seven_nine_four_ten_fifth_forward_shape
#print axioms actual_seven_nine_four_ten_fifth_transport

end Actual196BSecondNongrowingRootOneLowSixthTenFifth
