import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing

/-!
Continue the SAME third-growing actual row.
Its next two predecessors are nongrowing. The first has a forced
four-column prefix and the existing binary parameters satisfy r+w<=1+v.
All later coefficients and both unrelated growing/nongrowing alternatives
are retained. Reused private utilities are fully attributed in the API.
This source is independent-review and strict-compilation pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

private theorem four_forward_nongrowing
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail [a,b,c] s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = v+9 := by
      simpa only [overflowFirst,if_pos hv9] using heq.symm
    have hport : SevenColumn.carry (v+9) 0 = 1 := by
      simp only [SevenColumn.carry]
      omega
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem first_four_of_five
    (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    wordPrefix q 4 = [a,b,c,d] := by
  rw [prefix_five] at h
  have hfour := congrArg (fun w : List Nat => w.take 4) h
  change [q 0,q 1,q 2,q 3] = [a,b,c,d] at hfour
  rw [prefix_four]
  exact hfour

private theorem nongrowing_four
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = p) :
    NoOverflow p (wordPrefix q 4) 0 0 := by
  have h := actual_noOverflow q K 0 4 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 4) (wordPrefix q 4) 0 0 at h
  rw [hp] at h
  exact h

private theorem five_fourteen_growing_first (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hv : 14 = lowDigit a 1 + lowDigit 14 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 18 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  refine ⟨?_,?_,?_⟩ <;>
    rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega


private theorem eleven_eight_four_witness (r v w : Nat)
    (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) :
    NoOverflow [11,8,6+9*v,5+2*r+9*w]
      [5,14,2+5*v,12+r+5*w-10*v] 0 0 := by
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [6+9*v,5+2*r+9*w]
    [2+5*v,12+r+5*w-10*v] 1 0
  refine NoOverflow.cons (z := 1-v) (by omega) (by omega)
    (by simp only [SevenColumn.carry]; omega)
    (by
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl <;> decide) ?_
  have hlow : SevenColumn.carry (2+5*v) 1 = 0 := by
    simp only [SevenColumn.carry]
    omega
  rw [hlow]
  exact NoOverflow.cons (z := 1-w) (by omega) (by omega)
    (by
      have hr' : r = 0 ∨ r = 1 := by omega
      have hv' : v = 0 ∨ v = 1 := by omega
      have hw' : w = 0 ∨ w = 1 := by omega
      rcases hr' with rfl | rfl <;> rcases hv' with rfl | rfl <;>
        rcases hw' with rfl | rfl <;> decide)
    (by
      have hr' : r = 0 ∨ r = 1 := by omega
      have hv' : v = 0 ∨ v = 1 := by omega
      have hw' : w = 0 ∨ w = 1 := by omega
      rcases hr' with rfl | rfl <;> rcases hv' with rfl | rfl <;>
        rcases hw' with rfl | rfl <;> decide)
    (NoOverflow.nil _ _)

/-- The supplied forward source is nongrowing with this exact four-column prefix. -/
theorem eleven_eight_four_forward_source
    (r v w : Nat) (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [11,8,6+9*v,5+2*r+9*w]) :
    DecimalDigits.carry q K = 0 ∧
      wordPrefix q 4 = [5,14,2+5*v,12+r+5*w-10*v] := by
  have hhead := congrArg (fun p : List Nat => p.headD 0) hp
  change nextColumns q K 0 = 11 at hhead
  have ho := eleven_image_nongrowing q K ha hhead
  have hsafety : ∀ a, a ∈ [11,8,6+9*v,5+2*r+9*w] →
      1 ≤ a ∧ a ≤ 17 ∧ a ≠ 9 := by
    intro a hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> omega
  have hs := interior_nongrowing_unique [11,8,6+9*v,5+2*r+9*w]
    (wordPrefix q 4) [5,14,2+5*v,12+r+5*w-10*v] 0 0 hsafety
    (by decide) (by decide) (nongrowing_four q K _ ha hK ho hp)
    (eleven_eight_four_witness r v w hr hv hw)
  exact ⟨ho,hs⟩

private theorem five_fourteen_small_growing_impossible
    (v c : Nat) (hv : v ≤ 1) (s : List Nat)
    (h : OverflowTail [14,2+5*v,c] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hport1,hlow1⟩ :=
    five_fourteen_growing_first a1 z1 u1 ha1 hz1 hu1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hbound := growing_output_bounds 9 1 (2+5*v) a2 z2
    (by decide) hz2 hy2 hv2
  omega

private theorem five_fourteen_two_eighteen_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [5,14,2,18] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz0one : z0 = 1 := by omega
  rw [hlow0,hz0one] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hz1zero : z1 = 0 := by omega
  rw [hlow1,hz1zero] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 2 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have hz2one : z2 = 1 := by omega
  rw [hlow2,hz2one] at tail2
  obtain ⟨a3,z3,_s4,_hs3,ha3,hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  have hsum := Nat.mod_add_div a3 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
  omega

/-- A nongrowing source of this actual-family prefix forces the binary restriction. -/
theorem five_fourteen_small_nongrowing_source
    (r v w : Nat) (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (s : List Nat)
    (h : NoOverflow [5,14,2+5*v,12+r+5*w-10*v] s 0 0) :
    r+w ≤ 1+v ∧
      s = [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] := by
  have hbound : r+w ≤ 1+v := by
    by_cases hle : r+w ≤ 1+v
    · exact hle
    · have hr1 : r = 1 := by omega
      have hv0 : v = 0 := by omega
      have hw1 : w = 1 := by omega
      have hbad : NoOverflow [5,14,2,18] s 0 0 := by
        simpa only [hr1,hv0,hw1] using h
      exact False.elim (five_fourteen_two_eighteen_nongrowing_impossible s hbad)
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have ha0two : a0 = 2 := by omega
  have hz0one : z0 = 1 := by omega
  rw [hlow0,hz0one] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have ha1seventeen : a1 = 17 := by omega
  have hz1zero : z1 = 0 := by omega
  rw [hlow1,hz1zero] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (2+5*v) a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have ha2shape : a2 = 3*v := by omega
  have hz2shape : z2 = 1-v := by omega
  rw [hlow2,hz2shape] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (12+r+5*w-10*v) a3 0 (1-v) z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have ha3shape : a3 = 10*(1-v)+(12+r+5*w-10*v)/2 := by
    simpa only [Nat.sub_zero] using heq3
  cases tail3
  refine ⟨hbound,?_⟩
  rw [hs0,hs1,hs2,hs3,ha0two,ha1seventeen,ha2shape,ha3shape]

/-- Preserve the SAME actual predecessor, now with its exact prefix and parameter bound. -/
theorem actual_five_fourteen_small_previous
    (r v w t L : Nat) (d : Nat → Nat)
    (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (ht : 1 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,14,2+5*v,12+r+5*w-10*v]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧ r+w ≤ 1+v ∧
      wordPrefix (columnSum e K) 4 =
        [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := four_forward_nongrowing 5 14 (2+5*v) (12+r+5*w-10*v)
    (by decide) (by decide)
    (five_fourteen_small_growing_impossible v (12+r+5*w-10*v) hv)
    q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  obtain ⟨hbound,hsource⟩ := five_fourteen_small_nongrowing_source r v w hr hv hw _
    (nongrowing_four q K _ ha hK ho hip)
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hbound,hsource⟩

/-- Two actual nongrowing predecessors of the third-growing branch are retained. -/
theorem actual_eleven_eight_two_nongrowing
    (r v w t L : Nat) (d : Nat → Nat)
    (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,8,6+9*v,5+2*r+9*w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,14,2+5*v,12+r+5*w-10*v] ∧
      r+w ≤ 1+v ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        wordPrefix (columnSum f H) 4 =
          [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨ho,hE⟩ := eleven_eight_four_forward_source r v w hr hv hw q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  obtain ⟨f,H,hf,hHeq,hfwidth,hfcols,hfo,hbound,hF⟩ :=
    actual_five_fourteen_small_previous r v w (t-1) K e hr hv hw
      (by omega) (by omega) he hE
  have hftime : (t-1)-1 = t-2 := by omega
  rw [hftime] at hf
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hE,hbound,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF⟩

def ZeroPortSecondNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 5 = [5,1,10,3+5*r,12+5*z-10*r] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 5 = [2,10,14,11+2*r,5+5*r+3*z] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        ((DecimalDigits.carry (columnSum g J) J = 1 ∧ J+1 = H ∧
          ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
            wordPrefix (columnSum g J) 5 =
              [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 0 ∧
              wordPrefix (columnSum h N) 4 = [5,14,2+5*v,12+r+5*w-10*v] ∧
              r+w ≤ 1+v ∧
              ∃ i P, Canonical (orbit 196 (t-5)) i P ∧ P = N ∧
                nextWidth (columnSum i P) P = N ∧
                (∀ a, a < N → nextColumns (columnSum i P) P a = columnSum h N a) ∧
                DecimalDigits.carry (columnSum i P) P = 0 ∧
                wordPrefix (columnSum i P) 4 =
                  [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2]) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))


/-- Strengthen the existing third-growing witnesses without changing either alternative. -/
theorem refine_third_growing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 5 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1)
    (history : ZeroPortRefinedTailHistory t L d r z) :
    ZeroPortSecondNongrowingHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · obtain ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho⟩ := hG
    have hJ : 5 ≤ J := by omega
    have hYfour := first_four_of_five (columnSum g J)
      11 8 (6+9*v) (5+2*r+9*w) (3*r+3*z+9*k) hGprefix
    let qh := columnSum h N
    have hha : Admissible N qh := canonical_admissible _ _ _ hh
    have hip := (image_four qh N J g (by omega) hhcols).trans hYfour
    obtain ⟨_hho,hHprefix⟩ := eleven_eight_four_forward_source r v w
      hr (by omega) (by omega) qh N hha (by omega) hip
    obtain ⟨i,P,hi,hPeq,hiwidth,hicols,hio,hbound,hI⟩ :=
      actual_five_fourteen_small_previous r v w (t-4) N h
        hr (by omega) (by omega) (by omega) (by omega) hh hHprefix
    have hitime : (t-4)-1 = t-5 := by omega
    rw [hitime] at hi
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI⟩
  · exact Or.inr hN

/-- The generic zero-port source keeps the previous threshold and every actual witness. -/
theorem actual_zero_ports_second_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 5 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ZeroPortSecondNongrowingHistory t L d r z := by
  exact refine_third_growing_history t L d r z ht hL hr
    (actual_zero_ports_refined_predecessors t L d r z ht hL hr hz hd hp)

/-- Preserve the original first-growing alternative and refine the SAME third-growing arm. -/
theorem actual_nine_thirteen_bzero_second_nongrowing_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 9 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧
        GrowingSources 0 (wordPrefix (columnSum e K) 5)) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 5 = [4,16,13,14,14] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 5 = [2,8,6,17,6] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,3,8,13] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N+1 = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 1 ∧
              (∃ r z, r ≤ 1 ∧ z ≤ 1 ∧
                wordPrefix (columnSum h N) 5 = [10,3,0,8+9*r,5+9*z] ∧
                ZeroPortSecondNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_refined_tail_history t L d ht hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_history (t-4) N h r z
      (by omega) (by omega) hr htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms eleven_eight_four_forward_source
#print axioms five_fourteen_small_nongrowing_source
#print axioms actual_five_fourteen_small_previous
#print axioms actual_eleven_eight_two_nongrowing
#print axioms refine_third_growing_history
#print axioms actual_zero_ports_second_nongrowing_history
#print axioms actual_nine_thirteen_bzero_second_nongrowing_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
