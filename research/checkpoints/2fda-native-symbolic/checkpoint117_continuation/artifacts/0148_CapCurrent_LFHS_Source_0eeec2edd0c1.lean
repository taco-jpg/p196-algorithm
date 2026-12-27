import P196.Actual196BSecondNongrowingRootOneLowFifthZeroMiddleSuffix
import P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch
import P196.Actual196BSecondNongrowingRootOneLowSuffixSevenTwelve

/-!
Attach the fifth coefficient to the c3=1 branch on the SAME actual rows.
The high suffix is transported through exact nongrowing/growing/nongrowing
predecessors and then excluded by LowSuffixSevenTwelve. Combined with the
zero-middle suffix theorem, the initial [5,1,16,4,0] family has c2=1,c3=0;
its fourth port remains free. All dependency candidates remain strict-pending.
No inverse query, finite census or unconstrained suffix assumption is used.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthHighPortSuffix

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowFifthZeroMiddleSuffix
open Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch
open Actual196BSecondNongrowingRootOneLowSuffixSevenTwelve

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- These private utilities are exact attributed copies from the separate
   ZeroMiddleSuffix candidate. No imported private declaration is called. -/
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

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem first_four_of_five
    (q : Nat → Nat) (a b c d e : Nat)
    (hp : wordPrefix q 5 = [a,b,c,d,e]) :
    wordPrefix q 4 = [a,b,c,d] := by
  have h := congrArg (fun w : List Nat => w.take 4) hp
  change [q 0,q 1,q 2,q 3] = [a,b,c,d] at h
  rw [prefix_four]
  exact h

private theorem prefix_five_of_four
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    wordPrefix q 5 = [a,b,c,d,q 4] := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  rw [prefix_five,h0,h1,h2,h3]

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem nongrowing_five
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 5 = p) :
    NoOverflow p (wordPrefix q 5) 0 0 := by
  have h := actual_noOverflow q K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0 at h
  rw [hp] at h
  exact h


/-- Preserve the fifth coefficient in the SAME nongrowing source. -/
theorem eleven_eight_eighteen_eleven_nongrowing_source
    (c : Nat) (hc : c ≤ 1) (s : List Nat)
    (h : NoOverflow [11,8,18,11,7+9*c] s 0 0) :
    s = [5,14,8,15,13+4*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 14 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hstep2 : a2 = 8 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  obtain ⟨heq2,hport2⟩ := hstep2
  have hlow2 : SevenColumn.carry a2 1 = 0 := by rw [heq2]; decide
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 11 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 15 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique (7+9*c) a4 1 1 z4
    (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 13+4*c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;> simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2,heq3',heq4']

theorem actual_eleven_eight_eighteen_eleven_five_previous
    (t L c : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [11,8,18,11,7+9*c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [5,14,8,15,13+4*c] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 11 at hhead
  have hfirst : nextColumns q K 0 = 11 := (hcols 0 (by omega)).trans hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [11,8,18,11,7+9*c] ha
    (by omega) ho ((image_five q K L d hL hcols).trans hp)
  have hprefix := eleven_eight_eighteen_eleven_nongrowing_source c hc _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hprefix⟩

private theorem carry_five_bit (r : Nat) (hr : r < 2) :
    SevenColumn.carry 5 r = 0 := by
  simp only [SevenColumn.carry]
  omega

/-- The fifth output forces the supplied bit to zero and fixes the next
source coefficient, retaining the terminal reverse carry. -/
theorem five_fourteen_eight_fifteen_growing_suffix
    (q : Nat → Nat) (K c : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hq : wordPrefix q 4 = [14,18,9,5])
    (hout4 : nextColumns q K 4 = 13+4*c) :
    c = 0 ∧ ∃ c5, c5 ≤ 1 ∧
      wordPrefix q 5 = [14,18,9,5,8+9*c5] := by
  have hq3 := congrArg (fun w : List Nat => w.getD 3 0) hq
  change q 3 = 5 at hq3
  have hcarry3 := DecimalDigits.carry_bounded q K ha.2.2.1 3 (by omega)
  have hlow : DecimalDigits.carry q 4 = 0 := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = 0
    rw [hq3]
    exact carry_five_bit (DecimalDigits.carry q 3) (by omega)
  have htail := actual_overflowTail q K 4 1 ha (by decide) (by omega) ho
  change OverflowTail [nextColumns q K 4] [q 4] (q 3)
    (DecimalDigits.carry q 4) (DecimalDigits.carry q (K-4+1)) at htail
  rw [hout4,hq3,hlow] at htail
  obtain ⟨a,z,_s,hs,ha4,hz,hy,hv,tail⟩ := overflow_uncons htail
  have hhigh : DecimalDigits.carry q (K-4+1) = 0 :=
    hy.symm.trans (carry_five_bit z hz)
  rw [hhigh] at hy
  have hb := growing_output_bounds 5 0 (13+4*c) a z
    (by decide) hz hy hv
  have hc0 : c = 0 := by omega
  have hv13 : 5+8 = lowDigit a 0 + lowDigit 5 z := by
    simpa only [hc0,Nat.mul_zero,Nat.add_zero] using hv
  obtain ⟨r,hr,hreverse⟩ := tail.outer_carry
  obtain ⟨heq,_hlow4⟩ := growing_source_balance 5 8 0 a z r
    (by decide) (by decide) (by decide) ha4 hz hr hy hv13 hreverse
  have hq4 : q 4 = a := by
    have hhead := congrArg (fun w : List Nat => w.headD 0) hs
    exact hhead
  refine ⟨hc0,z,by omega,?_⟩
  rw [prefix_five_of_four q 14 18 9 5 hq,hq4,heq]


/-- Exact fifth-column nongrowing transport into the shared high-suffix obstruction. -/
theorem fourteen_eighteen_nine_five_suffix_nongrowing_source
    (c : Nat) (hc : c ≤ 1) (s : List Nat)
    (h : NoOverflow [14,18,9,5,8+9*c] s 0 0) :
    s = [7,9,4,12,13+5*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hstep1 : a1 = 9 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    constructor <;> omega
  obtain ⟨heq1,hport1⟩ := hstep1
  have hlow1 : SevenColumn.carry a1 0 = 0 := by rw [heq1]; decide
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hstep2 : a2 = 4 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  obtain ⟨heq2,hport2⟩ := hstep2
  have hlow2 : SevenColumn.carry a2 0 = 0 := by rw [heq2]; decide
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 5 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 12 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique (8+9*c) a4 1 1 z4
    (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 13+5*c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;> simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1,heq2,heq3',heq4']

/-- The c3=1 actual branch reaches the shared high-suffix obstruction
through the SAME three genuine predecessor rows. -/
theorem actual_eleven_eight_eighteen_eleven_high_suffix_impossible
    (t L c : Nat) (d : Nat → Nat)
    (ht : 13 ≤ t) (hL : 6 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [11,8,18,11,7+9*c]) : False := by
  obtain ⟨e,K,he,hKeq,_hwidth,_hcols,_heo,heprefix5⟩ :=
    actual_eleven_eight_eighteen_eleven_five_previous
      t L c d (by omega) (by omega) hc hd hp
  have heprefix4 := first_four_of_five (columnSum e K) 5 14 8 15 (13+4*c) heprefix5
  obtain ⟨f,H,hf0,hfwidth,hfcols,hfo⟩ :=
    actual_five_fourteen_eight_growing_predecessor
      1 (t-1) K e (by decide) (by omega) (by omega) he heprefix4
  have hftime : (t-1)-1 = t-2 := by omega
  have hf : Canonical (orbit 196 (t-2)) f H := by simpa only [hftime] using hf0
  have hHeq : H+1 = K := by simpa [nextWidth,hfo] using hfwidth
  have himage4 := (image_four (columnSum f H) H K e (by omega) hfcols).trans heprefix4
  have hfshape := five_fourteen_eight_forward_shape 1 (by decide)
    (columnSum f H) H (canonical_admissible _ _ _ hf)
    (by omega) hfo himage4
  change wordPrefix (columnSum f H) 4 = [14,18,9,5] at hfshape
  have he4 := congrArg (fun w : List Nat => w.getD 4 0) heprefix5
  change columnSum e K 4 = 13+4*c at he4
  have hf4 : nextColumns (columnSum f H) H 4 = 13+4*c :=
    (hfcols 4 (by omega)).trans he4
  obtain ⟨_hc0,c5,hc5,hfprefix5⟩ := five_fourteen_eight_fifteen_growing_suffix
    (columnSum f H) H c (canonical_admissible _ _ _ hf)
    (by omega) hfo hfshape hf4
  obtain ⟨h,N,hh0,hNeq,_hhwidth,hhcols,hho,_hhprefix4⟩ :=
    actual_fourteen_eighteen_nine_low_previous 1 (t-2) H f
      (by decide) (by omega) (by omega) hf hfshape
  have hhtime : (t-2)-1 = t-3 := by omega
  have hh : Canonical (orbit 196 (t-3)) h N := by simpa only [hhtime] using hh0
  have hno := nongrowing_five (columnSum h N) N [14,18,9,5,8+9*c5]
    (canonical_admissible _ _ _ hh) (by omega) hho
    ((image_five (columnSum h N) N H f (by omega) hhcols).trans hfprefix5)
  have hhprefix5 := fourteen_eighteen_nine_five_suffix_nongrowing_source c5 hc5 _ hno
  exact actual_seven_nine_four_twelve_high_suffix_impossible
    (t-3) N c5 h (by omega) (by omega) hc5 hh hhprefix5

/-- On the original five-column family, c2=1 and c3=0 on the SAME g.
The fourth port and the SAME nongrowing h remain explicit. -/
theorem actual_five_one_sixteen_four_zero_two_ports_fixed
    (t L : Nat) (d : Nat → Nat)
    (ht : 15 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,1,16,4,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [2,10,17,11,9] ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧
        H+1 = K ∧ nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum g H) H = 1 ∧
        (∃ c4, c4 ≤ 1 ∧
          wordPrefix (columnSum g H) 5 = [11,8,18,2,7+9*c4]) ∧
        ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
          N = H ∧ nextWidth (columnSum h N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h N) N = 0 := by
  obtain ⟨e,K,he,hKeq,hwidth,hcols,heo,heprefix,
    g,H,hg,hHeq,hgwidth,hgcols,hgo,hgshape,hthird⟩ :=
    actual_five_one_sixteen_four_zero_middle_one t L d (by omega) (by omega) hd hp
  obtain ⟨c3,c4,hc3,hc4,hgprefix⟩ := hgshape
  have hc3zero : c3 = 0 := by
    by_cases hz : c3 = 0
    · exact hz
    · have hc3one : c3 = 1 := by omega
      have hbad : wordPrefix (columnSum g H) 5 = [11,8,18,11,7+9*c4] := by
        simpa only [hc3one,Nat.mul_one] using hgprefix
      exact False.elim (actual_eleven_eight_eighteen_eleven_high_suffix_impossible
        (t-2) H c4 g (by omega) (by omega) hc4 hg hbad)
  have hfinal : wordPrefix (columnSum g H) 5 = [11,8,18,2,7+9*c4] := by
    simpa only [hc3zero,Nat.mul_zero,Nat.add_zero] using hgprefix
  exact ⟨e,K,he,hKeq,hwidth,hcols,heo,heprefix,
    g,H,hg,hHeq,hgwidth,hgcols,hgo,⟨c4,hc4,hfinal⟩,hthird⟩

#print axioms five_fourteen_eight_fifteen_growing_suffix
#print axioms actual_eleven_eight_eighteen_eleven_high_suffix_impossible
#print axioms actual_five_one_sixteen_four_zero_two_ports_fixed

end Actual196BSecondNongrowingRootOneLowFifthHighPortSuffix
