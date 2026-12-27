import P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
import P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort

/-!
The fifth coefficient of the actual prefix [5,1,16,4,0] rules out the
zero-middle alternative of its SAME growing predecessor. The proof keeps
the canonical times, exact widths, full forward columns and terminal
reverse carry. Four-column branches remain valid when the fifth
coefficient is not supplied. No inverse query or finite census is used.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthZeroMiddleSuffix

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthContinuation
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
open Actual196BSecondNongrowingRootOneLowFifthFirstPort

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- The following four private utilities are attributed exact copies from
   the reviewed DoubleZeroExclusion source. No imported private name is
   referenced. -/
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


/-- The exact zero fifth coefficient fixes the SAME nongrowing source. -/
theorem five_one_sixteen_four_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,1,16,4,0] s 0 0) :
    s = [2,10,17,11,9] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 10 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 17 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 4 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 11 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,_z4,_s5,hs4,ha4,_hz4,_hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hzero : lowDigit a4 1 = 0 := by omega
  have heq4 : a4 = 9 := by
    simp only [SevenColumn.lowDigit] at hzero
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4]

/-- Extend the already fixed SAME four-coefficient nongrowing source. -/
theorem eleven_eight_nine_two_fifth_nongrowing_value
    (c a : Nat) (hc : c ≤ 1)
    (h : NoOverflow [11,8,9,2,7+9*c] [5,14,9,0,a] 0 0) :
    a = 13+5*c := by
  obtain ⟨_a0,z0,_s0,hs0,_ha0,hz0,_hy0,hv0,tail0⟩ := nongrowing_uncons h
  rcases List.cons.inj hs0 with ⟨rfl,rfl⟩
  have hz0' : z0 = 1 := by
    simp only [SevenColumn.lowDigit] at hv0
    omega
  rw [hz0'] at tail0
  change NoOverflow [8,9,2,7+9*c] [14,9,0,a] 0 1 at tail0
  obtain ⟨_a1,z1,_s1,hs1,_ha1,hz1,_hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases List.cons.inj hs1 with ⟨rfl,rfl⟩
  have hz1' : z1 = 0 := by
    simp only [SevenColumn.lowDigit] at hv1
    omega
  rw [hz1'] at tail1
  change NoOverflow [9,2,7+9*c] [9,0,a] 1 0 at tail1
  obtain ⟨_a2,z2,_s2,hs2,_ha2,hz2,hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  rcases List.cons.inj hs2 with ⟨rfl,rfl⟩
  have hz2' : z2 = 0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hz2'] at tail2
  change NoOverflow [2,7+9*c] [0,a] 1 0 at tail2
  obtain ⟨_a3,z3,_s3,hs3,_ha3,hz3,_hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases List.cons.inj hs3 with ⟨rfl,rfl⟩
  have hz3' : z3 = 1 := by
    simp only [SevenColumn.lowDigit] at hv3
    omega
  rw [hz3'] at tail3
  change NoOverflow [7+9*c] [a] 0 1 at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,_tail4⟩ := nongrowing_uncons tail3
  have heada : a = a4 := (List.cons.inj hs4).1
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique (7+9*c) a4 0 1 z4
    (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 hv4
  have hfinal : a4 = 13+5*c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;> simpa using heq4
  exact heada.trans hfinal


private theorem growing_nine_one_one_output_le_nine
    (v : Nat) (s : List Nat) (h : OverflowTail [v] s 9 1 1) :
    v ≤ 9 := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hz' : z = 1 := by
    simp only [SevenColumn.carry] at hy
    omega
  rw [hz'] at hv
  change v = lowDigit a 1 + 0 at hv
  have hmod : lowDigit a 1 < 10 := by
    unfold SevenColumn.lowDigit
    exact Nat.mod_lt _ (by decide)
  omega

/-- The terminal reverse carry of the fourth source coefficient is kept. -/
theorem fourteen_eighteen_nine_nine_fifth_bound
    (v a : Nat)
    (h : OverflowTail [14,9,0,v] [18,9,9,a] 14 1 1) :
    v ≤ 9 := by
  obtain ⟨_a1,z1,_s1,hs1,_ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  rcases List.cons.inj hs1 with ⟨rfl,rfl⟩
  have hz1' : z1 = 1 := by
    simp only [SevenColumn.lowDigit] at hv1
    omega
  rw [hz1'] at tail1
  change OverflowTail [9,0,v] [9,9,a] 18 1 1 at tail1
  obtain ⟨_a2,z2,_s2,hs2,_ha2,hz2,_hy2,hv2,tail2⟩ := overflow_uncons tail1
  rcases List.cons.inj hs2 with ⟨rfl,rfl⟩
  have hz2' : z2 = 1 := by
    simp only [SevenColumn.lowDigit] at hv2
    omega
  rw [hz2'] at tail2
  change OverflowTail [0,v] [9,a] 9 1 1 at tail2
  obtain ⟨_a3,z3,_s3,hs3,_ha3,hz3,hy3,_hv3,tail3⟩ := overflow_uncons tail2
  rcases List.cons.inj hs3 with ⟨rfl,rfl⟩
  have hz3' : z3 = 1 := by
    simp only [SevenColumn.carry] at hy3
    omega
  rw [hz3'] at tail3
  change OverflowTail [v] [a] 9 1 1 at tail3
  exact growing_nine_one_one_output_le_nine v [a] tail3

/-- A SAME growing source with prefix [14,18,9,9] cannot emit a large fifth sum. -/
theorem five_fourteen_nine_zero_forward_fifth_bound
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,14,9,0])
    (hq : wordPrefix q 4 = [14,18,9,9]) :
    nextColumns q K 4 ≤ 9 := by
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change nextColumns q K 1 = 14 at h1
  change nextColumns q K 2 = 9 at h2
  change nextColumns q K 3 = 0 at h3
  have q0 := congrArg (fun w : List Nat => w.headD 0) hq
  have q1 := congrArg (fun w : List Nat => w.getD 1 0) hq
  have q2 := congrArg (fun w : List Nat => w.getD 2 0) hq
  have q3 := congrArg (fun w : List Nat => w.getD 3 0) hq
  change q 0 = 14 at q0
  change q 1 = 18 at q1
  change q 2 = 9 at q2
  change q 3 = 9 at q3
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail
    [nextColumns q K 1,nextColumns q K 2,nextColumns q K 3,nextColumns q K 4]
    [q 1,q 2,q 3,q 4] (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  rw [h1,h2,h3,q0,q1,q2,q3] at htail
  exact fourteen_eighteen_nine_nine_fifth_bound (nextColumns q K 4) (q 4) htail


/-- The fifth coefficient excludes the zero-middle actual branch.
The four-coefficient alternatives alone are not claimed impossible. -/
theorem actual_eleven_eight_nine_two_seven_plus_impossible
    (t L c : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [11,8,9,2,7+9*c]) : False := by
  have hp4 := first_four_of_five (columnSum d L) 11 8 9 2 (7+9*c) hp
  obtain ⟨e,K,he,hKeq,_hwidth,hcols,heo,heprefix,
    f,H,hf,hHeq,_hfwidth,hfcols,hfo,hfprefix,_hthird⟩ :=
    actual_eleven_eight_nine_two_three_modes t L d ht hL hd hp4
  have hefive := prefix_five_of_four (columnSum e K) 5 14 9 0 heprefix
  have hno := nongrowing_five (columnSum e K) K [11,8,9,2,7+9*c]
    (canonical_admissible _ _ _ he) (by omega) heo
    ((image_five (columnSum e K) K L d hL hcols).trans hp)
  rw [hefive] at hno
  have hevalue := eleven_eight_nine_two_fifth_nongrowing_value
    c (columnSum e K 4) hc hno
  have hH4 : 4 ≤ H := by omega
  have hH5 : 5 ≤ H := by
    by_cases hlarge : 5 ≤ H
    · exact hlarge
    · have hHeq4 : H = 4 := by omega
      have ha := canonical_admissible _ _ _ hf
      have hq0 := congrArg (fun w : List Nat => w.headD 0) hfprefix
      have hq3 := congrArg (fun w : List Nat => w.getD 3 0) hfprefix
      change columnSum f H 0 = 14 at hq0
      change columnSum f H 3 = 9 at hq3
      have hsym := ha.2.2.2.1 0 (by omega)
      have hindex : H-1-0 = 3 := by omega
      rw [hindex,hq0,hq3] at hsym
      omega
  have himage := (image_four (columnSum f H) H K e (by omega) hfcols).trans heprefix
  have hbound := five_fourteen_nine_zero_forward_fifth_bound
    (columnSum f H) H (canonical_admissible _ _ _ hf) hH5 hfo himage hfprefix
  have hlast := hfcols 4 (by omega)
  rw [hlast,hevalue] at hbound
  omega

private theorem carry_two_bit
    (c r : Nat) (hc : c ≤ 1) (hr : r < 2) :
    SevenColumn.carry (2+9*c) r = c := by
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  all_goals
    simp only [SevenColumn.carry]
    omega

/-- Extend the SAME growing source by its fourth-row carry, without choosing
or enumerating any later coefficient. -/
theorem two_ten_seventeen_eleven_fifth_extension
    (q : Nat → Nat) (K c3 : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1) (hc3 : c3 ≤ 1)
    (hq3 : q 3 = 2+9*c3)
    (hout4 : nextColumns q K 4 = 9) :
    ∃ c4, c4 ≤ 1 ∧ q 4 = 7+9*c4 := by
  have hcarry3 := DecimalDigits.carry_bounded q K ha.2.2.1 3 (by omega)
  have hlow : DecimalDigits.carry q 4 = c3 := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = c3
    rw [hq3]
    exact carry_two_bit c3 (DecimalDigits.carry q 3) hc3 (by omega)
  have htail := actual_overflowTail q K 4 1 ha (by decide) (by omega) ho
  change OverflowTail [nextColumns q K 4] [q 4] (q 3)
    (DecimalDigits.carry q 4) (DecimalDigits.carry q (K-4+1)) at htail
  rw [hout4,hq3,hlow] at htail
  obtain ⟨a,z,_s,hs,ha4,hz,hy,hv,tail⟩ := overflow_uncons htail
  have hhigh : DecimalDigits.carry q (K-4+1) = c3 :=
    hy.symm.trans (carry_two_bit c3 z hc3 hz)
  rw [hhigh] at hy
  obtain ⟨r,hr,hreverse⟩ := tail.outer_carry
  obtain ⟨heq,_hlow4⟩ := growing_source_balance 2 7 c3 a z r
    (by decide) (by decide) (by omega) ha4 hz hr hy hv hreverse
  have hq4 : q 4 = a := by
    have hhead := congrArg (fun w : List Nat => w.headD 0) hs
    exact hhead
  exact ⟨z,by omega,hq4.trans heq⟩


/-- Reusable five-column refinement of FirstPort on the SAME actual rows. -/
theorem actual_five_one_sixteen_four_zero_five_column_transport
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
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
        (∃ c2 c3 c4, c2 ≤ 1 ∧ c3 ≤ 1 ∧ c4 ≤ 1 ∧
          (c2 = 0 → c3 = 0) ∧
          wordPrefix (columnSum g H) 5 = [11,8,9+9*c2,2+9*c3,7+9*c4]) ∧
        ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
          N = H ∧ nextWidth (columnSum h N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h N) N = 0 := by
  have hp4 := first_four_of_five (columnSum d L) 5 1 16 4 0 hp
  obtain ⟨e,K,he,hwidth,hcols,heo,_heprefix,
    g,H,hg,hgwidth,hgcols,hgo,hgshape,
    h,N,hh,hhwidth,hhcols,hho⟩ :=
    actual_low_fifth_first_port_zero t L d ht hL hd hp4
  have hKeq : K = L := by simpa [nextWidth,heo] using hwidth
  have hHeq : H+1 = K := by simpa [nextWidth,hgo] using hgwidth
  have hNeq : N = H := by simpa [nextWidth,hho] using hhwidth
  have heno := nongrowing_five (columnSum e K) K [5,1,16,4,0]
    (canonical_admissible _ _ _ he) (by omega) heo
    ((image_five (columnSum e K) K L d (by omega) hcols).trans hp)
  have heprefix5 := five_one_sixteen_four_zero_nongrowing_source _ heno
  obtain ⟨c2,c3,hc2,hc3,hzero,hgprefix⟩ := hgshape
  have hq3 := congrArg (fun w : List Nat => w.getD 3 0) hgprefix
  change columnSum g H 3 = 2+9*c3 at hq3
  have he4 := congrArg (fun w : List Nat => w.getD 4 0) heprefix5
  change columnSum e K 4 = 9 at he4
  have hg4 : nextColumns (columnSum g H) H 4 = 9 :=
    (hgcols 4 (by omega)).trans he4
  obtain ⟨c4,hc4,hq4⟩ := two_ten_seventeen_eleven_fifth_extension
    (columnSum g H) H c3 (canonical_admissible _ _ _ hg)
    (by omega) hgo hc3 hq3 hg4
  have hgprefix5 : wordPrefix (columnSum g H) 5 =
      [11,8,9+9*c2,2+9*c3,7+9*c4] := by
    rw [prefix_five_of_four (columnSum g H) 11 8 (9+9*c2) (2+9*c3) hgprefix,hq4]
  exact ⟨e,K,he,hKeq,hwidth,hcols,heo,heprefix5,
    g,H,hg,hHeq,hgwidth,hgcols,hgo,⟨c2,c3,c4,hc2,hc3,hc4,hzero,hgprefix5⟩,
    h,N,hh,hNeq,hhwidth,hhcols,hho⟩

/-- The preserved fifth zero forces the middle bit to one on that SAME row. -/
theorem actual_five_one_sixteen_four_zero_middle_one
    (t L : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hL : 6 ≤ L)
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
        (∃ c3 c4, c3 ≤ 1 ∧ c4 ≤ 1 ∧
          wordPrefix (columnSum g H) 5 = [11,8,18,2+9*c3,7+9*c4]) ∧
        ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
          N = H ∧ nextWidth (columnSum h N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h N) N = 0 := by
  obtain ⟨e,K,he,hKeq,hwidth,hcols,heo,heprefix,
    g,H,hg,hHeq,hgwidth,hgcols,hgo,hgshape,hthird⟩ :=
    actual_five_one_sixteen_four_zero_five_column_transport
      t L d (by omega) hL hd hp
  obtain ⟨c2,c3,c4,hc2,hc3,hc4,hzero,hgprefix⟩ := hgshape
  have hc2one : c2 = 1 := by
    by_cases hz : c2 = 0
    · have hc3zero := hzero hz
      have hbad : wordPrefix (columnSum g H) 5 = [11,8,9,2,7+9*c4] := by
        simpa only [hz,hc3zero,Nat.mul_zero,Nat.add_zero] using hgprefix
      exact False.elim (actual_eleven_eight_nine_two_seven_plus_impossible
        (t-2) H c4 g (by omega) (by omega) hc4 hg hbad)
    · omega
  have hfinal : wordPrefix (columnSum g H) 5 = [11,8,18,2+9*c3,7+9*c4] := by
    simpa only [hc2one,Nat.mul_one] using hgprefix
  exact ⟨e,K,he,hKeq,hwidth,hcols,heo,heprefix,
    g,H,hg,hHeq,hgwidth,hgcols,hgo,⟨c3,c4,hc3,hc4,hfinal⟩,hthird⟩

#print axioms actual_eleven_eight_nine_two_seven_plus_impossible
#print axioms actual_five_one_sixteen_four_zero_five_column_transport
#print axioms actual_five_one_sixteen_four_zero_middle_one

end Actual196BSecondNongrowingRootOneLowFifthZeroMiddleSuffix
