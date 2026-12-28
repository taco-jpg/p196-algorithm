import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort

/-!
A further actual-history obstruction after both inner ports become zero.
The generic local obstruction covers every terminal coefficient 0 < x <= 10.
No claim of strict compilation or resolution of decimal196 is made here.
Private constructor and ancestry adapters are exact copies from FirstPort source8e668f81.
The four-column prefix/image adapters are exact copies from ThirdGrowingNongrowing source7b2824ca,
also retained verbatim in the direct SecondPort source19fc500d.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort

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

private theorem nongrowing_prefix
    (q : Nat → Nat) (K n : Nat) (p : List Nat)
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

/-- Convert a local growing contradiction into a restriction on the same supplied row. -/
private theorem short_forward_nongrowing
    (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 p.length)
      (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun s : List Nat => s.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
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
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 p.length = p at hrest
    rw [hrest,hzero,hlow] at htail
    exact False.elim (hdead _ htail)






/-- The two fixed balances force a base-eight predecessor before the fourth output. -/
theorem three_ten_fifteen_small_growing_impossible
    (u : Nat) (hu : u ≤ 6) (s : List Nat)
    (h : OverflowTail [10,15,u] s 12 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  have hout1 : 3+7 = lowDigit a1 1 + lowDigit (3+9*1) z1 := hv1
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 3 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hout1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hreverse2⟩ := tail2.outer_carry
  have hout2 : 7+8 = lowDigit a2 z1 + lowDigit (7+9*z1) z2 := hv2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 8 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hout2 hreverse2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hbound := growing_output_bounds 8 z2 u a3 z3 hz2 hz3 hy3 hv3
  omega

private theorem seven_one_growing_impossible
    (b u : Nat) (s : List Nat)
    (h : OverflowTail [1,b,u] s 16 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 7 1 1 a z (by decide) hz hy hv
  omega

private theorem three_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,10] s 0 0) :
    s = [1,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 10 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 15 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,heq0',heq1']

/-- The fourth scalar equations retain the emitted-nine case without a uniqueness assumption. -/
theorem fourteen_three_three_small_nongrowing_source
    (x : Nat) (hx : 0 < x) (hx10 : x ≤ 10) (s : List Nat)
    (h : NoOverflow [14,3,3,x] s 0 0) :
    ∃ A, 10 ≤ A ∧ A ≤ 14 ∧ s = [7,1,11,A] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 1 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 11 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hA : 10 ≤ a3 ∧ a3 ≤ 14 := by
    have hmod1 := Nat.mod_add_div (a3+1) 10
    have hmodz := Nat.mod_add_div (a3+z3) 10
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  refine ⟨a3,hA.1,hA.2,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2']

/-- The same next nongrowing row has a fourth coefficient at most six. -/
theorem seven_one_eleven_small_nongrowing_source
    (A : Nat) (hA10 : 10 ≤ A) (hA14 : A ≤ 14) (s : List Nat)
    (h : NoOverflow [7,1,11,A] s 0 0) :
    ∃ Y, 4 ≤ Y ∧ Y ≤ 6 ∧ s = [3,10,15,Y] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 10 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 15 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hY : 4 ≤ a3 ∧ a3 ≤ 6 := by
    have hmod1 := Nat.mod_add_div (a3+1) 10
    have hmodz := Nat.mod_add_div (a3+z3) 10
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  refine ⟨a3,hY.1,hY.2,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2']

/-- Both incoming modes contradict the same actual ancestry. -/
theorem actual_three_ten_fifteen_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hu : u ≤ 6)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,10,15,u]) : False := by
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
  have ho := short_forward_nongrowing 3 [10,15,u] (by decide) (by decide)
    (three_ten_fifteen_small_growing_impossible u hu) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hip2 := congrArg (List.take 2) hip
  change wordPrefix (nextColumns q K) 2 = [3,10] at hip2
  have hno := nongrowing_prefix q K 2 [3,10] ha (by omega) ho hip2
  have hsource := three_ten_nongrowing_source _ hno
  have hzero := congrArg (fun s : List Nat => s.headD 0) hsource
  have hone := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change columnSum e K 0 = 1 at hzero
  change columnSum e K 1 = 15 at hone
  exact actual_one_fifteen_impossible (t-1) K e (by omega) (by omega) he hzero hone

/-- A [7,1,11,A] row with10≤A≤14 cannot occur after three actual steps. -/
theorem actual_seven_one_eleven_small_impossible
    (t L A : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hA10 : 10 ≤ A) (hA14 : A ≤ 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,1,11,A]) : False := by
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
  have ho := short_forward_nongrowing 7 [1,11,A] (by decide) (by decide)
    (seven_one_growing_impossible 11 A) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [7,1,11,A] ha hK ho hip
  obtain ⟨Y,_hY4,hY6,hsource⟩ := seven_one_eleven_small_nongrowing_source A hA10 hA14 _ hno
  exact actual_three_ten_fifteen_small_impossible (t-1) K Y e
    (by omega) (by omega) hY6 he hsource

/-- The entire positive terminal interval up to ten is excluded on the actual row. -/
theorem actual_fourteen_three_three_small_terminal_impossible
    (t L x : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hx : 0 < x) (hx10 : x ≤ 10)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,x]) : False := by
  have hzero := congrArg (fun s : List Nat => s.headD 0) hp
  have hthree := congrArg (fun s : List Nat => s.getD 3 0) hp
  change columnSum d L 0 = 14 at hzero
  change columnSum d L 3 = x at hthree
  have hLfive : 5 ≤ L := by
    have hAd : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
    have hne : L ≠ 4 := by
      intro hfour
      have hsym := hAd.2.2.2.1 0 (by omega)
      have hsym' : columnSum d L 0 = columnSum d L 3 := by
        simpa only [hfour] using hsym
      rw [hzero,hthree] at hsym'
      omega
    omega
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [14,3,3,x] ha (by omega) ho hip
  obtain ⟨A,hA10,hA14,hsource⟩ :=
    fourteen_three_three_small_nongrowing_source x hx hx10 _ hno
  exact actual_seven_one_eleven_small_impossible (t-1) K A e
    (by omega) (by omega) hA10 hA14 he hsource

/-- The supplied fourth-column relation leaves only its large c-one arm. -/
theorem actual_terminal_port_restriction
    (v w c x z r t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,x])
    (hterminal : BranchGrowingFourth v w c 0 x z r) :
    c = 1 ∧ v = 0 ∧ z = 1 ∧ x = 12+w := by
  obtain ⟨hz,_hr,_hreverse,hchoice⟩ := hterminal
  rcases hchoice with hzero | hone
  · obtain ⟨_hc,hx,_hq,_hz,_hr⟩ := hzero
    exact False.elim (actual_fourteen_three_three_small_terminal_impossible
      t L x d ht hL (by omega) (by omega) hd hp)
  · obtain ⟨hc,hv,hx,_hcarry⟩ := hone
    have hz1 : z = 1 := by
      by_cases hz0 : z = 0
      · exact False.elim (actual_fourteen_three_three_small_terminal_impossible
          t L x d ht hL (by omega) (by omega) hd hp)
      · omega
    exact ⟨hc,hv,hz1,by omega⟩

/-- The terminal refinement keeps the supplied fourth carry relation and its final port. -/
def TerminalPortBranchGrowingSources (w : Nat) (s : List Nat) : Prop :=
  ∃ r, s = [14,3,3,12+w] ∧ BranchGrowingFourth 0 w 1 0 (12+w) 1 r

/-- Refine the same actual row from the two-zero-port source predicate. -/
theorem actual_both_ports_terminal_sources
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    c = 1 ∧ v = 0 ∧
      TerminalPortBranchGrowingSources w (wordPrefix (columnSum d L) 4) := by
  obtain ⟨x,z,r,_hx,hp,hterminal⟩ := hs
  obtain ⟨hc,hv,hz,hx⟩ :=
    actual_terminal_port_restriction v w c x z r t L d hw ht hL hd hp hterminal
  refine ⟨hc,hv,r,?_,?_⟩
  · simpa only [hx] using hp
  · simpa only [hc,hv,hz,hx] using hterminal

#print axioms three_ten_fifteen_small_growing_impossible
#print axioms fourteen_three_three_small_nongrowing_source
#print axioms seven_one_eleven_small_nongrowing_source
#print axioms actual_three_ten_fifteen_small_impossible
#print axioms actual_seven_one_eleven_small_impossible
#print axioms actual_fourteen_three_three_small_terminal_impossible
#print axioms actual_terminal_port_restriction
#print axioms actual_both_ports_terminal_sources

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort
