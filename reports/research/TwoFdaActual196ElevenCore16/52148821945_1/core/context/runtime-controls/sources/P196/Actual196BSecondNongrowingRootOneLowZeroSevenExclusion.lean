import P196.Actual196BSecondNongrowingRootOneLowFourthRowShape

/-!
Exclude the low-zero seven-column prefix on a genuine actual row.
The same four canonical predecessors and every forward column are retained.
Only scalar carry identities are used; no inverse query is evaluated.
Independent source review and strict compilation are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowZeroSevenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowFourthRowShape

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_seven (q : Nat → Nat) :
    wordPrefix q 7 = [q 0,q 1,q 2,q 3,q 4,q 5,q 6] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The supplied nongrowing source retains all seven forced coefficients. -/
theorem low_zero_first_source (s : List Nat)
    (h : NoOverflow [9,14,10,2,4,2,8] s 0 0) :
    s = [4,17,4,11,1,11,3] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0',hport0',hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 17 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 10 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 4 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 2 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 11 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,hport4,hlow4⟩ := nongrowing_inverse_unique 4 a4 1 0 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 1 := by simpa using heq4
  have hport4' : z4 = 1 := by simpa using hport4
  rw [hlow4,hport4'] at tail4
  obtain ⟨a5,z5,s6,hs5,ha5,hz5,hy5,hv5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨heq5,hport5,hlow5⟩ := nongrowing_inverse_unique 2 a5 0 1 z5
    (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 hv5
  have heq5' : a5 = 11 := by simpa using heq5
  have hport5' : z5 = 0 := by simpa using hport5
  rw [hlow5,hport5'] at tail5
  obtain ⟨a6,z6,s7,hs6,ha6,hz6,hy6,hv6,tail6⟩ := nongrowing_uncons tail5
  obtain ⟨heq6,_hport6,_hlow6⟩ := nongrowing_inverse_unique 8 a6 1 0 z6
    (by decide) (by decide) (by decide) ha6 (by decide) hz6 hy6 hv6
  have heq6' : a6 = 3 := by simpa using heq6
  cases tail6
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,heq0',heq1',heq2',heq3',heq4',heq5',heq6']

/-- The supplied nongrowing source retains all seven forced coefficients. -/
theorem low_zero_second_source (s : List Nat)
    (h : NoOverflow [4,17,4,11,1,11,3] s 0 0) :
    s = [2,8,12,5,0,15,11] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 17 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 8 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 12 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 11 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 5 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,hport4,hlow4⟩ := nongrowing_inverse_unique 1 a4 0 0 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 0 := by simpa using heq4
  have hport4' : z4 = 1 := by simpa using hport4
  rw [hlow4,hport4'] at tail4
  obtain ⟨a5,z5,s6,hs5,ha5,hz5,hy5,hv5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨heq5,hport5,hlow5⟩ := nongrowing_inverse_unique 11 a5 0 1 z5
    (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 hv5
  have heq5' : a5 = 15 := by simpa using heq5
  have hport5' : z5 = 1 := by simpa using hport5
  rw [hlow5,hport5'] at tail5
  obtain ⟨a6,z6,s7,hs6,ha6,hz6,hy6,hv6,tail6⟩ := nongrowing_uncons tail5
  obtain ⟨heq6,_hport6,_hlow6⟩ := nongrowing_inverse_unique 3 a6 1 1 z6
    (by decide) (by decide) (by decide) ha6 (by decide) hz6 hy6 hv6
  have heq6' : a6 = 11 := by simpa using heq6
  cases tail6
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,heq0',heq1',heq2',heq3',heq4',heq5',heq6']

/-- The supplied nongrowing source retains all seven forced coefficients. -/
theorem low_zero_third_source (s : List Nat)
    (h : NoOverflow [2,8,12,5,0,15,11] s 0 0) :
    s = [1,4,6,2,10,7,5] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 4 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 6 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 5 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 2 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,s5,hs4,_ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have heq4' : a4 = 10 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  have hport4' : z4 = 0 := by
    rw [heq4'] at hv4
    simp only [SevenColumn.lowDigit] at hv4
    omega
  have hlow4 : SevenColumn.carry a4 0 = 1 := by
    rw [heq4']
    decide
  rw [hlow4,hport4'] at tail4
  obtain ⟨a5,z5,s6,hs5,ha5,hz5,hy5,hv5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨heq5,hport5,hlow5⟩ := nongrowing_inverse_unique 15 a5 1 0 z5
    (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 hv5
  have heq5' : a5 = 7 := by simpa using heq5
  have hport5' : z5 = 0 := by simpa using hport5
  rw [hlow5,hport5'] at tail5
  obtain ⟨a6,z6,s7,hs6,ha6,hz6,hy6,hv6,tail6⟩ := nongrowing_uncons tail5
  obtain ⟨heq6,_hport6,_hlow6⟩ := nongrowing_inverse_unique 11 a6 0 0 z6
    (by decide) (by decide) (by decide) ha6 (by decide) hz6 hy6 hv6
  have heq6' : a6 = 5 := by simpa using heq6
  cases tail6
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,heq0',heq1',heq2',heq3',heq4',heq5',heq6']

/-- The two final coefficients conflict with the retained reverse carry. -/
theorem zero_seven_five_tail_impossible (s : List Nat) (y : Nat)
    (h : OverflowTail [7,5] s 0 0 y) : False := by
  obtain ⟨a5,z5,s5,_hs5,ha5,hz5,_hy5,hv5,tail5⟩ := overflow_uncons h
  obtain ⟨r5,hr5,hrev5⟩ := tail5.outer_carry
  have hzero : SevenColumn.carry (0+9*0) z5 = 0 := by
    simp only [SevenColumn.carry]
    omega
  obtain ⟨heq5,hlow5⟩ := growing_source_balance 0 7 0 a5 z5 r5
    (by decide) (by decide) (by decide) ha5 hz5 hr5 hzero hv5 hrev5
  rw [hlow5,heq5] at tail5
  obtain ⟨a6,z6,s6,_hs6,_ha6,hz6,hy6,hv6,_tail6⟩ := overflow_uncons tail5
  have hbound := growing_output_bounds 7 z5 5 a6 z6 hz5 hz6 hy6 hv6
  omega

/-- The supplied growing source cannot emit this seven-column prefix. -/
theorem low_zero_seven_forward_impossible (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 7 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 7 = [1,4,6,2,10,7,5]) : False := by
  have hp5 := congrArg (fun w : List Nat =>
    [w.headD 0,w.tail.headD 0,w.tail.tail.headD 0,
      w.tail.tail.tail.headD 0,w.tail.tail.tail.tail.headD 0]) hp
  change wordPrefix (nextColumns q K) 5 = [1,4,6,2,10+0] at hp5
  obtain ⟨c,hc,hsource⟩ :=
    low_return_forward_source_shape q K 0 ha (by omega) (by decide) ho hp5
  have h0 := congrArg (fun w : List Nat => w.headD 0) hsource
  have h1 := congrArg (fun w : List Nat => w.tail.headD 0) hsource
  have h2 := congrArg (fun w : List Nat => w.tail.tail.headD 0) hsource
  have h3 := congrArg (fun w : List Nat => w.tail.tail.tail.headD 0) hsource
  have h4 := congrArg (fun w : List Nat => w.tail.tail.tail.tail.headD 0) hsource
  change q 0 = 10 at h0
  change q 1 = 3+9*c at h1
  change q 2 = 12 at h2
  change q 3 = 9 at h3
  change q 4 = 0 at h4
  have hcarry5 : DecimalDigits.carry q 5 = 0 := by
    have hbit : c = 0 ∨ c = 1 := by omega
    rcases hbit with rfl | rfl <;>
      simp only [DecimalDigits.carry,h0,h1,h2,h3,h4] <;> decide
  have hrest := congrArg (fun w : List Nat => w.tail.tail.tail.tail.tail) hp
  change segment (nextColumns q K) 5 2 = [7,5] at hrest
  have htail := actual_overflowTail q K 5 2 ha (by decide) (by omega) ho
  change OverflowTail (segment (nextColumns q K) 5 2) (segment q 5 2)
    (q 4) (DecimalDigits.carry q 5) (DecimalDigits.carry q (K-5+1)) at htail
  rw [hrest,h4,hcarry5] at htail
  exact zero_seven_five_tail_impossible _ _ htail

/-- A genuine actual row excludes the low000 prefix, with arbitrary later coefficients. -/
theorem actual_low_zero_seven_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = [9,14,10,2,4,2,8]) : False := by
  have hp5 := congrArg (fun w : List Nat =>
    [w.headD 0,w.tail.headD 0,w.tail.tail.headD 0,
      w.tail.tail.tail.headD 0,w.tail.tail.tail.tail.headD 0]) hp
  change wordPrefix (columnSum d L) 5 = [9,14,10,2,4+9*0] at hp5
  obtain ⟨e,K,he,hew,hecols,heo,f,J,hf,hfw,hfcols,hfo,_hf5,
      g,H,hg,hgw,hgcols,hgo,_hg5,h,N,hh,hhw,hhcols,hho⟩ :=
    actual_low_family_four_step_modes t L 0 d ht (by omega) (by decide) hd hp5
  have hKeq : K = L := by simpa [nextWidth,heo] using hew
  have hJeq : J = K := by simpa [nextWidth,hfo] using hfw
  have hHeq : H = J := by simpa [nextWidth,hgo] using hgw
  have hNeq : N+1 = H := by simpa [nextWidth,hho] using hhw
  have hea := canonical_admissible _ _ _ he
  have hfa := canonical_admissible _ _ _ hf
  have hga := canonical_admissible _ _ _ hg
  have hha := canonical_admissible _ _ _ hh
  have heimage : wordPrefix (nextColumns (columnSum e K) K) 7 =
      wordPrefix (columnSum d L) 7 := by
    rw [prefix_seven,prefix_seven,hecols 0 (by omega),hecols 1 (by omega),
      hecols 2 (by omega),hecols 3 (by omega),hecols 4 (by omega),
      hecols 5 (by omega),hecols 6 (by omega)]
  have heno := actual_noOverflow (columnSum e K) K 0 7 hea (by omega) heo
  simp only [Nat.sub_zero,DecimalDigits.carry,heo] at heno
  change NoOverflow (wordPrefix (nextColumns (columnSum e K) K) 7)
    (wordPrefix (columnSum e K) 7) 0 0 at heno
  rw [heimage,hp] at heno
  have hep := low_zero_first_source _ heno
  have hfimage : wordPrefix (nextColumns (columnSum f J) J) 7 =
      wordPrefix (columnSum e K) 7 := by
    rw [prefix_seven,prefix_seven,hfcols 0 (by omega),hfcols 1 (by omega),
      hfcols 2 (by omega),hfcols 3 (by omega),hfcols 4 (by omega),
      hfcols 5 (by omega),hfcols 6 (by omega)]
  have hfno := actual_noOverflow (columnSum f J) J 0 7 hfa (by omega) hfo
  simp only [Nat.sub_zero,DecimalDigits.carry,hfo] at hfno
  change NoOverflow (wordPrefix (nextColumns (columnSum f J) J) 7)
    (wordPrefix (columnSum f J) 7) 0 0 at hfno
  rw [hfimage,hep] at hfno
  have hfp := low_zero_second_source _ hfno
  have hgimage : wordPrefix (nextColumns (columnSum g H) H) 7 =
      wordPrefix (columnSum f J) 7 := by
    rw [prefix_seven,prefix_seven,hgcols 0 (by omega),hgcols 1 (by omega),
      hgcols 2 (by omega),hgcols 3 (by omega),hgcols 4 (by omega),
      hgcols 5 (by omega),hgcols 6 (by omega)]
  have hgno := actual_noOverflow (columnSum g H) H 0 7 hga (by omega) hgo
  simp only [Nat.sub_zero,DecimalDigits.carry,hgo] at hgno
  change NoOverflow (wordPrefix (nextColumns (columnSum g H) H) 7)
    (wordPrefix (columnSum g H) 7) 0 0 at hgno
  rw [hgimage,hfp] at hgno
  have hgp := low_zero_third_source _ hgno
  have hhimage : wordPrefix (nextColumns (columnSum h N) N) 7 =
      wordPrefix (columnSum g H) 7 := by
    rw [prefix_seven,prefix_seven,hhcols 0 (by omega),hhcols 1 (by omega),
      hhcols 2 (by omega),hhcols 3 (by omega),hhcols 4 (by omega),
      hhcols 5 (by omega),hhcols 6 (by omega)]
  exact low_zero_seven_forward_impossible (columnSum h N) N hha (by omega) hho
    (hhimage.trans hgp)

#print axioms low_zero_first_source
#print axioms low_zero_second_source
#print axioms low_zero_third_source
#print axioms zero_seven_five_tail_impossible
#print axioms low_zero_seven_forward_impossible
#print axioms actual_low_zero_seven_impossible

end Actual196BSecondNongrowingRootOneLowZeroSevenExclusion
