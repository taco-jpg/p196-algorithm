import P196.Actual196SourceNineE8TwoThreeFifthCertificate
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The genuine incoming map to the SAME actual B excludes its second2/third3/
fifth17 E8 subfamily. The six guarded roots close after at most two actual
predecessor steps. Width-seven reflection is discharged for every complete
row before taking an earlier step; no extra age or width premise is added.
The two private predecessor/reflection lemmas below are exact attributed
copies from source3089b11e, with zero independent helper credit. This module
does not import or recheck that source's existing 87-row certificate.
-/
namespace Actual196SourceNineE8TwoThreeFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_seven_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      wordPrefix (columnSum e K) 7 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 7 ≤ K := by omega
  have hcols : wordPrefix (nextColumns q K) 7 = wordPrefix (columnSum d L) 7 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 7 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hw,hmap,hmem⟩

private theorem actual_seven_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p)
    (hbad : BreaksSevenReflection p) : 8 ≤ L := by
  by_cases hlarge : 8 ≤ L
  · exact hlarge
  · have hLeq : L = 7 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
    have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
    have h6 := congrArg (fun s : List Nat => s.getD 6 0) hp
    change columnSum d L 0 = p.getD 0 0 at h0
    change columnSum d L 1 = p.getD 1 0 at h1
    change columnSum d L 2 = p.getD 2 0 at h2
    change columnSum d L 4 = p.getD 4 0 at h4
    change columnSum d L 5 = p.getD 5 0 at h5
    change columnSum d L 6 = p.getD 6 0 at h6
    have hi0 : L-1-0 = 6 := by omega
    have hi1 : L-1-1 = 5 := by omega
    have hi2 : L-1-2 = 4 := by omega
    rw [hi0,h0,h6] at hs0
    rw [hi1,h1,h5] at hs1
    rw [hi2,h2,h4] at hs2
    rcases hbad with hbad0 | hbad1 | hbad2
    · exact False.elim (hbad0 hs0)
    · exact False.elim (hbad1 hs1)
    · exact False.elim (hbad2 hs2)

private theorem actual_level1_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) (hmember : p ∈ level1) :
    False := by
  obtain ⟨_e,_K,_he,_hK,_hw,_hmap,hmem⟩ := actual_seven_predecessor t L d p hL hd hp
  have hempty := e8_two_three_high_fifth_certificate.2.1 p hmember
  rw [hempty] at hmem
  simp only [List.not_mem_nil] at hmem

private theorem actual_level0_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) (hmember : p ∈ level0) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_seven_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 7 ∈ level1 :=
    e8_two_three_high_fifth_certificate.1 p hmember _ hmem
  have hbad := e8_two_three_high_fifth_certificate.2.2.2 _ hnext
  have hK8 := actual_seven_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 7) hK he rfl hbad
  exact actual_level1_impossible (t-1) K e
    (wordPrefix (columnSum e K) 7) hK8 he rfl hnext

theorem actual_eighteen_two_three_high_fifth_impossible
    (t L a v w : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (ha : a < 2) (hv : v < 2) (hw : w < 2) (hvw : v ≤ w)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 =
      [18,2,3,8+9*a,17,9*v,9+9*w]) : False := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hwCases : w = 0 ∨ w = 1 := by omega
  have hmember : [18,2,3,8+9*a,17,9*v,9+9*w] ∈ level0 := by
    by_cases hv0 : v = 0
    · subst v
      rcases haCases with rfl | rfl <;>
        rcases hwCases with rfl | rfl <;> decide +kernel
    · have hv1 : v = 1 := by omega
      have hw1 : w = 1 := by omega
      subst v
      subst w
      rcases haCases with rfl | rfl <;> decide +kernel
  have hbad := e8_two_three_high_fifth_certificate.2.2.1 _ hmember
  have hL8 := actual_seven_nonreflection_width t L d
    [18,2,3,8+9*a,17,9*v,9+9*w] hL hd hp hbad
  exact actual_level0_impossible t L d
    [18,2,3,8+9*a,17,9*v,9+9*w] hL8 hd hp hmember

/-- Same original parameters: only b is forced to zero; a and w remain. -/
theorem actual_eighteen_two_three_fifth_bit_zero
    (t L a b v w : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (ha : a < 2) (hb : b < 2) (hv : v < 2) (hw : w < 2) (hvw : v ≤ w)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 =
      [18,2,3,8+9*a,8+9*b,9*v,9+9*w]) : b = 0 := by
  by_cases hb0 : b = 0
  · exact hb0
  · have hb1 : b = 1 := by omega
    have hp1 : wordPrefix (columnSum d L) 7 =
        [18,2,3,8+9*a,17,9*v,9+9*w] := by
      simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using hp
    exact False.elim (actual_eighteen_two_three_high_fifth_impossible
      t L a v w d hL ha hv hw hvw hd hp1)

/-- Exact private SAME-map support copied from source a62789e3; zero helper novelty. -/
private theorem eight_equal_base_frame
    (u G v m : Nat) (hu : u < 2) (hG : G < 19)
    (hv : v < 2) (hm : m < 2)
    (hy : SevenColumn.carry (8+9*u) v = u)
    (he : 8 = lowDigit G u + lowDigit (8+9*u) v)
    (hr : SevenColumn.carry G m = v) :
    v ≤ u ∧ G = 9*v ∧ SevenColumn.carry G u = v := by
  have _retained_hy := hy
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  have hmCases : m = 0 ∨ m = 1 := by omega
  rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    rcases hmCases with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;> omega

private theorem nine_multiple_frame
    (v G w m : Nat) (hv : v < 2) (hG : G < 19)
    (hw : w < 2) (hm : m < 2)
    (hy : SevenColumn.carry (9*v) w = v)
    (he : 9 = lowDigit G v + lowDigit (9*v) w)
    (hr : SevenColumn.carry G m = w) :
    v ≤ w ∧ G = 9+9*w := by
  have hvCases : v = 0 ∨ v = 1 := by omega
  have hwCases : w = 0 ∨ w = 1 := by omega
  have hmCases : m = 0 ∨ m = 1 := by omega
  rcases hvCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl <;>
    rcases hmCases with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;> omega

private theorem head_eighteen_eight_tail_prefix
    (rest s : List Nat)
    (h : OverflowTail (11::5::11::16::8::rest) s 18 1 1) :
    ∃ p q a b v tail,
      p < 2 ∧ q < 2 ∧ a < 2 ∧ b < 2 ∧ v < 2 ∧ v ≤ b ∧
      s = (2+9*p)::(3+9*q)::(8+9*a)::(8+9*b)::(9*v)::tail ∧
      OverflowTail rest tail (9*v) v v := by
  obtain ⟨X,p,s1,hs0,hX,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨u,hu,hrev0⟩ := tail0.outer_carry
  obtain ⟨hXeq,hXlow⟩ := growing_source_balance 9 2 1 X p u
    (by decide) (by decide) (by decide) hX hp hu
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hy0)
    (by simpa only [Nat.reduceAdd,Nat.reduceMul] using hv0) hrev0
  rw [hXlow,hXeq] at tail0
  obtain ⟨Y,q,s2,hs1,hY,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  obtain ⟨hYeq,hYlow⟩ := growing_source_balance 2 3 p Y q u1
    (by decide) (by decide) hp hY hq hu1 hy1 hv1 hrev1
  rw [hYlow,hYeq] at tail1
  obtain ⟨Z,a,s3,hs2,hZ,ha,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
  obtain ⟨hZeq,hZlow⟩ := growing_source_balance 3 8 q Z a u2
    (by decide) (by decide) hq hZ ha hu2 hy2 hv2 hrev2
  rw [hZlow,hZeq] at tail2
  obtain ⟨D,b,s4,hs3,hD,hb,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hrev3⟩ := tail3.outer_carry
  obtain ⟨hDeq,hDlow⟩ := growing_source_balance 8 8 a D b u3
    (by decide) (by decide) ha hD hb hu3 hy3 hv3 hrev3
  rw [hDlow,hDeq] at tail3
  obtain ⟨G,v,s5,hs4,hG,hv,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨u4,hu4,hrev4⟩ := tail4.outer_carry
  obtain ⟨hvb,hGeq,hGlow⟩ := eight_equal_base_frame
    b G v u4 hb hG hv hu4 hy4 hv4 hrev4
  rw [hGlow,hGeq] at tail4
  refine ⟨p,q,a,b,v,s5,hp,hq,ha,hb,hv,hvb,?_,tail4⟩
  rw [hs0,hs1,hs2,hs3,hs4,hXeq,hYeq,hZeq,hDeq,hGeq]

private theorem head_eighteen_eight_seven_shape
    (s : List Nat) (h : OverflowTail [11,5,11,16,8,9] s 18 1 1) :
    ∃ p q a b v w, p < 2 ∧ q < 2 ∧ a < 2 ∧ b < 2 ∧
      v < 2 ∧ w < 2 ∧ v ≤ b ∧ v ≤ w ∧
      s = [2+9*p,3+9*q,8+9*a,8+9*b,9*v,9+9*w] := by
  obtain ⟨p,q,a,b,v,tail,hp,hq,ha,hb,hv,hvb,hs,ht⟩ :=
    head_eighteen_eight_tail_prefix [9] s h
  obtain ⟨G,w,last,hlast,hG,hw,hy,he,hend⟩ := overflow_uncons ht
  obtain ⟨m,hm,hr⟩ := hend.outer_carry
  obtain ⟨hvw,hGeq⟩ := nine_multiple_frame v G w m hv hG hw hm hy he hr
  cases hend
  refine ⟨p,q,a,b,v,w,hp,hq,ha,hb,hv,hw,hvb,hvw,?_⟩
  rw [hs,hlast,hGeq]

private theorem coupled_growing_seventh_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 7 ≤ K) (ho : DecimalDigits.carry q K = 1) :
    DecimalDigits.carry q (K-7) < 2 ∧
    SevenColumn.carry (q 6) (DecimalDigits.carry q (K-7)) =
      DecimalDigits.carry q (K-6) ∧
    nextColumns q K 6 =
      lowDigit (q 6) (DecimalDigits.carry q 6) +
      lowDigit (q 5) (DecimalDigits.carry q (K-6)) := by
  have hi : 6 < K := by omega
  have hindex : K-1-6 = K-7 := by omega
  have hdelayindex : K-1-5 = K-6 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-7) (by omega)
  have htransition := folded_carry_transition q K 6 hi ha.2.2.2.1
  have hemission := folded_emission_overflow q K 6 hi ho
  have hdelay := folded_delay_update q K 5 (by omega) ha.2.2.2.1
  have hdelay' :
      extended q K (K-6) =
        lowDigit (q 5) (DecimalDigits.carry q (K-6)) := by
    change extended q K (K-6) =
      (q 5+DecimalDigits.carry q (K-1-5))%10 at hdelay
    rw [hdelayindex] at hdelay
    exact hdelay
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · rw [hdelay'] at hemission
    exact hemission

theorem source_nine_eight_low_pair_fifth
    (t L : Nat) (P A B : Nat → Nat) (K J : Nat)
    (hL : 8 ≤ L)
    (hA : Canonical (orbit 196 (t-1)) A K) (hKL : K+1 = L)
    (hmapA : ∀ i, i < L →
      nextColumns (columnSum A K) K i = columnSum P L i)
    (hoA : DecimalDigits.carry (columnSum A K) K = 1)
    (hpA : wordPrefix (columnSum A K) 6 = [9,11,5,11,16,8])
    (hP6 : columnSum P L 6 = 18)
    (hB : Canonical (orbit 196 (t-2)) B J) (hJK : J+1 = K)
    (hmapB : ∀ i, i < K →
      nextColumns (columnSum B J) J i = columnSum A K i)
    (hoB : DecimalDigits.carry (columnSum B J) J = 1)
    (hBzero : columnSum B J 0 = 18)
    (hB1 : columnSum B J 1 = 2) (hB2 : columnSum B J 2 = 3) :
    columnSum B J 4 = 8 ∧ columnSum B J 5 = 0 := by
  have hK7 : 7 ≤ K := by omega
  have hJ6 : 6 ≤ J := by omega
  have ha := canonical_admissible _ _ _ hA
  have hb := canonical_admissible _ _ _ hB
  have hA0 : columnSum A K 0 = 9 :=
    congrArg (fun s : List Nat => s.getD 0 0) hpA
  have hA1 : columnSum A K 1 = 11 :=
    congrArg (fun s : List Nat => s.getD 1 0) hpA
  have hA2 : columnSum A K 2 = 5 :=
    congrArg (fun s : List Nat => s.getD 2 0) hpA
  have hA3 : columnSum A K 3 = 11 :=
    congrArg (fun s : List Nat => s.getD 3 0) hpA
  have hA4 : columnSum A K 4 = 16 :=
    congrArg (fun s : List Nat => s.getD 4 0) hpA
  have hA5 : columnSum A K 5 = 8 :=
    congrArg (fun s : List Nat => s.getD 5 0) hpA
  have hAlo6 : DecimalDigits.carry (columnSum A K) 6 = 0 := by
    simp only [DecimalDigits.carry,hA0,hA1,hA2,hA3,hA4,hA5,
      Nat.reduceAdd,Nat.reduceDiv]
  have hAframe := coupled_growing_seventh_frame (columnSum A K) K ha hK7 hoA
  have hAbit := DecimalDigits.carry_bounded (columnSum A K) K ha.2.2.1 (K-6) (by omega)
  have hA6bound := ha.2.2.1 6 (by omega)
  have hlow8 : lowDigit 8 (DecimalDigits.carry (columnSum A K) (K-6)) =
      8+DecimalDigits.carry (columnSum A K) (K-6) := by
    simp only [SevenColumn.lowDigit]
    omega
  have hem := hAframe.2.2
  rw [hmapA 6 (by omega),hP6,hAlo6,hA5,hlow8] at hem
  have hA6 : columnSum A K 6 = 9 := by
    have hmod := Nat.mod_lt (columnSum A K 6) (show 0 < 10 from by decide)
    have hsplit := Nat.mod_add_div (columnSum A K 6) 10
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hem
    omega
  have hBlo1 : DecimalDigits.carry (columnSum B J) 1 = 1 := by
    change (columnSum B J 0+0)/10 = 1
    rw [hBzero]
  have hBind : J-1+1 = J := by omega
  have hseg5 : segment (nextColumns (columnSum B J) J) 1 5 = [11,5,11,16,8] := by
    change [nextColumns (columnSum B J) J 1,nextColumns (columnSum B J) J 2,
      nextColumns (columnSum B J) J 3,nextColumns (columnSum B J) J 4,
      nextColumns (columnSum B J) J 5] = [11,5,11,16,8]
    rw [hmapB 1 (by omega),hmapB 2 (by omega),hmapB 3 (by omega),
      hmapB 4 (by omega),hmapB 5 (by omega),hA1,hA2,hA3,hA4,hA5]
  have htail5 : OverflowTail [11,5,11,16,8] (segment (columnSum B J) 1 5) 18 1 1 := by
    have ht := actual_overflowTail (columnSum B J) J 1 5 hb
      (by decide) (by omega) hoB
    simpa only [hseg5,Nat.reduceSub,hBzero,hBlo1,hBind,hoB] using ht
  obtain ⟨p0,q0,a0,b0,v0,tail0,_hp0,_hq0,_ha0,_hb0,hv0,_hvb0,hs0,ht0⟩ :=
    head_eighteen_eight_tail_prefix [] (segment (columnSum B J) 1 5) htail5
  cases ht0
  have hB5 : columnSum B J 5 = 9*v0 := by
    exact congrArg (fun s : List Nat => s.getD 4 0) hs0
  have hJ7 : 7 ≤ J := by
    by_cases hj : 7 ≤ J
    · exact hj
    · have hj6 : J = 6 := by omega
      have hmirror := hb.2.2.2.1 0 (by omega)
      have hindex : J-1-0 = 5 := by omega
      rw [hindex,hBzero,hB5] at hmirror
      omega
  have hseg6 : segment (nextColumns (columnSum B J) J) 1 6 = [11,5,11,16,8,9] := by
    change [nextColumns (columnSum B J) J 1,nextColumns (columnSum B J) J 2,
      nextColumns (columnSum B J) J 3,nextColumns (columnSum B J) J 4,
      nextColumns (columnSum B J) J 5,nextColumns (columnSum B J) J 6] =
      [11,5,11,16,8,9]
    rw [hmapB 1 (by omega),hmapB 2 (by omega),hmapB 3 (by omega),
      hmapB 4 (by omega),hmapB 5 (by omega),hmapB 6 (by omega),
      hA1,hA2,hA3,hA4,hA5,hA6]
  have htail6 : OverflowTail [11,5,11,16,8,9] (segment (columnSum B J) 1 6) 18 1 1 := by
    have ht := actual_overflowTail (columnSum B J) J 1 6 hb
      (by decide) (by omega) hoB
    simpa only [hseg6,Nat.reduceSub,hBzero,hBlo1,hBind,hoB] using ht
  obtain ⟨p,q,a,b,v,w,hp,hq,haBit,hbBit,hv,hw,hvb,hvw,hs⟩ :=
    head_eighteen_eight_seven_shape (segment (columnSum B J) 1 6) htail6
  have hpB : wordPrefix (columnSum B J) 7 =
      [18,2+9*p,3+9*q,8+9*a,8+9*b,9*v,9+9*w] := by
    change [columnSum B J 1,columnSum B J 2,columnSum B J 3,
      columnSum B J 4,columnSum B J 5,columnSum B J 6] =
      [2+9*p,3+9*q,8+9*a,8+9*b,9*v,9+9*w] at hs
    change columnSum B J 0 :: [columnSum B J 1,columnSum B J 2,
      columnSum B J 3,columnSum B J 4,columnSum B J 5,columnSum B J 6] =
      [18,2+9*p,3+9*q,8+9*a,8+9*b,9*v,9+9*w]
    rw [hBzero]
    exact congrArg (List.cons 18) hs
  have hfirst := congrArg (fun s : List Nat => s.getD 1 0) hpB
  have hsecond := congrArg (fun s : List Nat => s.getD 2 0) hpB
  change columnSum B J 1 = 2+9*p at hfirst
  change columnSum B J 2 = 3+9*q at hsecond
  have hpZero : p = 0 := by omega
  have hqZero : q = 0 := by omega
  have hpB0 : wordPrefix (columnSum B J) 7 =
      [18,2,3,8+9*a,8+9*b,9*v,9+9*w] := by
    simpa only [hpZero,hqZero,Nat.mul_zero,Nat.add_zero] using hpB
  have hbZero := actual_eighteen_two_three_fifth_bit_zero
    (t-2) J a b v w B hJ7 haBit hbBit hv hw hvw hB hpB0
  have hvZero : v = 0 := by omega
  have hfourth := congrArg (fun s : List Nat => s.getD 4 0) hpB0
  have hfifth := congrArg (fun s : List Nat => s.getD 5 0) hpB0
  change columnSum B J 4 = 8+9*b at hfourth
  change columnSum B J 5 = 9*v at hfifth
  exact ⟨by simpa only [hbZero,Nat.mul_zero,Nat.add_zero] using hfourth,
    by simpa only [hvZero,Nat.mul_zero] using hfifth⟩

#print axioms actual_eighteen_two_three_high_fifth_impossible
#print axioms actual_eighteen_two_three_fifth_bit_zero
#print axioms source_nine_eight_low_pair_fifth

end Actual196SourceNineE8TwoThreeFifthObstruction
