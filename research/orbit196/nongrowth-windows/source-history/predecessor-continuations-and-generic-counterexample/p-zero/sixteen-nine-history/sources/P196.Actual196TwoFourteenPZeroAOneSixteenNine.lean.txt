import P196.Actual196TwoFourteenPZeroAOneFiveNineEleven

/-!
Continue the SAME growing leaf [16,9,3,7+9*k] of the checked
FiveNineEleven incoming history. Four genuine nongrowing predecessors
and one growing predecessor are retained. The original bit k is forced
to zero by the existing upper-one/eighteen obstruction, not by a choice
of a new predecessor. The final growing source is [10,9,1,7+9*r].
No exclusion of that final family or of the whole original branch is claimed.

The sequential constructor proofs reuse NongrowingUniqueness, the
ZeroReturnStructure actual-row adapter, Slice05's eighteen obstruction,
and the accepted head-one growing-predecessor interface.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_eighteen_upper_one_impossible)
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem sixteen_nine_three_width_seven
    (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 4 = [16,9,3,7+9*k]) : 7 ≤ L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1 = 9 at h1
  change q 2 = 3 at h2
  change q 3 = 7+9*k at h3
  by_cases hlarge : 7 ≤ L
  · exact hlarge
  · exfalso
    have hc : L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hc with hfour | hfive | hsix
    · have hs := ha.2.2.2.1 1 (by omega)
      have he : q 1 = q 2 := by simpa only [hfour] using hs
      omega
    · have hs := ha.2.2.2.1 1 (by omega)
      have he : q 1 = q 3 := by simpa only [hfive] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have he : q 2 = q 3 := by simpa only [hsix] using hs
      omega

private theorem growing_second_below_head_impossible
    (v u : Nat) (p s : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hu : u < v-1)
    (h : OverflowTail (u :: p) s (v+9) 1 1) : False := by
  obtain ⟨A,z,_s1,_hs,_hA,hz,_hy,he,_tail⟩ := overflow_uncons h
  have hdiv := Nat.mod_add_div (v+9+z) 10
  change u = (A+1)%10+(v+9+z)%10 at he
  omega

theorem sixteen_nine_three_nongrowing_source
    (k : Nat) (hk : k < 2) (s : List Nat)
    (h : NoOverflow [16,9,3,7+9*k] s 0 0) :
    s = [8,4,11,13+4*k] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp0,hlo0⟩ := nongrowing_inverse_unique 16 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 8 := by simpa using hAe
  have hpz : p = 0 := by simpa using hp0
  rw [hlo0,hpz] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hq1,hlo1⟩ := nine_zero_ports B q hB hq hy1 hv1
  rw [hlo1,hq1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,hr1,hlo2⟩ := nongrowing_inverse_unique 3 C 0 1 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have h2 : C = 11 := by simpa using hCe
  have hro : r = 1 := by simpa using hr1
  rw [hlo2,hro] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDe,_hn,_hlo3⟩ := nongrowing_inverse_unique (7+9*k) D 1 1 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have h3 : D = 13+4*k := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem eight_four_eleven_nongrowing_source
    (k : Nat) (hk : k < 2) (s : List Nat)
    (h : NoOverflow [8,4,11,13+4*k] s 0 0) :
    s = [4,2,5,16+2*k] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp0,hlo0⟩ := nongrowing_inverse_unique 8 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 4 := by simpa using hAe
  have hpz : p = 0 := by simpa using hp0
  rw [hlo0,hpz] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBe,hq0,hlo1⟩ := nongrowing_inverse_unique 4 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 2 := by simpa using hBe
  have hqz : q = 0 := by simpa using hq0
  rw [hlo1,hqz] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,hr1,hlo2⟩ := nongrowing_inverse_unique 11 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have h2 : C = 5 := by simpa using hCe
  have hro : r = 1 := by simpa using hr1
  rw [hlo2,hro] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDe,_hn,_hlo3⟩ := nongrowing_inverse_unique (13+4*k) D 0 1 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have h3 : D = 16+2*k := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem four_two_five_nongrowing_source
    (k : Nat) (hk : k < 2) (s : List Nat)
    (h : NoOverflow [4,2,5,16+2*k] s 0 0) :
    k = 0 ∧ s = [2,1,2,18] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp0,hlo0⟩ := nongrowing_inverse_unique 4 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 2 := by simpa using hAe
  have hpz : p = 0 := by simpa using hp0
  rw [hlo0,hpz] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBe,hq0,hlo1⟩ := nongrowing_inverse_unique 2 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 1 := by simpa using hBe
  have hqz : q = 0 := by simpa using hq0
  rw [hlo1,hqz] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,hr1,hlo2⟩ := nongrowing_inverse_unique 5 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have h2 : C = 2 := by simpa using hCe
  have hro : r = 1 := by simpa using hr1
  rw [hlo2,hro] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hk0 : k = 0 := by
    by_cases hz : k = 0
    · exact hz
    · have ho : k = 1 := by omega
      have hbad : 18 = SevenColumn.lowDigit D 0 + SevenColumn.lowDigit D n := by
        simpa only [ho] using hv3
      exact False.elim (nongrowing_eighteen_upper_one_impossible D n hD hn hy3 hbad)
  have hv16 : 16 = SevenColumn.lowDigit D 0 + SevenColumn.lowDigit D n := by
    simpa only [hk0] using hv3
  obtain ⟨hDe,_hn,_hlo3⟩ := nongrowing_inverse_unique 16 D 0 1 n
    (by decide) (by decide) (by decide) hD (by decide) hn hy3 hv16
  have h3 : D = 18 := by simpa using hDe
  cases tail3
  exact ⟨hk0,by rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]⟩

theorem actual_sixteen_nine_three_nongrowing_step
    (t L k : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hk : k < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,9,3,7+9*k]) :
    ∃ e K, SameNongrowingFourStep t L d e K
      [16,9,3,7+9*k] [8,4,11,13+4*k] := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [16,9,3,7+9*k] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0 = 16 at h0
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 16 9 3 (7+9*k) d hL hd hp hmode
  have hs := sixteen_nine_three_nongrowing_source k hk _ hno
  exact ⟨e,K,he,hKL,hw,hcols,ho,hp,hs,hno⟩

theorem actual_eight_four_eleven_nongrowing_step
    (t L k : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hk : k < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,11,13+4*k]) :
    ∃ e K, SameNongrowingFourStep t L d e K
      [8,4,11,13+4*k] [4,2,5,16+2*k] := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [8,4,11,13+4*k] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 8 [4,11,13+4*k] (by decide) (by decide)
      (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK)
      (hp := hip)
    intro s h
    exact growing_second_below_head_impossible 8 4 [11,13+4*k] s
      (by decide) (by decide) (by decide) h
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 8 4 11 (13+4*k) d hL hd hp hmode
  have hs := eight_four_eleven_nongrowing_source k hk _ hno
  exact ⟨e,K,he,hKL,hw,hcols,ho,hp,hs,hno⟩

theorem actual_four_two_five_nongrowing_step
    (t L k : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hk : k < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,2,5,16+2*k]) :
    k = 0 ∧ ∃ e K, SameNongrowingFourStep t L d e K
      [4,2,5,16+2*k] [2,1,2,18] := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [4,2,5,16+2*k] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 4 [2,5,16+2*k] (by decide) (by decide)
      (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK)
      (hp := hip)
    intro s h
    exact growing_second_below_head_impossible 4 2 [5,16+2*k] s
      (by decide) (by decide) (by decide) h
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 2 5 (16+2*k) d hL hd hp hmode
  obtain ⟨hk0,hs⟩ := four_two_five_nongrowing_source k hk _ hno
  exact ⟨hk0,e,K,he,hKL,hw,hcols,ho,hp,hs,hno⟩

private theorem two_one_two_growing_impossible
    (s : List Nat) (h : OverflowTail [1,2,18] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,_hB,hq,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 1 = (A+1)%10+(11+p)%10 at hv0
  have hp0 : p = 0 := by omega
  have hA9 : A = 9 := by omega
  change (A+q)/10 = p at hy1
  have hq0 : q = 0 := by omega
  rw [hA9,hq0] at hv1
  change 2 = (B+1)%10+9 at hv1
  omega

theorem two_one_two_eighteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,1,2,18] s 0 0) :
    s = [1,0,11,8] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp0,hlo0⟩ := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 1 := by simpa using hAe
  have hpz : p = 0 := by simpa using hp0
  rw [hlo0,hpz] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBe,hq1,hlo1⟩ := nongrowing_inverse_unique 1 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 0 := by simpa using hBe
  have hqo : q = 1 := by simpa using hq1
  rw [hlo1,hqo] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,hr0,hlo2⟩ := nongrowing_inverse_unique 2 C 0 1 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have h2 : C = 11 := by simpa using hCe
  have hrz : r = 0 := by simpa using hr0
  rw [hlo2,hrz] at tail2
  obtain ⟨D,n,_s4,hs3,_hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  change (D+n)/10 = 0 at hy3
  change 18 = (D+1)%10+(D+n)%10 at hv3
  have hd := Nat.mod_add_div (D+1) 10
  have hmod : (D+n)%10 = D+n := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hv3
  have h3 : D = 8 := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_two_one_two_eighteen_nongrowing_step
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,1,2,18]) :
    ∃ e K, SameNongrowingFourStep t L d e K [2,1,2,18] [1,0,11,8] := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [2,1,2,18] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 2 [1,2,18] (by decide) (by decide)
      (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK)
      (hp := hip)
    exact two_one_two_growing_impossible
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 1 2 18 d hL hd hp hmode
  have hs := two_one_two_eighteen_nongrowing_source _ hno
  exact ⟨e,K,he,hKL,hw,hcols,ho,hp,hs,hno⟩

theorem one_zero_eleven_eight_growing_source
    (s : List Nat) (h : OverflowTail [0,11,8] s 10 1 1) :
    ∃ r n, r < 2 ∧ n < 2 ∧ s = [9,1,7+9*r] ∧
      SevenColumn.carry (7+9*r) n = r := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 0 = (A+1)%10+(10+p)%10 at hv0
  have hp0 : p = 0 := by omega
  have hA9 : A = 9 := by omega
  change (A+q)/10 = p at hy1
  have hq0 : q = 0 := by omega
  rw [hA9,hq0] at hv1 tail1
  change 11 = (B+1)%10+9 at hv1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  change (B+r)/10 = 0 at hy2
  have hdivB := Nat.mod_add_div (B+1) 10
  have hB1 : B = 1 := by omega
  have hBlow : SevenColumn.carry B 1 = 0 := by rw [hB1]; rfl
  change 8 = lowDigit C (SevenColumn.carry B 1) + lowDigit B r at hv2
  rw [hBlow,hB1] at hv2
  have hy2b : SevenColumn.carry 1 r = 0 := by
    change (1+r)/10 = 0
    simpa only [hB1] using hy2
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  obtain ⟨hCe,_hClow⟩ := growing_source_balance 1 7 0 C r n
    (by decide) (by decide) (by decide) hC hr hn hy2b hv2 hy3
  cases tail2
  refine ⟨r,n,hr,hn,?_,?_⟩
  · rw [hs0,hs1,hs2,hA9,hB1,hCe]
  · simpa only [hCe] using hy3

def OneZeroElevenEightGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K r n, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
    4 ≤ K ∧ r < 2 ∧ n < 2 ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 4 = [10,9,1,7+9*r] ∧
    OverflowTail [0,11,8] (segment (columnSum e K) 1 3) 10 1 1 ∧
    SevenColumn.carry (7+9*r) n = r

theorem actual_one_zero_eleven_eight_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,0,11,8]) :
    OneZeroElevenEightGrowingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.getD 0 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨h0,htail⟩ := growing_four_frame 1 0 11 8 (by decide) (by decide)
    q K ha hK ho hip
  obtain ⟨r,n,hr,hn,hs,hterminal⟩ := one_zero_eleven_eight_growing_source _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 1 = 9 at h1
  change q 2 = 1 at h2
  change q 3 = 7+9*r at h3
  have hprefix : wordPrefix q 4 = [10,9,1,7+9*r] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hprefix,htail,hterminal⟩

def SixteenNineThreeEarlierHistory
    (t L k : Nat) (d : Nat → Nat) : Prop :=
  k = 0 ∧ 7 ≤ L ∧
    ∃ e K f H g J h I,
      SameNongrowingFourStep t L d e K [16,9,3,7+9*k] [8,4,11,13+4*k] ∧
      SameNongrowingFourStep (t-1) K e f H [8,4,11,13+4*k] [4,2,5,16+2*k] ∧
      SameNongrowingFourStep ((t-1)-1) H f g J [4,2,5,16+2*k] [2,1,2,18] ∧
      SameNongrowingFourStep (((t-1)-1)-1) J g h I [2,1,2,18] [1,0,11,8] ∧
      OneZeroElevenEightGrowingHistory ((((t-1)-1)-1)-1) I h

theorem actual_sixteen_nine_three_earlier_history
    (t L k : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hk : k < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,9,3,7+9*k]) :
    SixteenNineThreeEarlierHistory t L k d := by
  have hL7 := sixteen_nine_three_width_seven (columnSum d L) L k
    (canonical_admissible _ _ _ hd) hL hp
  obtain ⟨e,K,hstep0⟩ := actual_sixteen_nine_three_nongrowing_step t L k d
    (by omega) hk hd hp
  have hKL : K = L := hstep0.2.1
  have hp1 := hstep0.2.2.2.2.2.2.1
  obtain ⟨f,H,hstep1⟩ := actual_eight_four_eleven_nongrowing_step (t-1) K k e
    (by omega) hk hstep0.1 hp1
  have hHK : H = K := hstep1.2.1
  have hp2 := hstep1.2.2.2.2.2.2.1
  obtain ⟨hk0,g,J,hstep2⟩ := actual_four_two_five_nongrowing_step ((t-1)-1) H k f
    (by omega) hk hstep1.1 hp2
  have hJH : J = H := hstep2.2.1
  have hp3 := hstep2.2.2.2.2.2.2.1
  obtain ⟨h,I,hstep3⟩ := actual_two_one_two_eighteen_nongrowing_step
    (((t-1)-1)-1) J g (by omega) hstep2.1 hp3
  have hIJ : I = J := hstep3.2.1
  have hp4 := hstep3.2.2.2.2.2.2.1
  have hlast := actual_one_zero_eleven_eight_growing_history
    ((((t-1)-1)-1)-1) I h (by omega) hstep3.1 hp4
  exact ⟨hk0,hL7,e,K,f,H,g,J,h,I,hstep0,hstep1,hstep2,hstep3,hlast⟩

theorem actual_sixteen_nine_three_bit_zero
    (t L k : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hk : k < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,9,3,7+9*k]) : k = 0 :=
  (actual_sixteen_nine_three_earlier_history t L k d hL hk hd hp).1

theorem sixteen_nine_three_earlier_actual_source
    (t L k : Nat) (d : Nat → Nat)
    (history : SixteenNineThreeEarlierHistory t L k d) :
    ∃ e K r n, Canonical (orbit 196 (t-5)) e K ∧ K+1 = L ∧ 6 ≤ K ∧
      r < 2 ∧ n < 2 ∧
      wordPrefix (columnSum e K) 4 = [10,9,1,7+9*r] ∧
      SevenColumn.carry (7+9*r) n = r := by
  obtain ⟨_hk0,hL7,a,A,b,B,c,C,f,F,ha,hb,hc,hf,
    e,K,r,n,he,hKF,_hK,hr,hn,_hw,_hcols,_ho,hp,_htail,hterminal⟩ := history
  have hAL : A = L := ha.2.1
  have hBA : B = A := hb.2.1
  have hCB : C = B := hc.2.1
  have hFC : F = C := hf.2.1
  have htime : (((((t-1)-1)-1)-1)-1) = t-5 := by omega
  exact ⟨e,K,r,n,by simpa only [htime] using he,
    by omega,by omega,hr,hn,hp,hterminal⟩

def FourteenThirteenSevenContinuedHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ f H, SameNongrowingFourStep t L d f H [14,13,7,1] [7,6,13,10] ∧
    ∃ g J k, Canonical (orbit 196 ((t-1)-1)) g J ∧ J+1 = H ∧ k < 2 ∧
      nextWidth (columnSum g J) J = H ∧
      (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
      DecimalDigits.carry (columnSum g J) J = 1 ∧
      wordPrefix (columnSum g J) 4 = [16,9,3,7+9*k] ∧
      OverflowTail [6,13,10] (segment (columnSum g J) 1 3) 16 1 1 ∧
      SixteenNineThreeEarlierHistory ((t-1)-1) J k g

theorem fourteen_thirteen_seven_continue_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (history : FourteenThirteenSevenEarlierHistory t L d) :
    FourteenThirteenSevenContinuedHistory t L d := by
  obtain ⟨f,H,hstep,g,J,k,hg,hJH,hk,hw,hcols,ho,hp,htail⟩ := history
  have hHL : H = L := hstep.2.1
  have hnew := actual_sixteen_nine_three_earlier_history ((t-1)-1) J k g
    (by omega) hk hg hp
  exact ⟨f,H,hstep,g,J,k,hg,hJH,hk,hw,hcols,ho,hp,htail,hnew⟩

theorem fourteen_thirteen_seven_continue_preserves_history
    (t L : Nat) (d : Nat → Nat)
    (history : FourteenThirteenSevenContinuedHistory t L d) :
    FourteenThirteenSevenEarlierHistory t L d := by
  obtain ⟨f,H,hstep,g,J,k,hg,hJH,hk,hw,hcols,ho,hp,htail,_hnew⟩ := history
  exact ⟨f,H,hstep,g,J,k,hg,hJH,hk,hw,hcols,ho,hp,htail⟩

#print axioms sixteen_nine_three_width_seven
#print axioms sixteen_nine_three_nongrowing_source
#print axioms eight_four_eleven_nongrowing_source
#print axioms four_two_five_nongrowing_source
#print axioms actual_sixteen_nine_three_nongrowing_step
#print axioms actual_eight_four_eleven_nongrowing_step
#print axioms actual_four_two_five_nongrowing_step
#print axioms two_one_two_eighteen_nongrowing_source
#print axioms actual_two_one_two_eighteen_nongrowing_step
#print axioms one_zero_eleven_eight_growing_source
#print axioms actual_one_zero_eleven_eight_growing_history
#print axioms actual_sixteen_nine_three_earlier_history
#print axioms actual_sixteen_nine_three_bit_zero
#print axioms sixteen_nine_three_earlier_actual_source
#print axioms fourteen_thirteen_seven_continue_history
#print axioms fourteen_thirteen_seven_continue_preserves_history

end Actual196TwoFourteenPZeroAOne
