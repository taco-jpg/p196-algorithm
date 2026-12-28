import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation

/-!
Continue the same final genuine predecessor of NongrowingContinuation.
Both growth modes and every earlier fifth-column choice remain explicit.
Growing forces the three earlier bits to zero, retaining its regular and
exceptional terminal-nine alternatives. Nongrowing has one exact source.
The five private utilities are byte-identical attributed copies from
LowNineThirteenBZeroNongrowingContinuation. No inverse census is used.
Source candidate; strict compilation and independent review are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation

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

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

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

def NongrowingSource (j u v w k : Nat) : List Nat :=
  [5,2+5*u,10*(1-u)+4+4*v,
   10*v+(6+9*w-(1-u))/2,
   10*((6+9*w-(1-u))%2)+((j-6)+9*k-v)/2]

/-- All five columns of the nongrowing source, with the same input bits. -/
theorem ten_five_eight_six_nongrowing_source
    (j u v w k : Nat) (s : List Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hk : k ≤ 1)
    (h : NoOverflow [10,5+9*u,8+9*v,6+9*w,(j-6)+9*k] s 0 0) :
    s = NongrowingSource j u v w k := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (5+9*u) a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 2+5*u := by omega
  have hport1' : z1 = 1-u := by omega
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (8+9*v) a2 0 (1-u) z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 10*(1-u)+4+4*v := by omega
  have hport2' : z2 = v := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique (6+9*w) a3 (1-u) v z3
    (by omega) (by omega) (by omega) ha3 (by omega) hz3 hy3 hv3
  rw [hlow3,hport3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique ((j-6)+9*k)
    a4 v ((6+9*w-(1-u))%2) z4
    (by omega) (by omega) (by omega) ha4 (by omega) hz4 hy4 hv4
  cases tail4
  unfold NongrowingSource
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3,heq4]

def GrowingSource (j k : Nat) (s : List Nat) : Prop :=
  ∃ a b c r, a < 2 ∧ b < 2 ∧ c < 2 ∧ r < 2 ∧
    ((k = 0 ∧ s = [9,15,2+9*a,4+9*b,(j-10)+9*c] ∧
      SevenColumn.carry ((j-10)+9*c) r = c) ∨
     (k = 1 ∧ j = 11 ∧ b = 0 ∧ c = 1 ∧ r = 1 ∧
      s = [9,15,2+9*a,4,9]))

private theorem terminal_five_cases
    (j k p a z r : Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14) (hk : k ≤ 1)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (4+9*p) z = p)
    (hv : (j-6)+9*k = lowDigit a p + lowDigit (4+9*p) z)
    (hreverse : SevenColumn.carry a r = z) :
    (k = 0 ∧ a = (j-10)+9*z ∧ SevenColumn.carry a p = z) ∨
    (k = 1 ∧ j = 11 ∧ p = 0 ∧ z = 1 ∧ a = 9 ∧ r = 1) := by
  by_cases hk0 : k = 0
  · have hdelta : 4+(j-10) = (j-6)+9*k := by omega
    have hv' : 4+(j-10) = lowDigit a p + lowDigit (4+9*p) z := by
      rw [hdelta]
      exact hv
    obtain ⟨heq,hlow⟩ := growing_source_balance 4 (j-10) p a z r
      (by omega) (by omega) hp ha hz hr hy hv' hreverse
    exact Or.inl ⟨hk0,heq,hlow⟩
  · have hk1 : k = 1 := by omega
    have hbounds := growing_output_bounds 4 p ((j-6)+9*k) a z hp hz hy hv
    have hj : j = 11 := by omega
    subst j
    subst k
    change 14 = lowDigit a p + lowDigit (4+9*p) z at hv
    have hports : p = 0 ∧ z = 1 ∧ a = 9 ∧ r = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv hreverse
      omega
    exact Or.inr ⟨rfl,rfl,hports⟩

/-- Growing eliminates all three earlier bits but keeps the terminal-nine exception. -/
theorem ten_five_eight_six_growing_source
    (j u v w k : Nat) (s : List Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hk : k ≤ 1)
    (h : OverflowTail [5+9*u,8+9*v,6+9*w,(j-6)+9*k] s 9 0 1) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ GrowingSource j k (9 :: s) := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  have hfirst : u = 0 ∧ z1 = 1 ∧ a1 = 15 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1 hrev1
    omega
  obtain ⟨hu0,hz1',heq1⟩ := hfirst
  rw [heq1,hz1'] at tail1
  change OverflowTail [8+9*v,6+9*w,(j-6)+9*k] _s1 15 1 1 at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hbounds2 := growing_output_bounds 6 1 (8+9*v) a2 z2
    (by decide) hz2 hy2 hv2
  have hv0 : v = 0 := by omega
  rw [hv0] at hv2
  change 6+2 = lowDigit a2 1 + lowDigit (6+9*1) z2 at hv2
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 2 1 a2 z2 r2
    (by decide) (by decide) (by decide) ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hbounds3 := growing_output_bounds 2 z2 (6+9*w) a3 z3
    hz2 hz3 hy3 hv3
  have hw0 : w = 0 := by omega
  rw [hw0] at hv3
  change 2+4 = lowDigit a3 z2 + lowDigit (2+9*z2) z3 at hv3
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 2 4 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  have hlast := terminal_five_cases j k z3 a4 z4 r4
    hj11 hj14 hk hz3 ha4 hz4 hr4 hy4 hv4 hrev4
  cases tail4
  refine ⟨hu0,hv0,hw0,z2,z3,z4,r4,hz2,hz3,hz4,hr4,?_⟩
  rcases hlast with hregular | hexception
  · obtain ⟨hk0,heq4,_hlow4⟩ := hregular
    refine Or.inl ⟨hk0,?_,?_⟩
    · rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]
    · rw [heq4] at hrev4
      exact hrev4
  · obtain ⟨hk1,hj,hb0,hc1,heq4,hr1⟩ := hexception
    refine Or.inr ⟨hk1,hj,hb0,hc1,hr1,?_⟩
    rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,hb0,heq4]

def NextModes (j u v w k t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 5 = NongrowingSource j u v w k) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      u = 0 ∧ v = 0 ∧ w = 0 ∧
      GrowingSource j k (wordPrefix (columnSum e K) 5)))

/-- Both modes belong to the same genuine predecessor, with full column equations. -/
theorem actual_ten_five_eight_six_previous
    (j u v w k t L : Nat) (d : Nat → Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hk : k ≤ 1)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 =
      [10,5+9*u,8+9*v,6+9*w,(j-6)+9*k]) :
    NextModes j u v w k t L d := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hsource := ten_five_eight_six_nongrowing_source j u v w k _
      hj11 hj14 hu hv hw hk (nongrowing_five q K _ ha hK ho hip)
    exact Or.inl ⟨ho,hKeq,hsource⟩
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hKeq : K+1 = L := by simpa [nextWidth,ho1] using hwidth
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns q K 0 = 10 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter10 : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [hhead] using houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    have hzero : q 0 = 9 := by
      simp only [SevenColumn.lowDigit] at houter10
      omega
    have hrest := congrArg List.tail hip
    change segment (nextColumns q K) 1 4 =
      [5+9*u,8+9*v,6+9*w,(j-6)+9*k] at hrest
    have hlow : SevenColumn.carry 9 0 = 0 := by decide
    rw [hrest,hzero,hlow] at htail
    obtain ⟨hu0,hv0,hw0,hsource⟩ :=
      ten_five_eight_six_growing_source j u v w k _ hj11 hj14 hu hv hw hk htail
    have hprefix : GrowingSource j k (wordPrefix q 5) := by
      change GrowingSource j k (q 0 :: segment q 1 4)
      rw [hzero]
      exact hsource
    exact Or.inr ⟨ho1,hKeq,hu0,hv0,hw0,hprefix⟩

def NextNongrowingContinuation (t L : Nat) (d : Nat → Nat) (c : Nat) : Prop :=
  9 ≤ L ∧ (c = 9 → 10 ≤ L) ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    ∃ y, wordPrefix (columnSum e K) 5 = [2,13,7,10,y] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        ∃ j, wordPrefix (columnSum f H) 5 = [1,6,13,14,j] ∧
          ((c = 9 ∧ y = 4 ∧ j = 11) ∨
           (c = 9 ∧ y = 9 ∧ j = 14) ∨
           (c = 14 ∧ y = 6 ∧ j = 12)) ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 1 ∧
            ∃ u v w k, u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ k ≤ 1 ∧
              wordPrefix (columnSum g J) 5 =
                [10,5+9*u,8+9*v,6+9*w,(j-6)+9*k] ∧
              NextModes j u v w k (t-3) J g

/-- Refine the supplied continuation itself; no earlier witness is replaced. -/
theorem refine_nongrowing_continuation
    (c t L : Nat) (d : Nat → Nat) (ht : 4 ≤ t)
    (history : NongrowingContinuation t L d c) :
    NextNongrowingContinuation t L d c := by
  obtain ⟨hL,hL9,e,K,he,hKeq,hewidth,hecols,heo,y,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,j,hF,htriple,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,u,v,w,k,hu,hv,hw,hk,hG⟩ := history
  have hj11 : 11 ≤ j := by omega
  have hj14 : j ≤ 14 := by omega
  have hnext := actual_ten_five_eight_six_previous j u v w k (t-3) J g
    hj11 hj14 hu hv hw hk (by omega) (by omega) hg hG
  exact ⟨hL,hL9,e,K,he,hKeq,hewidth,hecols,heo,y,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,j,hF,htriple,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,u,v,w,k,hu,hv,hw,hk,hG,hnext⟩

/-- The actual [5,6,16,0,c] row gains the next predecessor after four steps. -/
theorem actual_five_six_sixteen_zero_next_history
    (c t L : Nat) (d : Nat → Nat)
    (hc : c = 9 ∨ c = 14) (ht : 4 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,16,0,c]) :
    NextNongrowingContinuation t L d c := by
  exact refine_nongrowing_continuation c t L d ht
    (actual_five_six_sixteen_zero_history c t L d hc (by omega) hd hp)

def NextTerminalHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 5 = [10,13,12,2,9] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      ∃ c, (c = 9 ∨ c = 14) ∧
        wordPrefix (columnSum f H) 5 = [5,6,16,0,c] ∧
        NextNongrowingContinuation (t-2) H f c

/-- Keep the same terminal row, both fifth-column choices, and all intervening rows. -/
theorem refine_extended_terminal_history
    (t L : Nat) (d : Nat → Nat) (ht : 6 ≤ t)
    (history : ExtendedTerminalHistory t L d) :
    NextTerminalHistory t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,c,hc,hF,hcontinuation⟩ := history
  have hnext := refine_nongrowing_continuation c (t-2) H f (by omega) hcontinuation
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,c,hc,hF,hnext⟩

/-- The terminal word acquires the new mode restriction at its sixth predecessor. -/
theorem actual_one_five_seven_five_twelve_next_history
    (t L : Nat) (d : Nat → Nat) (ht : 6 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,5,7,5,12]) :
    NextTerminalHistory t L d := by
  exact refine_extended_terminal_history t L d ht
    (actual_one_five_seven_five_twelve_extended_history t L d (by omega) hd hp)

def NextZeroPortTailHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
        ((DecimalDigits.carry (columnSum g J) J = 1) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0 ∧ NextTerminalHistory (t-3) J g))

/-- The third-growing alternative remains unchanged on the supplied predecessor. -/
theorem refine_extended_zero_port_tail_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 9 ≤ t) (history : ExtendedZeroPortTailHistory t L d r z) :
    NextZeroPortTailHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨hgo,hJeq,hGprefix,hrzero,hzzero,hterminal⟩ := hN
    have hnext := refine_extended_terminal_history (t-3) J g (by omega) hterminal
    exact Or.inr ⟨hgo,hJeq,hGprefix,hrzero,hzzero,hnext⟩

/-- The zero-port branch inherits both exact next modes at the ninth step. -/
theorem actual_zero_ports_next_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 9 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    NextZeroPortTailHistory t L d r z := by
  exact refine_extended_zero_port_tail_history t L d r z ht
    (actual_zero_ports_extended_history t L d r z (by omega) hL hr hz hd hp)

/-- The original b-zero branch keeps all same-row links and unrelated growing alternatives. -/
theorem actual_nine_thirteen_bzero_next_nongrowing_tail
    (t L : Nat) (d : Nat → Nat)
    (ht : 13 ≤ t) (hL : 7 ≤ L)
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
                NextZeroPortTailHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_extended_nongrowing_tail t L d (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_extended_zero_port_tail_history (t-4) N h r z (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms ten_five_eight_six_nongrowing_source
#print axioms ten_five_eight_six_growing_source
#print axioms actual_ten_five_eight_six_previous
#print axioms refine_nongrowing_continuation
#print axioms actual_five_six_sixteen_zero_next_history
#print axioms refine_extended_terminal_history
#print axioms actual_one_five_seven_five_twelve_next_history
#print axioms refine_extended_zero_port_tail_history
#print axioms actual_zero_ports_next_history
#print axioms actual_nine_thirteen_bzero_next_nongrowing_tail

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext
