import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Full actual incoming family for [1,6,14,8].
The third-column nine wrap is retained before the fourth-eight equation
excludes it. Both remaining second-carry choices are preserved on the
SAME canonical predecessor, with its exact clock, width, join and ports.
Ten utility/scalar declarations are literal donor reuse without new credit.
No occurrence, terminal exclusion or closed induction is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def GrowingHead (x a b y : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  y + 10*a = x+1 ∧ 1 = (x+b)/10

private theorem growing_head
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) (hy : nextColumns p L 0 = y) :
    GrowingHead (p 0) (carry p 1) (carry p (L-1)) y := by
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have he := next_column_overflow_outer p L ha.1 hg
  refine ⟨ha.2.2.1 0 ha.1,
    carry_bounded p L ha.2.2.1 1 ha.1,
    carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1), ?_, ?_⟩
  · simpa only [hy] using he
  · simpa only [Nat.sub_zero, hg] using ht

private theorem growing_emission
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)
    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :
    nextColumns p L i =
      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by
  have hprev : i-1 < L := by omega
  have hdelay := folded_delay_update p L (i-1) hprev ha.2.2.2.1
  have hi1 : i-1+1 = i := by omega
  have hi2 : L-1-(i-1) = L-i := by omega
  rw [hi1, hi2] at hdelay
  have he := folded_emission_overflow p L i hfit hg
  rw [hdelay] at he
  exact he

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]

private theorem actual_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      ∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a, L, hprev⟩ := canonical_exists (orbit 196 k)
      (DecimalDigits.orbit_positive 196 (by decide) k)
    have ha : Admissible L (columnSum a L) :=
      NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev
    obtain ⟨f, hf, hcols⟩ :=
      representation_next (orbit 196 k) a (columnSum a L) L hprev (fun _ _ => rfl)
    have hcur : Canonical (step (orbit 196 k)) d W := hc
    have hwidth : W = nextWidth (columnSum a L) L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) d W hcur).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) f (nextWidth (columnSum a L) L) hf)
    have hmax : nextWidth (columnSum a L) L ≤ L+1 := by
      unfold nextWidth
      split <;> omega
    have hL : 4 ≤ L := by omega
    subst W
    refine ⟨a, L, hprev, ha, hL, rfl, ?_⟩
    intro i hi
    have heq := same_canonical_columns (step (orbit 196 k)) d f
      (nextWidth (columnSum a L) L) hcur hf i hi
    exact (hcols i hi).symm.trans heq.symm

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem canonical_clock_width_upper
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) :
    2*W ≤ k+7 := by
  obtain ⟨e,L,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e L he)
  omega

private theorem actual_positive_clock
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 5 ≤ W) : 0 < k := by
  have _hclock := canonical_clock_width_upper k W d hc
  omega

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem one_six_second_scalar
    (x a b : Nat) (hx : x ≤ 18) (_ha : a ≤ 1) (hb : b ≤ 1)
    (hback : a = (x+b)/10)
    (hemit : 6 = (x+1)%10+(10+a)%10) :
    x = 5+9*a := by
  omega

private theorem one_six_fourteen_third_cases
    (x a b c : Nat) (hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hemit : 14 = (x+a)%10+(5+9*a+b)%10) :
    (x = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (x = 18 ∧ b = 1) := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
  · left
    exact ⟨by omega,rfl,rfl,by omega⟩
  · right
    exact ⟨by omega,rfl⟩
  · omega
  · right
    exact ⟨by omega,rfl⟩

private theorem one_six_fourteen_eight_fourth_scalar
    (x c t : Nat) (_hx : x ≤ 18) (hc : c ≤ 1) (_ht : t ≤ 1)
    (hback : c = (x+t)/10)
    (hemit : 8 = (x+1)%10+(18+c)%10) :
    x = 9 ∧ c = 0 ∧ t = 0 := by
  have hrem : (18+c)%10 = 8+c := by omega
  rw [hrem] at hemit
  have hc0 : c = 0 := by omega
  have hx9 : x = 9 := by omega
  exact ⟨hx9,hc0,by omega⟩

private theorem one_six_fourteen_eight_width_six
    (p : Nat → Nat) (W : Nat) (ha : Admissible W p)
    (hW : 5 ≤ W) (h1 : p 1 = 6) (h3 : p 3 = 8) :
    6 ≤ W := by
  by_cases h5 : W = 5
  · have hsym := ha.2.2.2.1 1 (by omega)
    have hind : W-1-1 = 3 := by omega
    rw [hind,h1,h3] at hsym
    omega
  · omega

/-- Complete immediate predecessor of the retained fourth-eight boundary. -/
theorem actual196_one_six_fourteen_eight_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 6)
    (h2 : columnSum d W 2 = 14) (h3 : columnSum d W 3 = 8) :
    6 ≤ W ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ a : Nat,
        a ≤ 1 ∧
        Canonical (orbit 196 (k-1)) p (W-1) ∧
        Admissible (W-1) (columnSum p (W-1)) ∧
        carry (columnSum p (W-1)) (W-1) = 1 ∧
        nextWidth (columnSum p (W-1)) (W-1) = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i) ∧
        [columnSum p (W-1) 0,columnSum p (W-1) 1,
         columnSum p (W-1) 2,columnSum p (W-1) 3] =
          [10,5+9*a,18,9] ∧
        [carry (columnSum p (W-1)) 0,carry (columnSum p (W-1)) 1,
         carry (columnSum p (W-1)) 2,carry (columnSum p (W-1)) 3,
         carry (columnSum p (W-1)) 4] = [0,1,a,1,1] ∧
        [carry (columnSum p (W-1)) (W-1),carry (columnSum p (W-1)) ((W-1)-1),
         carry (columnSum p (W-1)) ((W-1)-2),carry (columnSum p (W-1)) ((W-1)-3),
         carry (columnSum p (W-1)) ((W-1)-4)] = [1,a,1,0,0] := by
  have haD : Admissible W (columnSum d W) :=
    NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  have hW6 := one_six_fourteen_eight_width_six (columnSum d W) W haD hW h1 h3
  have hk : 0 < k := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ho0 : nextColumns (columnSum p L) L 0 = 1 := (hjoin 0 (by omega)).trans h0
  have ho1 : nextColumns (columnSum p L) L 1 = 6 := (hjoin 1 (by omega)).trans h1
  have ho2 : nextColumns (columnSum p L) L 2 = 14 := (hjoin 2 (by omega)).trans h2
  have ho3 : nextColumns (columnSum p L) L 3 = 8 := (hjoin 3 (by omega)).trans h3
  have hbnd := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
  have hg : carry (columnSum p L) L = 1 := by
    by_cases hng : carry (columnSum p L) L = 0
    · have hmin := DecimalPrefixObstruction.no_overflow_outer_ge_two
        (columnSum p L) L ha hng
      omega
    · omega
  have hng : carry (columnSum p L) L ≠ 0 := by omega
  have hplus : L+1 = W := by
    simpa only [nextWidth,if_neg hng] using hnext
  have hLW : L = W-1 := by omega
  subst L
  let q := columnSum p (W-1)
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 1 (by decide) (by decide)
    (growing_head q (W-1) 1 ha hg ho0)
  let a := carry q ((W-1)-1)
  let b := carry q ((W-1)-2)
  let c := carry q ((W-1)-3)
  let t := carry q ((W-1)-4)
  have hab : a ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-1) (Nat.sub_le (W-1) 1)
  have hbb : b ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-2) (Nat.sub_le (W-1) 2)
  have hcb : c ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-3) (Nat.sub_le (W-1) 3)
  have htb : t ≤ 1 := carry_bounded q (W-1) ha.2.2.1 ((W-1)-4) (Nat.sub_le (W-1) 4)
  have hx1 := ha.2.2.1 1 (by omega)
  have hx2 := ha.2.2.1 2 (by omega)
  have hx3 := ha.2.2.1 3 (by omega)
  have hback1 := high_transition q (W-1) 1 ha (by omega)
  change a = (q 1+b)/10 at hback1
  have he1 := growing_emission q (W-1) 1 ha (by decide) (by omega) hg
  change nextColumns q (W-1) 1 = (q 1+carry q 1)%10+(q 0+a)%10 at he1
  rw [ho1,hp0,hl1] at he1
  have hp1 := one_six_second_scalar (q 1) a b hx1 hab hbb hback1 he1
  have hl2 : carry q 2 = a := by
    change (q 1+carry q 1)/10 = a
    rw [hp1,hl1]
    omega
  have hback2 := high_transition q (W-1) 2 ha (by omega)
  change b = (q 2+c)/10 at hback2
  have he2 := growing_emission q (W-1) 2 ha (by decide) (by omega) hg
  change nextColumns q (W-1) 2 = (q 2+carry q 2)%10+(q 1+b)%10 at he2
  rw [ho2,hp1,hl2] at he2
  have hthird := one_six_fourteen_third_cases (q 2) a b c hx2 hab hbb hcb hback2 he2
  have he3 := growing_emission q (W-1) 3 ha (by decide) (by omega) hg
  change nextColumns q (W-1) 3 = (q 3+carry q 3)%10+(q 2+c)%10 at he3
  have hregular : q 2 = 18 ∧ b = 1 := by
    rcases hthird with ⟨hx9,ha0,hb0,hc0⟩ | hreg
    · have hl3zero : carry q 3 = 0 := by
        change (q 2+carry q 2)/10 = 0
        rw [hx9,hl2,ha0]
      have hbad := he3
      rw [ho3,hx9,hl3zero,hc0] at hbad
      omega
    · exact hreg
  obtain ⟨hp2,hb1⟩ := hregular
  have hl3 : carry q 3 = 1 := by
    change (q 2+carry q 2)/10 = 1
    rw [hp2,hl2]
    omega
  have hback3 := high_transition q (W-1) 3 ha (by omega)
  change c = (q 3+t)/10 at hback3
  rw [ho3,hp2,hl3] at he3
  obtain ⟨hp3,hc0,ht0⟩ := one_six_fourteen_eight_fourth_scalar
    (q 3) c t hx3 hcb htb hback3 he3
  have hl4 : carry q 4 = 1 := by
    change (q 3+carry q 3)/10 = 1
    rw [hp3,hl3]
  refine ⟨hW6,hk,by omega,p,a,hab,hcanP,ha,hg,hnext,hjoin,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3] = [10,5+9*a,18,9]
    simp only [hp0,hp1,hp2,hp3,Nat.reduceAdd]
  · change [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4] = [0,1,a,1,1]
    simp only [show carry q 0 = 0 from rfl,hl1,hl2,hl3,hl4]
  · change [carry q (W-1),a,b,c,t] = [1,a,1,0,0]
    simp only [show carry q (W-1) = 1 from hg,hb1,hc0,ht0]

end P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming

#print axioms P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming.actual196_one_six_fourteen_eight_incoming
