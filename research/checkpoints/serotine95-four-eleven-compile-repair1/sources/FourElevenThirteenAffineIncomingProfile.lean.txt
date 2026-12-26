import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary SAME-row predecessor cover after the eighteen/nine affine branch.
Nine accepted donor declarations are reused verbatim. The new eight scalar
implications and canonical composition retain every original bit and both cuts.
A preliminary extra inequality f<=z was disproved and removed; both exact
counterexamples remain in the checkpoint. No occurrence or whole-arm exclusion
is inferred. Native compilation, replay and complete imported audit are pending. -/

private def NgCell (x lo hi y a b : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b

private theorem ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  have hind : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition p L i hfit ha.2.2.2.1
  have he := next_column_no_overflow p L i hfit ha.2.2.2.1 hng
  refine ⟨ha.2.2.1 i hfit,
    carry_bounded p L ha.2.2.1 (i+1) (by omega),
    carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)), ?_, ?_, ?_⟩
  · simpa only [hl] using ht.1
  · simpa only [hind, hh] using ht.2
  · simpa only [hind, hl, hh, hy] using he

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

private theorem ng_0_0_4 (x a b : Nat)
    (h : NgCell x 0 0 4 a b) :
    x = 2 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_four (x a b : Nat) (h : GrowingHead x a b 4) :
    x = 13 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem ng_four_second
    (x a z b : Nat) (_hb : b ≤ 1)
    (h : NgCell x 0 0 (11+2*b) a z) :
    x = 5+b ∧ a = 0 ∧ z = 1 := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | decide

private theorem ng_four_third
    (x a z b c : Nat) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (h : NgCell x 0 1 (5+5*b+3*c) a z) :
    x = 12+3*b+(2-b)*c ∧ a = 1 ∧ z = (1-b)*(1-c)+b*c := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | decide

private theorem ng_four_fourth
    (x a z b c e : Nat) (_hb : b ≤ 1) (_hc : c ≤ 1) (_he : e ≤ 1)
    (h : NgCell x 1 ((1-b)*(1-c)+b*c) (1+15*(1-c)+2*e) a z) :
    x = e+(1-c)*(17-10*b)+10*b*c ∧
    a = (1-b)*(1-c)+b*c ∧ z = 1-c := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _hout⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | decide

private theorem growing_four_second
    (x z f b : Nat) (_hx : x ≤ 18) (_hz : z ≤ 1)
    (_hf : f ≤ 1) (_hb : b ≤ 1)
    (_hback : z = (x+f)/10)
    (_hout : (x+1)%10+(13+z)%10 = 11+2*b) :
    b ≤ z ∧ x = 7+11*b+9*(1-b)*z ∧ (x+1)/10 = z := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hzCases : z = 0 ∨ z = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases hfCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | decide

private theorem growing_four_zero_third
    (x z f g c : Nat) (_hx : x ≤ 18) (_hz : z ≤ 1)
    (_hf : f ≤ 1) (_hg : g ≤ 1) (_hc : c ≤ 1)
    (_hback : f = (x+g)/10)
    (_hout : (x+z)%10+(7+9*z+f)%10 = 5+3*c) :
    c = 1 ∧ x = 1+9*f ∧ (x+z)/10 = f := by
  have hzCases : z = 0 ∨ z = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hgCases : g = 0 ∨ g = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hzCases with rfl | rfl <;>
    rcases hfCases with rfl | rfl <;>
    rcases hgCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | (simp_all <;> omega)

private theorem growing_four_one_third
    (x f g c : Nat) (_hx : x ≤ 18)
    (_hf : f ≤ 1) (_hg : g ≤ 1) (_hc : c ≤ 1)
    (_hback : f = (x+g)/10)
    (_hout : (x+1)%10+(18+f)%10 = 10+3*c) :
    x = 1+3*c+9*f ∧ (x+1)/10 = f := by
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hgCases : g = 0 ∨ g = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hfCases with rfl | rfl <;>
    rcases hgCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | decide

private theorem growing_four_zero_fourth
    (x f g h e : Nat) (_hx : x ≤ 18) (_hf : f ≤ 1)
    (_hg : g ≤ 1) (_hh : h ≤ 1) (_he : e ≤ 1)
    (_hback : g = (x+h)/10)
    (_hout : (x+f)%10+(1+9*f+g)%10 = 1+2*e) :
    x = 2*e+9*g ∧ (x+f)/10 = g ∧ g ≤ e+f ∧
      (e = 0 → g = 1 → h = 1) := by
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hgCases : g = 0 ∨ g = 1 := by omega
  have hhCases : h = 0 ∨ h = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases hfCases with rfl | rfl <;>
    rcases hgCases with rfl | rfl <;>
    rcases hhCases with rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | (simp_all <;> omega)

private theorem growing_four_one_fourth
    (x f g h c e : Nat) (_hx : x ≤ 18) (_hf : f ≤ 1)
    (_hg : g ≤ 1) (_hh : h ≤ 1) (_hc : c ≤ 1) (_he : e ≤ 1)
    (_hback : g = (x+h)/10)
    (_hout : (x+f)%10+(1+3*c+9*f+g)%10 = 1+15*(1-c)+2*e) :
    c = 1 ∧ e = 1 ∧ f = 1 ∧ g = 0 ∧ h = 0 ∧
      x = 9 ∧ (x+f)/10 = 1 := by
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hgCases : g = 0 ∨ g = 1 := by omega
  have hhCases : h = 0 ∨ h = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases hfCases with rfl | rfl <;>
    rcases hgCases with rfl | rfl <;>
    rcases hhCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;>
    first | omega | (simp_all <;> omega)

private theorem nongrowing_profile
    (p : Nat → Nat) (L b c e : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 11+2*b)
    (h2 : nextColumns p L 2 = 5+5*b+3*c)
    (h3 : nextColumns p L 3 = 1+15*(1-c)+2*e) :
    [p 0,p 1,p 2,p 3] = [2,5+b,12+3*b+(2-b)*c,e+(1-c)*(17-10*b)+10*b*c] ∧
    [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,(1-b)*(1-c)+b*c] ∧
    [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [0,0,1,(1-b)*(1-c)+b*c,1-c] := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_4
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 4 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_four_second
    (p 1) (carry p 2) (carry p (L-2)) b hb
    (ng_cell p L 1 0 0 (11+2*b) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_four_third
    (p 2) (carry p 3) (carry p (L-3)) b c hb hc
    (ng_cell p L 2 0 1 (5+5*b+3*c) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_four_fourth
    (p 3) (carry p 4) (carry p (L-4)) b c e hb hc he
    (ng_cell p L 3 1 ((1-b)*(1-c)+b*c) (1+15*(1-c)+2*e)
      ha (by omega) hng hl3 hh3 h3)
  exact ⟨by simp only [hp0,hp1,hp2,hp3],
    by simp only [hl0,hl1,hl2,hl3,hl4],
    by simp only [hng,hh1,hh2,hh3,hh4]⟩

private theorem growing_profile
    (p : Nat → Nat) (L b c e : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (hgrow : carry p L = 1)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 11+2*b)
    (h2 : nextColumns p L 2 = 5+5*b+3*c)
    (h3 : nextColumns p L 3 = 1+15*(1-c)+2*e) :
    c = 1 ∧ ((b = 0 ∧ ∃ z f g h : Nat,
        z ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧ h ≤ 1 ∧ g ≤ e+f ∧
        (e = 0 → g = 1 → h = 1) ∧
        [p 0,p 1,p 2,p 3] = [13,7+9*z,1+9*f,2*e+9*g] ∧
        [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,z,f,g] ∧
        [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [1,z,f,g,h]) ∨
     (b = 1 ∧ e = 1 ∧
        [p 0,p 1,p 2,p 3] = [13,18,13,9] ∧
        [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,1,1,1] ∧
        [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [1,1,1,0,0])) := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0,hl1⟩ := growing_head_four
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 4 ha hgrow h0)
  let z : Nat := carry p (L-1)
  let f : Nat := carry p (L-2)
  let g : Nat := carry p (L-3)
  let h : Nat := carry p (L-4)
  have hz : z ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hf : f ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hg : g ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hh : h ≤ 1 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have back1 : z = (p 1+f)/10 := by
    have t := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).2
    have hi : L-1-1 = L-2 := by omega
    simpa only [hi] using t
  have back2 : f = (p 2+g)/10 := by
    have t := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).2
    have hi : L-1-2 = L-3 := by omega
    simpa only [hi] using t
  have back3 : g = (p 3+h)/10 := by
    have t := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).2
    have hi : L-1-3 = L-4 := by omega
    simpa only [hi] using t
  have emit1 : (p 1+1)%10+(13+z)%10 = 11+2*b := by
    have t := growing_emission p L 1 ha (by decide) (by omega) hgrow
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+z)%10 at t
    rw [h1,hp0,hl1] at t
    exact t.symm
  obtain ⟨hbz,hp1,hq2⟩ :=
    growing_four_second (p 1) z f b (ha.2.2.1 1 (by omega)) hz hf hb back1 emit1
  have hl2 : carry p 2 = z := by
    have t := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    change carry p 2 = (p 1+carry p 1)/10 at t
    rw [hl1] at t
    exact t.trans hq2
  have emit2 : (p 2+z)%10+(p 1+f)%10 = 5+5*b+3*c := by
    have t := growing_emission p L 2 ha (by decide) (by omega) hgrow
    change nextColumns p L 2 =
      (p 2+carry p 2)%10+(p 1+f)%10 at t
    rw [h2,hl2] at t
    exact t.symm
  have emit3 : (p 3+carry p 3)%10+(p 2+g)%10 = 1+15*(1-c)+2*e := by
    have t := growing_emission p L 3 ha (by decide) (by omega) hgrow
    change nextColumns p L 3 =
      (p 3+carry p 3)%10+(p 2+g)%10 at t
    rw [h3] at t
    exact t.symm
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · have hp1z : p 1 = 7+9*z := by
      simpa only [hb0,Nat.reduceMul,Nat.reduceSub,Nat.add_zero] using hp1
    have emit2zero : (p 2+z)%10+(7+9*z+f)%10 = 5+3*c := by
      simpa only [hb0,hp1z,Nat.reduceMul,Nat.add_zero] using emit2
    obtain ⟨hc1,hp2,hq3⟩ := growing_four_zero_third
      (p 2) z f g c (ha.2.2.1 2 (by omega)) hz hf hg hc back2 emit2zero
    have hl3 : carry p 3 = f := by
      have t := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
      change carry p 3 = (p 2+carry p 2)/10 at t
      rw [hl2] at t
      exact t.trans hq3
    have emit3zero : (p 3+f)%10+(1+9*f+g)%10 = 1+2*e := by
      simpa only [hc1,hp2,hl3,Nat.reduceSub,Nat.reduceMul,Nat.add_zero] using emit3
    obtain ⟨hp3,hq4,hge,hlast⟩ := growing_four_zero_fourth
      (p 3) f g h e (ha.2.2.1 3 (by omega)) hf hg hh he back3 emit3zero
    have hl4 : carry p 4 = g := by
      have t := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
      change carry p 4 = (p 3+carry p 3)/10 at t
      rw [hl3] at t
      exact t.trans hq4
    refine ⟨hc1,Or.inl ⟨hb0,z,f,g,h,hz,hf,hg,hh,hge,hlast,?_,?_,?_⟩⟩
    · simp only [hp0,hp1z,hp2,hp3]
    · simp only [hl0,hl1,hl2,hl3,hl4]
    · change [carry p L,z,f,g,h] = [1,z,f,g,h]
      simp only [hgrow]
  · have hz1 : z = 1 := by omega
    have hp1a : p 1 = 18 := by
      simpa only [hb1,Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd,
        Nat.zero_mul,Nat.add_zero] using hp1
    have hl2one : carry p 2 = 1 := hl2.trans hz1
    have emit2one : (p 2+1)%10+(18+f)%10 = 10+3*c := by
      simpa only [hz1,hp1a,hb1,Nat.reduceMul,Nat.reduceAdd] using emit2
    obtain ⟨hp2,hq3⟩ := growing_four_one_third
      (p 2) f g c (ha.2.2.1 2 (by omega)) hf hg hc back2 emit2one
    have hl3 : carry p 3 = f := by
      have t := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
      change carry p 3 = (p 2+carry p 2)/10 at t
      rw [hl2one] at t
      exact t.trans hq3
    have emit3one : (p 3+f)%10+(1+3*c+9*f+g)%10 = 1+15*(1-c)+2*e := by
      simpa only [hp2,hl3] using emit3
    obtain ⟨hc1,he1,hf1,hg0,hh0,hp3,hq4⟩ := growing_four_one_fourth
      (p 3) f g h c e (ha.2.2.1 3 (by omega)) hf hg hh hc he back3 emit3one
    have hp2a : p 2 = 13 := by
      simpa only [hc1,hf1,Nat.reduceMul,Nat.reduceAdd] using hp2
    have hl4 : carry p 4 = 1 := by
      have t := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
      change carry p 4 = (p 3+carry p 3)/10 at t
      rw [hl3] at t
      exact t.trans hq4
    refine ⟨hc1,Or.inr ⟨hb1,he1,?_,?_,?_⟩⟩
    · simp only [hp0,hp1a,hp2a,hp3]
    · simp only [hl0,hl1,hl2one,hl3,hf1,hl4]
    · change [carry p L,z,f,g,h] = [1,1,1,0,0]
      simp only [hgrow,hz1,hf1,hg0,hh0]

/-- Complete necessary incoming cover for the SAME canonical orbit196 row. -/
theorem actual196_four_eleven_thirteen_affine_incoming_profile
    (k W b c e : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (h0 : columnSum d W 0 = 4) (h1 : columnSum d W 1 = 11+2*b)
    (h2 : columnSum d W 2 = 5+5*b+3*c)
    (h3 : columnSum d W 3 = 1+15*(1-c)+2*e) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      ((carry (columnSum a L) L = 0 ∧ L = W ∧
        [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2,(columnSum a L) 3] = [2,5+b,12+3*b+(2-b)*c,e+(1-c)*(17-10*b)+10*b*c] ∧
    [carry (columnSum a L) 0,carry (columnSum a L) 1,carry (columnSum a L) 2,carry (columnSum a L) 3,carry (columnSum a L) 4] = [0,0,0,1,(1-b)*(1-c)+b*c] ∧
    [carry (columnSum a L) L,carry (columnSum a L) (L-1),carry (columnSum a L) (L-2),carry (columnSum a L) (L-3),carry (columnSum a L) (L-4)] = [0,0,1,(1-b)*(1-c)+b*c,1-c]) ∨
       (carry (columnSum a L) L = 1 ∧ L+1 = W ∧ c = 1 ∧
        ((b = 0 ∧ ∃ z f g h : Nat,
        z ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧ h ≤ 1 ∧ g ≤ e+f ∧
        (e = 0 → g = 1 → h = 1) ∧
        [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2,(columnSum a L) 3] = [13,7+9*z,1+9*f,2*e+9*g] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,carry (columnSum a L) 2,carry (columnSum a L) 3,carry (columnSum a L) 4] = [0,1,z,f,g] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),carry (columnSum a L) (L-2),carry (columnSum a L) (L-3),carry (columnSum a L) (L-4)] = [1,z,f,g,h]) ∨
     (b = 1 ∧ e = 1 ∧
        [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2,(columnSum a L) 3] = [13,18,13,9] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,carry (columnSum a L) 2,carry (columnSum a L) 3,carry (columnSum a L) 4] = [0,1,1,1,1] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),carry (columnSum a L) (L-2),carry (columnSum a L) (L-3),carry (columnSum a L) (L-4)] = [1,1,1,0,0])))) := by
  obtain ⟨a,L,hprev,ha,hL,hstep,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ht0 : nextColumns (columnSum a L) L 0 = 4 :=
    (hcols 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 11+2*b :=
    (hcols 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 5+5*b+3*c :=
    (hcols 2 (by omega)).trans h2
  have ht3 : nextColumns (columnSum a L) L 3 = 1+15*(1-c)+2*e :=
    (hcols 3 (by omega)).trans h3
  have hbound := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
  have hcases : carry (columnSum a L) L = 0 ∨ carry (columnSum a L) L = 1 := by omega
  rcases hcases with hng | hg
  · have hwidth : L = W := by
      simpa only [nextWidth,if_pos hng] using hstep
    refine ⟨a,L,hprev,ha,hL,hstep,hcols,Or.inl ⟨hng,hwidth,?_⟩⟩
    exact nongrowing_profile (columnSum a L) L b c e ha hL hb hc he hng ht0 ht1 ht2 ht3
  · have hn : carry (columnSum a L) L ≠ 0 := by omega
    have hwidth : L+1 = W := by
      simpa only [nextWidth,if_neg hn] using hstep
    obtain ⟨hc1,hprofile⟩ :=
      growing_profile (columnSum a L) L b c e ha hL hb hc he hg ht0 ht1 ht2 ht3
    exact ⟨a,L,hprev,ha,hL,hstep,hcols,Or.inr ⟨hg,hwidth,hc1,hprofile⟩⟩

#print axioms P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile.actual196_four_eleven_thirteen_affine_incoming_profile
end P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile
