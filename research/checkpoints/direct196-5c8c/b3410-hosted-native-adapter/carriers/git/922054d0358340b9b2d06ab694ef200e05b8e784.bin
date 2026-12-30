import P196.Actual196FourteenSourceEighteenZeroReturn
import P196.Actual196TwoFourteenPZeroAOneObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Arbitrary-fourth actual349: one supplied current row, five genuine older rows.
The existing structured-fourth349/12117 returns are not treated as universal.
The accepted public three-even growing classification, arbitrary-fourth
12117 bit restriction, and actual104 obstruction are reused directly.
The raw309 neutral-nine alternatives are both retained before the actual104
obstruction; the oldest1018 third0/9 alternatives and reflected final bit remain.
Four literal accepted private utilities have zero new mathematical credit.
No native action, original transition query, or accepted provider replay.
-/
namespace Direct196Overflow.BThreeFourNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem actual_width_at_least_three
    (t n : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d n) : 3≤n := by
  obtain ⟨e,K,he,lower,_upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have width : n=K :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hcan he).1
  omega

private theorem prefix_three_four
    (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3 = [a,b,c]) :
    wordPrefix q 4 = [a,b,c,q 3] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  rw [prefix_four,h0,h1,h2]

private theorem room_three_four_nine
    (t n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 3 = [3,4,9]) : 6 ≤ n := by
  have room := actual_width_at_least_three t n d hd
  have ha := canonical_admissible _ _ _ hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d n 0 = 3 at h0
  change columnSum d n 1 = 4 at h1
  change columnSum d n 2 = 9 at h2
  by_cases wide : 6 ≤ n
  · exact wide
  · have sizes : n=3 ∨ n=4 ∨ n=5 := by omega
    rcases sizes with rfl | rfl | rfl
    · have hs := ha.2.2.2.1 0 (by decide)
      change columnSum d 3 0 = columnSum d 3 2 at hs
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      change columnSum d 4 1 = columnSum d 4 2 at hs
      omega
    · have hm := ha.2.2.2.2 2 (by decide) (by decide)
      rw [h2] at hm
      omega

private theorem room_twelve_one_seventeen
    (n : Nat) (q : Nat → Nat) (hn : 5 ≤ n) (ha : Admissible n q)
    (hp : wordPrefix q 3 = [12,1,17]) : 6 ≤ n := by
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 2 = 17 at h2
  by_cases wide : 6 ≤ n
  · exact wide
  · have size : n=5 := by omega
    rcases size with rfl
    have hm := ha.2.2.2.2 2 (by decide) (by decide)
    rw [h2] at hm
    omega

private theorem room_opposite_middle_carries
    (n : Nat) (q : Nat → Nat) (hn : 6 ≤ n)
    (hl : carry q 3 = 1) (hh : carry q (n-3) = 0) : 7 ≤ n := by
  by_cases wide : 7 ≤ n
  · exact wide
  · have size : n=6 := by omega
    rcases size with rfl
    change carry q 3 = 0 at hh
    omega

private theorem ng_zero_zero_twelve (x a b : Nat)
    (h : NgCell x 0 0 12 a b) : x=6 ∧ a=0 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_zero_one (x a b : Nat)
    (h : NgCell x 0 0 1 a b) : x=0 ∧ a=0 ∧ b=1 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_one_seventeen (x a b : Nat)
    (h : NgCell x 0 1 17 a b) : x=18 ∧ a=1 ∧ b=1 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_zero_six (x a b : Nat)
    (h : NgCell x 0 0 6 a b) : x=3 ∧ a=0 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_zero_zero (x a b : Nat)
    (h : NgCell x 0 0 0 a b) : x=0 ∧ a=0 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_zero_eighteen (x a b : Nat)
    (h : NgCell x 0 0 18 a b) : x=9 ∧ a=0 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_zero_three (x a b : Nat)
    (h : NgCell x 0 0 3 a b) : x=1 ∧ a=0 ∧ b=1 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_one_zero (x a b : Nat)
    (h : NgCell x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

-- The coefficient9 boundary retains both alternatives until an actual-row theorem applies.
private theorem ng_one_zero_nine (x a b : Nat)
    (h : NgCell x 1 0 9 a b) :
    (x=4 ∧ a=0 ∧ b=0) ∨ (x=9 ∧ a=1 ∧ b=0) := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem one_ten_nine_scalar (A B a b f : Nat)
    (hA : A≤18) (hB : B≤18) (ha : a≤1) (hb : b≤1) (hf : f≤1)
    (emit1 : 10=(A+1)%10+(10+a)%10)
    (back1 : a=(A+b)/10)
    (emit2 : 9=(B+(A+1)/10)%10+(A+b)%10)
    (back2 : b=(B+f)/10) :
    A=18 ∧ a=1 ∧ B=9*b ∧ b≤f := by
  have a1 : a=1 := by omega
  rcases a1 with rfl
  have A18 : A=18 := by omega
  rcases A18 with rfl
  have casesB : b=0 ∨ b=1 := by omega
  rcases casesB with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at emit2
    omega
  · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at emit2
    omega

private theorem bit_nine_carry (z : Nat) (hz : z≤1) : (9*z+1)/10=z := by
  omega

private theorem fourth_value (x c : Nat) (hc : c≤1) :
    (x+1)%10+(17+c)%10=7+c+(x+1)%10 := by omega

private theorem fourth_bounds (x c y : Nat) (hc : c≤1)
    (hy : y=7+c+(x+1)%10) : 7≤y ∧ y≤17 := by
  have hmod := Nat.mod_lt (x+1) (by decide : 0<10)
  omega

private theorem chain_widths (n R S U V W : Nat)
    (hR : R+1=n) (hS : S=R) (hU : U=S) (hV : V=U)
    (hW : W+1=V) (hV7 : 7≤V) :
    8≤n ∧ 7≤R ∧ 7≤S ∧ 7≤U ∧ 7≤V ∧ 6≤W := by omega

private theorem fifth_clock (t : Nat) (h : 0<t-5) : 6≤t := by omega

private theorem ng_twelve_one_seventeen
    (t n : Nat) (d : Nat → Nat) (hn : 6≤n)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 3 = [12,1,17]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=n ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i, i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[6,0,18] ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) 2=0 ∧
      carry (columnSum e K) 3=1 ∧
      carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) (K-2)=1 ∧
      carry (columnSum e K) (K-3)=1 := by
  have hp4 := prefix_three_four (columnSum d n) 12 1 17 hp
  obtain ⟨e,K,he,hKn,hw,hcols,ho,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 1 17 (columnSum d n 3) d
      (by omega) hd hp4 (mode_twelve_four 1 17 (columnSum d n 3))
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change carry q K=0 at ho
  have d0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have d1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have d2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d n 0=12 at d0
  change columnSum d n 1=1 at d1
  change columnSum d n 2=17 at d2
  have e0 : nextColumns q K 0=12 := (hcols 0 (by omega)).trans d0
  have e1 : nextColumns q K 1=1 := (hcols 1 (by omega)).trans d1
  have e2 : nextColumns q K 2=17 := (hcols 2 (by omega)).trans d2
  have cell0 := ng_cell q K 0 0 0 12 ha (by omega) ho rfl
    (by simpa only [Nat.sub_zero] using ho) e0
  obtain ⟨x0,l1,u1⟩ := ng_zero_zero_twelve _ _ _ cell0
  have cell1 := ng_cell q K 1 0 0 1 ha (by omega) ho l1 u1 e1
  obtain ⟨x1,l2,u2⟩ := ng_zero_zero_one _ _ _ cell1
  have cell2 := ng_cell q K 2 0 1 17 ha (by omega) ho l2 u2 e2
  obtain ⟨x2,l3,u3⟩ := ng_zero_one_seventeen _ _ _ cell2
  refine ⟨e,K,he,hKn,hw,hcols,ho,?_,l1,l2,l3,u1,u2,u3⟩
  change wordPrefix q 3=[6,0,18]
  rw [prefix_three,x0,x1,x2]

private theorem ng_six_zero_eighteen
    (t n : Nat) (d : Nat → Nat) (hn : 6≤n)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 3 = [6,0,18]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=n ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i, i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[3,0,9] ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) 2=0 ∧
      carry (columnSum e K) 3=0 ∧
      carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) (K-2)=0 ∧
      carry (columnSum e K) (K-3)=0 := by
  have hp4 := prefix_three_four (columnSum d n) 6 0 18 hp
  obtain ⟨e,K,he,hKn,hw,hcols,ho,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 0 18 (columnSum d n 3) d
      (by omega) hd hp4 (mode_small_zero_four 6 18 (columnSum d n 3) (Or.inr rfl))
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change carry q K=0 at ho
  have d0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have d1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have d2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d n 0=6 at d0
  change columnSum d n 1=0 at d1
  change columnSum d n 2=18 at d2
  have e0 : nextColumns q K 0=6 := (hcols 0 (by omega)).trans d0
  have e1 : nextColumns q K 1=0 := (hcols 1 (by omega)).trans d1
  have e2 : nextColumns q K 2=18 := (hcols 2 (by omega)).trans d2
  have cell0 := ng_cell q K 0 0 0 6 ha (by omega) ho rfl
    (by simpa only [Nat.sub_zero] using ho) e0
  obtain ⟨x0,l1,u1⟩ := ng_zero_zero_six _ _ _ cell0
  have cell1 := ng_cell q K 1 0 0 0 ha (by omega) ho l1 u1 e1
  obtain ⟨x1,l2,u2⟩ := ng_zero_zero_zero _ _ _ cell1
  have cell2 := ng_cell q K 2 0 0 18 ha (by omega) ho l2 u2 e2
  obtain ⟨x2,l3,u3⟩ := ng_zero_zero_eighteen _ _ _ cell2
  refine ⟨e,K,he,hKn,hw,hcols,ho,?_,l1,l2,l3,u1,u2,u3⟩
  change wordPrefix q 3=[3,0,9]
  rw [prefix_three,x0,x1,x2]

private theorem ng_three_zero_nine
    (t n : Nat) (d : Nat → Nat) (hn : 6≤n)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 3 = [3,0,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=n ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i, i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[1,10,9] ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) 2=1 ∧
      carry (columnSum e K) 3=1 ∧
      carry (columnSum e K) (K-1)=1 ∧
      carry (columnSum e K) (K-2)=0 ∧
      carry (columnSum e K) (K-3)=0 := by
  have hp4 := prefix_three_four (columnSum d n) 3 0 9 hp
  obtain ⟨e,K,he,hKn,hw,hcols,ho,_relation⟩ :=
    actual_nongrowing_four_relation t n 3 0 9 (columnSum d n 3) d
      (by omega) hd hp4 (mode_small_zero_four 3 9 (columnSum d n 3) (Or.inl rfl))
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change carry q K=0 at ho
  have d0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have d1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have d2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d n 0=3 at d0
  change columnSum d n 1=0 at d1
  change columnSum d n 2=9 at d2
  have e0 : nextColumns q K 0=3 := (hcols 0 (by omega)).trans d0
  have e1 : nextColumns q K 1=0 := (hcols 1 (by omega)).trans d1
  have e2 : nextColumns q K 2=9 := (hcols 2 (by omega)).trans d2
  have cell0 := ng_cell q K 0 0 0 3 ha (by omega) ho rfl
    (by simpa only [Nat.sub_zero] using ho) e0
  obtain ⟨x0,l1,u1⟩ := ng_zero_zero_three _ _ _ cell0
  have cell1 := ng_cell q K 1 0 1 0 ha (by omega) ho l1 u1 e1
  obtain ⟨x1,l2,u2⟩ := ng_zero_one_zero _ _ _ cell1
  have cell2 := ng_cell q K 2 1 0 9 ha (by omega) ho l2 u2 e2
  rcases ng_one_zero_nine _ _ _ cell2 with ⟨x4,_low4,_high4⟩ | ⟨x2,l3,u3⟩
  · have dead : wordPrefix q 3=[1,10,4] := by rw [prefix_three,x0,x1,x4]
    exact False.elim
      (Actual196FourteenSourceEighteenZeroRestriction.actual_one_ten_small_impossible
        (t-1) K 4 e (by omega) (by decide) he dead)
  · refine ⟨e,K,he,hKn,hw,hcols,ho,?_,l1,l2,l3,u1,u2,u3⟩
    change wordPrefix q 3=[1,10,9]
    rw [prefix_three,x0,x1,x2]

private theorem growing_before_three_four_nine
    (t n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 3=[3,4,9]) :
    ∃ r K c, Canonical (orbit 196 (t-1)) r K ∧ 6≤K ∧ K+1=n ∧
      nextWidth (columnSum r K) K=n ∧
      (∀ i, i<n → nextColumns (columnSum r K) K i=columnSum d n i) ∧
      carry (columnSum r K) K=1 ∧ wordPrefix (columnSum r K) 3=[12,1,17] ∧
      c<2 ∧ carry (columnSum r K) 1=1 ∧ carry (columnSum r K) 2=0 ∧
      carry (columnSum r K) 3=1 ∧ carry (columnSum r K) (K-1)=0 ∧
      carry (columnSum r K) (K-2)=1 ∧ carry (columnSum r K) (K-3)=c ∧
      columnSum d n 3=7+c+(columnSum r K 3+1)%10 ∧
      7≤columnSum d n 3 ∧ columnSum d n 3≤17 := by
  have room := room_three_four_nine t n d hd hp
  obtain ⟨r,K,hr,hw,maps,hg,hKn⟩ :=
    Actual196TwoFourteenPZeroAOne.actual_three_even_growing_predecessor
      t n 4 9 d (by omega) (Or.inr rfl) hd hp
  let q := columnSum r K
  have ha : Admissible K q := canonical_admissible _ _ _ hr
  change carry q K=1 at hg
  have roomK : 5≤K := by omega
  have current4 := prefix_three_four (columnSum d n) 3 4 9 hp
  have image4 := (image_four q K n d (by omega) maps).trans current4
  obtain ⟨x0,_tail⟩ := growing_four_frame 3 4 9 (columnSum d n 3)
    (by decide) (by decide) q K ha (by omega) hg image4
  change q 0=12 at x0
  have l1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [x0]
  let a := carry q (K-1)
  let b := carry q (K-2)
  let c := carry q (K-3)
  have ab : a<2 := by
    have hb := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have bb : b<2 := by
    have hb := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have cb : c≤1 := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
  have d1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have d2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d n 1=4 at d1
  change columnSum d n 2=9 at d2
  have e1 : nextColumns q K 1=4 := (maps 1 (by omega)).trans d1
  have e2 : nextColumns q K 2=9 := (maps 2 (by omega)).trans d2
  have index1 : K-1+1=K := by omega
  have index2 : K-2+1=K-1 := by omega
  have upper1 : carry q (K-1+1)=1 := by rw [index1]; exact hg
  have upper2 : carry q (K-2+1)=a := by rw [index2]
  obtain ⟨x1,l2raw⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
      q K 1 3 1 1 ha (by decide) (by omega) hg
      (by decide) (by decide) (by decide) (by simpa using x0) l1 upper1 e1
  change q 1=1+9*a at x1
  change carry q 2=a at l2raw
  obtain ⟨x2,l3raw⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
      q K 2 1 8 a ha (by decide) (by omega) hg
      (by decide) (by decide) ab x1 l2raw upper2 e2
  change q 2=8+9*b at x2
  change carry q 3=b at l3raw
  have source4 : wordPrefix q 4=[12,1+9*a,8+9*b,q 3] := by
    rw [prefix_four,x0,x1,x2]
  obtain ⟨a0,b1⟩ :=
    Actual196FourteenSourceEighteenZeroRestriction.actual_twelve_middle_bits
      (t-1) K a b (q 3) r (by omega) ab bb hr source4
  have source3 : wordPrefix q 3=[12,1,17] := by
    rw [prefix_three,x0,x1,x2,a0,b1]
  have room6 := room_twelve_one_seventeen K q roomK ha source3
  have l2 : carry q 2=0 := l2raw.trans a0
  have l3 : carry q 3=1 := l3raw.trans b1
  have x2value : q 2=17 := by simpa only [b1,Nat.reduceMul,Nat.reduceAdd] using x2
  have em3 := growing_emission q K 3 ha (by decide) (by omega) hg
  change nextColumns q K 3=(q 3+carry q 3)%10+(q 2+c)%10 at em3
  rw [l3,x2value] at em3
  have currentFourth : columnSum d n 3=7+c+(q 3+1)%10 :=
    (maps 3 (by omega)).symm.trans (em3.trans (fourth_value (q 3) c cb))
  have bounds := fourth_bounds (q 3) c (columnSum d n 3) cb currentFourth
  exact ⟨r,K,c,hr,room6,hKn,hw,maps,hg,source3,by omega,l1,l2,l3,
    a0,b1,rfl,currentFourth,bounds.1,bounds.2⟩

private theorem growing_before_one_ten_nine
    (t n : Nat) (d : Nat → Nat) (hn : 7≤n)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 3=[1,10,9]) :
    ∃ w K z f, Canonical (orbit 196 (t-1)) w K ∧ K+1=n ∧ 6≤K ∧
      nextWidth (columnSum w K) K=n ∧
      (∀ i, i<n → nextColumns (columnSum w K) K i=columnSum d n i) ∧
      carry (columnSum w K) K=1 ∧ z<2 ∧ f<2 ∧ z≤f ∧
      wordPrefix (columnSum w K) 3=[10,18,9*z] ∧
      carry (columnSum w K) 1=1 ∧ carry (columnSum w K) 2=1 ∧
      carry (columnSum w K) 3=z ∧ carry (columnSum w K) (K-1)=1 ∧
      carry (columnSum w K) (K-2)=z ∧ carry (columnSum w K) (K-3)=f := by
  have positive := actual_width_four_positive t n d (by omega) hd
  have d0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have d1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have d2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d n 0=1 at d0
  change columnSum d n 1=10 at d1
  change columnSum d n 2=9 at d2
  obtain ⟨w,K,hw,hwidth,maps,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t n d positive (by omega) hd d0
  let q := columnSum w K
  have ha : Admissible K q := canonical_admissible _ _ _ hw
  change carry q K=1 at hg
  change nextWidth q K=n at hwidth
  have hKn : K+1=n := by simpa [nextWidth,hg] using hwidth
  have room : 6≤K := by omega
  have current4 := prefix_three_four (columnSum d n) 1 10 9 hp
  have image4 := (image_four q K n d (by omega) maps).trans current4
  obtain ⟨x0,_tail⟩ := growing_four_frame 1 10 9 (columnSum d n 3)
    (by decide) (by decide) q K ha (by omega) hg image4
  change q 0=10 at x0
  have l1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [x0]
  have low2raw : carry q 2=(q 1+1)/10 := by
    change (q 1+carry q 1)/10=(q 1+1)/10
    rw [l1]
  let a := carry q (K-1)
  let z := carry q (K-2)
  let f := carry q (K-3)
  have ab : a≤1 := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have zb : z≤1 := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
  have fb : f≤1 := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
  have e1 : nextColumns q K 1=10 := (maps 1 (by omega)).trans d1
  have e2 : nextColumns q K 2=9 := (maps 2 (by omega)).trans d2
  have emission1 := growing_emission q K 1 ha (by decide) (by omega) hg
  change nextColumns q K 1=(q 1+carry q 1)%10+(q 0+a)%10 at emission1
  rw [e1,l1,x0] at emission1
  have emission2 := growing_emission q K 2 ha (by decide) (by omega) hg
  change nextColumns q K 2=(q 2+carry q 2)%10+(q 1+z)%10 at emission2
  rw [e2,low2raw] at emission2
  have back1 : a=(q 1+z)/10 := by
    have h := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h
  have back2 : z=(q 2+f)/10 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h
  obtain ⟨x1,a1,x2,zf⟩ := one_ten_nine_scalar (q 1) (q 2) a z f
    (ha.2.2.1 1 (by omega)) (ha.2.2.1 2 (by omega)) ab zb fb
    emission1 back1 emission2 back2
  have l2 : carry q 2=1 := by simpa only [x1,Nat.reduceAdd,Nat.reduceDiv] using low2raw
  have l3 : carry q 3=z := by
    change (q 2+carry q 2)/10=z
    rw [x2,l2]
    exact bit_nine_carry z zb
  have source : wordPrefix q 3=[10,18,9*z] := by rw [prefix_three,x0,x1,x2]
  exact ⟨w,K,z,f,hw,hKn,room,hwidth,maps,hg,by omega,by omega,zf,
    source,l1,l2,l3,a1,rfl,rfl⟩

def ReturnAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,4,9] ∧
  8≤n ∧ 6≤t ∧
  ∃ r R s S u U v V w W c z f,
    Canonical (orbit 196 (t-1)) r R ∧ 7≤R ∧ R+1=n ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 3=[12,1,17] ∧
    c<2 ∧ carry (columnSum r R) 1=1 ∧ carry (columnSum r R) 2=0 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) (R-2)=1 ∧ carry (columnSum r R) (R-3)=c ∧
    columnSum d n 3=7+c+(columnSum r R 3+1)%10 ∧
    7≤columnSum d n 3 ∧ columnSum d n 3≤17 ∧
    Canonical (orbit 196 (t-2)) s S ∧ 7≤S ∧ S=R ∧
    nextWidth (columnSum s S) S=R ∧
    (∀ i, i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
    carry (columnSum s S) S=0 ∧ wordPrefix (columnSum s S) 3=[6,0,18] ∧
    carry (columnSum s S) 1=0 ∧ carry (columnSum s S) 2=0 ∧
    carry (columnSum s S) 3=1 ∧ carry (columnSum s S) (S-1)=0 ∧
    carry (columnSum s S) (S-2)=1 ∧ carry (columnSum s S) (S-3)=1 ∧
    Canonical (orbit 196 (t-3)) u U ∧ 7≤U ∧ U=S ∧
    nextWidth (columnSum u U) U=S ∧
    (∀ i, i<S → nextColumns (columnSum u U) U i=columnSum s S i) ∧
    carry (columnSum u U) U=0 ∧ wordPrefix (columnSum u U) 3=[3,0,9] ∧
    carry (columnSum u U) 1=0 ∧ carry (columnSum u U) 2=0 ∧
    carry (columnSum u U) 3=0 ∧ carry (columnSum u U) (U-1)=0 ∧
    carry (columnSum u U) (U-2)=0 ∧ carry (columnSum u U) (U-3)=0 ∧
    Canonical (orbit 196 (t-4)) v V ∧ 7≤V ∧ V=U ∧
    nextWidth (columnSum v V) V=U ∧
    (∀ i, i<U → nextColumns (columnSum v V) V i=columnSum u U i) ∧
    carry (columnSum v V) V=0 ∧ wordPrefix (columnSum v V) 3=[1,10,9] ∧
    carry (columnSum v V) 1=0 ∧ carry (columnSum v V) 2=1 ∧
    carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-1)=1 ∧
    carry (columnSum v V) (V-2)=0 ∧ carry (columnSum v V) (V-3)=0 ∧
    Canonical (orbit 196 (t-5)) w W ∧ 6≤W ∧ W+1=V ∧
    nextWidth (columnSum w W) W=V ∧
    (∀ i, i<V → nextColumns (columnSum w W) W i=columnSum v V i) ∧
    carry (columnSum w W) W=1 ∧ z<2 ∧ f<2 ∧ z≤f ∧
    wordPrefix (columnSum w W) 3=[10,18,9*z] ∧
    carry (columnSum w W) 1=1 ∧ carry (columnSum w W) 2=1 ∧
    carry (columnSum w W) 3=z ∧ carry (columnSum w W) (W-1)=1 ∧
    carry (columnSum w W) (W-2)=z ∧ carry (columnSum w W) (W-3)=f


theorem actual_three_four_nine_return
    (t n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 3=[3,4,9]) :
    ReturnAt t n d := by
  obtain ⟨r,R,c,hr,R6,hRn,nr,mr,gr,pr,cb,rl1,rl2,rl3,rh1,rh2,rh3,
    currentFourth,currentLower,currentUpper⟩ :=
    growing_before_three_four_nine t n d hd hp
  obtain ⟨s,S,hsRaw,hSR,ns,ms,gs,ps,sl1,sl2,sl3,sh1,sh2,sh3⟩ :=
    ng_twelve_one_seventeen (t-1) R r R6 hr pr
  have hs : Canonical (orbit 196 (t-2)) s S := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hsRaw
  have S6 : 6≤S := by simpa only [hSR] using R6
  obtain ⟨u,U,huRaw,hUS,nu,mu,gu,pu,ul1,ul2,ul3,uh1,uh2,uh3⟩ :=
    ng_six_zero_eighteen (t-2) S s S6 hs ps
  have hu : Canonical (orbit 196 (t-3)) u U := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using huRaw
  have U6 : 6≤U := by simpa only [hUS] using S6
  obtain ⟨v,V,hvRaw,hVU,nv,mv,gv,pv,vl1,vl2,vl3,vh1,vh2,vh3⟩ :=
    ng_three_zero_nine (t-3) U u U6 hu pu
  have hv : Canonical (orbit 196 (t-4)) v V := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hvRaw
  have V6 : 6≤V := by simpa only [hVU] using U6
  have V7 := room_opposite_middle_carries V (columnSum v V) V6 vl3 vh3
  obtain ⟨w,W,z,f,hwRaw,hWV,_W6,nw,mw,gw,zb,fb,zf,pw,wl1,wl2,wl3,wh1,wh2,wh3⟩ :=
    growing_before_one_ten_nine (t-4) V v V7 hv pv
  have hw : Canonical (orbit 196 (t-5)) w W := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hwRaw
  obtain ⟨n8,R7,S7,U7,_V7,W6⟩ := chain_widths n R S U V W hRn hSR hUS hVU hWV V7
  have oldestPositive := actual_width_four_positive (t-5) W w
    (Nat.le_trans (by decide : 4≤6) W6) hw
  have t6 := fifth_clock t oldestPositive
  exact ⟨hd,hp,n8,t6,r,R,s,S,u,U,v,V,w,W,c,z,f,
    hr,R7,hRn,nr,mr,gr,pr,cb,rl1,rl2,rl3,rh1,rh2,rh3,
    currentFourth,currentLower,currentUpper,
    hs,S7,hSR,ns,ms,gs,ps,sl1,sl2,sl3,sh1,sh2,sh3,
    hu,U7,hUS,nu,mu,gu,pu,ul1,ul2,ul3,uh1,uh2,uh3,
    hv,V7,hVU,nv,mv,gv,pv,vl1,vl2,vl3,vh1,vh2,vh3,
    hw,W6,hWV,nw,mw,gw,zb,fb,zf,pw,wl1,wl2,wl3,wh1,wh2,wh3⟩

end Direct196Overflow.BThreeFourNineReturn

#print axioms Direct196Overflow.BThreeFourNineReturn.actual_three_four_nine_return
#print axioms Direct196Overflow.BThreeFourNineReturn.ReturnAt
