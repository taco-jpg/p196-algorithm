import Lean
import P196.CapActualThirteenSixNineSeventeenRestriction

/-!
Fifth-column restrictions on the SAME actual [6,13,9,8] ancestor.
The original source-nine alternative is retained. The prefix/image/frame
utilities follow the existing accepted extraction layout and the exact
low-fifth preparation, with zero independent mathematical credit.
No inverse evaluation, numerical trajectory, native execution, or global
orbit196 closure is asserted.
-/
namespace CapActualSixThirteenNineEightFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)
open Actual196SixThirteenFourSevenObstruction
open CapActualThirteenSixNineSeventeenRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capSixEightPrior%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenFourSevenObstruction
    (`Actual196SixThirteenFourSevenObstruction ++ n.getId)
  pure (Lean.mkIdent name)

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5=[q 0,q 1,q 2,q 3,q 4] := by
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1≤v) (hv9 : v≤9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 5=[v,a,b,c,d]) :
    q 0=v+9 ∧ OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[v,a,b,c] at hp4
  have hzero := (growing_four_frame v a b c hv1 hv9 q K ha
    (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4=[a,b,c,d] at hrest
  have hlow : SevenColumn.carry (v+9) 0=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hrest,hzero,hlow] at htail
  exact ⟨hzero,htail⟩

private theorem three_six_nine_fourteen_growing_low_false
    (u : Nat) (hu : u≤3) (s : List Nat)
    (h : OverflowTail [6,9,14,u] s 12 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,z,_s4,_hs3,_hd,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨haeq,halow⟩ := growing_source_balance 3 3 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  obtain ⟨hbeq,hblow⟩ := growing_source_balance 3 6 p b q r
    (by decide) (by decide) hp hb hq hr hy1 he1 hy2
  rw [halow,hblow,hbeq] at he2
  rw [hbeq] at hy2
  obtain ⟨hceq,hclow⟩ := growing_source_balance 6 8 q c r z
    (by decide) (by decide) hq hc hr hz hy2 he2 hy3
  rw [halow,hblow,hclow,hceq] at he3
  rw [hceq] at hy3
  have hbound := growing_output_bounds 8 r u d z hr hz hy3 he3
  omega

theorem actual_three_six_nine_fourteen_low_impossible
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L) (hu : u≤3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,6,9,14,u]) : False := by
  have ha := canonical_admissible _ _ _ hd
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change columnSum d L 1=6 at h1
  change columnSum d L 3=14 at h3
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      subst L
      have hs := ha.2.2.2.1 1 (by decide)
      change columnSum d 5 1=columnSum d 5 3 at hs
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let R := columnSum e K
  have haR : Admissible K R := canonical_admissible _ _ _ he
  change nextWidth R K=L at hw
  have hK5 : 5≤K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hip : wordPrefix (nextColumns R K) 5=[3,6,9,14,u] :=
    (image_five R K L d hL hcols).trans hp
  have ho : DecimalDigits.carry R K=0 :=
    short_forward_nongrowing 3 [6,9,14,u] (by decide) (by decide)
      (three_six_nine_fourteen_growing_low_false u hu)
      R K haR (by change 5≤K; exact hK5) hip
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip
  change wordPrefix (nextColumns R K) 4=[3,6,9,14] at hip4
  have hno := nongrowing_prefix R K 4 [3,6,9,14] haR (by omega) ho hip4
  obtain ⟨_rest,hs⟩ :=
    (capSixEightPrior% three_six_nongrowing_one_thirteen) 9 14 _ hno
  have hR0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hR1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  change columnSum e K 0=1 at hR0
  change columnSum e K 1=13 at hR1
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e htime (by omega) he hR0 (by omega)

private theorem nine_lower_zero_reverse_one
    (a z : Nat) (ha : a<19) (hz : z<2)
    (hc : SevenColumn.carry a z=1)
    (he : 9=SevenColumn.lowDigit a 0+SevenColumn.lowDigit a z) :
    (a=9 ∧ z=1 ∧ SevenColumn.carry a 0=0) ∨
    (a=14 ∧ z=1 ∧ SevenColumn.carry a 0=1) := by
  have hsum : 10≤a+z := by
    unfold SevenColumn.carry at hc
    omega
  by_cases ha9 : a=9
  · have hz1 : z=1 := by omega
    exact Or.inl ⟨ha9,hz1,by
      simp only [ha9,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]⟩
  · have ha10 : 10≤a := by omega
    have hsmall : a+z<20 := by omega
    simp only [SevenColumn.lowDigit,Nat.add_zero] at he
    have ha14 : a=14 := by omega
    have hz1 : z=1 := by omega
    exact Or.inr ⟨ha14,hz1,by
      simp only [ha14,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]⟩

private theorem low_fifth_source_at_most_three
    (u a z : Nat) (hu : u≤8) (hz : z<2)
    (hc : SevenColumn.carry a z=0)
    (he : u=SevenColumn.lowDigit a 1+SevenColumn.lowDigit a z) :
    a≤3 := by
  have hsum : a+z<10 := by
    unfold SevenColumn.carry at hc
    omega
  by_cases ha9 : a=9
  · have hz0 : z=0 := by omega
    have he9 : u=9 := by
      simpa only [ha9,hz0,SevenColumn.lowDigit,
        Nat.reduceAdd,Nat.reduceMod] using he
    omega
  · have hsmall : a+1<10 := by omega
    have hm1 := Nat.mod_eq_of_lt hsmall
    have hmz := Nat.mod_eq_of_lt hsum
    simp only [SevenColumn.lowDigit,hm1,hmz] at he
    omega

private theorem six_thirteen_nine_eight_nongrowing_source
    (u : Nat) (hu : u≤8) (s : List Nat)
    (h : NoOverflow [6,13,9,8,u] s 0 0) :
    (∃ a rest, a≤3 ∧ s=3::6::9::14::a::rest) ∨
    (∃ rest, s=3::6::14::rest) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 6 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha03 : a0=3 := by simpa using hfirst
  have hz00 : z0=0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 13 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha16 : a1=6 := by simpa using hsecond
  have hz11 : z1=1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  rcases nine_lower_zero_reverse_one a2 z2 ha2 hz2 hy2 he2 with
    ⟨ha29,hz21,hlow2⟩ | ⟨ha214,_hz21,_hlow2⟩
  · rw [hlow2,hz21] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hfourth,hport3,hlow3⟩ :=
      nongrowing_inverse_unique 8 a3 0 1 z3
        (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
    have ha314 : a3=14 := by simpa using hfourth
    have hz30 : z3=0 := by simpa using hport3
    rw [hlow3,hz30] at tail3
    obtain ⟨a4,z4,s5,hs4,_ha4,hz4,hy4,he4,_tail4⟩ := nongrowing_uncons tail3
    have ha4 := low_fifth_source_at_most_three u a4 z4 hu hz4 hy4 he4
    exact Or.inl ⟨a4,s5,ha4,by
      rw [hs0,hs1,hs2,hs3,hs4,ha03,ha16,ha29,ha314]⟩
  · exact Or.inr ⟨s3,by rw [hs0,hs1,hs2,ha03,ha16,ha214]⟩

private theorem six_thirteen_nine_eight_growing_source
    (u : Nat) (s : List Nat)
    (h : OverflowTail [13,9,8,u] s 15 1 1) :
    ∃ p q r D, p<2 ∧ q<2 ∧ r<2 ∧ D<19 ∧
      s=[7+9*p,2+9*q,6+9*r,D] ∧ 5≤u ∧
      (u=8 → ∃ z, z<2 ∧ D=2+9*z) := by
  obtain ⟨a,p,_s1,hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,r,_s3,hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨haeq,halow⟩ := growing_source_balance 6 7 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  obtain ⟨hbeq,hblow⟩ := growing_source_balance 7 2 p b q r
    (by decide) (by decide) hp hb hq hr hy1 he1 hy2
  rw [halow,hblow,hbeq] at he2
  rw [hbeq] at hy2
  obtain ⟨hceq,hclow⟩ := growing_source_balance 2 6 q c r z
    (by decide) (by decide) hq hc hr hz hy2 he2 hy3
  rw [halow,hblow,hclow,hceq] at he3
  rw [hceq] at hy3
  have hbound := growing_output_bounds 6 r u D z hr hz hy3 he3
  cases tail3 with
  | nil terminal =>
    obtain ⟨n,hn,hy4⟩ := terminal
    have hfinal : u=8 → ∃ z, z<2 ∧ D=2+9*z := by
      intro hu8
      rw [hu8] at he3
      obtain ⟨hDeq,_hDlow⟩ := growing_source_balance 6 2 r D z n
        (by decide) (by decide) hr hD hz hn hy3 he3 hy4
      exact ⟨z,hz,hDeq⟩
    exact ⟨p,q,r,D,hp,hq,hr,hD,
      by rw [hs0,hs1,hs2,hs3,haeq,hbeq,hceq],by omega,hfinal⟩

theorem actual_six_thirteen_nine_eight_low_fifth_growing_predecessor
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L) (hu : u≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,13,9,8,u]) :
    ∃ e K p q r D,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      p<2 ∧ q<2 ∧ r<2 ∧ D<19 ∧
      wordPrefix (columnSum e K) 5=[15,7+9*p,2+9*q,6+9*r,D] ∧
      5≤u ∧ (u=8 → ∃ z, z<2 ∧ D=2+9*z) := by
  have ha := canonical_admissible _ _ _ hd
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change columnSum d L 1=13 at h1
  change columnSum d L 3=8 at h3
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      subst L
      have hs := ha.2.2.2.1 1 (by decide)
      change columnSum d 5 1=columnSum d 5 3 at hs
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let R := columnSum e K
  have haR : Admissible K R := canonical_admissible _ _ _ he
  change nextWidth R K=L at hw
  have hK5 : 5≤K := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hip : wordPrefix (nextColumns R K) 5=[6,13,9,8,u] :=
    (image_five R K L d hL hcols).trans hp
  by_cases hzero : DecimalDigits.carry R K=0
  · have hno := nongrowing_prefix R K 5 [6,13,9,8,u] haR hK5 hzero hip
    rcases six_thirteen_nine_eight_nongrowing_source u hu _ hno with
      ⟨a,_rest,ha3,hs⟩ | ⟨_rest,hs⟩
    · have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
      have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
      have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
      have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hs
      change columnSum e K 0=3 at h0
      change columnSum e K 1=6 at h1
      change columnSum e K 2=9 at h2
      change columnSum e K 3=14 at h3
      change columnSum e K 4=a at h4
      have hprefix : wordPrefix (columnSum e K) 5=[3,6,9,14,a] := by
        rw [prefix_five,h0,h1,h2,h3,h4]
      exact False.elim (actual_three_six_nine_fourteen_low_impossible
        (t-1) K a e hK5 ha3 he hprefix)
    · have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
      have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
      change columnSum e K 0=3 at h0
      change columnSum e K 1=6 at h1
      change columnSum e K 2=14 at h2
      have hprefix :
          wordPrefix (columnSum e K) 4=[3,6,14,columnSum e K 3] := by
        rw [prefix_four,h0,h1,h2]
      exact False.elim (actual_three_six_large_impossible
        (t-1) K 14 (columnSum e K 3) e hK5 (by decide) he hprefix)
  · have hb := DecimalDigits.carry_bounded R K haR.2.2.1 K (Nat.le_refl K)
    have hmode : DecimalDigits.carry R K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry R K=0 then K else K+1)=L at hw
      rw [if_neg hzero] at hw
      exact hw
    obtain ⟨hhead,htail⟩ := growing_five_frame 6 13 9 8 u
      (by decide) (by decide) R K haR hK5 hmode hip
    obtain ⟨p,q,r,D,hp2,hq2,hr2,hD,hsegment,hu5,hfinal⟩ :=
      six_thirteen_nine_eight_growing_source u _ htail
    have hprefix :
        wordPrefix R 5=[15,7+9*p,2+9*q,6+9*r,D] := by
      change R 0::segment R 1 4=[15,7+9*p,2+9*q,6+9*r,D]
      rw [hhead,hsegment]
    exact ⟨e,K,p,q,r,D,he,hK5,hKL,hw,hcols,hmode,
      hp2,hq2,hr2,hD,hprefix,hu5,hfinal⟩

private theorem four_ten_sixteen_seven_fifteen_growing_source
    (s : List Nat)
    (h : OverflowTail [10,16,7,15] s 13 1 1)
    (hs : s.take 3=[6,9,17]) :
    s=[6,9,17,7] ∨ s=[6,9,17,16] := by
  obtain ⟨a,p,_s1,hs0,_ha,_hp,_hy0,_he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,hs1,_hb,_hq,_hy1,_he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,r,_s3,hs2,_hc,hr,_hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  have ha6 : a=6 := by
    simpa [hs0] using congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hb9 : b=9 := by
    simpa [hs0,hs1] using congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hc17 : c=17 := by
    simpa [hs0,hs1,hs2] using congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hr1 : r=1 := by
    have hc : r=0 ∨ r=1 := by omega
    rcases hc with rfl | rfl
    · simp [ha6,hb9,hc17,SevenColumn.carry,SevenColumn.lowDigit] at he2
    · rfl
  have hy3' : SevenColumn.carry 17 z=1 := by
    simpa only [hc17,hr1] using hy3
  have he3' : 15=SevenColumn.lowDigit D 1+SevenColumn.lowDigit 17 z := by
    simpa only [ha6,hb9,hc17,SevenColumn.carry,
      Nat.reduceAdd,Nat.reduceDiv] using he3
  cases tail3 with
  | nil terminal =>
    obtain ⟨n,hn,hy4⟩ := terminal
    obtain ⟨hDeq,_hDlow⟩ := growing_source_balance 8 7 1 D z n
      (by decide) (by decide) (by decide) hD hz hn hy3' he3' hy4
    have hz01 : z=0 ∨ z=1 := by omega
    rcases hz01 with rfl | rfl
    · exact Or.inl (by simpa [hs0,hs1,hs2,hs3,ha6,hb9,hc17] using hDeq)
    · exact Or.inr (by simpa [hs0,hs1,hs2,hs3,ha6,hb9,hc17] using hDeq)

private theorem thirteen_six_nine_seventeen_fifth_source
    (v : Nat) (s : List Nat)
    (h : NoOverflow [13,6,9,17,v] s 0 0)
    (hs : s.take 4=[6,13,9,8]) (hv : v=7 ∨ v=16) :
    (v=7 ∧ s=[6,13,9,8,3]) ∨ (v=16 ∧ s=[6,13,9,8,8]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 13 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha06 : a0=6 := by simpa using hfirst
  have hz01 : z0=1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 6 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha113 : a1=13 := by simpa using hsecond
  have hz10 : z1=0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,_ha2,hz2,hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  have ha29 : a2=9 := by
    simpa [hs0,hs1,hs2] using congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hz20 : z2=0 := by
    have hcases : z2=0 ∨ z2=1 := by omega
    rcases hcases with rfl | rfl
    · rfl
    · simp [ha29,SevenColumn.carry] at hy2
  have hlow2 : SevenColumn.carry a2 1=1 := by
    simp [ha29,SevenColumn.carry]
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfourth,hport3,hlow3⟩ :=
    nongrowing_inverse_unique 17 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha38 : a3=8 := by simpa using hfourth
  have hz30 : z3=0 := by simpa using hport3
  rw [hlow3,hz30] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  rcases hv with rfl | rfl
  · obtain ⟨hfifth,_hport4,_hlow4⟩ :=
      nongrowing_inverse_unique 7 a4 0 0 z4
        (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 he4
    have ha43 : a4=3 := by simpa using hfifth
    cases tail4
    exact Or.inl ⟨rfl,by rw [hs0,hs1,hs2,hs3,hs4,ha06,ha113,ha29,ha38,ha43]⟩
  · obtain ⟨hfifth,_hport4,_hlow4⟩ :=
      nongrowing_inverse_unique 16 a4 0 0 z4
        (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 he4
    have ha48 : a4=8 := by simpa using hfifth
    cases tail4
    exact Or.inr ⟨rfl,by rw [hs0,hs1,hs2,hs3,hs4,ha06,ha113,ha29,ha38,ha48]⟩

theorem actual_four_ten_sixteen_seven_fifteen_three_predecessors
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,10,16,7,15]) :
    ∃ e K f H g J p q r z,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ 5≤H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,13,9,8] ∧
      wordPrefix (columnSum e K) 5=[13,6,9,17,16] ∧
      wordPrefix (columnSum f H) 5=[6,13,9,8,8] ∧
      Canonical (orbit 196 (((t-1)-1)-1)) g J ∧ 5≤J ∧ J+1=H ∧
      nextWidth (columnSum g J) J=H ∧
      (∀ i, i<H → nextColumns (columnSum g J) J i=columnSum f H i) ∧
      DecimalDigits.carry (columnSum g J) J=1 ∧
      p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧
      wordPrefix (columnSum g J) 5=
        [15,7+9*p,2+9*q,6+9*r,2+9*z] := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[4,10,16,7] at hp4
  obtain ⟨e,K,f,H,he,hK,hKL,hwE,hcolsE,hoE,hpE,
    hf,hH,hHK,hwF,hcolsF,hoF,hpF⟩ :=
    actual_four_ten_sixteen_seven_two_predecessors t L d hL hd hp4
  let T := columnSum e K
  let U := columnSum f H
  have haT : Admissible K T := canonical_admissible _ _ _ he
  have haU : Admissible H U := canonical_admissible _ _ _ hf
  have hipE : wordPrefix (nextColumns T K) 5=[4,10,16,7,15] :=
    (image_five T K L d hL hcolsE).trans hp
  obtain ⟨_hT0,htailE⟩ := growing_five_frame 4 10 16 7 15
    (by decide) (by decide) T K haT hK hoE hipE
  have hfirst : (segment T 1 4).take 3=[6,9,17] := by
    have hh := congrArg List.tail hpE
    change [T 1,T 2,T 3]=[6,9,17] at hh
    change [T 1,T 2,T 3]=[6,9,17]
    exact hh
  have hsegments := four_ten_sixteen_seven_fifteen_growing_source
    _ htailE hfirst
  have hT4 : T 4=7 ∨ T 4=16 := by
    rcases hsegments with hs | hs
    · have h4 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
      change T 4=7 at h4
      exact Or.inl h4
    · have h4 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
      change T 4=16 at h4
      exact Or.inr h4
  have hT0 := congrArg (fun xs : List Nat => xs.getD 0 0) hpE
  have hT1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpE
  have hT2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpE
  have hT3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpE
  change T 0=13 at hT0
  change T 1=6 at hT1
  change T 2=9 at hT2
  change T 3=17 at hT3
  have hT5 : wordPrefix T 5=[13,6,9,17,T 4] := by
    rw [prefix_five,hT0,hT1,hT2,hT3]
  have hipF : wordPrefix (nextColumns U H) 5=[13,6,9,17,T 4] :=
    (image_five U H K e hK hcolsF).trans hT5
  have hno := nongrowing_prefix U H 5 [13,6,9,17,T 4] haU hH hoF hipF
  have hUfirst : (wordPrefix U 5).take 4=[6,13,9,8] := by
    change wordPrefix U 4=[6,13,9,8]
    exact hpF
  rcases thirteen_six_nine_seventeen_fifth_source (T 4) _ hno hUfirst hT4 with
    ⟨_hT47,hU5⟩ | ⟨hT416,hU5⟩
  · obtain ⟨_g,_J,_p,_q,_r,_D,_hg,_hJ,_hJH,_hwG,_hcolsG,
      _hoG,_hp,_hq,_hr,_hD,_hpG,hu5,_hfinal⟩ :=
      actual_six_thirteen_nine_eight_low_fifth_growing_predecessor
        ((t-1)-1) H 3 f hH (by decide) hf hU5
    omega
  · obtain ⟨g,J,p,q,r,D,hg,hJ,hJH,hwG,hcolsG,hoG,
      hp2,hq2,hr2,_hD,hpG,_hu5,hfinal⟩ :=
      actual_six_thirteen_nine_eight_low_fifth_growing_predecessor
        ((t-1)-1) H 8 f hH (by decide) hf hU5
    obtain ⟨z,hz2,hDz⟩ := hfinal rfl
    have hpE5 : wordPrefix (columnSum e K) 5=[13,6,9,17,16] := by
      simpa only [hT416] using hT5
    have hpG5 : wordPrefix (columnSum g J) 5=
        [15,7+9*p,2+9*q,6+9*r,2+9*z] := by
      simpa only [hDz] using hpG
    exact ⟨e,K,f,H,g,J,p,q,r,z,he,hK,hKL,hwE,hcolsE,hoE,hpE,
      hf,hH,hHK,hwF,hcolsF,hoF,hpF,hpE5,hU5,hg,hJ,hJH,hwG,hcolsG,hoG,
      hp2,hq2,hr2,hz2,hpG5⟩

end CapActualSixThirteenNineEightFifth

#print axioms CapActualSixThirteenNineEightFifth.actual_three_six_nine_fourteen_low_impossible
#print axioms CapActualSixThirteenNineEightFifth.actual_six_thirteen_nine_eight_low_fifth_growing_predecessor
#print axioms CapActualSixThirteenNineEightFifth.actual_four_ten_sixteen_seven_fifteen_three_predecessors
