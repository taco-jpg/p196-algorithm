import Lean
import P196.Actual196SixTwelveFourteenNineHistory
import P196.Actual196ThirteenFiveNineNineEarlierHistory
import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction

/-!
The two retained actual ancestors of [6,12,14,9] each have a growing
incoming step. The SAME [3,6,7,4] source retains [12,3+9*a,4+9*b,9*c]
with c <= b. The SAME [7,13,8,5] source retains
[16,6+9*a,2+9*b,3+9*c]. Both original modes and every old witness remain.
All scalar source balances and the two mode guards reuse existing APIs.
-/
namespace Actual196SixTwelveFourteenNineGrowingContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196SixTwelveFourteenNineHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sixTwelveEarlier%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196ThirteenFiveNineNineEarlierHistory
    (`Actual196ThirteenFiveNineNineEarlierHistory ++ n.getId)))

macro "sixTwelveFrame%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixTwelveFourteenNineHistory
    (`Actual196SixTwelveFourteenNineHistory ++ n.getId)))

private theorem three_six_seven_four_growing_source
    (s : List Nat) (h : OverflowTail [6,7,4] s 12 1 1) :
    ∃ a b c n, a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ c≤b ∧
      s=[3+9*a,4+9*b,9*c] ∧
      SevenColumn.carry (3+9*a) 1=a ∧
      SevenColumn.carry (4+9*b) a=b ∧
      SevenColumn.carry (9*c) b=c ∧
      SevenColumn.carry (9*c) n=c := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 3 3 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBc⟩ := growing_source_balance 3 4 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [hAc,hBc,hBeq] at he2
  rw [hBeq] at hy2
  obtain ⟨hCeq,hCc⟩ := growing_zero_balance 4 b C c n
    hb hC hc hn hy2 he2 hy3
  have hCeq' : C=9*c := by simpa only [Nat.zero_add] using hCeq
  rw [hAeq] at hAc
  rw [hBeq] at hBc
  rw [hCeq'] at hCc hy3
  have hcb : c≤b := by
    have hcarry := hCc
    unfold SevenColumn.carry at hcarry
    omega
  cases tail2
  exact ⟨a,b,c,n,ha,hb,hc,hn,hcb,
    by rw [hs0,hs1,hs2,hAeq,hBeq,hCeq'],hAc,hBc,hCc,hy3⟩

def ThreeSixSevenFourGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ 6≤L ∧ wordPrefix (columnSum d L) 4=[3,6,7,4] ∧
    ∃ (e : Nat → Nat) (K a b c n : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧
    K+1=L ∧ nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ c≤b ∧
    wordPrefix (columnSum e K) 4=[12,3+9*a,4+9*b,9*c] ∧
    OverflowTail [6,7,4] (segment (columnSum e K) 1 3) 12 1 1 ∧
    SevenColumn.carry (3+9*a) 1=a ∧
    SevenColumn.carry (4+9*b) a=b ∧
    SevenColumn.carry (9*c) b=c ∧
    SevenColumn.carry (9*c) n=c

private theorem actual_three_six_seven_four_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,6,7,4]) :
    ThreeSixSevenFourGrowingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hm⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_four q K L d (by omega) hm).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 4 [3,6,7,4] ha (by omega) ho hip
    obtain ⟨h0,h1⟩ := (sixTwelveEarlier% three_six_nongrowing_head) 4 _ hno
    change columnSum e K 0=1 at h0
    change columnSum e K 1=13 at h1
    have htp := actual_width_four_positive (t-1) K e (by omega) he
    exact False.elim (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
      (t-1) K e htp (by omega) he h0 (by omega))
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho] using hw
    obtain ⟨h0,htail⟩ := growing_four_frame 3 6 7 4
      (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨a,b,c,n,hab,hbb,hcb,hn,hcbound,hshape,hAc,hBc,hCc,hterminal⟩ :=
      three_six_seven_four_growing_source _ htail
    have hsource : wordPrefix q 4=[12,3+9*a,4+9*b,9*c] := by
      change q 0 :: segment q 1 3=_
      rw [h0,hshape]
    exact ⟨ht,hL,hp,e,K,a,b,c,n,he,hK,by omega,hKL,hw,hm,ho1,
      hab,hbb,hcb,hn,hcbound,hsource,htail,hAc,hBc,hCc,hterminal⟩

private theorem seven_thirteen_eight_five_growing_source
    (s : List Nat) (h : OverflowTail [13,8,5] s 16 1 1) :
    ∃ a b c n, a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧
      s=[6+9*a,2+9*b,3+9*c] ∧
      SevenColumn.carry (6+9*a) 1=a ∧
      SevenColumn.carry (2+9*b) a=b ∧
      SevenColumn.carry (3+9*c) b=c ∧
      SevenColumn.carry (3+9*c) n=c := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 7 6 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBc⟩ := growing_source_balance 6 2 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [hAc,hBc,hBeq] at he2
  rw [hBeq] at hy2
  obtain ⟨hCeq,hCc⟩ := growing_source_balance 2 3 b C c n
    (by decide) (by decide) hb hC hc hn hy2 he2 hy3
  rw [hAeq] at hAc
  rw [hBeq] at hBc
  rw [hCeq] at hCc hy3
  cases tail2
  exact ⟨a,b,c,n,ha,hb,hc,hn,
    by rw [hs0,hs1,hs2,hAeq,hBeq,hCeq],hAc,hBc,hCc,hy3⟩

def SevenThirteenEightFiveGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ 6≤L ∧ wordPrefix (columnSum d L) 4=[7,13,8,5] ∧
    ∃ (e : Nat → Nat) (K a b c n : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧
    K+1=L ∧ nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 4=[16,6+9*a,2+9*b,3+9*c] ∧
    OverflowTail [13,8,5] (segment (columnSum e K) 1 3) 16 1 1 ∧
    SevenColumn.carry (6+9*a) 1=a ∧
    SevenColumn.carry (2+9*b) a=b ∧
    SevenColumn.carry (3+9*c) b=c ∧
    SevenColumn.carry (3+9*c) n=c

private theorem actual_seven_thirteen_eight_five_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,13,8,5]) :
    SevenThirteenEightFiveGrowingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,_hK,hKL,hw,hm,ho,h0,htail⟩ :=
    (sixTwelveFrame% actual_seven_large_growing_frame)
      t L 13 8 5 d (by omega) (by decide) (by decide) hd hp
  obtain ⟨a,b,c,n,hab,hbb,hcb,hn,hshape,hAc,hBc,hCc,hterminal⟩ :=
    seven_thirteen_eight_five_growing_source _ htail
  have hsource : wordPrefix (columnSum e K) 4=[16,6+9*a,2+9*b,3+9*c] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 3=_
    rw [h0,hshape]
  exact ⟨ht,hL,hp,e,K,a,b,c,n,he,by omega,by omega,hKL,hw,hm,ho,
    hab,hbb,hcb,hn,hsource,htail,hAc,hBc,hCc,hterminal⟩

def SixTwelveFourteenNineGrowingContinuation
    (t L : Nat) (d : Nat → Nat) : Prop :=
  SixTwelveFourteenNineHistory t L d ∧
  (0<t ∧ 7≤L ∧ wordPrefix (columnSum d L) 4=[6,12,14,9] ∧
    ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[3,6,7,4] ∧
      NoOverflow [6,12,14,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      ThreeSixSevenFourGrowingHistory (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[15,6,17,10] ∧
      OverflowTail [12,14,9] (segment (columnSum e K) 1 3) 15 1 1 ∧
      ∃ (n : Nat) (f : Nat → Nat) (J : Nat),
        n<2 ∧ SevenColumn.carry 6 1=0 ∧ SevenColumn.carry 17 0=1 ∧
        SevenColumn.carry 10 1=1 ∧ SevenColumn.carry 10 n=1 ∧
        6≤J ∧ (t-1)-1<t-1 ∧
        SameNongrowingFourStep (t-1) K e f J [15,6,17,10] [7,13,8,5] ∧
        SevenThirteenEightFiveGrowingHistory ((t-1)-1) J f)))

theorem actual_six_twelve_fourteen_nine_growing_continuation
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,12,14,9]) :
    SixTwelveFourteenNineGrowingContinuation t L d := by
  have old := actual_six_twelve_fourteen_nine_history t L d hL hd hp
  refine ⟨old,?_⟩
  rcases old with ⟨ht,hL7,hpold,e,K,he,hK,hage,hw,hm,hmode⟩
  rcases hmode with hng | hg
  · rcases hng with ⟨ho,hKL,hpre,hno⟩
    have hnext := actual_three_six_seven_four_growing_history (t-1) K e hK he hpre
    exact ⟨ht,hL7,hpold,e,K,he,hK,hage,hw,hm,
      Or.inl ⟨ho,hKL,hpre,hno,hnext⟩⟩
  · rcases hg with ⟨ho,hKL,hpre,htail,n,f,J,hn,hca,hcb,hcc,hct,hJ,hage2,hstep⟩
    have hf := hstep.1
    have hfp : wordPrefix (columnSum f J) 4=[7,13,8,5] :=
      hstep.2.2.2.2.2.2.1
    have hnext := actual_seven_thirteen_eight_five_growing_history
      ((t-1)-1) J f hJ hf hfp
    exact ⟨ht,hL7,hpold,e,K,he,hK,hage,hw,hm,
      Or.inr ⟨ho,hKL,hpre,htail,n,f,J,hn,hca,hcb,hcc,hct,hJ,hage2,hstep,hnext⟩⟩

#print axioms actual_six_twelve_fourteen_nine_growing_continuation

end Actual196SixTwelveFourteenNineGrowingContinuation
