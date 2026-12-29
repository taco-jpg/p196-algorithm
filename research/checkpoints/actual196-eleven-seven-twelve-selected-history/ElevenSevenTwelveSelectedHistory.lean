import P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection

/-! SOURCE_ONLY_UNCOMPILED. SAME actual predecessor continuation of the
accepted high 2910 source. Existing actual exclusions are imported directly. -/
namespace P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "upper513[" n:ident "]" : term => do
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion
    (`P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion ++ n.getId))

private theorem inverse_eleven_seven_twelve_zero (s : List Nat)
    (h : NoOverflow [11,7,12,0] s 0 0) : s=[5,13,15,9] := by
  have computed : noOverflowPred [11,7,12,0] 0 0=[[5,13,15,9]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

private theorem inverse_five_thirteen_fifteen_nine (s : List Nat)
    (h : NoOverflow [5,13,15,9] s 0 0) :
    s=[2,16,17,4] ∨ s=[2,16,17,9] := by
  have computed : noOverflowPred [5,13,15,9] 0 0=
      [[2,16,17,4],[2,16,17,9]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  simpa only [List.mem_cons,List.mem_singleton] using mem

private theorem inverse_two_sixteen_seventeen_nine (s : List Nat)
    (h : NoOverflow [2,16,17,9] s 0 0) :
    s=[1,8,8,9] ∨ s=[1,8,8,14] := by
  have computed : noOverflowPred [2,16,17,9] 0 0=
      [[1,8,8,9],[1,8,8,14]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  simpa only [List.mem_cons,List.mem_singleton] using mem

private theorem five_thirteen_fifteen_nine_selected_step
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,13,15,9]) :
    ∃ e K, SameNongrowingFourStep k W d e K [5,13,15,9] [2,16,17,9] := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  change nextWidth q K=W at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 5≤K := by omega
  have image := (image_four q K W d (by omega) join).trans hprefix
  have zero : DecimalDigits.carry q K=0 := by
    by_cases flat : DecimalDigits.carry q K=0
    · exact flat
    · have bound := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      have grow : DecimalDigits.carry q K=1 := by omega
      obtain ⟨p,z,hp,hz,word⟩ := upper513[five_thirteen_fifteen_growing_prefix]
        q K 9 ad (by omega) grow image
      exact False.elim (Actual196FourteenSourceNineReturnSlice.actual_fourteen_eight_middle_impossible
        (k-1) K 7 p z e room (by decide) (by decide) hp hz can word)
  have same : K=W := by simpa [nextWidth,zero] using next
  have rel := nongrowing_prefix q K 4 [5,13,15,9] ad (by omega) zero image
  have word : wordPrefix q 4=[2,16,17,9] := by
    rcases inverse_five_thirteen_fifteen_nine _ rel with low | high
    · exact False.elim (upper513[actual_two_sixteen_seventeen_middle_impossible]
        (k-1) K 4 e room (by decide) (by decide) can low)
    · exact high
  exact ⟨e,K,can,same,next,join,zero,hprefix,word,rel⟩

private theorem two_sixteen_seventeen_nine_selected_step
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[2,16,17,9]) :
    ∃ e K, SameNongrowingFourStep k W d e K [2,16,17,9] [1,8,8,9] := by
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,16,17,9] → DecimalDigits.carry q K=0 := by
    intro q K ad room image
    have dead : ∀ s, OverflowTail [16,17,9] s 11 1 1 → False := by
      intro s rel
      obtain ⟨A,p,_rest,_word,_hA,hp,_hy,hv,_tail⟩ := overflow_uncons rel
      simp only [SevenColumn.lowDigit] at hv
      have digit : (A+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
    exact short_forward_nongrowing 2 [16,17,9] (by decide) (by decide)
      dead q K ad (by change 4≤K; exact room) image
  obtain ⟨e,K,can,same,next,join,zero,rel⟩ := actual_nongrowing_four_relation
    k W 2 16 17 9 d hW hcanon hprefix mode
  have word : wordPrefix (columnSum e K) 4=[1,8,8,9] := by
    rcases inverse_two_sixteen_seventeen_nine _ rel with low | high
    · exact low
    · exact False.elim (Actual196FourteenSourceNineReturnSlice.actual_one_eight_eight_large_impossible
        (k-1) K 14 e (by omega) (by decide) can high)
  exact ⟨e,K,can,same,next,join,zero,hprefix,word,rel⟩

private theorem one_eight_eight_nine_room
    (W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,8,8,9]) : 8≤W := by
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  change columnSum d W 2=8 at third
  change columnSum d W 3=9 at fourth
  by_cases large : 8≤W
  · exact large
  · have casesW : W=6 ∨ W=7 := by omega
    rcases casesW with six | seven
    · simp only [columnSum,reflected,six,Nat.reduceSub] at third fourth
      omega
    · simp only [columnSum,reflected,seven,Nat.reduceSub] at fourth
      omega

def ElevenSevenTwelveHistory (k W : Nat) (d : Nat → Nat) : Prop :=
  columnSum d W 3=0 ∧ 8≤W ∧ 4≤k ∧
  ∃ (p : Nat → Nat) (L : Nat) (q : Nat → Nat) (R : Nat) (s : Nat → Nat) (J : Nat),
    SameNongrowingFourStep k W d p L [11,7,12,0] [5,13,15,9] ∧
    SameNongrowingFourStep (k-1) L p q R [5,13,15,9] [2,16,17,9] ∧
    SameNongrowingFourStep ((k-1)-1) R q s J [2,16,17,9] [1,8,8,9]

theorem actual196_eleven_seven_twelve_selected_history
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[11,7,12]) :
    ElevenSevenTwelveHistory k W d := by
  have fourth := FiveThirteenFifteenUpperExclusion.actual196_eleven_seven_twelve_fourth_zero
    k W d hW hcanon hprefix
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  change columnSum d W 0=11 at h0
  change columnSum d W 1=7 at h1
  change columnSum d W 2=12 at h2
  have four : wordPrefix (columnSum d W) 4=[11,7,12,0] := by
    rw [prefix_four,h0,h1,h2,fourth]
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[11,7,12,0] → DecimalDigits.carry q K=0 := by
    intro q K ad _room image
    have head := congrArg (fun xs : List Nat => xs.getD 0 0) image
    change nextColumns q K 0=11 at head
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨p,L,canP,sameP,nextP,joinP,zeroP,relP⟩ :=
    actual_nongrowing_four_relation k W 11 7 12 0 d (by omega) hcanon four mode
  have wordP := inverse_eleven_seven_twelve_zero _ relP
  obtain ⟨q,R,stepQ⟩ := five_thirteen_fifteen_nine_selected_step
    (k-1) L p (by omega) canP wordP
  have keepQ := stepQ
  obtain ⟨canQ,sameQ,_nextQ,_joinQ,_zeroQ,_currentQ,wordQ,_relQ⟩ := stepQ
  obtain ⟨s,J,stepS⟩ := two_sixteen_seventeen_nine_selected_step
    ((k-1)-1) R q (by omega) canQ wordQ
  have keepS := stepS
  obtain ⟨canS,sameS,_nextS,_joinS,_zeroS,_currentS,wordS,_relS⟩ := stepS
  have eight := one_eight_eight_nine_room J s (by omega) wordS
  have olderClock := actual_width_four_positive (((k-1)-1)-1) J s (by omega) canS
  exact ⟨fourth,by omega,by omega,p,L,q,R,s,J,
    ⟨canP,sameP,nextP,joinP,zeroP,four,wordP,relP⟩,keepQ,keepS⟩

theorem actual196_two_nine_ten_deeper_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3 = [2,9,10]) :
    4 ≤ k ∧ 6 ≤ W ∧ 3 ≤ columnSum d W 3 ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧
      L+1 = W ∧ 5 ≤ L ∧ 3 ≤ k-1 ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum p L) 3 = [11,7,3+9*b] ∧
        carry (columnSum p L) 0 = 0 ∧
        carry (columnSum p L) 1 = 1 ∧
        carry (columnSum p L) 2 = 0 ∧
        carry (columnSum p L) 3 = b ∧
        carry (columnSum p L) (L-1) = 0 ∧
        carry (columnSum p L) (L-2) = b ∧
        carry (columnSum p L) (L-3) = c ∧
        carry (columnSum p L) (L-4) = e ∧
        carry (columnSum p L) 4 = (columnSum p L 3+b)/10 ∧
        c = (columnSum p L 3+e)/10 ∧
        columnSum d W 3 =
          (columnSum p L 3+b)%10+(3+9*b+c)%10 ∧
        (W=6 → b=1 ∧ columnSum p L 3=7 ∧ c=0 ∧ columnSum d W 3=10) ∧
        b=1 ∧ 6≤L ∧ 7≤W ∧ wordPrefix (columnSum p L) 4=[11,7,12,0] ∧
        columnSum p L 3=0 ∧ c=0 ∧ columnSum d W 3=3 ∧
        ElevenSevenTwelveHistory (k-1) L p := by
  have parent := TwoNineTenHighSelection.actual196_two_nine_ten_high_growing_history
    k W d hcanon hprefix
  obtain ⟨clock,room,lower,p,L,can,ad,width,roomP,clockP,next,join,one,
    b,c,e,hb,hc,he,word,zero,oneLow,zeroLow,bitLow,far1,far2,far3,far4,
    low4,reverse,emitted,corner,bOne,six,seven,four,zeroFourth,cZero,three⟩ := parent
  have high : wordPrefix (columnSum p L) 3=[11,7,12] := by
    simpa only [bOne,Nat.reduceMul,Nat.reduceAdd] using word
  have deeper := actual196_eleven_seven_twelve_selected_history (k-1) L p six can high
  exact ⟨clock,room,lower,p,L,can,ad,width,roomP,clockP,next,join,one,
    b,c,e,hb,hc,he,word,zero,oneLow,zeroLow,bitLow,far1,far2,far3,far4,
    low4,reverse,emitted,corner,bOne,six,seven,four,zeroFourth,cZero,three,deeper⟩

end P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory.actual196_eleven_seven_twelve_selected_history
#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory.actual196_two_nine_ten_deeper_history
