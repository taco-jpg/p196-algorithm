import P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection
import P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion
import P196.Actual196NongrowthAdjacency.OneEightSevenTenExclusion

/-! SOURCE_ONLY_UNCOMPILED. Generic actual1173 exclusion with arbitrary fourth
coefficient. Every inverse row is the SAME actual predecessor supplied by the
original reverse-add semantics. Existing exclusions are used directly. -/
namespace P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_fourteen_eight_three_family_impossible
    (k W p z : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hp : p<2) (hz : z<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,8+9*p,3+9*z]) : False := by
  obtain ⟨_pOne,_zZero,e,K,can,_ad,same,_next,_join,_zero,word⟩ :=
    FourteenEightThreeSelection.actual196_fourteen_eight_three_selected_predecessor
      k W p z d hW hp hz hcanon hprefix
  exact SevenEightElevenExclusion.actual196_seven_eight_eleven_impossible
    (k-1) K e (by omega) can word

private theorem inverse_two_sixteen_fifteen
    (v : Nat) (s : List Nat) (h : NoOverflow [2,16,15,v] s 0 0) :
    ∃ D, 9≤D ∧ s=[1,8,7,D] := by
  obtain ⟨A,B,C,D,p,q,r,z,word,hA,hB,hC,_hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,_hv3⟩ := nongrowing_four_view 2 16 15 v s h
  have first := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have a : A=1 := by simpa only [Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd] using first.1
  have pZero : p=0 := by simpa only [Nat.reduceSub,Nat.reduceMod] using first.2.1
  have lowerA : SevenColumn.carry A 0=0 := first.2.2
  have reverseB : SevenColumn.carry B q=0 := by simpa only [pZero] using hy1
  have outputB : 16=lowDigit B 0+lowDigit B q := by simpa only [lowerA] using hv1
  have second := nongrowing_inverse_unique 16 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq reverseB outputB
  have b : B=8 := by simpa only [Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd] using second.1
  have qZero : q=0 := by simpa only [Nat.reduceSub,Nat.reduceMod] using second.2.1
  have lowerB : SevenColumn.carry B 0=0 := second.2.2
  have reverseC : SevenColumn.carry C r=0 := by simpa only [qZero] using hy2
  have outputC : 15=lowDigit C 0+lowDigit C r := by simpa only [lowerA,lowerB] using hv2
  have third := nongrowing_inverse_unique 15 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr reverseC outputC
  have c : C=7 := by simpa only [Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd] using third.1
  have rOne : r=1 := by simpa only [Nat.reduceSub,Nat.reduceMod] using third.2.1
  have large : 9≤D := by
    simp only [SevenColumn.carry] at hy3
    omega
  exact ⟨D,large,by simpa only [a,b,c] using word⟩

theorem actual196_two_sixteen_fifteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[2,16,15]) : False := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change columnSum d W 0=2 at h0
  change columnSum d W 1=16 at h1
  change columnSum d W 2=15 at h2
  have four : wordPrefix (columnSum d W) 4=[2,16,15,columnSum d W 3] := by
    rw [prefix_four,h0,h1,h2]
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,16,15,columnSum d W 3] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    have dead : ∀ s, OverflowTail [16,15,columnSum d W 3] s 11 1 1 → False := by
      intro s rel
      obtain ⟨A,p,_rest,_word,_hA,hp,_hy,hv,_tail⟩ := overflow_uncons rel
      simp only [SevenColumn.lowDigit] at hv
      have digit : (A+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
    exact short_forward_nongrowing 2 [16,15,columnSum d W 3]
      (by decide) (by decide) dead q K ad (by change 4≤K; exact room) image
  obtain ⟨e,K,can,same,_next,_join,_zero,relation⟩ :=
    actual_nongrowing_four_relation k W 2 16 15 (columnSum d W 3) d
      hW hcanon four mode
  obtain ⟨D,large,word⟩ := inverse_two_sixteen_fifteen (columnSum d W 3) _ relation
  by_cases nine : D=9
  · exact Actual196FourteenSourceNineReturnSlice.actual_one_eight_seven_nine_impossible (k-1) K e (by omega) can
      (by simpa only [nine] using word)
  · by_cases ten : D=10
    · exact OneEightSevenTenExclusion.actual196_one_eight_seven_ten_impossible
        (k-1) K e (by omega) can (by simpa only [ten] using word)
    · exact Actual196FourteenSourceNineReturnSlice.actual_one_eight_seven_large_impossible (k-1) K D e
        (by omega) (by omega) can word

private theorem inverse_five_thirteen_eleven (s : List Nat)
    (h : NoOverflow [5,13,11] s 0 0) : s=[2,16,15] := by
  have computed : noOverflowPred [5,13,11] 0 0=[[2,16,15]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

/-- Scalar counterexample to omitting reverseB; no actual orbit membership. -/
private theorem missing_reverse_port_counterexample :
    (8:Nat)<19 ∧ (13:Nat)<19 ∧ (0:Nat)<2 ∧
    (13:Nat)=(8+1)%10+(14+0)%10 ∧ (8+0)/10=0 ∧
    (11:Nat)=(13+(8+1)/10)%10+(8+0)%10 ∧ (13:Nat)≠3+9*0 := by decide

private theorem growing_five_thirteen_scalar
    (A B p q r : Nat) (_hA : A<19) (_hB : B<19) (hp : p<2) (hq : q<2) (hr : r<2)
    (reverseB : (B+r)/10=q)
    (first : 13=(A+1)%10+(14+p)%10)
    (port : (A+q)/10=p)
    (second : 11=(B+(A+1)/10)%10+(A+q)%10) :
    A=8+9*p ∧ B=3+9*q := by
  have pc : p=0 ∨ p=1 := by omega
  have qc : q=0 ∨ q=1 := by omega
  have rc : r=0 ∨ r=1 := by omega
  rcases pc with rfl | rfl <;> rcases qc with rfl | rfl <;>
    rcases rc with rfl | rfl <;> constructor <;> omega

private theorem growing_five_thirteen_source
    (v : Nat) (s : List Nat) (h : OverflowTail [13,11,v] s 14 1 1) :
    ∃ p q, p<2 ∧ q<2 ∧ s.getD 0 0=8+9*p ∧ s.getD 1 0=3+9*q := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r,hr,hy2⟩ := tail1.outer_carry
  have reverseB : (B+r)/10=q := by simpa only [SevenColumn.carry] using hy2
  have first : 13=(A+1)%10+(14+p)%10 := by
    simpa only [SevenColumn.lowDigit] using hv0
  have port : (A+q)/10=p := by simpa only [SevenColumn.carry] using hy1
  have second : 11=(B+(A+1)/10)%10+(A+q)%10 := by
    simpa only [SevenColumn.lowDigit,SevenColumn.carry] using hv1
  obtain ⟨a,b⟩ := growing_five_thirteen_scalar A B p q r hA hB hp hq hr reverseB first port second
  exact ⟨p,q,hp,hq,by rw [hs0]; exact a,by rw [hs0,hs1]; exact b⟩

theorem actual196_five_thirteen_eleven_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,13,11]) : False := by
  have positive := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,width,join⟩ :=
    ZeroGapASecondActual.previous_columns k W d positive hcanon
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ can
  have maximum : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 4≤K := by omega
  have image3 := (image_three (columnSum e K) K W d (by omega) join).trans hprefix
  by_cases zero : DecimalDigits.carry (columnSum e K) K=0
  · have same : K=W := by simpa [nextWidth,zero] using width
    have relation := nongrowing_prefix (columnSum e K) K 3 [5,13,11]
      ad (by omega) zero image3
    exact actual196_two_sixteen_fifteen_impossible (k-1) K e (by omega) can
      (inverse_five_thirteen_eleven _ relation)
  · have bound := DecimalDigits.carry_bounded
      (columnSum e K) K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry (columnSum e K) K=1 := by omega
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
    change columnSum d W 0=5 at h0
    change columnSum d W 1=13 at h1
    change columnSum d W 2=11 at h2
    have four : wordPrefix (columnSum d W) 4=[5,13,11,columnSum d W 3] := by
      rw [prefix_four,h0,h1,h2]
    have image4 := (image_four (columnSum e K) K W d (by omega) join).trans four
    obtain ⟨headRaw,tailRaw⟩ := growing_four_frame 5 13 11 (columnSum d W 3)
      (by decide) (by decide) (columnSum e K) K ad room one image4
    have head : columnSum e K 0=14 := by simpa only [Nat.reduceAdd] using headRaw
    have tail : OverflowTail [13,11,columnSum d W 3]
        (segment (columnSum e K) 1 3) 14 1 1 := by
      simpa only [Nat.reduceAdd] using tailRaw
    obtain ⟨p,q,hp,hq,second,third⟩ :=
      growing_five_thirteen_source (columnSum d W 3) (segment (columnSum e K) 1 3) tail
    change columnSum e K 1=8+9*p at second
    change columnSum e K 2=3+9*q at third
    have word : wordPrefix (columnSum e K) 3=[14,8+9*p,3+9*q] := by
      rw [prefix_three,head,second,third]
    have five : 5≤K := by
      by_cases large : 5≤K
      · exact large
      · exfalso
        have K4 : K=4 := by omega
        have sym := ad.2.2.2.1 1 (by omega)
        have eq : columnSum e K 1=columnSum e K 2 := by
          simpa only [K4,Nat.reduceSub] using sym
        omega
    exact actual196_fourteen_eight_three_family_impossible (k-1) K p q e five hp hq can word

private theorem inverse_eleven_seven_three (s : List Nat)
    (h : NoOverflow [11,7,3] s 0 0) : s=[5,13,11] := by
  have computed : noOverflowPred [11,7,3] 0 0=[[5,13,11]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

theorem actual196_eleven_seven_three_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[11,7,3]) : False := by
  have positive := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,width,join⟩ :=
    ZeroGapASecondActual.previous_columns k W d positive hcanon
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ can
  have maximum : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 4≤K := by omega
  have image := (image_three (columnSum e K) K W d (by omega) join).trans hprefix
  have head := congrArg (fun s : List Nat => s.getD 0 0) image
  change nextColumns (columnSum e K) K 0=11 at head
  have zero := forward_head_gt_ten_nongrowing (columnSum e K) K ad (by omega)
  have same : K=W := by simpa [nextWidth,zero] using width
  have relation := nongrowing_prefix (columnSum e K) K 3 [11,7,3]
    ad (by omega) zero image
  exact actual196_five_thirteen_eleven_impossible (k-1) K e (by omega) can
    (inverse_eleven_seven_three _ relation)

end P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_fourteen_eight_three_family_impossible

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_two_sixteen_fifteen_impossible

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_five_thirteen_eleven_impossible

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_eleven_seven_three_impossible
