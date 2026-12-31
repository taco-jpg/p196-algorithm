import P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
import P196.Actual196NongrowthAdjacency.FourteenThirteenZeroZeroExclusion
import P196.Actual196FiveFamilyFinalFBalances

/-! Conditional refinement of a supplied actual growing predecessor of [5,9,4,0].
The source map, canonical clock, width join, pointwise transition and physical
overflow bit are retained. The nongrowing incoming mode is outside this module.
The three-tail proof uses the accepted overflow view, not an inverse table.
The fifth-column check has only the 38 original forward inputs Y<19,n<2.
SOURCE_ONLY_UNCOMPILED: native verification is a separate Root-owned action. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
open P196.Actual196NongrowthAdjacency.FourteenThirteenZeroZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem first_tail_scalar
    (A p q : Nat) (hA : A<19) (hp : p<2) (hq : q<2)
    (carryEq : (A+q)/10=p)
    (digitEq : 9=(A+1)%10+(14+p)%10) :
    (A=4 ∧ p=0) ∨ (A=13 ∧ p=1) := by
  have bit : p=0 ∨ p=1 := by omega
  rcases bit with rfl | rfl
  · change 9=(A+1)%10+4 at digitEq
    have div := Nat.mod_add_div (A+1) 10
    exact Or.inl ⟨by omega,rfl⟩
  · change 9=(A+1)%10+5 at digitEq
    have div := Nat.mod_add_div (A+1) 10
    exact Or.inr ⟨by omega,rfl⟩

private theorem four_second_tail_scalar
    (B q r : Nat) (hB : B<19) (hq : q<2) (hr : r<2)
    (carryEq : (B+r)/10=q)
    (digitEq : 4=B%10+(4+q)%10) :
    B=0 ∧ q=0 := by
  have bit : q=0 ∨ q=1 := by omega
  rcases bit with rfl | rfl
  · change 4=B%10+4 at digitEq
    have div := Nat.mod_add_div B 10
    exact ⟨by omega,rfl⟩
  · change 4=B%10+5 at digitEq
    omega

private theorem thirteen_second_tail_scalar
    (B q r : Nat) (hB : B<19) (hq : q<2) (hr : r<2)
    (carryEq : (B+r)/10=q)
    (digitEq : 4=(B+1)%10+(13+q)%10) :
    (B=0 ∧ q=0) ∨ (B=9 ∧ q=1 ∧ r=1) := by
  have bit : q=0 ∨ q=1 := by omega
  rcases bit with rfl | rfl
  · change 4=(B+1)%10+3 at digitEq
    have div := Nat.mod_add_div (B+1) 10
    exact Or.inl ⟨by omega,rfl⟩
  · change 4=(B+1)%10+4 at digitEq
    have div := Nat.mod_add_div (B+1) 10
    exact Or.inr ⟨by omega,rfl,by omega⟩

theorem five_nine_four_zero_overflow_tail
    (s : List Nat) (tail : OverflowTail [9,4,0] s 14 1 1) :
    s=[4,0,0] ∨ s=[13,0,0] ∨ s=[13,9,9] := by
  obtain ⟨A,B,C,p,q,r,n,hs,hA,hB,hC,hp,hq,hr,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3⟩ :=
    overflow_three_view 9 4 0 14 s tail
  have first := first_tail_scalar A p q hA hp hq
    (by simpa only [SevenColumn.carry] using hy1)
    (by simpa only [SevenColumn.lowDigit] using hv0)
  rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change 4=lowDigit B 0+lowDigit 4 q at hv1
    have second := four_second_tail_scalar B q r hB hq hr
      (by simpa only [SevenColumn.carry] using hy2)
      (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using hv1)
    obtain ⟨rfl,rfl⟩ := second
    change 0=lowDigit C 0+lowDigit 0 r at hv2
    have last : C=0 ∧ r=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv2
      omega
    obtain ⟨rfl,rfl⟩ := last
    exact Or.inl hs
  · change 4=lowDigit B 1+lowDigit 13 q at hv1
    have second := thirteen_second_tail_scalar B q r hB hq hr
      (by simpa only [SevenColumn.carry] using hy2)
      (by simpa only [SevenColumn.lowDigit] using hv1)
    rcases second with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · change 0=lowDigit C 0+lowDigit 0 r at hv2
      have last : C=0 ∧ r=0 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv2
        omega
      obtain ⟨rfl,rfl⟩ := last
      exact Or.inr (Or.inl hs)
    · change 0=lowDigit C 1+lowDigit 9 1 at hv2
      have last : C=9 := by
        simp only [SevenColumn.lowDigit] at hv2
        omega
      subst C
      exact Or.inr (Or.inr hs)

def SameGrowingFour
    (t L K : Nat) (d e : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
    Canonical (orbit 196 (t-1)) e K ∧
    4≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum d L) 4=[5,9,4,0]

theorem same_growing_four_selected
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e) :
    SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 4=[14,13,9,9] ∧
      OverflowTail [9,4,0] (segment (columnSum e K) 1 3) 14 1 1 := by
  have keep := history
  obtain ⟨_canD,canE,room,join,_width,columns,mode,word⟩ := history
  have ad := canonical_admissible _ _ _ canE
  have image := (image_four (columnSum e K) K L d (by omega) columns).trans word
  obtain ⟨head,raw⟩ := growing_four_frame 5 9 4 0
    (by decide) (by decide) (columnSum e K) K ad room mode image
  change columnSum e K 0=14 at head
  change OverflowTail [9,4,0] (segment (columnSum e K) 1 3) 14 1 1 at raw
  have choices := five_nine_four_zero_overflow_tail _ raw
  rcases choices with first | second | last
  · have h1 := congrArg (fun s : List Nat => s.getD 0 0) first
    have h2 := congrArg (fun s : List Nat => s.getD 1 0) first
    change columnSum e K 1=4 at h1
    change columnSum e K 2=0 at h2
    have source : wordPrefix (columnSum e K) 3=[14,4,0] := by
      rw [prefix_three,head,h1,h2]
    exact False.elim
      (actual196_fourteen_four_zero_impossible (t-1) K e canE source)
  · have h1 := congrArg (fun s : List Nat => s.getD 0 0) second
    have h2 := congrArg (fun s : List Nat => s.getD 1 0) second
    have h3 := congrArg (fun s : List Nat => s.getD 2 0) second
    change columnSum e K 1=13 at h1
    change columnSum e K 2=0 at h2
    change columnSum e K 3=0 at h3
    have source : wordPrefix (columnSum e K) 4=[14,13,0,0] := by
      rw [prefix_four,head,h1,h2,h3]
    exact False.elim
      (actual_fourteen_thirteen_zero_zero_impossible (t-1) K e room canE source)
  · have h1 := congrArg (fun s : List Nat => s.getD 0 0) last
    have h2 := congrArg (fun s : List Nat => s.getD 1 0) last
    have h3 := congrArg (fun s : List Nat => s.getD 2 0) last
    change columnSum e K 1=13 at h1
    change columnSum e K 2=9 at h2
    change columnSum e K 3=9 at h3
    have source : wordPrefix (columnSum e K) 4=[14,13,9,9] := by
      rw [prefix_four,head,h1,h2,h3]
    exact ⟨keep,source,raw⟩

theorem growing_selected_fifth_scalar :
    ∀ (Y : Fin 19) (n : Fin 2),
      (forwardPrefix [14,13,9,9,Y.val] n.val).take 4=[5,9,4,0] →
      (Y.val+n.val)/10=1 ∧
      (forwardPrefix [14,13,9,9,Y.val] n.val).getD 4 0≤9 ∧
      ((forwardPrefix [14,13,9,9,Y.val] n.val).getD 4 0=9 → Y.val=18) := by
  decide

theorem same_growing_fifth_selected
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e) :
    SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 4=[14,13,9,9] ∧
      OverflowTail [9,4,0] (segment (columnSum e K) 1 3) 14 1 1 ∧
      5≤K ∧
      DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)<2 ∧
      forwardPrefix (wordPrefix (columnSum e K) 5)
        (DecimalDigits.carry (columnSum e K) (K-5))=
        wordPrefix (columnSum d L) 5 ∧
      columnSum d L 4≤9 ∧
      (columnSum d L 4=9 → columnSum e K 4=18) := by
  obtain ⟨keep,source,raw⟩ := same_growing_four_selected t L K d e history
  obtain ⟨_canD,canE,room,join,_width,columns,_mode,word⟩ := history
  have ad := canonical_admissible _ _ _ canE
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) source
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) source
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) source
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) source
  change columnSum e K 0=14 at h0
  change columnSum e K 1=13 at h1
  change columnSum e K 2=9 at h2
  change columnSum e K 3=9 at h3
  have wide : 5≤K := by
    by_cases enough : 5≤K
    · exact enough
    · have eq : K=4 := by omega
      have mirror := columnSum_symmetric e K 0 (by omega)
      rw [eq] at h0 h3 mirror
      change columnSum e 4 0=columnSum e 4 3 at mirror
      omega
  have sourceFive : wordPrefix (columnSum e K) 5=
      [14,13,9,9,columnSum e K 4] := by
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
      columnSum e K 3,columnSum e K 4]=_
    rw [h0,h1,h2,h3]
  let n := DecimalDigits.carry (columnSum e K) (K-5)
  have hn : n<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K
      ad.2.2.1 (K-5) (by omega)
    dsimp [n]
    omega
  have hY : columnSum e K 4<19 := by
    have bound := ad.2.2.1 4 (by omega)
    omega
  have forward := actual_forwardPrefix (columnSum e K) K 5 ad wide
  have image := Actual196FiveFamilyFinalF.image_five
    (columnSum e K) K L d (by omega) columns
  have exactForward := forward.trans image
  have listed : forwardPrefix [14,13,9,9,columnSum e K 4] n=
      wordPrefix (columnSum d L) 5 := by
    simpa only [sourceFive] using exactForward
  have firstFour :
      (forwardPrefix [14,13,9,9,columnSum e K 4] n).take 4=[5,9,4,0] := by
    rw [listed]
    change wordPrefix (columnSum d L) 4=[5,9,4,0]
    exact word
  have finite := growing_selected_fifth_scalar
    ⟨columnSum e K 4,hY⟩ ⟨n,hn⟩ firstFour
  have lastValue :
      (forwardPrefix [14,13,9,9,columnSum e K 4] n).getD 4 0=
        columnSum d L 4 := by
    rw [listed]
    rfl
  change (columnSum e K 4+n)/10=1 ∧
    (forwardPrefix [14,13,9,9,columnSum e K 4] n).getD 4 0≤9 ∧
    ((forwardPrefix [14,13,9,9,columnSum e K 4] n).getD 4 0=9 →
      columnSum e K 4=18) at finite
  rw [lastValue] at finite
  have reverse := (folded_carry_transition (columnSum e K) K 4
    (by omega) ad.2.2.2.1).2
  have idx : K-1-4=K-5 := by omega
  rw [idx] at reverse
  have upperFour : DecimalDigits.carry (columnSum e K) (K-4)=1 :=
    reverse.trans finite.1
  exact ⟨keep,source,raw,wide,upperFour,hn,exactForward,finite.2.1,finite.2.2⟩

theorem same_growing_fifth_fourteen_impossible
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e)
    (fifth : columnSum d L 4=14) : False := by
  have selected := same_growing_fifth_selected t L K d e history
  obtain ⟨_keep,_source,_raw,_wide,_upper,_inner,_forward,bound,_nine⟩ := selected
  omega

theorem same_growing_fifth_nine_source
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e)
    (fifth : columnSum d L 4=9) :
    SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 5=[14,13,9,9,18] := by
  have selected := same_growing_fifth_selected t L K d e history
  obtain ⟨keep,source,_raw,_wide,_upper,_inner,_forward,_bound,nine⟩ := selected
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) source
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) source
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) source
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) source
  change columnSum e K 0=14 at h0
  change columnSum e K 1=13 at h1
  change columnSum e K 2=9 at h2
  change columnSum e K 3=9 at h3
  have h4 := nine fifth
  refine ⟨keep,?_⟩
  change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
    columnSum e K 3,columnSum e K 4]=_
  rw [h0,h1,h2,h3,h4]

#print axioms five_nine_four_zero_overflow_tail
#print axioms same_growing_four_selected
#print axioms growing_selected_fifth_scalar
#print axioms same_growing_fifth_selected
#print axioms same_growing_fifth_fourteen_impossible
#print axioms same_growing_fifth_nine_source
end P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection
