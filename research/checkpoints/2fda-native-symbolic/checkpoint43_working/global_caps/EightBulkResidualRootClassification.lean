import P196.NeutralNineCap.EightBulkOpeningHead
import P196.NeutralNineCap.EightBulkRootOne
import P196.NeutralNineCap.EightBulkClosingTenAlphabet
import P196.NeutralNineCap.EightBulkClosingThreeTail
import P196.NeutralNineCap.EightBulkClosingFiveCorridor
import P196.NeutralNineCap.EightBulkClosingThirdTen
import P196.NeutralNineCap.EightBulkZeroOneOneFourTail
import P196.NeutralNineCap.EightBulkNineTenTail
import P196.NeutralNineCap.EightBulkThirteenTenOpening
import P196.NeutralNineCap.EightBulkFourteenTenAlphabet
import P196.NeutralNineCap.EightBulkTwelveOneFifthDomain
import P196.NeutralNineCap.EightBulkSixteenTwelveTail
import P196.NeutralNineCap.EightBulkTwoEighteenTwelveExclusion
import P196.NeutralNineCap.EightBulkFiveEighteenTwelveExclusion
import P196.NeutralNineCap.EightBulkSeventeenTwelveFourBoundary
import P196.NeutralNineCap.EightBulkZeroOneEighteenExclusion
import P196.NeutralNineCap.EightBulkTwoOneEighteenExclusion
import P196.NeutralNineCap.EightBulkThreeOneEighteenExclusion
import P196.NeutralNineCap.EightBulkEightSeventeenOneEighteenExclusion
import P196.NeutralNineCap.EightBulkFourteenOneSixth

/-! Exhaustive necessary root cases for the original positive304*k return.
The free cap may initially have any width. Short caps are handled using
the accepted head and terminal theorems; every later predecessor is taken
from the same complete bulk-plus-cap row. The seven cases below are not
existence claims, nor are they sufficient conditions for a physical return.
In particular, neither the penultimate10 family nor the general55 family
is silently replaced by a more restricted suffix subfamily.

This source composes accepted and separately reviewed pending results.
It has no table, census, candidate trace, or replacement returned family.
-/
namespace NeutralNineCap.EightBulkResidualRootClassification
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Seven exhaustive necessary full-root families. Arbitrary prefixes
remain arbitrary. Actual return compatibility is a separate condition. -/
inductive ResidualRoot : List Nat → Prop where
  | penultimateTen (P : List Nat) (y : Nat)
      (hy : y=10 ∨ y=12 ∨ y=14) :
      ResidualRoot (P++[y,10,4])
  | fiveFive (P : List Nat) :
      ResidualRoot (P++[5,5,1,4])
  | thirteenTen (P : List Nat) (a : Nat)
      (ha : a=1 ∨ a=2 ∨ a=3 ∨ a=10 ∨ a=11 ∨ a=12) :
      ResidualRoot (P++[a,13,10,1,4])
  | fourteenTen (P : List Nat) (b a : Nat)
      (ha : (a=1 ∧ (b=8 ∨ b=9 ∨ b=17 ∨ b=18)) ∨ (a=9 ∧ b≤9)) :
      ResidualRoot (P++[b,a,14,10,1,4])
  | seventeenTwelve (P : List Nat) (v : Nat)
      (hv : (5≤v ∧ v≤8) ∨ (12≤v ∧ v≤17)) :
      ResidualRoot (P++[v,10,17,12,1,4])
  | eighteenTwelve (P : List Nat) (v : Nat)
      (hv : v=1 ∨ v=5 ∨ v=7 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=14 ∨ v=16) :
      ResidualRoot (P++[v,1,18,12,1,4])
  | fourteenOne (P : List Nat) (u v : Nat)
      (hv : EightBulkFourteenOneSixth.SixthOptions v u) :
      ResidualRoot (P++[u,v,15,14,1,4])

private theorem first_eight_edges
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    ∀ t, t<8 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)) := by
  intro t ht
  have hs := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [hm,existingEightTailWordNext] using hs

private theorem empty_root_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hnil : R 0=[]) : False := by
  have h0 := first_eight_edges k R hk h 0 (by decide)
  have hs : word 0++R 0=[0,16,5,8,3,11,14]++[9] := by
    rw [hnil]
    rfl
  rw [hs] at h0
  have hf : TerminalRightEnd.Fields (rightFrameAt 0) 9 9 :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ht := TerminalRightEnd.last_coefficient (rightFrameAt 0) 9 9 hf
    [0,16,5,8,3,11,14] (word 1++R 1) 9 h0
  omega

private theorem root_three_cells
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    ∃ P y x, R 0=P++[y,x,4] ∧ P≠[] ∧ (R 0).headD 0=0 ∧
      (x=1 ∨ x=10) ∧ y∈[1,3,5,10,12,14] := by
  rcases List.eq_nil_or_concat (R 0) with hnil|⟨L,a,hL⟩
  · exact False.elim (empty_root_impossible k R hk h hnil)
  · rw [List.concat_eq_append] at hL
    have ha := (EightBulkTail.returning_right_cap_root_terminal_four
      k R hk h L a hL).1
    have h4 : R 0=L++[4] := by simpa only [ha] using hL
    have hpos : 0<(R 0).length := by
      rw [h4]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have hhead := EightBulkOpeningHead.opening_head_zero R
      (first_eight_edges k R hk h) hpos
    rcases List.eq_nil_or_concat L with hnil|⟨M,x,hM⟩
    · have hr : R 0=[4] := by simpa only [hnil,List.nil_append] using h4
      have he : 4=0 := by simpa only [hr,List.headD_cons] using hhead
      omega
    · rw [List.concat_eq_append] at hM
      have h2 : R 0=M++[x,4] := by
        simpa only [hM,List.append_assoc,List.singleton_append] using h4
      have hx := EightBulkTail.returning_right_cap_root_penultimate_options
        k R hk h M x 4 h2
      rcases List.eq_nil_or_concat M with hnil|⟨P,y,hP⟩
      · have hr : R 0=[x,4] := by simpa only [hnil,List.nil_append] using h2
        have he : x=0 := by simpa only [hr,List.headD_cons] using hhead
        omega
      · rw [List.concat_eq_append] at hP
        have h3 : R 0=P++[y,x,4] := by
          simpa only [hP,List.append_assoc,List.singleton_append] using h2
        have hy := EightBulkRootOne.returning_right_cap_root_third_options
          k R hk h P y x h3
        have hne : P≠[] := by
          intro hnil
          have hr : R 0=[y,x,4] := by simpa only [hnil,List.nil_append] using h3
          have he : y=0 := by simpa only [hr,List.headD_cons] using hhead
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
          omega
        exact ⟨P,y,x,h3,hne,hhead,hx,hy⟩

/-- The retained bulk supplies another full-row predecessor while the
displayed terminal suffix is shorter than eight cells. -/
private theorem extend_suffix (R0 P S : List Nat)
    (hs : S.length<8) (hroot : word 0++R0=P++S) :
    ∃ Q a, P=Q++[a] ∧ word 0++R0=Q++(a::S) := by
  have hne : P≠[] := by
    intro hnil
    have hl := congrArg List.length hroot
    have hb : (word 0).length=8 := by rfl
    simp only [hnil,List.length_append,List.length_nil,hb] at hl
    omega
  rcases List.eq_nil_or_concat P with hnil|⟨Q,a,hQ⟩
  · exact False.elim (hne hnil)
  · rw [List.concat_eq_append] at hQ
    refine ⟨Q,a,hQ,?_⟩
    simpa only [hQ,List.append_assoc,List.singleton_append] using hroot

/- This is the already reviewed ClosingOneTail composition, applied
directly to its accepted inputs. That historical source is not imported
or treated as an accepted proof object. -/
private theorem one_one_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[1,1,4]) : False := by
  obtain ⟨Q,a,_hP,hs⟩ := extend_suffix (R 0) P [1,1,4] (by decide) hroot
  have ha := EightBulkClosingPair.returning_full_closing_fourth_zero
    k R hk h Q a hs
  subst a
  exact EightBulkZeroOneOneFourTail.returning_full_not_zero_one_one_four_tail
    k R hk h Q hs

private theorem classify_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[5,1,4]) :
    ResidualRoot (word 0++R 0) := by
  obtain ⟨Q,a,_hP,hs⟩ := extend_suffix (R 0) P [5,1,4] (by decide) hroot
  have ha := EightBulkClosingFiveCorridor.returning_full_five_fourth_eq_five
    k R hk h Q a hs
  subst a
  rw [hs]
  exact ResidualRoot.fiveFive Q

private theorem classify_third_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[10,1,4]) :
    ResidualRoot (word 0++R 0) := by
  obtain ⟨Q,x,_hP,h4⟩ := extend_suffix (R 0) P [10,1,4] (by decide) hroot
  have hx := EightBulkClosingThirdTen.returning_full_third_ten_fourth_options
    k R hk h Q x h4
  rcases hx with rfl|rfl|rfl
  · exact False.elim
      (EightBulkNineTenTail.returning_full_not_nine_ten_tail k R hk h Q h4)
  · obtain ⟨U,a,_hQ,h5⟩ :=
      extend_suffix (R 0) Q [13,10,1,4] (by decide) h4
    have ha := (EightBulkThirteenTenOpening.returning_full_thirteen_ten_options
      k R hk h U a h5).1
    rw [h5]
    exact ResidualRoot.thirteenTen U a ha
  · obtain ⟨U,a,_hQ,h5⟩ :=
      extend_suffix (R 0) Q [14,10,1,4] (by decide) h4
    obtain ⟨V,b,_hU,h6⟩ :=
      extend_suffix (R 0) U [a,14,10,1,4] (by decide) h5
    have hab := EightBulkFourteenTenAlphabet.returning_full_fourteen_ten_predecessor_pair
      k R hk h V b a h6
    rw [h6]
    exact ResidualRoot.fourteenTen V b a hab

private theorem seventeen_without_four (v : Nat)
    (hv : (4≤v ∧ v≤8) ∨ (12≤v ∧ v≤17)) (h4 : v≠4) :
    (5≤v ∧ v≤8) ∨ (12≤v ∧ v≤17) := by
  omega

private theorem eighteen_remaining (v : Nat)
    (hv : EightBulkOneEighteenSixth.LowOptions v ∨
      EightBulkOneEighteenSixth.HighOptions v)
    (h0 : v≠0) (h2 : v≠2) (h3 : v≠3) (h8 : v≠8) (h17 : v≠17) :
    v=1 ∨ v=5 ∨ v=7 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=14 ∨ v=16 := by
  unfold EightBulkOneEighteenSixth.LowOptions EightBulkOneEighteenSixth.HighOptions at hv
  omega

private theorem classify_seventeen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[10,17,12,1,4]) :
    ResidualRoot (word 0++R 0) := by
  obtain ⟨Q,v,_hP,h6⟩ :=
    extend_suffix (R 0) P [10,17,12,1,4] (by decide) hroot
  have hv := (EightBulkSeventeenTwelveSixth.returning_full_seventeen_twelve_sixth_options
    k R hk h Q v h6).1
  have h4 : v≠4 := by
    intro he
    subst v
    exact EightBulkSeventeenTwelveFourBoundary.returning_full_not_four_seventeen_twelve
      k R hk h Q h6
  rw [h6]
  exact ResidualRoot.seventeenTwelve Q v (seventeen_without_four v hv h4)

private theorem classify_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[1,18,12,1,4]) :
    ResidualRoot (word 0++R 0) := by
  obtain ⟨Q,v,_hP,h6⟩ :=
    extend_suffix (R 0) P [1,18,12,1,4] (by decide) hroot
  have hr := EightBulkOneEighteenSixth.returning_full_one_eighteen_sixth_route
    k R hk h Q v h6
  obtain ⟨P1,P3,P5,H,d,D,c,_h1,_hc1,_h3,_hc3,_h5,hcase⟩ := hr
  have hv : EightBulkOneEighteenSixth.LowOptions v ∨
      EightBulkOneEighteenSixth.HighOptions v := by
    rcases hcase with ⟨_hc,_hD,_hP5,_hd,_hH,hv⟩|⟨_hc,_hD,_hP5,_hd,_hP3,_hH,hv⟩
    · exact Or.inl hv
    · exact Or.inr hv
  have h0 : v≠0 := by
    intro he
    subst v
    exact EightBulkZeroOneEighteenExclusion.returning_full_not_zero_one_eighteen
      k R hk h Q h6
  have h2 : v≠2 := by
    intro he
    subst v
    exact EightBulkTwoOneEighteenExclusion.returning_full_not_two_one_eighteen
      k R hk h Q h6
  have h3 : v≠3 := by
    intro he
    subst v
    exact EightBulkThreeOneEighteenExclusion.returning_full_not_three_one_eighteen_tail
      k R hk h Q h6
  have h8 : v≠8 := by
    intro he
    subst v
    exact EightBulkEightSeventeenOneEighteenExclusion.returning_full_not_eight_seventeen_one_eighteen_tail
      k R hk h Q 8 (Or.inl rfl) h6
  have h17 : v≠17 := by
    intro he
    subst v
    exact EightBulkEightSeventeenOneEighteenExclusion.returning_full_not_eight_seventeen_one_eighteen_tail
      k R hk h Q 17 (Or.inr rfl) h6
  rw [h6]
  exact ResidualRoot.eighteenTwelve Q v (eighteen_remaining v hv h0 h2 h3 h8 h17)

private theorem classify_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[12,1,4]) :
    ResidualRoot (word 0++R 0) := by
  obtain ⟨Q,x,_hP,h4⟩ := extend_suffix (R 0) P [12,1,4] (by decide) hroot
  obtain ⟨U,s,_hQ,h5⟩ := extend_suffix (R 0) Q [x,12,1,4] (by decide) h4
  have hd := EightBulkTwelveOneFifthDomain.returning_full_twelve_one_fifth_domain
    k R hk h U s x h5
  rcases hd with ⟨hx,_hs⟩|⟨hx,hs⟩|⟨hx,hs⟩
  · subst x
    exact False.elim
      (EightBulkSixteenTwelveTail.returning_full_not_sixteen_twelve_tail
        k R hk h Q h4)
  · subst x
    subst s
    exact classify_seventeen k R hk h U h5
  · subst x
    rcases hs with rfl|rfl|rfl
    · exact classify_eighteen k R hk h U h5
    · exact False.elim
        (EightBulkTwoEighteenTwelveExclusion.returning_full_not_two_eighteen_twelve
          k R hk h U h5)
    · exact False.elim
        (EightBulkFiveEighteenTwelveExclusion.returning_full_not_five_eighteen_twelve
          k R hk h U h5)

private theorem classify_fourteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[14,1,4]) :
    ResidualRoot (word 0++R 0) := by
  obtain ⟨Q,x,_hP,h4⟩ := extend_suffix (R 0) P [14,1,4] (by decide) hroot
  obtain ⟨hx,U,v,hQ,_hp⟩ :=
    EightBulkFourteenOneFifth.returning_full_fourteen_one_fifth_predecessor
      k R hk h Q x h4
  have h5 : word 0++R 0=U++[v,15,14,1,4] := by
    simpa only [hQ,hx,List.append_assoc,List.singleton_append] using h4
  obtain ⟨V,u,hU,huv⟩ :=
    EightBulkFourteenOneSixth.returning_full_fourteen_one_sixth_predecessor
      k R hk h U v h5
  have h6 : word 0++R 0=V++[u,v,15,14,1,4] := by
    simpa only [hU,List.append_assoc,List.singleton_append] using h5
  rw [h6]
  exact ResidualRoot.fourteenOne V u v huv

/-- Every original positive whole-clock return has positive free width
at least four, starts with0, and lies in one of the seven residual full-root
families. The original R, period, and actual physical frames are unchanged. -/
theorem returning_root_classification
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    4≤(R 0).length ∧ (R 0).headD 0=0 ∧ ResidualRoot (word 0++R 0) := by
  obtain ⟨P,y,x,hroot,hP,hhead,hx,hy⟩ := root_three_cells k R hk h
  have hPlen : 0<P.length := by
    cases P with
    | nil => exact False.elim (hP rfl)
    | cons a P => simp only [List.length_cons]; omega
  have hwidth : 4≤(R 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨hwidth,hhead,?_⟩
  have hfull : word 0++R 0=(word 0++P)++[y,x,4] := by
    simpa only [List.append_assoc] using congrArg (fun T => word 0++T) hroot
  rcases hx with rfl|rfl
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (one_one_impossible k R hk h (word 0++P) hfull)
    · exact False.elim
        (EightBulkClosingThreeTail.returning_full_not_three_one_four_tail
          k R hk h (word 0++P) hfull)
    · exact classify_five k R hk h (word 0++P) hfull
    · exact classify_third_ten k R hk h (word 0++P) hfull
    · exact classify_twelve k R hk h (word 0++P) hfull
    · exact classify_fourteen k R hk h (word 0++P) hfull
  · have hy10 := EightBulkClosingTenAlphabet.returning_cap_ten_third_options
      k R hk h P y hroot
    rw [hfull]
    exact ResidualRoot.penultimateTen (word 0++P) y hy10

#print axioms returning_root_classification
end NeutralNineCap.EightBulkResidualRootClassification
