import P196.Actual196C2BOneNongrowingFixedReturn
import P196.Agent104P620Witness.ActualPrefix

/-!
A refinement of the retained low-fourth return, using its same witnesses.
The inner terminal third7 branch has a growing predecessor and a bounded
sixth column. All other terminal bits and the original incoming modes remain.
The private prefix/transition utilities are exact attributed copies.
The five-column induction adapts the existing predecessor/reflection method;
its three rows are separate from the retained failed-route certificate.
-/
namespace Actual196C2BOneFixedReturnLowerMode

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneNongrowingFixedReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneNongrowingLowFourth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- Exact private utility from P196.Actual196C2BOneNongrowingFixedReturn, source 3e19d4c4500f78277cd04f4281269afdbcd064f0; zero separate helper credit. -/
private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

/- Exact private utility from P196.Actual196C2BOneNongrowingFixedReturn, source 3e19d4c4500f78277cd04f4281269afdbcd064f0; zero separate helper credit. -/
private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

/- Exact private utility from P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSAncestry, source a24da0a41fadc48144365219293339eb771ce687; zero separate helper credit. -/
private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/- Exact private utility from P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSAncestry, source a24da0a41fadc48144365219293339eb771ce687; zero separate helper credit. -/
private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

/- Exact private utility from P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSAncestry, source a24da0a41fadc48144365219293339eb771ce687; zero separate helper credit. -/
private theorem fixed_growing_five_frame
    (v a b c e : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,e]) :
    q 0 = overflowFirst v ∧
      OverflowTail [a,b,c,e] (segment q 1 4)
        (overflowFirst v) (SevenColumn.carry (overflowFirst v) 0) 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = overflowFirst v := heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [a,b,c,e] at hrest
  rw [hrest,hzero] at htail
  exact ⟨hzero,htail⟩

private inductive LowerFiveDead : List Nat → Prop
  | step {p : List Nat}
      (reflection : p.getD 0 0 ≠ p.getD 4 0)
      (previous : ∀ s, s ∈ prefixPredecessors p → LowerFiveDead s) :
      LowerFiveDead p

private theorem lower_last_dead : LowerFiveDead [1,5,10,12,18] := by
  refine LowerFiveDead.step (p := [1,5,10,12,18]) (by decide) ?_
  intro s hs
  have hpred : prefixPredecessors [1,5,10,12,18] = [] := by
    decide +kernel
  rw [hpred] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem lower_middle_dead : LowerFiveDead [2,11,1,6,17] := by
  refine LowerFiveDead.step (p := [2,11,1,6,17]) (by decide) ?_
  intro s hs
  have hpred : prefixPredecessors [2,11,1,6,17] = [[1,5,10,12,18]] := by
    decide +kernel
  rw [hpred] at hs
  have heq := List.mem_singleton.mp hs
  subst s
  exact lower_last_dead

private theorem lower_first_dead : LowerFiveDead [5,2,3,13,14] := by
  refine LowerFiveDead.step (p := [5,2,3,13,14]) (by decide) ?_
  intro s hs
  have hpred : prefixPredecessors [5,2,3,13,14] = [[2,11,1,6,17]] := by
    decide +kernel
  rw [hpred] at hs
  have heq := List.mem_singleton.mp hs
  subst s
  exact lower_middle_dead

private theorem actual_five_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=p)
    (hbad : p.getD 0 0 ≠ p.getD 4 0) : 6≤L := by
  by_cases hlarge : 6≤L
  · exact hlarge
  · have hLeq : L=5 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hmirror := ha.2.2.2.1 0 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 4=p.getD 4 0 at h4
    have hi : L-1-0=4 := by omega
    rw [hi,h0,h4] at hmirror
    exact False.elim (hbad hmirror)

private theorem actual_five_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (columnSum e K) 5 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hcols := image_five q K L d (by omega) hmap
  have hmem := actual_mem_prefixPredecessors q K 5 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hw,hmap,hmem⟩

private theorem lower_five_dead_actual_impossible
    {p : List Nat} (hdead : LowerFiveDead p) :
    ∀ (t L : Nat) (d : Nat → Nat), 5≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 5=p → False := by
  induction hdead with
  | @step p hbad _hprevious ih =>
    intro t L d hL hd hp
    have hL6 := actual_five_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ :=
      actual_five_predecessor t L d p hL6 hd hp
    exact ih (wordPrefix (columnSum e K) 5) hmem (t-1) K e hK he rfl

theorem actual_five_two_three_thirteen_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[5,2,3,13,14]) : False := by
  exact lower_five_dead_actual_impossible lower_first_dead t L d hL hd hp

private theorem lower_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,4,7,7,9] s 0 0) :
    s=[5,2,3,13,14] := by
  have hm := h.mem_noOverflowPred
  have htable : noOverflowPred [10,4,7,7,9] 0 0 = [[5,2,3,13,14]] := by
    decide +kernel
  rw [htable] at hm
  exact List.mem_singleton.mp hm

private theorem lower_growing_shape
    (q : Nat → Nat) (hzero : q 0=9)
    (h : OverflowTail [4,7,7,9] (segment q 1 4) 9 0 1) :
    ∃ p r s, p<2 ∧ r<2 ∧ s<2 ∧
      wordPrefix q 5=[9,14,2+9*p,5+9*r,4+9*s] := by
  have hm := h.mem_overflowTailPred
  have htable : overflowTailPred [4,7,7,9] 9 0 1 =
      [[14,2,5,4],[14,2,5,13],[14,2,14,4],[14,2,14,13],
       [14,11,5,4],[14,11,5,13],[14,11,14,4],[14,11,14,13]] := by
    decide +kernel
  rw [htable] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have make (p r s : Nat) (hp : p<2) (hr : r<2) (hs : s<2)
      (hseg : segment q 1 4=[14,2+9*p,5+9*r,4+9*s]) :
      ∃ p r s, p<2 ∧ r<2 ∧ s<2 ∧
        wordPrefix q 5=[9,14,2+9*p,5+9*r,4+9*s] := by
    refine ⟨p,r,s,hp,hr,hs,?_⟩
    rw [prefix_five]
    change [q 1,q 2,q 3,q 4]=[14,2+9*p,5+9*r,4+9*s] at hseg
    rw [hzero]
    exact congrArg (List.cons 9) hseg
  rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact make 0 0 0 (by decide) (by decide) (by decide) h0
  · exact make 0 0 1 (by decide) (by decide) (by decide) h1
  · exact make 0 1 0 (by decide) (by decide) (by decide) h2
  · exact make 0 1 1 (by decide) (by decide) (by decide) h3
  · exact make 1 0 0 (by decide) (by decide) (by decide) h4
  · exact make 1 0 1 (by decide) (by decide) (by decide) h5
  · exact make 1 1 0 (by decide) (by decide) (by decide) h6
  · exact make 1 1 1 (by decide) (by decide) (by decide) h7

private theorem inner_bit_carry (A b z : Nat)
    (hA0 : 1≤A) (hA1 : A≤8) (hb : b<2) (hz : z<2) :
    SevenColumn.carry (A+9*b) z=b := by
  have hcases : b=0 ∨ b=1 := by omega
  rcases hcases with rfl | rfl <;>
    simp only [SevenColumn.carry,Nat.mul_zero,Nat.mul_one,Nat.add_zero] <;> omega

private theorem inner_lower_port
    (q : Nat → Nat) (K i A b : Nat)
    (ha : Admissible K q) (hi : i<K)
    (hA0 : 1≤A) (hA1 : A≤8) (hb : b<2) (hqi : q i=A+9*b) :
    DecimalDigits.carry q (i+1)=b := by
  have hz := DecimalDigits.carry_bounded q K ha.2.2.1 i (by omega)
  change SevenColumn.carry (q i) (DecimalDigits.carry q i)=b
  rw [hqi]
  exact inner_bit_carry A b _ hA0 hA1 hb (by omega)

private theorem inner_reverse_port
    (q : Nat → Nat) (K i A b : Nat)
    (ha : Admissible K q) (hi : i<K)
    (hA0 : 1≤A) (hA1 : A≤8) (hb : b<2) (hqi : q i=A+9*b) :
    DecimalDigits.carry q (K-i)=b := by
  have hz := DecimalDigits.carry_bounded q K ha.2.2.1 (K-(i+1)) (by omega)
  have hf := reverse_frame q K i ha hi
  rw [hqi] at hf
  have hc := inner_bit_carry A b (DecimalDigits.carry q (K-(i+1)))
    hA0 hA1 hb (by omega)
  exact hf.symm.trans hc

private theorem lower_source_width
    (t K p r s : Nat) (e : Nat → Nat) (hK : 5≤K)
    (hp : p<2) (hr : r<2) (hs : s<2)
    (he : Canonical (orbit 196 t) e K)
    (hpre : wordPrefix (columnSum e K) 5=[9,14,2+9*p,5+9*r,4+9*s]) :
    9≤K := by
  by_cases hlarge : 9≤K
  · exact hlarge
  · have ha := canonical_admissible _ _ _ he
    have hmirror := ha.2.2.2.1 4 (by omega)
    have h0 : columnSum e K 0=9 := congrArg (fun z : List Nat => z.getD 0 0) hpre
    have h1 : columnSum e K 1=14 := congrArg (fun z : List Nat => z.getD 1 0) hpre
    have h2 : columnSum e K 2=2+9*p := congrArg (fun z : List Nat => z.getD 2 0) hpre
    have h3 : columnSum e K 3=5+9*r := congrArg (fun z : List Nat => z.getD 3 0) hpre
    have h4 : columnSum e K 4=4+9*s := congrArg (fun z : List Nat => z.getD 4 0) hpre
    have hcases : K=5 ∨ K=6 ∨ K=7 ∨ K=8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,h0,h1,h2,h3,h4] at hmirror <;> omega

def FixedLowerGrowingIncoming (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K p r s, Canonical (orbit 196 (t-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧ p<2 ∧ r<2 ∧ s<2 ∧
    wordPrefix (columnSum e K) 5=[9,14,2+9*p,5+9*r,4+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=0 ∧
    DecimalDigits.carry (columnSum e K) 2=1 ∧
    DecimalDigits.carry (columnSum e K) 3=p ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-2)=p ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    columnSum d L 5≤14

theorem actual_ten_four_seven_seven_nine_growing_incoming
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[10,4,7,7,9]) :
    FixedLowerGrowingIncoming t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmapq : ∀ i, i<L → nextColumns q K i=columnSum d L i := hmap
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_five q K L d (by omega) hmapq).trans hp
  have hg : DecimalDigits.carry q K=1 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (by omega)
    by_cases hn : DecimalDigits.carry q K=0
    · have hno := nongrowing_prefix q K 5 [10,4,7,7,9] ha hK hn hip
      have hs := lower_nongrowing_source _ hno
      exact False.elim (actual_five_two_three_thirteen_fourteen_impossible
        (t-1) K e (by omega) he hs)
    · omega
  have hKL : K+1=L := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hw
  obtain ⟨hfirst,htail⟩ := fixed_growing_five_frame 10 4 7 7 9 q K ha hK hg hip
  change q 0=9 at hfirst
  change OverflowTail [4,7,7,9] (segment q 1 4) 9 0 1 at htail
  obtain ⟨p,r,s,hpBit,hr,hs,hpre⟩ := lower_growing_shape q hfirst htail
  have hK9 := lower_source_width (t-1) K p r s e hK hpBit hr hs he hpre
  have h1 : q 1=14 := congrArg (fun z : List Nat => z.getD 1 0) hpre
  have h2 : q 2=2+9*p := congrArg (fun z : List Nat => z.getD 2 0) hpre
  have h3 : q 3=5+9*r := congrArg (fun z : List Nat => z.getD 3 0) hpre
  have h4 : q 4=4+9*s := congrArg (fun z : List Nat => z.getD 4 0) hpre
  have hl1 : DecimalDigits.carry q 1=0 := by
    simpa only [DecimalDigits.carry,hfirst]
  have hl2 : DecimalDigits.carry q 2=1 :=
    inner_lower_port q K 1 5 1 ha (by omega) (by decide) (by decide) (by decide) h1
  have hl3 : DecimalDigits.carry q 3=p :=
    inner_lower_port q K 2 2 p ha (by omega) (by decide) (by decide) hpBit h2
  have hl4 : DecimalDigits.carry q 4=r :=
    inner_lower_port q K 3 5 r ha (by omega) (by decide) (by decide) hr h3
  have hl5 : DecimalDigits.carry q 5=s :=
    inner_lower_port q K 4 4 s ha (by omega) (by decide) (by decide) hs h4
  have hr1 : DecimalDigits.carry q (K-1)=1 :=
    inner_reverse_port q K 1 5 1 ha (by omega) (by decide) (by decide) (by decide) h1
  have hr2 : DecimalDigits.carry q (K-2)=p :=
    inner_reverse_port q K 2 2 p ha (by omega) (by decide) (by decide) hpBit h2
  have hr3 : DecimalDigits.carry q (K-3)=r :=
    inner_reverse_port q K 3 5 r ha (by omega) (by decide) (by decide) hr h3
  have hr4 : DecimalDigits.carry q (K-4)=s :=
    inner_reverse_port q K 4 4 s ha (by omega) (by decide) (by decide) hs h4
  have hreverse := reverse_frame q K 4 ha (by omega)
  rw [h4,hr4] at hreverse
  have hz := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
  have hemit := growing_emission q K 5 ha (by omega) (by decide) hg
  rw [hmapq 5 (by omega),hl5,h4] at hemit
  have hbound := growing_output_bounds 4 s (columnSum d L 5)
    (q 5) (DecimalDigits.carry q (K-5)) hs (by omega) hreverse hemit
  exact ⟨e,K,p,r,s,he,hK9,hKL,hw,hmapq,hg,hpBit,hr,hs,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hbound.2⟩

/- Exact private utility from P196.Actual196C2BOneNongrowingFixedReturn, source 3e19d4c4500f78277cd04f4281269afdbcd064f0; zero separate helper credit. -/
private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem lower_carry_five
    (q : Nat → Nat) (a b c d e : Nat)
    (hp : wordPrefix q 4=[a,b,c,d]) (he : q 4=e) :
    DecimalDigits.carry q 5 =
      SevenColumn.carry e (SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)))) := by
  have h0 : q 0=a := congrArg (fun z : List Nat => z.getD 0 0) hp
  have h1 : q 1=b := congrArg (fun z : List Nat => z.getD 1 0) hp
  have h2 : q 2=c := congrArg (fun z : List Nat => z.getD 2 0) hp
  have h3 : q 3=d := congrArg (fun z : List Nat => z.getD 3 0) hp
  simp only [DecimalDigits.carry,SevenColumn.carry,h0,h1,h2,h3,he]

def FixedLowerSixthCases
    (w h y a z b p k n f : Nat) : Prop :=
  h<2 ∧ a<2 ∧ b<2 ∧ k<2 ∧ n=0 ∧
  ((w=9 ∧ h=1 ∧ y=9 ∧ a=0 ∧ z=9 ∧ b=1 ∧ p=0 ∧ f=1+k) ∨
   (w=14 ∧ y=4 ∧ a=0 ∧ z=9 ∧ b=1 ∧ p=0 ∧ f=1+k) ∨
   (w=14 ∧ y=4 ∧ a=1 ∧ z=10 ∧ b=0 ∧ p=1 ∧ f=3+k) ∨
   (w=14 ∧ y=4 ∧ a=1 ∧ z=10 ∧ b=1 ∧ p=2 ∧ f=5+k))

private theorem fixed_lower_sixth_cases
    (w h y a z b p k n f : Nat)
    (hw : w≤14) (hh : h<2) (ha : a<2) (hb : b<2) (hk : k<2)
    (hwr : SevenColumn.carry w h=1)
    (hy : y=SevenColumn.lowDigit w 0)
    (hyr : SevenColumn.carry y a=0)
    (hz : z=SevenColumn.lowDigit y 1+SevenColumn.lowDigit y a)
    (hzr : SevenColumn.carry z b=1)
    (hp : p=SevenColumn.lowDigit z 1+SevenColumn.lowDigit z b)
    (hpr : SevenColumn.carry p k=n)
    (hf : f=SevenColumn.lowDigit p 1+SevenColumn.lowDigit p k) :
    FixedLowerSixthCases w h y a z b p k n f := by
  unfold FixedLowerSixthCases
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

/-- Literal retained local frames; this is not an actual-orbit occurrence. -/
theorem fixed_lower_fourteen_local_frames :
    SevenColumn.carry 14 0=1 ∧
    4=SevenColumn.lowDigit 14 0 ∧
    SevenColumn.carry 4 0=0 ∧
    9=SevenColumn.lowDigit 4 1+SevenColumn.lowDigit 4 0 ∧
    SevenColumn.carry 9 1=1 ∧
    0=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 1 ∧
    SevenColumn.carry 0 0=0 ∧
    1=SevenColumn.lowDigit 0 1+SevenColumn.lowDigit 0 0 ∧
    SevenColumn.carry 4 1=0 ∧
    14=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 4 1 ∧
    SevenColumn.carry 9 0=0 ∧
    FixedLowerSixthCases 14 0 4 0 9 1 0 0 0 1 := by
  unfold FixedLowerSixthCases SevenColumn.carry SevenColumn.lowDigit
  decide

private theorem fixed_lower_sixths_from_maps
    (K L n : Nat) (F P T U H : Nat → Nat)
    (hK : 6≤K) (hL : 6≤L)
    (hH : Admissible K H) (hP : Admissible L P)
    (hT : Admissible L T) (hU : Admissible L U)
    (hG : DecimalDigits.carry H K=1)
    (hNP : DecimalDigits.carry P L=0)
    (hNT : DecimalDigits.carry T L=0)
    (hNU : DecimalDigits.carry U L=0)
    (hGU : ∀ i, i<L → nextColumns H K i=U i)
    (hUT : ∀ i, i<L → nextColumns U L i=T i)
    (hTP : ∀ i, i<L → nextColumns T L i=P i)
    (hPF : ∀ i, i<L → nextColumns P L i=F i)
    (hHfour : H 4=9)
    (hHl : DecimalDigits.carry H 5=0)
    (hHr : DecimalDigits.carry H (K-5)=1)
    (hPl : DecimalDigits.carry P 5=1)
    (hPr : DecimalDigits.carry P (L-5)=n)
    (hTl : DecimalDigits.carry T 5=1)
    (hTr : DecimalDigits.carry T (L-5)=1)
    (hUl : DecimalDigits.carry U 5=1)
    (hUr : DecimalDigits.carry U (L-5)=0)
    (hbound : H 5≤14) :
    FixedLowerSixthCases
      (H 5) (DecimalDigits.carry H (K-6))
      (U 5) (DecimalDigits.carry U (L-6))
      (T 5) (DecimalDigits.carry T (L-6))
      (P 5) (DecimalDigits.carry P (L-6)) n (F 5) := by
  have hh := DecimalDigits.carry_bounded H K hH.2.2.1 (K-6) (by omega)
  have ha := DecimalDigits.carry_bounded U L hU.2.2.1 (L-6) (by omega)
  have hb := DecimalDigits.carry_bounded T L hT.2.2.1 (L-6) (by omega)
  have hk := DecimalDigits.carry_bounded P L hP.2.2.1 (L-6) (by omega)
  have hwr := reverse_frame H K 5 hH (by omega)
  rw [hHr] at hwr
  have hyr := reverse_frame U L 5 hU (by omega)
  rw [hUr] at hyr
  have hzr := reverse_frame T L 5 hT (by omega)
  rw [hTr] at hzr
  have hpr := reverse_frame P L 5 hP (by omega)
  rw [hPr] at hpr
  have hy := growing_emission H K 5 hH (by omega) (by decide) hG
  rw [hGU 5 (by omega),hHl,hHfour,hHr] at hy
  change U 5=SevenColumn.lowDigit (H 5) 0 at hy
  have hz := nongrowing_emission U L 5 hU (by omega) hNU
  rw [hUT 5 (by omega),hUl] at hz
  have hp := nongrowing_emission T L 5 hT (by omega) hNT
  rw [hTP 5 (by omega),hTl] at hp
  have hf := nongrowing_emission P L 5 hP (by omega) hNP
  rw [hPF 5 (by omega),hPl] at hf
  exact fixed_lower_sixth_cases
    (H 5) (DecimalDigits.carry H (K-6))
    (U 5) (DecimalDigits.carry U (L-6))
    (T 5) (DecimalDigits.carry T (L-6))
    (P 5) (DecimalDigits.carry P (L-6)) n (F 5)
    hbound (by omega) (by omega) (by omega) (by omega)
    hwr hy hyr hz hzr hp hpr hf

def FixedLowCoupledGrowingSource
    (t L n : Nat) (d p q u : Nat → Nat) : Prop :=
  ∃ e K a b, Canonical (orbit 196 (t-1-1-1-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum u L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ a=0 ∧
    wordPrefix (columnSum e K) 5=[10,4+9*a,7+9*b,7,9] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=0 ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=0 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    (b=0 →
      FixedLowerGrowingIncoming (t-1-1-1-1) K e ∧
      FixedLowerSixthCases
        (columnSum e K 5) (DecimalDigits.carry (columnSum e K) (K-6))
        (columnSum u L 5) (DecimalDigits.carry (columnSum u L) (L-6))
        (columnSum q L 5) (DecimalDigits.carry (columnSum q L) (L-6))
        (columnSum p L 5) (DecimalDigits.carry (columnSum p L) (L-6))
        n (columnSum d L 5))

def FixedLowReturnLowerHistory (t L n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 6≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 5=[10,4,16,3,4+n] ∧
  4≤t ∧ ∃ p q u,
    SameNongrowingFourStep t L d p L [10,4,16,3] [5,2,8,1] ∧
    SameNongrowingFourStep (t-1) L p q L [5,2,8,1] [2,11,3,10] ∧
    SameNongrowingFourStep (t-1-1) L q u L [2,11,3,10] [1,5,11,14] ∧
    columnSum p L 4=12 ∧
    DecimalDigits.carry (columnSum p L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum p L) (L-5)=n ∧
    columnSum q L 4=15 ∧
    DecimalDigits.carry (columnSum q L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum q L) (L-5)=1 ∧
    columnSum u L 4=17 ∧
    DecimalDigits.carry (columnSum u L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum u L) (L-5)=0 ∧
    FixedLowCoupledGrowingSource t L n d p q u

theorem refine_fixed_low_return_lower_history
    (t L n : Nat) (d : Nat → Nat)
    (old : FixedLowReturnHistory t L n d) :
    FixedLowReturnLowerHistory t L n d := by
  obtain ⟨hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,hGrowing⟩ := old
  obtain ⟨e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5⟩ := hGrowing
  refine ⟨hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,
    e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,?_⟩
  intro hb0
  have hpre0 : wordPrefix (columnSum e K) 5=[10,4,7,7,9] := by
    simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hpre
  have hIncoming := actual_ten_four_seven_seven_nine_growing_incoming
    (t-1-1-1-1) K e (by omega) he hpre0
  have hIncomingSaved := hIncoming
  obtain ⟨_R,_J,_ap,_ar,_as,_hR,_hJ,_hJK,_hwR,_hmapR,_hgR,_hap,_har,_has,_hpR,
    _hRl1,_hRl2,_hRl3,_hRl4,_hRl5,_hRr1,_hRr2,_hRr3,_hRr4,hbound⟩ := hIncoming
  have hAdmH : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hAdmP : Admissible L (columnSum p L) := canonical_admissible _ _ _ hP.1
  have hAdmT : Admissible L (columnSum q L) := canonical_admissible _ _ _ hT.1
  have hAdmU : Admissible L (columnSum u L) := canonical_admissible _ _ _ hU.1
  have hHfour : columnSum e K 4=9 :=
    congrArg (fun z : List Nat => z.getD 4 0) hpre
  have hPl : DecimalDigits.carry (columnSum p L) 5=1 :=
    lower_carry_five (columnSum p L) 5 2 8 1 12 hP.2.2.2.2.2.2.1 hP4
  have hTl : DecimalDigits.carry (columnSum q L) 5=1 :=
    lower_carry_five (columnSum q L) 2 11 3 10 15 hT.2.2.2.2.2.2.1 hT4
  have hUl : DecimalDigits.carry (columnSum u L) 5=1 :=
    lower_carry_five (columnSum u L) 1 5 11 14 17 hU.2.2.2.2.2.2.1 hU4
  have hcases := fixed_lower_sixths_from_maps K L n
    (columnSum d L) (columnSum p L) (columnSum q L)
    (columnSum u L) (columnSum e K)
    (by omega) hL hAdmH hAdmP hAdmT hAdmU hg
    hP.2.2.2.2.1 hT.2.2.2.2.1 hU.2.2.2.2.1
    hmap hU.2.2.2.1 hT.2.2.2.1 hP.2.2.2.1
    hHfour hl5 hr5 hPl hPr5 hTl hTr5 hUl hUr5 hbound
  exact ⟨hIncomingSaved,hcases⟩

theorem fixed_low_return_lower_preserves_history
    (t L n : Nat) (d : Nat → Nat)
    (history : FixedLowReturnLowerHistory t L n d) :
    FixedLowReturnHistory t L n d := by
  obtain ⟨hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,hGrowing⟩ := history
  obtain ⟨e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,_hnew⟩ := hGrowing
  exact ⟨hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,
    e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5⟩

def BOneNongrowingUpperFixedReturnLower
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperLowFourth t L j c n d ∧
  ∃ e K a b r s z,
    Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧
    wordPrefix (columnSum e K) 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    DecimalDigits.carry (columnSum e K) (K-5)=z ∧
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1 ∧ (b=1 → c=0 ∧ s=0) ∧
    (b=1 → FixedLowReturnHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnLowerHistory (t-1) K n e)

private theorem refine_nongrowing_upper_fixed_return_lower
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingUpperFixedReturn t L j c n d) :
    BOneNongrowingUpperFixedReturnLower t L j c n d := by
  obtain ⟨hprevious,e,K,a,b,r,s,z,he,hK,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero,hbr,hcs,hfixed⟩ := old
  refine ⟨hprevious,e,K,a,b,r,s,z,he,hK,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero,hbr,hcs,hfixed,?_⟩
  intro hb1
  exact refine_fixed_low_return_lower_history (t-1) K n e (hfixed hb1)

def BOneNongrowingFixedReturnLowerEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingLowFourthEarlierHistory t L j c n d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ c<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 4=[5,2,7,3+5*c] ∧
  BOneNongrowingFifthFrame j c n L (columnSum d L) ∧
  3≤t ∧ ∃ e f,
    SameNongrowingFourStep t L d e L
      [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
    SameNongrowingFourStep (t-1) L e f L
      [2,11,3,1+3*c] [1,5,11,10+c] ∧
    columnSum e L 4+15*c=15+2*n+j*n ∧
    DecimalDigits.carry (columnSum e L) 5+c=1 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 ∧
    columnSum f L 4=7+2*c+n+c*j*n ∧
    DecimalDigits.carry (columnSum f L) 5=c ∧
    DecimalDigits.carry (columnSum f L) (L-5)+2*c*j*n=c+j*n ∧
    BOneNongrowingUpperFixedReturn (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnLower (t-2) L j c n f

private theorem refine_nongrowing_fixed_return_lower_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingFixedReturnEarlierHistory t L j c n d) :
    BOneNongrowingFixedReturnLowerEarlierHistory t L j c n d := by
  obtain ⟨hprevious,hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hupper⟩ := old
  exact ⟨hprevious,hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hupper,
    refine_nongrowing_upper_fixed_return_lower (t-2) L j c n f hupper⟩

def BOneFixedReturnLowerHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneLowFourthHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingFixedReturnEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnLowerEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_fixed_return_lower_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFixedReturnHistory t L j c n d) :
    BOneFixedReturnLowerHistory t L j c n d := by
  obtain ⟨hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := old
  refine ⟨hprevious,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,hearlier,
      refine_nongrowing_fixed_return_lower_earlier (t-1) K j c n e hearlier⟩
  · exact Or.inr hg

theorem bone_fixed_return_lower_preserves_history
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFixedReturnLowerHistory t L j c n d) :
    BOneFixedReturnHistory t L j c n d := by
  obtain ⟨hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := history
  refine ⟨hprevious,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier,_hnew⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,hearlier⟩
  · exact Or.inr hg

#print axioms actual_five_two_three_thirteen_fourteen_impossible
#print axioms actual_ten_four_seven_seven_nine_growing_incoming
#print axioms fixed_lower_fourteen_local_frames
#print axioms refine_fixed_low_return_lower_history
#print axioms fixed_low_return_lower_preserves_history
#print axioms refine_bone_fixed_return_lower_history
#print axioms bone_fixed_return_lower_preserves_history

end Actual196C2BOneFixedReturnLowerMode
