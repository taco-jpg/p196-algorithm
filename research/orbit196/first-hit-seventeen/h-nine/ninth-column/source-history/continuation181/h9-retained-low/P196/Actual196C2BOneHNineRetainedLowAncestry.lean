import P196.Actual196C2BOneHNineParentLowNinth

/-!
The remaining low ninth values retain their complete actual predecessor chain.
The terminal source width and tenth-column restrictions are derived from the
SAME words and maps. Both original low ninth alternatives remain explicit.
The four inverse rows are reused from saved exploration. Private utilities
are exact attributed ParentLowNinth copies; its terminal port theorem is reused.
No actual-orbit existence or global first-hit conclusion is asserted here.
-/
namespace Actual196C2BOneHNineRetainedLowAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneHNineParentLowNinth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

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

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem actual_nine_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=p)
    (hbad : p.getD 0 0 ≠ p.getD 8 0) : 10≤L := by
  by_cases hlarge : 10≤L
  · exact hlarge
  · have hLeq : L=9 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h8 := congrArg (fun s : List Nat => s.getD 8 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 8=p.getD 8 0 at h8
    have hi0 : L-1-0=8 := by omega
    rw [hi0,h0,h8] at hs0
    exact False.elim (hbad hs0)

private theorem actual_nine_predecessor_with_maps
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=p)
    (hbad : p.getD 0 0 ≠ p.getD 8 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 9≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (columnSum e K) 9 ∈ prefixPredecessors p := by
  have hL10 := actual_nine_nonreflection_width t L d p hL hd hp hbad
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 9≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 9=wordPrefix (columnSum d L) 9 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,
      nextColumns q K 6,nextColumns q K 7,nextColumns q K 8]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7,columnSum d L 8]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),
      hmap 6 (by omega),hmap 7 (by omega),hmap 8 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 9 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,by omega,hw,hmap,hmem⟩

private theorem terminal_predecessor_fields (q : Nat → Nat)
    (hp : wordPrefix q 9 ∈ terminalTwelvePredecessors) :
    q 0=10 ∧ q 4=5 ∧ q 5=9 ∧ q 6=15 ∧ q 7=2 ∧ q 8=9 := by
  simp only [terminalTwelvePredecessors,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    exact ⟨congrArg (fun s : List Nat => s.getD 0 0) hp,
      congrArg (fun s : List Nat => s.getD 4 0) hp,
      congrArg (fun s : List Nat => s.getD 5 0) hp,
      congrArg (fun s : List Nat => s.getD 6 0) hp,
      congrArg (fun s : List Nat => s.getD 7 0) hp,
      congrArg (fun s : List Nat => s.getD 8 0) hp⟩

private theorem head_ten_grows (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (h0 : q 0=10) :
    DecimalDigits.carry q K=1 := by
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have hr := reverse_frame q K 0 ha ha.1
  change (q 0+DecimalDigits.carry q (K-1))/10=DecimalDigits.carry q K at hr
  rw [h0] at hr
  have hv : (10+DecimalDigits.carry q (K-1))/10=1 := by omega
  exact hr.symm.trans hv

private theorem terminal_delay_reverse (r : Nat) (hr : r<2)
    (he : 12=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 2 r) : r=1 := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl | rfl
  · have hbad : (12 : Nat)=11 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    cases hbad
  · rfl

private theorem nine_reverse_one (r : Nat) (hr : r<2)
    (he : SevenColumn.carry 9 r=1) : r=1 := by
  unfold SevenColumn.carry at he
  omega


private theorem terminal_predecessor_ne_nine (q : Nat → Nat)
    (hp : wordPrefix q 9 ∈ terminalTwelvePredecessors) :
    q 1≠9 ∧ q 2≠9 ∧ q 3≠9 := by
  simp only [terminalTwelvePredecessors,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · have h1 : q 1=3 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=3 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=2 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩
  · have h1 : q 1=3 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=3 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=11 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩
  · have h1 : q 1=3 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=12 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=2 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩
  · have h1 : q 1=3 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=12 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=11 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩
  · have h1 : q 1=12 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=3 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=2 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩
  · have h1 : q 1=12 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=3 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=11 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩
  · have h1 : q 1=12 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=12 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=2 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩
  · have h1 : q 1=12 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : q 2=12 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : q 3=11 := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact ⟨by rw [h1]; decide,by rw [h2]; decide,by rw [h3]; decide⟩

private theorem terminal_source_width
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 9≤K)
    (h1 : q 1≠9) (h2 : q 2≠9) (h3 : q 3≠9)
    (h4 : q 4=5) (h6 : q 6=15) (h7 : q 7=2) (h8 : q 8=9)
    (hl8 : DecimalDigits.carry q 8=0) (hl9 : DecimalDigits.carry q 9=0)
    (hr9 : DecimalDigits.carry q (K-9)=1) : 19≤K := by
  by_cases hlarge : 19≤K
  · exact hlarge
  · have hc : K=9 ∨ K=10 ∨ K=11 ∨ K=12 ∨ K=13 ∨ K=14 ∨
        K=15 ∨ K=16 ∨ K=17 ∨ K=18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · change (0 : Nat)=1 at hr9
      cases hr9
    · have hs := ha.2.2.2.1 8 (by decide)
      change q 8=q 1 at hs
      exact False.elim (h1 (hs.symm.trans h8))
    · have hs := ha.2.2.2.1 8 (by decide)
      change q 8=q 2 at hs
      exact False.elim (h2 (hs.symm.trans h8))
    · have hs := ha.2.2.2.1 8 (by decide)
      change q 8=q 3 at hs
      exact False.elim (h3 (hs.symm.trans h8))
    · have hs := ha.2.2.2.1 8 (by decide)
      change q 8=q 4 at hs
      rw [h8,h4] at hs
      cases hs
    · have hs := ha.2.2.2.1 6 (by decide)
      change q 6=q 7 at hs
      rw [h6,h7] at hs
      cases hs
    · have hs := ha.2.2.2.1 8 (by decide)
      change q 8=q 6 at hs
      rw [h8,h6] at hs
      cases hs
    · have hs := ha.2.2.2.1 8 (by decide)
      change q 8=q 7 at hs
      rw [h8,h7] at hs
      cases hs
    · change DecimalDigits.carry q 8=1 at hr9
      exact False.elim (Nat.zero_ne_one (hl8.symm.trans hr9))
    · change DecimalDigits.carry q 9=1 at hr9
      exact False.elim (Nat.zero_ne_one (hl9.symm.trans hr9))

private theorem source_tenth_scalar (A C n : Nat)
    (hA : A≤18) (hn : n<2)
    (hcarry : SevenColumn.carry A n=1)
    (hC : C=A%10) (hmin : 4≤C) :
    A=9 ∨ (14≤A ∧ A≤18) := by
  unfold SevenColumn.carry at hcarry
  by_cases hsmall : A<10
  · left
    omega
  · right
    omega

structure TerminalTwelveSourceHistory (t L : Nat) (d : Nat → Nat) : Prop where
  original : Canonical (orbit 196 t) d L ∧
    wordPrefix (columnSum d L) 9=[1,4,6,5,7,15,5,8,12]
  width : 20≤L
  predecessor :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 19≤K ∧ t-1<t ∧ K+1=L ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (columnSum e K) 9 ∈ terminalTwelvePredecessors ∧
      DecimalDigits.carry (columnSum e K) 8=0 ∧
      DecimalDigits.carry (columnSum e K) 9=0 ∧
      DecimalDigits.carry (columnSum e K) (K-8)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-9)=1 ∧
      DecimalDigits.carry (columnSum d L) (L-9)=0 ∧
      columnSum d L 9=(columnSum e K 9)%10 ∧ columnSum d L 9≤9 ∧
      (4≤columnSum d L 9 →
        columnSum e K 9=9 ∨ (14≤columnSum e K 9 ∧ columnSum e K 9≤18))


theorem actual_terminal_twelve_source_history
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[1,4,6,5,7,15,5,8,12]) :
    TerminalTwelveSourceHistory t L d := by
  obtain ⟨e,K,he,hK,hage,hw,hmap,hmem⟩ :=
    actual_nine_predecessor_with_maps t L d _ hL hd hp (by decide)
  rw [low_ninth_inverse_rows.1] at hmem
  let q := columnSum e K
  have haq : Admissible K q := canonical_admissible _ _ _ he
  obtain ⟨hq0,hq4,hq5,hq6,hq7,hq8⟩ := terminal_predecessor_fields q hmem
  obtain ⟨hq1,hq2,hq3⟩ := terminal_predecessor_ne_nine q hmem
  have hg := head_ten_grows q K haq hq0
  have hne : DecimalDigits.carry q K≠0 := by rw [hg]; decide
  change nextWidth q K=L at hw
  have hLK : L=K+1 := by
    simpa only [nextWidth,if_neg hne] using hw.symm
  have hl4 := DecimalDigits.carry_bounded q K haq.2.2.1 4 (by omega)
  have hl5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [hq4]
    omega
  have hl6 : DecimalDigits.carry q 6=0 := by
    change (q 5+DecimalDigits.carry q 5)/10=0
    simp only [hq5,hl5,Nat.reduceAdd,Nat.reduceDiv]
  have hl7 : DecimalDigits.carry q 7=1 := by
    change (q 6+DecimalDigits.carry q 6)/10=1
    simp only [hq6,hl6,Nat.reduceAdd,Nat.reduceDiv]
  have hl8 : DecimalDigits.carry q 8=0 := by
    change (q 7+DecimalDigits.carry q 7)/10=0
    simp only [hq7,hl7,Nat.reduceAdd,Nat.reduceDiv]
  have hl9 : DecimalDigits.carry q 9=0 := by
    change (q 8+DecimalDigits.carry q 8)/10=0
    simp only [hq8,hl8,Nat.reduceAdd,Nat.reduceDiv]
  have hc8 : columnSum d L 8=12 :=
    congrArg (fun s : List Nat => s.getD 8 0) hp
  have hem := growing_emission q K 8 haq (by omega) (by decide) hg
  change nextColumns q K 8=
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q 8)+
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q (K-8)) at hem
  rw [hmap 8 (by omega),hc8,hq8,hl8,hq7] at hem
  have hr8 := terminal_delay_reverse (DecimalDigits.carry q (K-8))
    (Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded q K haq.2.2.1 (K-8) (Nat.sub_le K 8))) hem
  have hrev := reverse_frame q K 8 haq (by omega)
  change SevenColumn.carry (q 8) (DecimalDigits.carry q (K-9))=
    DecimalDigits.carry q (K-8) at hrev
  rw [hq8,hr8] at hrev
  have hr9 := nine_reverse_one (DecimalDigits.carry q (K-9))
    (Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded q K haq.2.2.1 (K-9) (Nat.sub_le K 9))) hrev
  have hK19 := terminal_source_width q K haq hK hq1 hq2 hq3
    hq4 hq6 hq7 hq8 hl8 hl9 hr9
  have hL20 : 20≤L := by omega
  have hc9 := actual_terminal_twelve_reverse_nine_zero t L d hL hd hp
  have he9 := growing_emission q K 9 haq (by omega) (by decide) hg
  change nextColumns q K 9=
    SevenColumn.lowDigit (q 9) (DecimalDigits.carry q 9)+
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-9)) at he9
  rw [hmap 9 (by omega),hl9,hq8,hr9] at he9
  have hmod : columnSum d L 9=(q 9)%10 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he9
  have had := canonical_admissible _ _ _ hd
  have ht9 := reverse_frame (columnSum d L) L 9 had (by omega)
  change SevenColumn.carry (columnSum d L 9)
    (DecimalDigits.carry (columnSum d L) (L-10))=
      DecimalDigits.carry (columnSum d L) (L-9) at ht9
  rw [hc9] at ht9
  have hupper : columnSum d L 9≤9 := by
    unfold SevenColumn.carry at ht9
    omega
  have hcase : 4≤columnSum d L 9 →
      q 9=9 ∨ (14≤q 9 ∧ q 9≤18) := by
    intro hmin
    have hA := haq.2.2.1 9 (by omega)
    have hn := DecimalDigits.carry_bounded q K haq.2.2.1 (K-10) (Nat.sub_le K 10)
    have hc := reverse_frame q K 9 haq (by omega)
    change SevenColumn.carry (q 9) (DecimalDigits.carry q (K-10))=
      DecimalDigits.carry q (K-9) at hc
    rw [hr9] at hc
    exact source_tenth_scalar (q 9) (columnSum d L 9)
      (DecimalDigits.carry q (K-10)) hA (by omega) hc hmod hmin
  exact ⟨⟨hd,hp⟩,hL20,e,K,he,hK19,hage,hLK.symm,hg,hmap,hmem,
    hl8,hl9,hr8,hr9,hc9,hmod,hupper,hcase⟩


theorem retained_low_inverse_rows :
    prefixPredecessors [9,14,11,5,4,5,9,11,1] =
      [[4,17,5,2,12,2,4,15,10]] ∧
    prefixPredecessors [9,14,11,5,4,5,9,11,2] =
      [[4,17,5,2,12,2,4,15,10]] ∧
    prefixPredecessors [4,17,5,2,12,2,4,15,10] =
      [[2,8,12,10,15,10,11,17,4]] ∧
    prefixPredecessors [2,8,12,10,15,10,11,17,4] =
      [[1,4,6,5,7,15,5,8,12]] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

private theorem retained_root_inverse (x : Nat) (hx : 1≤x ∧ x≤2) :
    prefixPredecessors [9,14,11,5,4,5,9,11,x] =
      [[4,17,5,2,12,2,4,15,10]] := by
  have hc : x=1 ∨ x=2 := by omega
  rcases hc with rfl | rfl
  · exact retained_low_inverse_rows.1
  · exact retained_low_inverse_rows.2.1

private theorem head_small_nongrowing (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (h0 : q 0<9) :
    DecimalDigits.carry q K=0 := by
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have hr := reverse_frame q K 0 ha ha.1
  change (q 0+DecimalDigits.carry q (K-1))/10=DecimalDigits.carry q K at hr
  have hz : (q 0+DecimalDigits.carry q (K-1))/10=0 := by omega
  exact hr.symm.trans hz

private theorem four_emits_ten_reverse (r : Nat) (hr : r<2)
    (he : 10=SevenColumn.lowDigit 4 1+SevenColumn.lowDigit 4 r) : r=1 := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl | rfl
  · have hbad : (10 : Nat)=9 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    cases hbad
  · rfl

private theorem nongrowing_tenth_lower (C r B : Nat)
    (hr : r<2) (hB : 9≤B)
    (he : B=SevenColumn.lowDigit C 1+SevenColumn.lowDigit C r) : 4≤C := by
  by_cases hmin : 4≤C
  · exact hmin
  · have hC : C≤3 := by omega
    have hc1 : C+1<10 := by omega
    have hcr : C+r<10 := by omega
    unfold SevenColumn.lowDigit at he
    rw [Nat.mod_eq_of_lt hc1,Nat.mod_eq_of_lt hcr] at he
    omega

structure RetainedLowRootHistory (t L x : Nat) (d : Nat → Nat) : Prop where
  original : Canonical (orbit 196 t) d L ∧
    wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x] ∧ 1≤x ∧ x≤2
  width : 20≤L
  age : 4≤t
  earlier :
    ∃ e b c : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 (t-2)) b L ∧
      Canonical (orbit 196 (t-3)) c L ∧
      wordPrefix (columnSum e L) 9=[4,17,5,2,12,2,4,15,10] ∧
      wordPrefix (columnSum b L) 9=[2,8,12,10,15,10,11,17,4] ∧
      wordPrefix (columnSum c L) 9=[1,4,6,5,7,15,5,8,12] ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      DecimalDigits.carry (columnSum b L) L=0 ∧
      DecimalDigits.carry (columnSum c L) L=0 ∧
      nextWidth (columnSum e L) L=L ∧
      nextWidth (columnSum b L) L=L ∧
      nextWidth (columnSum c L) L=L ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum d L i) ∧
      (∀ i, i<L → nextColumns (columnSum b L) L i=columnSum e L i) ∧
      (∀ i, i<L → nextColumns (columnSum c L) L i=columnSum b L i) ∧
      DecimalDigits.carry (columnSum b L) (L-9)=1 ∧
      DecimalDigits.carry (columnSum c L) 9=1 ∧
      DecimalDigits.carry (columnSum c L) (L-9)=0 ∧
      4≤columnSum c L 9 ∧ columnSum c L 9≤9 ∧
      TerminalTwelveSourceHistory (t-3) L c


theorem actual_retained_low_root_history
    (t L x : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (hx : 1≤x ∧ x≤2) : RetainedLowRootHistory t L x d := by
  have hbad : ([9,14,11,5,4,5,9,11,x] : List Nat).getD 0 0 ≠
      ([9,14,11,5,4,5,9,11,x] : List Nat).getD 8 0 := by
    change 9≠x
    omega
  obtain ⟨e,K,he,_hK,_hageE,hwE,hmapE,hmemE⟩ :=
    actual_nine_predecessor_with_maps t L d _ hL hd hp hbad
  rw [retained_root_inverse x hx] at hmemE
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmemE
  have hae := canonical_admissible _ _ _ he
  have he0 : columnSum e K 0=4 :=
    congrArg (fun s : List Nat => s.getD 0 0) hmemE
  have hnE := head_small_nongrowing (columnSum e K) K hae
    (by rw [he0]; decide)
  have hKE : K=L := by
    simpa only [nextWidth,if_pos hnE] using hwE
  subst K
  obtain ⟨b,J,hb0,_hJ,_hageB,hwB,hmapB,hmemB⟩ :=
    actual_nine_predecessor_with_maps (t-1) L e _ hL he hmemE (by decide)
  rw [retained_low_inverse_rows.2.2.1] at hmemB
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmemB
  have hab := canonical_admissible _ _ _ hb0
  have hbHead : columnSum b J 0=2 :=
    congrArg (fun s : List Nat => s.getD 0 0) hmemB
  have hnB := head_small_nongrowing (columnSum b J) J hab
    (by rw [hbHead]; decide)
  have hJL : J=L := by
    simpa only [nextWidth,if_pos hnB] using hwB
  subst J
  have hb : Canonical (orbit 196 (t-2)) b L := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hb0
  obtain ⟨c,M,hc0,_hM,_hageC,hwC,hmapC,hmemC⟩ :=
    actual_nine_predecessor_with_maps (t-2) L b _ hL hb hmemB (by decide)
  rw [retained_low_inverse_rows.2.2.2] at hmemC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmemC
  have hac := canonical_admissible _ _ _ hc0
  have hcHead : columnSum c M 0=1 :=
    congrArg (fun s : List Nat => s.getD 0 0) hmemC
  have hnC := head_small_nongrowing (columnSum c M) M hac
    (by rw [hcHead]; decide)
  have hML : M=L := by
    simpa only [nextWidth,if_pos hnC] using hwC
  subst M
  have hc : Canonical (orbit 196 (t-3)) c L := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hc0
  have hterminal := actual_terminal_twelve_source_history (t-3) L c hL hc hmemC
  obtain ⟨r,N,_hr,_hN,hageR,_hwidthR,_hgR,_hmapR,_hprefixR,
    _hlR8,_hlR9,_hrR8,_hrR9,hcReverse9,_hmodC,hupperC,_hcaseR⟩ :=
    hterminal.predecessor
  have hL20 := hterminal.width
  have hage : 4≤t := by omega

  have hb7 : columnSum b L 7=17 :=
    congrArg (fun s : List Nat => s.getD 7 0) hmemB
  have hb8 : columnSum b L 8=4 :=
    congrArg (fun s : List Nat => s.getD 8 0) hmemB
  have he8 : columnSum e L 8=10 :=
    congrArg (fun s : List Nat => s.getD 8 0) hmemE
  have hbl7 := DecimalDigits.carry_bounded (columnSum b L) L
    hab.2.2.1 7 (by omega)
  have hbl8 : DecimalDigits.carry (columnSum b L) 8=1 := by
    change (columnSum b L 7+DecimalDigits.carry (columnSum b L) 7)/10=1
    rw [hb7]
    omega
  have hBE8 := nongrowing_emission (columnSum b L) L 8 hab (by omega) hnB
  change nextColumns (columnSum b L) L 8=
    SevenColumn.lowDigit (columnSum b L 8) (DecimalDigits.carry (columnSum b L) 8)+
    SevenColumn.lowDigit (columnSum b L 8) (DecimalDigits.carry (columnSum b L) (L-9)) at hBE8
  rw [hmapB 8 (by omega),he8,hb8,hbl8] at hBE8
  have hBr9 := four_emits_ten_reverse (DecimalDigits.carry (columnSum b L) (L-9))
    (Nat.lt_succ_of_le (DecimalDigits.carry_bounded (columnSum b L) L
      hab.2.2.1 (L-9) (Nat.sub_le L 9))) hBE8
  have hc8 : columnSum c L 8=12 :=
    congrArg (fun s : List Nat => s.getD 8 0) hmemC
  have hcl8 := DecimalDigits.carry_bounded (columnSum c L) L
    hac.2.2.1 8 (by omega)
  have hCl9 : DecimalDigits.carry (columnSum c L) 9=1 := by
    change (columnSum c L 8+DecimalDigits.carry (columnSum c L) 8)/10=1
    rw [hc8]
    omega
  have hbr10 := DecimalDigits.carry_bounded (columnSum b L) L
    hab.2.2.1 (L-10) (Nat.sub_le L 10)
  have hB9rev := reverse_frame (columnSum b L) L 9 hab (by omega)
  change SevenColumn.carry (columnSum b L 9)
    (DecimalDigits.carry (columnSum b L) (L-10))=
      DecimalDigits.carry (columnSum b L) (L-9) at hB9rev
  rw [hBr9] at hB9rev
  have hB9min : 9≤columnSum b L 9 := by
    unfold SevenColumn.carry at hB9rev
    omega
  have hCB9 := nongrowing_emission (columnSum c L) L 9 hac (by omega) hnC
  change nextColumns (columnSum c L) L 9=
    SevenColumn.lowDigit (columnSum c L 9) (DecimalDigits.carry (columnSum c L) 9)+
    SevenColumn.lowDigit (columnSum c L 9) (DecimalDigits.carry (columnSum c L) (L-10)) at hCB9
  rw [hmapC 9 (by omega),hCl9] at hCB9
  have hC9min := nongrowing_tenth_lower (columnSum c L 9)
    (DecimalDigits.carry (columnSum c L) (L-10)) (columnSum b L 9)
    (Nat.lt_succ_of_le (DecimalDigits.carry_bounded (columnSum c L) L
      hac.2.2.1 (L-10) (Nat.sub_le L 10))) hB9min hCB9
  refine { original := ⟨hd,hp,hx.1,hx.2⟩
           width := hL20
           age := hage
           earlier := ?_ }
  exact ⟨e,b,c,he,hb,hc,hmemE,hmemB,hmemC,hnE,hnB,hnC,
    hwE,hwB,hwC,hmapE,hmapB,hmapC,hBr9,hCl9,hcReverse9,hC9min,hupperC,hterminal⟩

theorem actual_retained_low_root_width_twenty
    (t L x : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (hx : 1≤x ∧ x≤2) : 20≤L :=
  (actual_retained_low_root_history t L x d hL hd hp hx).width

end Actual196C2BOneHNineRetainedLowAncestry

#print axioms Actual196C2BOneHNineRetainedLowAncestry.actual_terminal_twelve_source_history
#print axioms Actual196C2BOneHNineRetainedLowAncestry.retained_low_inverse_rows
#print axioms Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_history
#print axioms Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_width_twenty
