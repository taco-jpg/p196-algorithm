import P196.Direct196Overflow.FirstHitBoundedGap
import P196.Direct196Overflow.AZeroTailHistory
import P196.Direct196Overflow.AZeroFullColumns

/-!
Selected-row helpers for the original ten-transition A obstruction.
Existing generic local tail theorems are applied to the original H/G/F rows.
The initial J/K refinement reuses the exact private scalar proof from
AZeroBoundedGap; it is needed here under the weaker m>=4 premise.
No new predecessors or independently chosen carry ports are introduced.
-/
namespace Direct196Overflow.AZeroTenLayerActual
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem prefix_three (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3 = [a,b,c]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c := by
  refine ⟨?_,?_,?_⟩
  · simpa using ZeroGapBWhole.prefix_value q 3 [a,b,c] hp 0 (by decide)
  · simpa using ZeroGapBWhole.prefix_value q 3 [a,b,c] hp 1 (by decide)
  · simpa using ZeroGapBWhole.prefix_value q 3 [a,b,c] hp 2 (by decide)

private theorem zero_prefix_value (q : Nat → Nat) (m a j : Nat)
    (hp : wordPrefix q (m + 3) = [a,a] ++ List.replicate (m + 1) 0)
    (hj : j < m + 1) : q (j + 2) = 0 := by
  have hv := ZeroGapBWhole.prefix_value q (m + 3)
    ([a,a] ++ List.replicate (m + 1) 0) hp (j + 2) (by omega)
  change q (j + 2) = (List.replicate (m + 1) 0).getD j 0 at hv
  simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv

private theorem tail_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

private theorem selected_jk_prefixes (W : Nat) (j k l i : Nat → Nat)
    (hW : 4 ≤ W)
    (haj : Admissible W j) (hak : Admissible W k)
    (hal : Admissible W l)
    (hcj : DecimalDigits.carry j W = 0)
    (hck : DecimalDigits.carry k W = 0)
    (hcl : DecimalDigits.carry l W = 0)
    (hj : wordPrefix j 3 = [4,2,4] ∨ wordPrefix j 3 = [4,2,7])
    (hk : wordPrefix k 3 = [2,1,2] ∨ wordPrefix k 3 = [2,1,3])
    (hl : wordPrefix l 3 = [1,0,11])
    (hl3 : l 3 = 3) (hlh4 : DecimalDigits.carry l (W-4) = 0)
    (hi2 : i 2 = 9) (hi3 : i 3 = 9)
    (hji : ∀ a, a < W → nextColumns j W a = i a)
    (hkj : ∀ a, a < W → nextColumns k W a = j a)
    (hlk : ∀ a, a < W → nextColumns l W a = k a) :
    wordPrefix j 4 = [4,2,4,14] ∧ wordPrefix k 4 = [2,1,2,7] := by
  have hjv : j 0 = 4 ∧ j 1 = 2 ∧ (j 2 = 4 ∨ j 2 = 7) := by
    rcases hj with hj | hj
    · obtain ⟨h0,h1,h2⟩ := prefix_three j 4 2 4 hj
      exact ⟨h0,h1,Or.inl h2⟩
    · obtain ⟨h0,h1,h2⟩ := prefix_three j 4 2 7 hj
      exact ⟨h0,h1,Or.inr h2⟩
  have hkv : k 0 = 2 ∧ k 1 = 1 ∧ (k 2 = 2 ∨ k 2 = 3) := by
    rcases hk with hk | hk
    · obtain ⟨h0,h1,h2⟩ := prefix_three k 2 1 2 hk
      exact ⟨h0,h1,Or.inl h2⟩
    · obtain ⟨h0,h1,h2⟩ := prefix_three k 2 1 3 hk
      exact ⟨h0,h1,Or.inr h2⟩
  obtain ⟨hl0,hl1,hl2⟩ := prefix_three l 1 0 11 hl
  have hjlow2 : DecimalDigits.carry j 2 = 0 := by
    simp [DecimalDigits.carry,hjv.1,hjv.2.1]
  have hklow2 : DecimalDigits.carry k 2 = 0 := by
    simp [DecimalDigits.carry,hkv.1,hkv.2.1]
  have hllow3 : DecimalDigits.carry l 3 = 1 := by
    simp [DecimalDigits.carry,hl0,hl1,hl2]
  have hjb2 := carry_bounded j W haj.2.2.1 (W-1-2) (by omega)
  have hjemit2 := folded_emission_no_overflow j W 2 (by omega) haj.2.2.2.1 hcj
  rw [hji 2 (by omega),hi2,hjlow2,Nat.add_zero] at hjemit2
  have hj2small : j 2 < 10 := by omega
  have hj2highsmall : j 2 + DecimalDigits.carry j (W-1-2) < 10 := by omega
  rw [Nat.mod_eq_of_lt hj2small,Nat.mod_eq_of_lt hj2highsmall] at hjemit2
  have hj2 : j 2 = 4 := by omega
  have hkb2 := carry_bounded k W hak.2.2.1 (W-1-2) (by omega)
  have hkemit2 := folded_emission_no_overflow k W 2 (by omega) hak.2.2.2.1 hck
  rw [hkj 2 (by omega),hj2,hklow2,Nat.add_zero] at hkemit2
  have hk2small : k 2 < 10 := by omega
  have hk2highsmall : k 2 + DecimalDigits.carry k (W-1-2) < 10 := by omega
  rw [Nat.mod_eq_of_lt hk2small,Nat.mod_eq_of_lt hk2highsmall] at hkemit2
  have hk2 : k 2 = 2 := by omega
  have hlemit3 := folded_emission_no_overflow l W 3 (by omega) hal.2.2.2.1 hcl
  rw [hlk 3 (by omega),hl3,hllow3,show W-1-3=W-4 by omega,hlh4] at hlemit3
  have hk3 : k 3 = 7 := hlemit3
  have hjlow3 : DecimalDigits.carry j 3 = 0 := by
    change (j 2 + DecimalDigits.carry j 2) / 10 = 0
    rw [hj2,hjlow2]
  have hklow3 : DecimalDigits.carry k 3 = 0 := by
    change (k 2 + DecimalDigits.carry k 2) / 10 = 0
    rw [hk2,hklow2]
  have hkb3 := carry_bounded k W hak.2.2.1 (W-1-3) (by omega)
  have hkemit3 := folded_emission_no_overflow k W 3 (by omega) hak.2.2.2.1 hck
  rw [hkj 3 (by omega),hk3,hklow3,Nat.add_zero] at hkemit3
  have hk3highsmall : 7 + DecimalDigits.carry k (W-1-3) < 10 := by omega
  rw [Nat.mod_eq_of_lt hk3highsmall] at hkemit3
  have hj3case : j 3 = 14 ∨ j 3 = 15 := by omega
  have hjb3 := carry_bounded j W haj.2.2.1 (W-1-3) (by omega)
  have hjemit3 := folded_emission_no_overflow j W 3 (by omega) haj.2.2.2.1 hcj
  rw [hji 3 (by omega),hi3,hjlow3,Nat.add_zero] at hjemit3
  have hj3 : j 3 = 14 := by
    rcases hj3case with h14 | h15
    · exact h14
    · rw [h15] at hjemit3
      omega
  constructor
  · change [j 0,j 1,j 2,j 3] = [4,2,4,14]
    rw [hjv.1,hjv.2.1,hj2,hj3]
  · change [k 0,k 1,k 2,k 3] = [2,1,2,7]
    rw [hkv.1,hkv.2.1,hk2,hk3]


private theorem prefix_succ (q : Nat → Nat) (k : Nat) :
    wordPrefix q (k+1) = wordPrefix q k ++ [q k] := by
  simp only [wordPrefix_eq_range_map,List.range_succ,List.map_append,
    List.map_cons,List.map_nil]

private theorem prefix_two (q : Nat → Nat) (k a b : Nat) (w : List Nat)
    (hp : wordPrefix q k = w) (ha : q k = a) (hb : q (k+1) = b) :
    wordPrefix q (k+2) = w ++ [a,b] := by
  rw [show k+2=(k+1)+1 by omega,prefix_succ,prefix_succ,hp,ha,hb]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem nines_carry (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m+3) = [16] ++ List.replicate (m+2) 9) :
    q (m+2) = 9 ∧ DecimalDigits.carry q (m+3) = 1 := by
  have h0 : q 0 = 16 := by
    simpa using ZeroGapBWhole.prefix_value q (m+3)
      ([16] ++ List.replicate (m+2) 9) hp 0 (by omega)
  have hn : ∀ j, j < m+2 → q (j+1) = 9 := by
    intro j hj
    have hv := ZeroGapBWhole.prefix_value q (m+3)
      ([16] ++ List.replicate (m+2) 9) hp (j+1) (by omega)
    change q (j+1) = (List.replicate (m+2) 9).getD j 0 at hv
    simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv
  have hc : ∀ j, j ≤ m+2 → DecimalDigits.carry q (j+1) = 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.zero_add,DecimalDigits.carry,h0,Nat.add_zero,Nat.reduceDiv]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hv := hn j (by omega)
      have hstep : DecimalDigits.carry q ((j+1)+1) = 1 := by
        change (q (j+1) + DecimalDigits.carry q (j+1)) / 10 = 1
        rw [hv,hprev]
      simpa only [Nat.succ_eq_add_one] using hstep
  refine ⟨?_,?_⟩
  · simpa only [show m+1+1=m+2 by omega] using hn (m+1) (by omega)
  · simpa only [show m+2+1=m+3 by omega] using hc (m+2) (Nat.le_refl _)

/-- Both surviving follower cases constrain the already selected H/G
rows; the full transition identities are hypotheses, not choices. -/
private theorem same_selected_hg_tails
    (L m b : Nat) (h g f : Nat → Nat)
    (hm : 4 ≤ m) (hL : 2*m+13 ≤ L) (hb : b=0 ∨ b=11)
    (hah : Admissible (L-2) h) (hag : Admissible (L-1) g)
    (hch : DecimalDigits.carry h (L-2) = 1)
    (hcg : DecimalDigits.carry g (L-1) = 0)
    (hhg : ∀ a, a < L-1 → nextColumns h (L-2) a = g a)
    (hgf : ∀ a, a < L-1 → nextColumns g (L-1) a = f a)
    (hph : wordPrefix h (m+3) = [16] ++ List.replicate (m+2) 9)
    (hpg : wordPrefix g (m+3) = [7,7] ++ List.replicate (m+1) 0)
    (hpf : wordPrefix f (m+5) =
      ZeroGapASecond.join [14,14,0] m 0 (if b=0 then [14,14] else [5,9])) :
    wordPrefix h (m+4) =
      ([16] ++ List.replicate (m+2) 9) ++ [if b=0 then 16 else 11] ∧
    wordPrefix g (m+5) =
      ([7,7] ++ List.replicate (m+1) 0) ++ (if b=0 then [7,7] else [2,9]) := by
  have hpfshort : wordPrefix f (m+3) = [14,14] ++ List.replicate (m+1) 0 := by
    have ht := congrArg (List.take (m+3)) hpf
    have he : (wordPrefix f (m+5)).take (m+3) = wordPrefix f (m+3) := by
      simp only [wordPrefix_eq_range_map,← List.map_take,List.take_range,
        Nat.min_eq_left (show m+3 ≤ m+5 by omega)]
    rw [he] at ht
    simpa [ZeroGapASecond.join,List.take_append,List.replicate_succ] using ht
  obtain ⟨hhn,hhlo⟩ := nines_carry h m hph
  have hhprev : h ((m+3)-1) = 9 := by
    simpa only [show (m+3)-1=m+2 by omega] using hhn
  have hgzero : g ((m+3)-1) = 0 := by
    simpa only [show (m+3)-1=m+2 by omega]
      using zero_prefix_value g m 7 m hpg (by omega)
  have hfzero : f ((m+3)-1) = 0 := by
    simpa only [show (m+3)-1=m+2 by omega]
      using zero_prefix_value f m 14 m hpfshort (by omega)
  rcases hb with hb | hb
  · subst b
    simp only [if_pos rfl] at hpf ⊢
    obtain ⟨hfa,hfb⟩ := tail_values f m 14 14 hpf
    have hfb' : f ((m+3)+1) = 14 := by
      simpa only [show (m+3)+1=m+4 by omega] using hfb
    obtain ⟨_,_,hg7,hg7next,_,_,_,_,_,_⟩ :=
      AZeroFollowerZero.same_zero_tail_fourteens h g f (L-2) (L-1) (m+3)
        hah hag (by omega) (by omega) (by omega) hch hcg hhg hgf
        hhprev hhlo hgzero hfzero (Or.inr hfa) (Or.inr hfb')
    have hh16 := (AZeroSurvivingMiddle.overflow_seven_seven_source_cases h
      (L-2) (m+3) hah (by omega) (by omega) hch hhprev hhlo
      ((hhg (m+3) (by omega)).trans hg7)
      ((hhg ((m+3)+1) (by omega)).trans hg7next)).1
    constructor
    · rw [show m+4=(m+3)+1 by omega,prefix_succ,hph,hh16]
    · simpa only [show (m+3)+2=m+5 by omega] using
        prefix_two g (m+3) 7 7 ([7,7] ++ List.replicate (m+1) 0)
          hpg hg7 hg7next
  · subst b
    simp only [show ¬(11:Nat)=0 by decide,if_false] at hpf ⊢
    obtain ⟨hfa,hfb⟩ := tail_values f m 5 9 hpf
    have hfb' : f ((m+3)+1) = 9 := by
      simpa only [show (m+3)+1=m+4 by omega] using hfb
    obtain ⟨hg2,hg9,_,_,_,_,_,_,hh11,_⟩ :=
      AZeroFollowerEleven.same_eleven_tail_source_cases h g f
        (L-2) (L-1) (m+3) hah hag (by omega) (by omega) (by omega)
        hch hcg hhg hgf hhprev hhlo hgzero hfzero hfa hfb'
    constructor
    · rw [show m+4=(m+3)+1 by omega,prefix_succ,hph,hh11]
    · simpa only [show (m+3)+2=m+5 by omega] using
        prefix_two g (m+3) 2 9 ([7,7] ++ List.replicate (m+1) 0)
          hpg hg2 hg9

private theorem selected_initial_prefixes
    (t L m finish : Nat) (i j k l : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m) (hL : 2*m+13 ≤ L)
    (hi : Canonical (orbit 196 (t-5)) i (L-2))
    (haj : Admissible (L-2) j) (hak : Admissible (L-2) k)
    (hal : Admissible (L-2) l)
    (hcj : DecimalDigits.carry j (L-2) = 0)
    (hck : DecimalDigits.carry k (L-2) = 0)
    (hcl : DecimalDigits.carry l (L-2) = 0)
    (hpi : wordPrefix (columnSum i (L-2)) 3 = [8,4,9])
    (hpj : wordPrefix j 3 = [4,2,4] ∨ wordPrefix j 3 = [4,2,7])
    (hpk : wordPrefix k 3 = [2,1,2] ∨ wordPrefix k 3 = [2,1,3])
    (hpl : wordPrefix l 3 = [1,0,11])
    (hl3 : l 3 = 3)
    (hcase : (columnSum i (L-2) 3 = 9 ∧ DecimalDigits.carry l (L-6) = 0) ∨
      (columnSum i (L-2) 3 = 14 ∧ DecimalDigits.carry l (L-6) = 1))
    (hroute : Route 1 (interval (columnSum i (L-2)) 2 (m+1)) finish)
    (hji : ∀ a, a < L-2 → nextColumns j (L-2) a = columnSum i (L-2) a)
    (hkj : ∀ a, a < L-2 → nextColumns k (L-2) a = j a)
    (hlk : ∀ a, a < L-2 → nextColumns l (L-2) a = k a) :
    wordPrefix (columnSum i (L-2)) 4 = [8,4,9,9] ∧
    wordPrefix j 4 = [4,2,4,14] ∧
    wordPrefix k 4 = [2,1,2,7] ∧
    wordPrefix l 4 = [1,0,11,3] := by
  obtain ⟨hi0,hi1,hi2⟩ := prefix_three (columnSum i (L-2)) 8 4 9 hpi
  have hr : Route 1 (interval (columnSum i (L-2)) 2 ((m-2)+3)) finish := by
    simpa only [show (m-2)+3=m+1 by omega] using hroute
  have hi3 := (AZeroSecondHold.actual_initial_two_neutral_holds
    (t-5) (L-2) (m-2) finish i (by omega) (by omega) hi hi0 hi1 hr).2
  have hlh4 : DecimalDigits.carry l ((L-2)-4) = 0 := by
    rcases hcase with ⟨_,hc⟩ | ⟨hv,_⟩
    · simpa only [show (L-2)-4=L-6 by omega] using hc
    · omega
  obtain ⟨hpj4,hpk4⟩ := selected_jk_prefixes (L-2) j k l
    (columnSum i (L-2)) (by omega) haj hak hal hcj hck hcl
    hpj hpk hpl hl3 hlh4 hi2 hi3 hji hkj hlk
  refine ⟨?_,hpj4,hpk4,?_⟩
  · change [columnSum i (L-2) 0,columnSum i (L-2) 1,
      columnSum i (L-2) 2,columnSum i (L-2) 3] = [8,4,9,9]
    rw [hi0,hi1,hi2,hi3]
  · obtain ⟨hl0,hl1,hl2⟩ := prefix_three l 1 0 11 hpl
    change [l 0,l 1,l 2,l 3] = [1,0,11,3]
    rw [hl0,hl1,hl2,hl3]

end Direct196Overflow.AZeroTenLayerActual
