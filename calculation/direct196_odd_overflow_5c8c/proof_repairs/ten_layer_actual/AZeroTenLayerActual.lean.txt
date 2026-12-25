import P196.Direct196Overflow.FirstHitBoundedGap
import P196.Direct196Overflow.AZeroFollowerEleven
import P196.Direct196Overflow.AZeroSurvivingMiddle
import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.AZeroTenLayerStrip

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
open Direct196Overflow.AZeroTenLayerStrip (Excluded hPrefix gPrefix fPrefix ePrefix dPrefix)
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
      rfl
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

/-- Supply every original physical column, including coordinates beyond
the shortest folded half, to the finite ten-row certificate. -/
private theorem physical_ten_strip
    (W m b finish : Nat) (r p l k j i h g f e d : Nat → Nat)
    (hW : 21 ≤ W) (hcase : Excluded m b)
    (har : Admissible (W-4) r)
    (hap : Admissible (W-3) p)
    (hal : Admissible (W-2) l)
    (hak : Admissible (W-2) k)
    (haj : Admissible (W-2) j)
    (hai : Admissible (W-2) i)
    (hah : Admissible (W-2) h)
    (hag : Admissible (W-1) g)
    (haf : Admissible (W-1) f)
    (hae : Admissible (W) e)
    (hcr : DecimalDigits.carry r (W-4) = 1)
    (hcp : DecimalDigits.carry p (W-3) = 1)
    (hcl : DecimalDigits.carry l (W-2) = 0)
    (hck : DecimalDigits.carry k (W-2) = 0)
    (hcj : DecimalDigits.carry j (W-2) = 0)
    (hci : DecimalDigits.carry i (W-2) = 0)
    (hch : DecimalDigits.carry h (W-2) = 1)
    (hcg : DecimalDigits.carry g (W-1) = 0)
    (hcf : DecimalDigits.carry f (W-1) = 1)
    (hce : DecimalDigits.carry e (W) = 0)
    (hrp : ∀ a, a < W-3 → nextColumns r (W-4) a = p a)
    (hplmap : ∀ a, a < W-2 → nextColumns p (W-3) a = l a)
    (hlk : ∀ a, a < W-2 → nextColumns l (W-2) a = k a)
    (hkj : ∀ a, a < W-2 → nextColumns k (W-2) a = j a)
    (hji : ∀ a, a < W-2 → nextColumns j (W-2) a = i a)
    (hih : ∀ a, a < W-2 → nextColumns i (W-2) a = h a)
    (hhg : ∀ a, a < W-1 → nextColumns h (W-2) a = g a)
    (hgf : ∀ a, a < W-1 → nextColumns g (W-1) a = f a)
    (hfe : ∀ a, a < W → nextColumns f (W-1) a = e a)
    (hed : ∀ a, a < W → nextColumns e (W) a = d a)
    (hpr : wordPrefix r 3 = [9,9,11])
    (hpp : wordPrefix p 3 = [10,9,1])
    (hpl : wordPrefix l 4 = [1,0,11,3])
    (hpk : wordPrefix k 4 = [2,1,2,7])
    (hpj : wordPrefix j 4 = [4,2,4,14])
    (hpi : wordPrefix i 4 = [8,4,9,9])
    (hph : wordPrefix h (hPrefix m b).length = hPrefix m b)
    (hpg : wordPrefix g (gPrefix m b).length = gPrefix m b)
    (hpf : wordPrefix f (fPrefix m b).length = fPrefix m b)
    (hpe : wordPrefix e (ePrefix m b).length = ePrefix m b)
    (hpd : wordPrefix d (dPrefix m b).length = dPrefix m b)
    (hbinary : ∀ a, a < W → d a = 0 ∨ d a = 11)
    (hroute : Route 1 (interval i 2 (m+1)) finish) : False := by
  apply AZeroTenLayerStrip.eleven_columns_impossible m b finish r p l k j i h g f e d
    (actualState (W-4) r)
    (actualState (W-3) p)
    (actualState (W-2) l)
    (actualState (W-2) k)
    (actualState (W-2) j)
    (actualState (W-2) i)
    (actualState (W-2) h)
    (actualState (W-1) g)
    (actualState (W-1) f)
    (actualState (W) e) hcase
  · simpa only [hcr] using actual_initial (W-4) r har
  · simpa only [hcp] using actual_initial (W-3) p hap
  · simpa only [hcl] using actual_initial (W-2) l hal
  · simpa only [hck] using actual_initial (W-2) k hak
  · simpa only [hcj] using actual_initial (W-2) j haj
  · simpa only [hci] using actual_initial (W-2) i hai
  · simpa only [hch] using actual_initial (W-2) h hah
  · simpa only [hcg] using actual_initial (W-1) g hag
  · simpa only [hcf] using actual_initial (W-1) f haf
  · simpa only [hce] using actual_initial (W) e hae
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-4) r har a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-3) p hap a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-2) l hal a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-2) k hak a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-2) j haj a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-2) i hai a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-2) h hah a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-1) g hag a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W-1) f haf a (by omega)
  · intro a ha
    exact AZeroFullColumns.actual_transition_full (W) e hae a (by omega)
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-4) r har a (by omega)).trans
      (hrp a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-3) p hap a (by omega)).trans
      (hplmap a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-2) l hal a (by omega)).trans
      (hlk a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-2) k hak a (by omega)).trans
      (hkj a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-2) j haj a (by omega)).trans
      (hji a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-2) i hai a (by omega)).trans
      (hih a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-2) h hah a (by omega)).trans
      (hhg a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-1) g hag a (by omega)).trans
      (hgf a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W-1) f haf a (by omega)).trans
      (hfe a (by omega))
  · intro a ha
    exact (AZeroFullColumns.actual_emit_full (W) e hae a (by omega)).trans
      (hed a (by omega))
  · intro a ha
    exact ZeroGapBWhole.prefix_value r 3 ([9,9,11]) hpr a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value p 3 ([10,9,1]) hpp a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value l 4 ([1,0,11,3]) hpl a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value k 4 ([2,1,2,7]) hpk a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value j 4 ([4,2,4,14]) hpj a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value i 4 ([8,4,9,9]) hpi a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value h (hPrefix m b).length (hPrefix m b) hph a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value g (gPrefix m b).length (gPrefix m b) hpg a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value f (fPrefix m b).length (fPrefix m b) hpf a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value e (ePrefix m b).length (ePrefix m b) hpe a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value d (dPrefix m b).length (dPrefix m b) hpd a ha
  · intro a ha; exact hbinary a (by omega)
  · exact hroute

/-- This contradiction applies to one fixed physical history on the196
orbit. The selected gap and follower are never replaced by other witnesses. -/
theorem same_history_parameters_not_excluded
    (t L m b : Nat) (d e f : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m) (hb : b=0 ∨ b=11)
    (hwidth : 2*m+13 ≤ L)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hf : Canonical (orbit 196 (t-2)) f (L-1))
    (hce : DecimalDigits.carry (columnSum e L) L = 0)
    (hcf : DecimalDigits.carry (columnSum f (L-1)) (L-1) = 1)
    (hpd : wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m b)
    (hpe : wordPrefix (columnSum e L) (m+5) =
      ZeroGapA.source m (if b=0 then 10 else 15))
    (hpf : wordPrefix (columnSum f (L-1)) (m+5) =
      ZeroGapASecond.join [14,14,0] m 0 (if b=0 then [14,14] else [5,9]))
    (hed : ∀ a, a < L → nextColumns (columnSum e L) L a = columnSum d L a)
    (hfe : ∀ a, a < L →
      nextColumns (columnSum f (L-1)) (L-1) a = columnSum e L a)
    (hbinary : ∀ a, a < L → columnSum d L a = 0 ∨ columnSum d L a = 11)
    (hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f) :
    ¬ Excluded m b := by
  intro hcase
  obtain ⟨g,h,i,j,k,l,p,r,hcan,hcarry,hprefix,hroute,hports,hmaps⟩ := hhistory
  obtain ⟨hg,hh,hi,hj,hk,hl,hp,hr⟩ := hcan
  obtain ⟨hcg,hch,hci,hcj,hck,hcl,hcp,hcr⟩ := hcarry
  obtain ⟨hpg,hph,hpi,hpj,hpk,hpl,hpp,hpr⟩ := hprefix
  obtain ⟨hl3,hp3,hportcase,hplow,hpdelay,hrlow,hrdelay⟩ := hports
  obtain ⟨hgf,hhg,hih,hji,hkj,hlk,hplmap,hrp⟩ := hmaps
  have har : Admissible (L-4) (columnSum r (L-4)) :=
    NormalizationBridge.canonical_admissible _ _ _ hr
  have hap : Admissible (L-3) (columnSum p (L-3)) :=
    NormalizationBridge.canonical_admissible _ _ _ hp
  have hal : Admissible (L-2) (columnSum l (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hl
  have hak : Admissible (L-2) (columnSum k (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hk
  have haj : Admissible (L-2) (columnSum j (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hj
  have hai : Admissible (L-2) (columnSum i (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hi
  have hah : Admissible (L-2) (columnSum h (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hh
  have hag : Admissible (L-1) (columnSum g (L-1)) :=
    NormalizationBridge.canonical_admissible _ _ _ hg
  have haf : Admissible (L-1) (columnSum f (L-1)) :=
    NormalizationBridge.canonical_admissible _ _ _ hf
  have hae : Admissible (L) (columnSum e (L)) :=
    NormalizationBridge.canonical_admissible _ _ _ he
  obtain ⟨hpi4,hpj4,hpk4,hpl4⟩ := selected_initial_prefixes t L m _
    i (columnSum j (L-2)) (columnSum k (L-2)) (columnSum l (L-2))
    ht hm hwidth hi haj hak hal hcj hck hcl
    hpi hpj hpk hpl hl3 hportcase hroute hji hkj hlk
  obtain ⟨hph4,hpg5⟩ := same_selected_hg_tails L m b
    (columnSum h (L-2)) (columnSum g (L-1)) (columnSum f (L-1))
    hm hwidth hb hah hag hch hcg hhg hgf hph hpg hpf
  have hhLen : (hPrefix m b).length = m+4 := by
    simp [hPrefix,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hgLen : (gPrefix m b).length = m+5 := by
    by_cases hz : b=0 <;> simp [gPrefix,hz,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hfLen : (fPrefix m b).length = m+5 := by
    by_cases hz : b=0 <;> simp [fPrefix,hz,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have heLen : (ePrefix m b).length = m+5 := by
    simp [ePrefix,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hdLen : (dPrefix m b).length = m+5 := by
    simp [dPrefix,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hph' : wordPrefix (columnSum h (L-2)) (hPrefix m b).length =
      hPrefix m b := by
    rw [hhLen]
    simpa only [hPrefix] using hph4
  have hpg' : wordPrefix (columnSum g (L-1)) (gPrefix m b).length =
      gPrefix m b := by
    rw [hgLen]
    simpa only [gPrefix] using hpg5
  have hpf' : wordPrefix (columnSum f (L-1)) (fPrefix m b).length =
      fPrefix m b := by
    rw [hfLen]
    simpa [fPrefix,ZeroGapASecond.join,List.replicate_succ,List.append_assoc] using hpf
  have hpe' : wordPrefix (columnSum e L) (ePrefix m b).length = ePrefix m b := by
    rw [heLen]
    simpa [ePrefix,ZeroGapA.source] using hpe
  have hpd' : wordPrefix (columnSum d L) (dPrefix m b).length = dPrefix m b := by
    rw [hdLen]
    simpa [dPrefix,ZeroGapA.target] using hpd
  exact physical_ten_strip L m b _
    (columnSum r (L-4)) (columnSum p (L-3)) (columnSum l (L-2))
    (columnSum k (L-2)) (columnSum j (L-2)) (columnSum i (L-2))
    (columnSum h (L-2)) (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) (by omega) hcase
    har hap hal hak haj hai hah hag haf hae
    hcr hcp hcl hck hcj hci hch hcg hcf hce
    hrp hplmap hlk hkj hji hih hhg hgf hfe hed
    hpr hpp hpl4 hpk4 hpj4 hpi4 hph' hpg' hpf' hpe' hpd' hbinary hroute

def ThreeCaseFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
    (∃ m b, 4 ≤ m ∧ m ≤ 7 ∧
      ((m=5 ∧ (b=0 ∨ b=11)) ∨ (m=6 ∧ b=0)) ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e f : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        Canonical (orbit 196 (t - 2)) f (L - 1) ∧
        DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
        columnSum f (L - 1) 0 = 14 ∧
        ((b = 0 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsZeroSurvivors m ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧
            2 * m + 13 ≤ L) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapASecond.join [14,14,0] m 0 [5,9] ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L)) ∧
        (∀ a, a < L →
          nextColumns (columnSum e L) L a = columnSum d L a) ∧
        (∀ a, a < L →
          nextColumns (columnSum f (L - 1)) (L - 1) a = columnSum e L a) ∧
        FirstHitEarlierHistory.EarlierAHistory t L m f) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L)

/-- Keep the SAME bounded-frontier witnesses and eliminate precisely the
five rejected parameter pairs. The entire B alternative is retained. -/
theorem bounded_frontier_three_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t)
    (hbinary : ∀ a, a < L → columnSum d L a = 0 ∨ columnSum d L a = 11)
    (hfront : FirstHitBoundedGap.BoundedEarlierFrontier t L d) :
    ThreeCaseFrontier t L d := by
  unfold ThreeCaseFrontier
  rcases hfront with hA | hB
  · obtain ⟨m,b,hm,hm7,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,
      hrows,hwidth,hed,hfe,hhistory⟩ := hA
    have hu : 2*m+13 ≤ L ∧
        wordPrefix (columnSum e L) (m+5) =
          ZeroGapA.source m (if b=0 then 10 else 15) ∧
        wordPrefix (columnSum f (L-1)) (m+5) =
          ZeroGapASecond.join [14,14,0] m 0
            (if b=0 then [14,14] else [5,9]) := by
      rcases hrows with ⟨hb0,hsource,hmem,htail,hw⟩ |
        ⟨hb11,hsource,hmem,htail,hw⟩
      · exact ⟨hw,by simpa only [hb0,if_pos rfl] using hsource,
          by simpa only [hb0,if_pos rfl] using htail⟩
      · exact ⟨hw,by simpa only [hb11,show ¬(11:Nat)=0 by decide,if_false] using hsource,
          by simpa only [hb11,show ¬(11:Nat)=0 by decide,if_false] using htail⟩
    have hn := same_history_parameters_not_excluded t L m b d e f
      ht hm hb hu.1 he hf hce hcf hprefix hu.2.1 hu.2.2 hed hfe hbinary hhistory
    have hsurvive : (m=5 ∧ (b=0 ∨ b=11)) ∨ (m=6 ∧ b=0) := by
      unfold Excluded at hn
      omega
    exact Or.inl ⟨m,b,hm,hm7,hsurvive,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,
      hrows,hwidth,hed,hfe,hhistory⟩
  · exact Or.inr hB

/-- Necessary three-case A restriction for an actual late first
overflowing palindrome. No membership of an arbitrary control in196 is used. -/
theorem actual_first_hit_overflow_three_case_frontier
    (t L : Nat) (d : Nat → Nat) (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ThreeCaseFrontier t L d := by
  have hpalStep : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  have hbinary : ∀ a, a < L → columnSum d L a = 0 ∨ columnSum d L a = 11 :=
    ((DecimalDigits.step_palindrome_iff_overflow d L hcan.1
      hcan.2.1 hcan.2.2.1 hc).mp hpalStep).2
  exact bounded_frontier_three_cases t L d ht hbinary
    (FirstHitBoundedGap.actual_first_hit_overflow_bounded_frontier
      t L d ht hcan hc hfirst hpal)

#print axioms same_history_parameters_not_excluded
#print axioms bounded_frontier_three_cases
#print axioms actual_first_hit_overflow_three_case_frontier

end Direct196Overflow.AZeroTenLayerActual
