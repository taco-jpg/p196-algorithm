import P196.Direct196Overflow.FirstHitEarlierHistory
import P196.Direct196Overflow.AZeroThirdHold
import P196.Direct196Overflow.AZeroFiveLayerStrip

/-!
Bound the original A zero-run parameter using the SAME five earlier
rows. The finite strip and its original transition semantics are imported
from AZeroFiveLayerStrip. This adapter never chooses independent earlier
rows, drops a carry correlation, or replaces an actual finite width.
-/
namespace Direct196Overflow.AZeroBoundedGap
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage
set_option autoImplicit false
set_option Elab.async false

private theorem prefix_three (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3 = [a,b,c]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c := by
  refine ⟨?_,?_,?_⟩
  · simpa using ZeroGapBWhole.prefix_value q 3 [a,b,c] hp 0 (by decide)
  · simpa using ZeroGapBWhole.prefix_value q 3 [a,b,c] hp 1 (by decide)
  · simpa using ZeroGapBWhole.prefix_value q 3 [a,b,c] hp 2 (by decide)

private theorem route_take {s t : Nat} {w : List Nat}
    (hr : Route s w t) (n : Nat) :
    ∃ u, Route s (w.take n) u := by
  induction hr generalizing n with
  | nil s => exact ⟨s, by simpa using Route.nil s⟩
  | @hold s t w hs hr ih =>
    cases n with
    | zero => exact ⟨s, by simpa using Route.nil s⟩
    | succ n =>
      obtain ⟨u,hu⟩ := ih n
      exact ⟨u, by simpa using Route.hold hs hu⟩
  | @move s t w hr ih =>
    cases n with
    | zero => exact ⟨s, by simpa using Route.nil s⟩
    | succ n =>
      obtain ⟨u,hu⟩ := ih n
      exact ⟨u, by simpa using Route.move hu⟩

private theorem interval_take (q : Nat → Nat) (a k n : Nat) (hn : n ≤ k) :
    (interval q a k).take n = interval q a n := by
  induction n generalizing a k with
  | zero => simp [interval]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [interval,List.take_succ_cons]
      rw [ih (a+1) k (by omega)]

/-- Refine only the already selected J/K rows. The fourth L coefficient
and its reflected carry come from the SAME earlier-history record. -/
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

/-- Bind the original finite-strip theorem to actual folded carry paths.
The width bound keeps every consumed coordinate within each folded half. -/
private theorem physical_strip_impossible (L finish : Nat)
    (r p l k j i : Nat → Nat) (hL : 26 ≤ L)
    (har : Admissible (L-4) r) (hap : Admissible (L-3) p)
    (hal : Admissible (L-2) l) (hak : Admissible (L-2) k)
    (haj : Admissible (L-2) j)
    (hcr : DecimalDigits.carry r (L-4) = 1)
    (hcp : DecimalDigits.carry p (L-3) = 1)
    (hcl : DecimalDigits.carry l (L-2) = 0)
    (hck : DecimalDigits.carry k (L-2) = 0)
    (hcj : DecimalDigits.carry j (L-2) = 0)
    (hrp : ∀ a, a < L-3 → nextColumns r (L-4) a = p a)
    (hpl : ∀ a, a < L-2 → nextColumns p (L-3) a = l a)
    (hlk : ∀ a, a < L-2 → nextColumns l (L-2) a = k a)
    (hkj : ∀ a, a < L-2 → nextColumns k (L-2) a = j a)
    (hji : ∀ a, a < L-2 → nextColumns j (L-2) a = i a)
    (hpr : wordPrefix r 3 = [9,9,11])
    (hpp : wordPrefix p 3 = [10,9,1])
    (hpl4 : wordPrefix l 4 = [1,0,11,3])
    (hpk4 : wordPrefix k 4 = [2,1,2,7])
    (hpj4 : wordPrefix j 4 = [4,2,4,14])
    (hpi6 : wordPrefix i 6 = [8,4,9,9,14,14])
    (hroute : Route 1 (interval i 2 9) finish) : False := by
  apply AZeroFiveLayerStrip.eleven_columns_impossible r p l k j i
    (actualState (L-4) r) (actualState (L-3) p)
    (actualState (L-2) l) (actualState (L-2) k) (actualState (L-2) j) finish
  · simpa only [hcr] using actual_initial (L-4) r har
  · simpa only [hcp] using actual_initial (L-3) p hap
  · simpa only [hcl] using actual_initial (L-2) l hal
  · simpa only [hck] using actual_initial (L-2) k hak
  · simpa only [hcj] using actual_initial (L-2) j haj
  · intro a ha; exact actual_transition (L-4) r har a (by omega)
  · intro a ha; exact actual_transition (L-3) p hap a (by omega)
  · intro a ha; exact actual_transition (L-2) l hal a (by omega)
  · intro a ha; exact actual_transition (L-2) k hak a (by omega)
  · intro a ha; exact actual_transition (L-2) j haj a (by omega)
  · intro a ha
    exact (actual_emit (L-4) r har a (by omega)).trans (hrp a (by omega))
  · intro a ha
    exact (actual_emit (L-3) p hap a (by omega)).trans (hpl a (by omega))
  · intro a ha
    exact (actual_emit (L-2) l hal a (by omega)).trans (hlk a (by omega))
  · intro a ha
    exact (actual_emit (L-2) k hak a (by omega)).trans (hkj a (by omega))
  · intro a ha
    exact (actual_emit (L-2) j haj a (by omega)).trans (hji a (by omega))
  · intro a ha
    exact ZeroGapBWhole.prefix_value r 3 [9,9,11] hpr a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value p 3 [10,9,1] hpp a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value l 4 [1,0,11,3] hpl4 a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value k 4 [2,1,2,7] hpk4 a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value j 4 [4,2,4,14] hpj4 a ha
  · intro a ha
    exact ZeroGapBWhole.prefix_value i 6 [8,4,9,9,14,14] hpi6 a ha
  · exact hroute

/-- The original SAME-row history bounds the zero-run parameter.
This statement uses no independent existential predecessor. -/
theorem earlier_history_gap_bound (t L m : Nat) (f : Nat → Nat)
    (ht : 110 ≤ t) (hwidth : 2*m+13 ≤ L)
    (hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f) :
    m ≤ 7 := by
  by_cases hbound : m ≤ 7
  · exact hbound
  exfalso
  have hm : 8 ≤ m := by omega
  obtain ⟨g,h,i,j,k,l,p,r,hcan,hcarry,hprefix,hroute,hports,hmaps⟩ := hhistory
  obtain ⟨hg,hh,hi,hj,hk,hl,hp,hr⟩ := hcan
  obtain ⟨hcg,hch,hci,hcj,hck,hcl,hcp,hcr⟩ := hcarry
  obtain ⟨hpg,hph,hpi,hpj,hpk,hpl,hpp,hpr⟩ := hprefix
  obtain ⟨hl3,hp3,hcase,hplow,hpdelay,hrlow,hrdelay⟩ := hports
  obtain ⟨hgf,hhg,hih,hji,hkj,hlk,hplmap,hrp⟩ := hmaps
  obtain ⟨hi0,hi1,hi2⟩ := prefix_three (columnSum i (L-2)) 8 4 9 hpi
  have hroute7 : Route 1
      (interval (columnSum i (L-2)) 2 ((m-6)+7))
      (state (DecimalDigits.carry (columnSum i (L-2)) (2+(m+1)))
        (DecimalDigits.carry (columnSum i (L-2)) (L-2-(2+(m+1))))) := by
    simpa only [show (m-6)+7=m+1 by omega] using hroute
  have hpi6 := AZeroThirdHold.actual_long_initial_route_prefix
    (t-5) (L-2) (m-6)
    (state (DecimalDigits.carry (columnSum i (L-2)) (2+(m+1)))
      (DecimalDigits.carry (columnSum i (L-2)) (L-2-(2+(m+1)))))
    i (by omega) (by omega) hi hi0 hi1 hroute7
  have hi3 : columnSum i (L-2) 3 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum i (L-2)) 6
      [8,4,9,9,14,14] hpi6 3 (by decide)
  have hlh4 : DecimalDigits.carry (columnSum l (L-2)) ((L-2)-4) = 0 := by
    rcases hcase with ⟨_,hc⟩ | ⟨hv,_⟩
    · simpa only [show (L-2)-4=L-6 by omega] using hc
    · omega
  have haj : Admissible (L-2) (columnSum j (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hj
  have hak : Admissible (L-2) (columnSum k (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hk
  have hal : Admissible (L-2) (columnSum l (L-2)) :=
    NormalizationBridge.canonical_admissible _ _ _ hl
  have hap : Admissible (L-3) (columnSum p (L-3)) :=
    NormalizationBridge.canonical_admissible _ _ _ hp
  have har : Admissible (L-4) (columnSum r (L-4)) :=
    NormalizationBridge.canonical_admissible _ _ _ hr
  obtain ⟨hpj4,hpk4⟩ := selected_jk_prefixes (L-2)
    (columnSum j (L-2)) (columnSum k (L-2)) (columnSum l (L-2))
    (columnSum i (L-2)) (by omega) haj hak hal hcj hck hcl
    hpj hpk hpl hl3 hlh4 hi2 hi3 hji hkj hlk
  have hpl4 : wordPrefix (columnSum l (L-2)) 4 = [1,0,11,3] := by
    obtain ⟨hl0,hl1,hl2⟩ := prefix_three (columnSum l (L-2)) 1 0 11 hpl
    change [columnSum l (L-2) 0,columnSum l (L-2) 1,
      columnSum l (L-2) 2,columnSum l (L-2) 3] = [1,0,11,3]
    rw [hl0,hl1,hl2,hl3]
  obtain ⟨finish9,hroute9⟩ := route_take hroute 9
  rw [interval_take (columnSum i (L-2)) 2 (m+1) 9 (by omega)] at hroute9
  exact physical_strip_impossible L finish9
    (columnSum r (L-4)) (columnSum p (L-3)) (columnSum l (L-2))
    (columnSum k (L-2)) (columnSum j (L-2)) (columnSum i (L-2))
    (by omega) har hap hal hak haj hcr hcp hcl hck hcj
    hrp hplmap hlk hkj hji hpr hpp hpl4 hpk4 hpj4 hpi6 hroute9

/-- An actual late fourteen/zero row cannot carry a zero gap m>=8,
under the existing uniform width hypothesis. No palindrome premise is added. -/
theorem actual_zero_gap_bound (t L m : Nat) (f : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m) (hwidth : 2*m+13 ≤ L)
    (hf : Canonical (orbit 196 (t-2)) f (L-1))
    (hp : wordPrefix (columnSum f (L-1)) (m+3) =
      [14,14] ++ List.replicate (m+1) 0) : m ≤ 7 := by
  exact earlier_history_gap_bound t L m f ht hwidth
    (FirstHitEarlierHistory.actual_zero_earlier_history t L m f ht hm hwidth hf hp)

#print axioms earlier_history_gap_bound
#print axioms actual_zero_gap_bound
end Direct196Overflow.AZeroBoundedGap
