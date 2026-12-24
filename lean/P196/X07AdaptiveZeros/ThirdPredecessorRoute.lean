import P196.X07AdaptiveZeros.TwoPredecessorLanguage
import P196.X07AdaptiveZeros.TwoPredecessorShape
import P196.X07AdaptiveZeros.ThirdPredecessorRouteFinite

/-!
One further actual inverse step through the established nongrowth regular
Route language.  Its six-state finite certificate is tied to the same
complete source word's forward and backward carries.  The final theorem
isolates all three-step regular ancestors containing a zero column in the
three-overflow branch, with outer trajectory 18,9,10,1.  It does not assert
positivity of that branch or an all-time nonreturn theorem.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

namespace RegularInverseLanguage
open N152CarrySeparation.NeutralRunInverse

private theorem interval_member (q : Nat → Nat) (lo n i : Nat)
    (hlo : lo≤i) (hhi : i<lo+n) : q i∈interval q lo n := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
      change q i∈q lo::interval q (lo+1) n
      by_cases he : i=lo
      · exact List.mem_cons.mpr (Or.inl (congrArg q he))
      · exact List.mem_cons.mpr (Or.inr (ih (lo:=lo+1) (by omega) (by omega)))

private theorem actual_overflow_interior (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L=1) (hi0 : 1≤i) (hi : i<L) :
    nextColumns q L i=(q i+carry q i)%10+
      (q (i-1)+carry q (L-i))%10 := by
  have hd := folded_delay_update q L (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show L-1-(i-1)=L-i by omega] at hd
  have he := folded_emission_overflow q L i hi hg
  rw [hd] at he
  exact he

/-- A Route interval in the next actual overflowing word lifts through the
six-state inverse relation.  Both carry ports are values of carry q. -/
theorem actual_overflow_route_lift (q : Nat → Nat) (L lo n s t : Nat)
    (ha : Admissible L q) (hg : carry q L=1)
    (hlo : 1≤lo) (hbound : lo+n≤L)
    (hr : Route s (interval (nextColumns q L) lo n) t)
    (hstart : RouteOverflowState s (q (lo-1)) (carry q lo) (carry q (L-lo))) :
    (∀ i, lo≤i → i<lo+n → 0<q i) ∧
      RouteOverflowState t (q (lo+n-1)) (carry q (lo+n))
        (carry q (L-(lo+n))) := by
  induction n generalizing lo s with
  | zero =>
      change Route s [] t at hr
      cases hr
      refine ⟨?_,?_⟩
      · intro i hi hj; omega
      · simpa only [Nat.add_zero] using hstart
  | succ n ih =>
      have hi : lo<L := by omega
      have ht := folded_carry_transition q L lo hi ha.2.2.2.1
      rw [show L-1-lo=L-(lo+1) by omega] at ht
      have he := actual_overflow_interior q L lo ha hg hlo hi
      have hx := ha.2.2.1 lo hi
      have hk := carry_bounded q L ha.2.2.1 (L-(lo+1)) (by omega)
      change Route s (nextColumns q L lo::interval (nextColumns q L) (lo+1) n) t at hr
      rcases route_cons_cases s t (nextColumns q L lo)
          (interval (nextColumns q L) (lo+1) n) hr with h|h
      · have hstep := route_overflow_hold s (q (lo-1)) (carry q lo)
          (carry q (L-lo)) (q lo) (carry q (L-(lo+1)))
          hstart hx hk h.2.1 ht.2 (he.symm.trans h.1)
        have hnew : RouteOverflowState s (q ((lo+1)-1)) (carry q (lo+1))
            (carry q (L-(lo+1))) := by
          rw [show lo+1-1=lo by omega,ht.1]
          exact hstep.2
        have htail := ih (lo:=lo+1) (s:=s) (by omega) (by omega) h.2.2 hnew
        refine ⟨?_,?_⟩
        · intro i hi0 hi1
          by_cases heq : i=lo
          · simpa only [heq] using hstep.1
          · exact htail.1 i (by omega) (by omega)
        · simpa only [show lo+1+n=lo+(n+1) by omega] using htail.2
      · have hstep := route_overflow_move s (q (lo-1)) (carry q lo)
          (carry q (L-lo)) (q lo) (carry q (L-(lo+1)))
          hstart hx hk ht.2 (he.symm.trans h.1)
        have hnew : RouteOverflowState (tick s) (q ((lo+1)-1)) (carry q (lo+1))
            (carry q (L-(lo+1))) := by
          rw [show lo+1-1=lo by omega,ht.1]
          exact hstep.2
        have htail := ih (lo:=lo+1) (s:=tick s) (by omega) (by omega) h.2 hnew
        refine ⟨?_,?_⟩
        · intro i hi0 hi1
          by_cases heq : i=lo
          · simpa only [heq] using hstep.1
          · exact htail.1 i (by omega) (by omega)
        · simpa only [show lo+1+n=lo+(n+1) by omega] using htail.2

private theorem regular_route_overflow_boundary_finite :
    ∀ a ∈ List.range 19, ∀ b ∈ List.range 19, ∀ e ∈ [0,1],
      outerTwoCarry a b e=1 → outerTwoNext a b e=(5,4) →
      a=14 ∧ b=9 ∧ e=0 := by decide

theorem regular_route_overflow_boundary (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L) (hg : carry q L=1)
    (hzero : nextColumns q L 0=5) (hone : nextColumns q L 1=4) :
    q 0=14 ∧ q 1=9 ∧ carry q 2=1 ∧ carry q (L-2)=0 := by
  have ht := outer_two_actual_transition q L ha hL
  have hp : outerTwoNext (q 0) (q 1) (carry q (L-2))=(5,4) := by
    rw [ht.1,hzero,hone]
  have hb := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  obtain ⟨h0,h1,he⟩ := regular_route_overflow_boundary_finite
    (q 0) (by simp; have := ha.2.2.1 0 (by omega); omega)
    (q 1) (by simp; have := ha.2.2.1 1 (by omega); omega)
    (carry q (L-2)) (by simp; omega) (ht.2.trans hg) hp
  refine ⟨h0,h1,?_,he⟩
  change (q 1+(q 0+0)/10)/10=1
  rw [h0,h1]

/-- Reflection completes the interval lower bound for every nongrowth
regular inverse word.  This is a thin use of the established Route alphabet. -/
theorem regular_route_columns_ge_four (p : Nat → Nat) (M s t : Nat)
    (ha : Admissible M p) (hs : 2≤s) (hM : M=2*s+3)
    (hzero : p 0=5) (hone : p 1=4)
    (hr : Route 1 (interval p 2 (s-2)) t)
    (hnear : 4≤p s) (hmid : 4≤p (s+1)) :
    ∀ i, i<M → 4≤p i := by
  have hhalf : ∀ i, i≤s+1 → 4≤p i := by
    intro i hi
    by_cases hi0 : i=0
    · simpa only [hi0,hzero] using (show 4≤5 by decide)
    by_cases hi1 : i=1
    · simpa only [hi1,hone] using (show 4≤4 by decide)
    by_cases hin : i=s
    · simpa only [hin] using hnear
    by_cases him : i=s+1
    · simpa only [him] using hmid
    exact route_coefficient_ge_four hr (p i)
      (interval_member p 2 (s-2) i (by omega) (by omega))
  intro i hi
  by_cases hlow : i≤s+1
  · exact hhalf i hlow
  · rw [ha.2.2.2.1 i hi]
    exact hhalf (M-1-i) (by omega)

/-- An actual overflowing inverse of either permitted Route endpoint is
positive on its complete physical width, including both central positions. -/
theorem source_positive_of_regular_route_overflow (q : Nat → Nat) (L s t : Nat)
    (ha : Admissible L q) (hs : 2≤s) (hL : L=2*s+2) (hg : carry q L=1)
    (hzero : nextColumns q L 0=5) (hone : nextColumns q L 1=4)
    (hr : Route 1 (interval (nextColumns q L) 2 (s-2)) t)
    (hnear : (t=1 ∧ nextColumns q L s=14) ∨
      (t=2 ∧ nextColumns q L s=13)) :
    ∀ i, i<L → 0<q i := by
  obtain ⟨hq0,hq1,hc2,hcR⟩ := regular_route_overflow_boundary q L ha (by omega)
    hg hzero hone
  have hstart : RouteOverflowState 1 (q (2-1)) (carry q 2) (carry q (L-2)) := by
    simpa only [Nat.reduceSub,hq1,hc2,hcR] using route_overflow_start
  have hlift := actual_overflow_route_lift q L 2 (s-2) 1 t ha hg
    (by decide) (by omega) hr hstart
  rw [show 2+(s-2)=s by omega] at hlift
  have ht := folded_carry_transition q L s (by omega) ha.2.2.2.1
  have hem := actual_overflow_interior q L s ha hg (by omega) (by omega)
  have hnear' : (t=1 ∧ (q s+carry q s)%10+(q (s-1)+carry q (L-s))%10=14) ∨
      (t=2 ∧ (q s+carry q s)%10+(q (s-1)+carry q (L-s))%10=13) := by
    rw [hem] at hnear
    exact hnear
  have hc := route_overflow_centre t (q (s-1)) (carry q s) (carry q (L-s))
    (q s) (carry q (L-1-s)) hlift.2 (ha.2.2.1 s (by omega))
    (carry_bounded q L ha.2.2.1 (L-1-s) (by omega)) ht.2 hnear'
  have hcentre : 0<q s := by omega
  have hhalf : ∀ i, i≤s → 0<q i := by
    intro i hi
    by_cases hi0 : i=0
    · rw [hi0,hq0]; decide
    by_cases hi1 : i=1
    · rw [hi1,hq1]; decide
    by_cases hic : i=s
    · simpa only [hic] using hcentre
    exact hlift.1 i (by omega) (by omega)
  intro i hi
  by_cases hlow : i≤s
  · exact hhalf i hlow
  · rw [ha.2.2.2.1 i hi]
    exact hhalf (L-1-i) (by omega)

end RegularInverseLanguage
open RegularInverseLanguage N152CarrySeparation.NeutralRunInverse

/-- Every true third predecessor whose middle addition is nongrowing has
positive paired columns.  The first addition may either grow or preserve width. -/
theorem regular_three_predecessor_model_positive_middle_no_overflow
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s)
    (hmid : carry (nextColumns q L) (nextWidth q L)=0)
    (he : Lychrel196.step (Lychrel196.step (Lychrel196.step n))=val 10 (W 10 s)) :
    ∀ i, i<L → 0<q i := by
  have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d q L hc hrep
  obtain ⟨hwidth,hzero,hone,hlang⟩ := regular_two_predecessor_model_language_no_overflow
    (Lychrel196.step n) (nextWidth q L) s e (nextColumns q L)
    hcNext hrepNext hs hmid he
  by_cases hg : carry q L=0
  · have hw : nextWidth q L=L := by simp [nextWidth,hg]
    have han := NormalizationBridge.admissible_next q L ha
    have hlarge : ∀ i, i<nextWidth q L → 4≤nextColumns q L i := by
      rcases hlang with h|h
      · exact regular_route_columns_ge_four (nextColumns q L) (nextWidth q L) s 1
          han hs hwidth hzero hone h.1 (by omega) (by omega)
      · exact regular_route_columns_ge_four (nextColumns q L) (nextWidth q L) s 2
          han hs hwidth hzero hone h.1 (by omega) (by omega)
    apply source_positive_of_next_ge_three_no_overflow q L ha hg
    intro i hi
    have hh := hlarge i (by omega)
    omega
  · have hbit := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have hg1 : carry q L=1 := by omega
    have hw : nextWidth q L=L+1 := by simp [nextWidth,hg1]
    have hL : L=2*s+2 := by omega
    rcases hlang with h|h
    · exact source_positive_of_regular_route_overflow q L s 1 ha hs hL hg1
        hzero hone h.1 (Or.inl ⟨rfl,h.2.1⟩)
    · exact source_positive_of_regular_route_overflow q L s 2 ha hs hL hg1
        hzero hone h.1 (Or.inr ⟨rfl,h.2.1⟩)

/-- A zero column in a third regular predecessor forces all three actual
overflows.  The three source outer coefficients are consequently 18,9,10;
the regular target outer coefficient is already known to be one. -/
theorem regular_three_predecessor_zero_forces_overflow
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s)
    (he : Lychrel196.step (Lychrel196.step (Lychrel196.step n))=val 10 (W 10 s))
    (hz : ∃ i, i<L ∧ q i=0) :
    carry q L=1 ∧
      carry (nextColumns q L) (nextWidth q L)=1 ∧
      carry (nextColumns (nextColumns q L) (nextWidth q L))
        (nextWidth (nextColumns q L) (nextWidth q L))=1 ∧
      L=2*s+1 ∧ q 0=18 ∧ nextColumns q L 0=9 ∧
      nextColumns (nextColumns q L) (nextWidth q L) 0=10 ∧
      nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
        (nextWidth (nextColumns q L) (nextWidth q L)) 0=1 := by
  have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  have han := NormalizationBridge.admissible_next q L ha
  obtain ⟨i,hi,hqi⟩ := hz
  have hmid0 : carry (nextColumns q L) (nextWidth q L)≠0 := by
    intro hm
    have hh := regular_three_predecessor_model_positive_middle_no_overflow
      n L s d q hc hrep hs hm he i hi
    omega
  have hbmid := carry_bounded (nextColumns q L) (nextWidth q L) han.2.2.1
    (nextWidth q L) (Nat.le_refl _)
  have hmid : carry (nextColumns q L) (nextWidth q L)=1 := by omega
  obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d q L hc hrep
  obtain ⟨hwidth,hshape⟩ := regular_two_predecessor_model_shape_overflow
    (Lychrel196.step n) (nextWidth q L) s e (nextColumns q L)
    hcNext hrepNext hs hmid he
  have hg0 : carry q L≠0 := by
    intro hg
    have hw : nextWidth q L=L := by simp [nextWidth,hg]
    have hp := source_positive_of_next_ge_three_no_overflow q L ha hg (by
      intro j hj
      rw [hshape j (by omega)]
      split <;> decide)
    have hh := hp i hi
    omega
  have hbg := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  have hg : carry q L=1 := by omega
  have hw : nextWidth q L=L+1 := by simp [nextWidth,hg]
  have hsourceWidth : L=2*s+1 := by omega
  have houterNext : nextColumns q L 0=9 := by
    rw [hshape 0 (by omega),if_neg (by omega)]
  have houterEq := next_column_overflow_outer q L ha.1 hg
  have hcOne : carry q 1=q 0/10 := by rfl
  rw [houterNext,hcOne] at houterEq
  have hbound := ha.2.2.1 0 ha.1
  have hlarge : 9≤q 0 := by
    by_cases hn : 9≤q 0
    · exact hn
    · have hh := NormalizationBridge.outer_small_no_overflow q L ha (by omega)
      omega
  have houter : q 0=18 := by omega
  obtain ⟨f,hcTwice,hrepTwice⟩ := representation_next (Lychrel196.step n)
    e (nextColumns q L) (nextWidth q L) hcNext hrepNext
  have hlast := regular_predecessor_model_positive
    (Lychrel196.step (Lychrel196.step n))
    (nextWidth (nextColumns q L) (nextWidth q L)) s f
    (nextColumns (nextColumns q L) (nextWidth q L)) hcTwice hrepTwice hs he
  have haTwice := NormalizationBridge.admissible_next
    (nextColumns q L) (nextWidth q L) han
  have hlastOuter := next_column_overflow_outer
    (nextColumns (nextColumns q L) (nextWidth q L))
    (nextWidth (nextColumns q L) (nextWidth q L)) haTwice.1 hlast.1
  have hlastLow : carry (nextColumns (nextColumns q L) (nextWidth q L)) 1=
      nextColumns (nextColumns q L) (nextWidth q L) 0/10 := by rfl
  rw [hlastLow,hlast.2.2.1] at hlastOuter
  exact ⟨hg,hmid,hlast.1,hsourceWidth,houter,houterNext,hlast.2.2.1,by omega⟩

#print axioms RegularInverseLanguage.actual_overflow_route_lift
#print axioms RegularInverseLanguage.regular_route_overflow_boundary
#print axioms RegularInverseLanguage.regular_route_columns_ge_four
#print axioms RegularInverseLanguage.source_positive_of_regular_route_overflow
#print axioms regular_three_predecessor_model_positive_middle_no_overflow
#print axioms regular_three_predecessor_zero_forces_overflow
end X07AdaptiveZeros
