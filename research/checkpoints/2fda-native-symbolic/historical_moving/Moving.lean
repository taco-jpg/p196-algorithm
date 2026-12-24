import P196.NeutralNineCap.Charge

/-! Extend the neutral carry rule through shifted moving frames. The extra
one-cell target allowed by a shortened source is the only strengthened
induction premise. Frozen Dynamics declarations remain unchanged. -/
namespace NeutralNineCap
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem moving_neutral_prefix_window (f : CapFrame) (c : Nat) (Q : List Nat)
    (hc : c≤1) (hH : f.highLeft0.length=1)
    (hopp : c+exitCarry Q.reverse f.highIn=1) :
    frameWindow (rightFrame f c (9*c) 9) (9::Q) =
      9::frameWindow (rightFrame f c (9*c) 9) Q := by
  let h := exitCarry Q.reverse f.highIn
  have hh : h≤1 := by dsimp [h]; omega
  have hnc := nine_carry c hc
  have hnh := nine_carry h hh
  have hd : (9+h)%10=9*c := by
    have hcv : c=0 ∨ c=1 := by omega
    rcases hcv with rfl|rfl <;> dsimp [h] at * <;> omega
  have hs : (9+c)%10+9*c=9 := by
    have hcv : c=0 ∨ c=1 := by omega
    rcases hcv with rfl|rfl <;> decide
  have hhi : (digits (9::Q).reverse f.highIn).reverse =
      (9+h)%10 :: (digits Q.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,h]
  have hlo : exitCarry (9::Q) c=exitCarry Q c := by
    simp only [exitCarry,hnc]
  simp only [frameWindow,rightFrame,window,ite_self,hH,
    List.replicate_succ,List.replicate_zero,List.nil_append,hhi,hlo,digits,hnc,
    List.cons_append,List.zipWith_cons_cons,hd,hs]

private theorem moving_peel_neutral_head (f : CapFrame) (c : Nat) (Q Z : List Nat)
    (hc : c≤1) (hH : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hopp : c+exitCarry Q.reverse f.highIn=1)
    (ha : Accept (rightFrame f c (9*c) 9) (9::Q) (9::Z)) :
    Accept (rightFrame f c (9*c) 9) Q Z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ham
    exact ha.1 a (List.mem_cons_of_mem 9 ham)
  · simp only [rightFrame,ite_self]
  · have hw := ha.2.2.1
    rw [moving_neutral_prefix_window f c Q hc hH hopp] at hw
    simp only [rightFrame,hm,List.replicate_zero,List.nil_append,List.cons_append] at hw ⊢
    exact (List.cons.inj hw).2
  · simpa only [rightFrame,exitCarry,nine_carry c hc] using ha.2.2.2

/-- The carry-flip induction only needs the source cap to be no longer
than the target. At a nonmoving shifted edge, the successor's ACTUAL high exit is the
source neutral low inlet, for every binary successor inlet. The sole
exceptional source class is the wholly9 cap; original border exclusions
can discharge that class separately. -/
theorem accepted_nonnine_carry_flip_le (f : CapFrame) (c nextIn : Nat)
    (R Z : List Nat) (hc : c≤1) (hh : f.highIn≤1) (hn : nextIn≤1)
    (hH : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hwidth : R.length≤Z.length) (hZ : bounded Z)
    (hnonnine : R≠List.replicate R.length 9)
    (ha : Accept (rightFrame f c (9*c) 9) ([9,9]++R) ([9,9]++Z)) :
    exitCarry Z.reverse nextIn=c := by
  induction R generalizing Z with
  | nil => simp at hnonnine
  | cons x T ih =>
    cases Z with
    | nil => simp at hwidth
    | cons y U =>
      have he := accepted_head_equations f true false c x y T U hc hh hH hm ha
      have hx : x≤18 := ha.1 x (by simp)
      have hT : bounded T.reverse := by
        intro a ham
        exact ha.1 a (by simp [List.mem_reverse.mp ham])
      have hU : bounded U := by
        intro a ham
        exact hZ a (List.mem_cons_of_mem y ham)
      have hUr : bounded U.reverse := by
        intro a ham
        exact hU a (List.mem_reverse.mp ham)
      have hb := exit_bound T.reverse f.highIn hh hT
      have hk := exit_bound U.reverse nextIn hn hUr
      by_cases hxn : x=9
      · subst x
        have hy : y=9 := by
          have hv := he.2
          have hcv : c=0 ∨ c=1 := by omega
          rcases hcv with rfl|rfl <;> simpa using hv
        subst y
        have hnt : T≠List.replicate T.length 9 := by
          intro ht
          apply hnonnine
          simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons 9) ht
        have hop : c+exitCarry (9::9::T).reverse f.highIn=1 := by
          have hv := he.1
          simp only [nine_carry _ hb] at hv
          simpa only [List.reverse_cons,exit_append,exitCarry,nine_carry _ hb] using hv
        have hp := moving_peel_neutral_head f c (9::9::T) (9::9::U) hc hH hm hop ha
        have hwt : T.length≤U.length := by simpa using hwidth
        have hrec := ih U hwt hU hnt hp
        simpa only [List.reverse_cons,exit_append,exitCarry,hrec,nine_carry c hc]
      · have hy : y=(x+c)%10+9*c := he.2
        have hf := nonnine_head_flip x c _ _ hx hc hb hk he.1 hxn
        simpa only [List.reverse_cons,exit_append,exitCarry,hy] using hf


/-- A shifted moving frame consumes one leading nine. After that exact
source/target cancellation, the nonmoving induction has a one-cell longer
target; the generalized length premise preserves the actual carry result. -/
theorem accepted_moving_nonnine_carry_flip (f : CapFrame) (c nextIn : Nat)
    (R Z : List Nat) (hc : c≤1) (hh : f.highIn≤1) (hn : nextIn≤1)
    (hH : f.highLeft0.length=1) (hm : f.targetLeft.length=1)
    (hwidth : R.length=Z.length) (hZ : bounded Z)
    (hnonnine : R≠List.replicate R.length 9)
    (ha : Accept (rightFrame f c (9*c) 9) ([9,9]++R) ([9,9]++Z)) :
    exitCarry Z.reverse nextIn=c := by
  cases R with
  | nil => simp at hnonnine
  | cons x T =>
    cases Z with
    | nil => simp at hwidth
    | cons y U =>
      have hx := moving_shifted_head_is_nine f c x y T U hc hh hH hm ha
      subst x
      have hnt : T≠List.replicate T.length 9 := by
        intro ht
        apply hnonnine
        simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons 9) ht
      have he := accepted_head_equations f true true c 9 y T U hc hh hH hm ha
      have hT : bounded T.reverse := by
        intro a ham
        exact ha.1 a (by simp [List.mem_reverse.mp ham])
      have hb := exit_bound T.reverse f.highIn hh hT
      have hop : c+exitCarry (9::9::T).reverse f.highIn=1 := by
        have hv := he.1
        simp only [nine_carry _ hb] at hv
        simpa only [List.reverse_cons,exit_append,exitCarry,nine_carry _ hb] using hv
      let g : CapFrame := { f with targetLeft := [] }
      have hg : Accept (rightFrame g c (9*c) 9) (9::9::T) (9::9::y::U) := by
        refine ⟨?_,?_,?_,?_⟩
        · intro a ham
          exact ha.1 a (List.mem_cons_of_mem 9 ham)
        · simp only [rightFrame,ite_self]
        · have hw := ha.2.2.1
          simp only [List.cons_append,List.nil_append] at hw
          rw [moving_neutral_prefix_window f c (9::9::T) hc hH hop] at hw
          simp only [rightFrame,hm,List.replicate_succ,List.replicate_zero,
            List.nil_append,List.cons_append] at hw
          have hw' := (List.cons.inj hw).2
          simpa only [g,frameWindow,rightFrame,List.length_nil,List.replicate_zero,
            List.nil_append] using hw'
        · simpa only [g,rightFrame,List.cons_append,List.nil_append,
            exitCarry,nine_carry c hc] using ha.2.2.2
      have hle : T.length≤(y::U).length := by
        simp only [List.length_cons] at hwidth ⊢
        omega
      exact accepted_nonnine_carry_flip_le g c nextIn T (y::U) hc hh hn
        hH rfl hle hZ hnt hg

/-- All even original phases, including the four shifted moving phases,
force the actual high exit of the following cap to equal the current low
inlet. The original charge table discharges the exceptional pure-nine case. -/
theorem returning_neutral_even_high_exit (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : N76UniformCapAccounting.ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (t : Fin 228) (heven : t.val%2=0)
    (nextIn : Nat) (hn : nextIn≤1) :
    exitCarry (Q ((t.val+1)%228)).reverse nextIn=C t := by
  let f := N76LiteralBridge.tableFrame (t.val%76)
  have hf := table_shape (t.val%76) (Nat.mod_lt _ (by decide))
  have ht76 : (t.val%76)%2=0 := by omega
  have hH : f.highLeft0.length=1 := by
    dsimp [f]
    rw [original_high_left_length _ (Nat.mod_lt _ (by decide)),ht76]
  have hs := h t t.isLt
  have hwidth : (Q t).length=(Q ((t.val+1)%228)).length :=
    (hW t t.isLt).trans (hW ((t.val+1)%228) (Nat.mod_lt _ (by decide))).symm
  have hZ : bounded (Q ((t.val+1)%228)) := by
    have hz := (h ((t.val+1)%228) (Nat.mod_lt _ (by decide))).2.1
    intro a ham
    exact hz a (List.mem_append_right [9,9] ham)
  have hnon := returning_neutral_never_pure_nine C Q hW hpos h t
  have hms : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by
    have hsum := hf.targetSum
    change f.targetLeft.length+f.targetRight.length=1 at hsum
    omega
  rcases hms with hm|hm
  · exact accepted_nonnine_carry_flip f (C t) nextIn (Q t) (Q ((t.val+1)%228))
      hs.1 hf.highIn hn hH hm hwidth hZ hnon hs.2
  · exact accepted_moving_nonnine_carry_flip f (C t) nextIn
      (Q t) (Q ((t.val+1)%228)) hs.1 hf.highIn hn hH hm hwidth hZ hnon hs.2

/-- This is an equation between the actual successive low inlets of a
returning neutral family. All 114 even phases satisfy it. -/
theorem returning_neutral_even_inlet_flip (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : N76UniformCapAccounting.ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (t : Fin 228) (heven : t.val%2=0) :
    C ((t.val+1)%228)=1-C t := by
  let n := (t.val+1)%228
  have hn : n<228 := Nat.mod_lt _ (by decide)
  let k := (n+1)%228
  have hk : k<228 := Nat.mod_lt _ (by decide)
  have hQn : Q n≠[] := by
    intro hz
    have he := hW n hn
    rw [hz] at he
    simp only [List.length_nil] at he
    omega
  have hQk : Q k≠[] := by
    intro hz
    have he := hW k hk
    rw [hz] at he
    simp only [List.length_nil] at he
    omega
  have hf := table_shape (n%76) (Nat.mod_lt _ (by decide))
  have hop := accepted_neutral_opposition (N76LiteralBridge.tableFrame (n%76))
    (C n) (Q n) (Q k) hf (h n hn).1 hQn hQk (h n hn).2
  have hex := returning_neutral_even_high_exit C Q hW hpos h t heven
    (N76LiteralBridge.tableFrame (n%76)).highIn hf.highIn
  change exitCarry (Q n).reverse (N76LiteralBridge.tableFrame (n%76)).highIn=C t at hex
  rw [hex] at hop
  change C n=1-C t
  omega

theorem original_even_carry_flip_phase_count :
    ((List.range 228).filter (fun t => decide (t%2=0))).length=114 := by decide

#print axioms accepted_nonnine_carry_flip_le
#print axioms accepted_moving_nonnine_carry_flip
#print axioms returning_neutral_even_high_exit
#print axioms returning_neutral_even_inlet_flip
#print axioms original_even_carry_flip_phase_count
end NeutralNineCap
