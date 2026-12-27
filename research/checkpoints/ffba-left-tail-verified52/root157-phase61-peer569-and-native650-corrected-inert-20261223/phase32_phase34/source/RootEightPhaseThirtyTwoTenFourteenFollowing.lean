import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenEarlierSources

/-! Complete phase32 terminal16 bounds after the actual output10,14.
The low inlet and reflected-zero source word are retained exactly. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage
open PhaseThirtyFourThirtySixFifthEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoTenFourteenFollowing

macro "thirtytwo_nine_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.nine_zero_target_source_scalar)
macro "thirtytwo_fourteen_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.eighteen_fourteen_source)
macro "thirtytwo_small_pad" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.small_remainder_pad)
macro "thirtytwo_pad_lower" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.right_pad_lower)

private theorem append_sixteen_ne_nil (T : List Nat) : T++[16]≠[] := by
  intro h
  have hbad : [16]=([] : List Nat) := (List.append_eq_nil.mp h).2
  cases hbad

/-- The arbitrary true low inlet is kept in the complete residual. -/
theorem phase32_after_second_cons (u i a : Nat) (A : List Nat) :
    phase32AfterSecond (a::A) u i =
      ((a+i)%10+(u+(a+exitCarry A.reverse 0)/10)%10)::
        phase32AfterSecond A a ((a+i)/10) := by
  unfold phase32AfterSecond
  rw [common34_reverse_digits_cons a A 0]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,
    List.cons_append,List.zipWith_cons_cons]

private theorem ten_source_scalar (u i a r : Nat)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (ha : a≤18) (hr : r≤1)
    (hhead : (a+i)%10+(u+(a+r)/10)%10=10) :
    ((a=9 ∧ r=0) ∨ a=18) ∧ (a+i)/10=a/10 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hui with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead ⊢
  all_goals first | decide | omega

private theorem fourteen_source_scalar (p a r : Nat)
    (hp : p=9 ∨ p=18) (ha : a≤18) (hr : r≤1)
    (hhead : (a+p/10)%10+(p+(a+r)/10)%10=14) :
    (a=5 ∨ a=14) ∧ (a+p/10)/10=a/10 := by
  rcases hp with rfl | rfl
  · have hq0 : (a+r)/10=0 := by omega
    have hcell : a%10+9=14 := by
      simpa only [hq0,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] using hhead
    have ha5 : a=5 := thirtytwo_nine_source a r 14 hq0 hcell
    refine ⟨Or.inl ha5,?_⟩
    simpa only [ha5] using (show ((5:Nat)+9/10)/10=5/10 by decide)
  · exact thirtytwo_fourteen_source a r ha hr hhead

private theorem four_source_scalar (p a r : Nat)
    (hp : p=5 ∨ p=14) (ha : a≤18) (hr : r≤1)
    (hhead : (a+p/10)%10+(p+(a+r)/10)%10=4) :
    p=14 ∧ a=9 ∧ r=0 ∧ (a+p/10)/10=1 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hp with rfl | rfl <;> rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead ⊢
  all_goals first | decide | omega

private theorem nine_source_scalar (p a r : Nat)
    (hp : p=5 ∨ p=14) (ha : a≤18) (hr : r≤1)
    (hhead : (a+p/10)%10+(p+(a+r)/10)%10=9) :
    (a=4 ∨ a=13) ∧ (a+p/10)/10=a/10 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hp with rfl | rfl <;> rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead ⊢
  all_goals first | decide | omega

/-- A small previous remainder gives a true bound on the nonempty output
tail. The terminal16 cell is never treated as that output head. -/
theorem phase32_remainder_target_head_lower
    (p i : Nat) (L T : List Nat) (hL : bounded L)
    (hp : p%10≤8) (hTne : T≠[])
    (hmap : phase32AfterSecond L p i=T++[16]) :
    p%10≤T.headD 0 := by
  cases T with
  | nil => exact False.elim (hTne rfl)
  | cons t S =>
    cases L with
    | nil =>
      have hbad : ([] : List Nat)=S++[16] := by
        simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
      exact False.elim (append_sixteen_ne_nil S hbad.symm)
    | cons a A =>
      have hr : exitCarry (a::A).reverse 0≤1 :=
        exit_bound (a::A).reverse 0 (by decide)
          (fun x hx => hL x (List.mem_reverse.mp hx))
      have hpad := thirtytwo_small_pad p (exitCarry (a::A).reverse 0) hr hp
      have ht : t=(a+i)%10+(p%10+exitCarry (a::A).reverse 0) := by
        simpa only [phase32AfterSecond,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,hpad] using
          (congrArg (fun R : List Nat => R.headD 0) hmap).symm
      have hlow := thirtytwo_pad_lower ((a+i)%10) (p%10)
        (exitCarry (a::A).reverse 0)
      simpa only [List.headD_cons,ht] using hlow

/-- The zero reflected exit is on the exact complete source L. -/
theorem phase32_nine_reverse_zero_target_head_lower
    (i : Nat) (L T : List Nat)
    (hzero : exitCarry L.reverse 0=0) (hTne : T≠[])
    (hmap : phase32AfterSecond L 9 i=T++[16]) :
    9≤T.headD 0 := by
  cases T with
  | nil => exact False.elim (hTne rfl)
  | cons t S =>
    cases L with
    | nil =>
      have hbad : ([] : List Nat)=S++[16] := by
        simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
      exact False.elim (append_sixteen_ne_nil S hbad.symm)
    | cons a A =>
      have ht : t=(a+i)%10+9 := by
        simpa only [phase32AfterSecond,digits,hzero,Nat.add_zero,
          Nat.reduceMod,List.cons_append,List.zipWith_cons_cons,List.headD_cons]
          using (congrArg (fun R : List Nat => R.headD 0) hmap).symm
      have hlow := thirtytwo_pad_lower ((a+i)%10) 9 0
      simpa only [List.headD_cons,ht,Nat.add_zero] using hlow

/-- Two full peels retain the same L and arbitrary actual remaining T. -/
theorem phase32_ten_fourteen_cut_sources
    (L T : List Nat) (u i : Nat) (hL : bounded L)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::14::T)++[16]) :
    ∃ a p C,
      L=a::p::C ∧ bounded C ∧ (a=9 ∨ a=18) ∧ (p=5 ∨ p=14) ∧
      phase32AfterSecond (p::C) a (a/10)=(14::T)++[16] ∧
      phase32AfterSecond C p (p/10)=T++[16] := by
  cases L with
  | nil =>
    have hbad : ([] : List Nat)=(14::T)++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    exact False.elim (append_sixteen_ne_nil (14::T) hbad.symm)
  | cons a R =>
    have ha : a≤18 := hL a List.mem_cons_self
    have hR : bounded R := fun x hx => hL x (List.mem_cons_of_mem a hx)
    have hrR : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hhead : (a+i)%10+(u+(a+exitCarry R.reverse 0)/10)%10=10 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hmap
    have hfirst := ten_source_scalar u i a (exitCarry R.reverse 0)
      hui ha hrR hhead
    have haset : a=9 ∨ a=18 :=
      hfirst.1.elim (fun hh => Or.inl hh.1) Or.inr
    have hcut : phase32AfterSecond R a (a/10)=(14::T)++[16] := by
      have hh := hmap
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hfirst.2] using (List.cons.inj hh).2
    cases R with
    | nil =>
      have hbad : ([] : List Nat)=T++[16] := by
        simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hcut
      exact False.elim (append_sixteen_ne_nil T hbad.symm)
    | cons p C =>
      have hp : p≤18 := hR p List.mem_cons_self
      have hC : bounded C := fun x hx => hR x (List.mem_cons_of_mem p hx)
      have hrC : exitCarry C.reverse 0≤1 :=
        exit_bound C.reverse 0 (by decide)
          (fun x hx => hC x (List.mem_reverse.mp hx))
      have hhead2 : (p+a/10)%10+(a+(p+exitCarry C.reverse 0)/10)%10=14 := by
        simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
          using congrArg (fun W : List Nat => W.headD 0) hcut
      have hsecond := fourteen_source_scalar a p (exitCarry C.reverse 0)
        haset hp hrC hhead2
      have htail : phase32AfterSecond C p (p/10)=T++[16] := by
        have hh := hcut
        rw [phase32_after_second_cons] at hh
        simpa only [List.cons_append,hsecond.2] using (List.cons.inj hh).2
      exact ⟨a,p,C,rfl,hC,haset,hsecond.1,hcut,htail⟩

theorem phase32_ten_fourteen_four_following_lower
    (L T : List Nat) (u i : Nat) (hL : bounded L) (hTne : T≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::14::4::T)++[16]) :
    9≤T.headD 0 := by
  obtain ⟨a,p,C,hLword,hC,ha,hp,hcut1,hcut⟩ :=
    phase32_ten_fourteen_cut_sources L (4::T) u i hL hui hmap
  cases C with
  | nil =>
    have hbad : ([] : List Nat)=T++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hcut
    exact False.elim (append_sixteen_ne_nil T hbad.symm)
  | cons b R =>
    have hb : b≤18 := hC b List.mem_cons_self
    have hR : bounded R := fun x hx => hC x (List.mem_cons_of_mem b hx)
    have hr : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hhead : (b+p/10)%10+(p+(b+exitCarry R.reverse 0)/10)%10=4 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hcut
    have hrow := four_source_scalar p b (exitCarry R.reverse 0) hp hb hr hhead
    have htail : phase32AfterSecond R 9 1=T++[16] := by
      have hh := hcut
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hrow.2.2.2,hrow.2.1]
        using (List.cons.inj hh).2
    exact phase32_nine_reverse_zero_target_head_lower 1 R T
      hrow.2.2.1 hTne htail

theorem phase32_ten_fourteen_nine_following_lower
    (L T : List Nat) (u i : Nat) (hL : bounded L) (hTne : T≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::14::9::T)++[16]) :
    3≤T.headD 0 := by
  obtain ⟨a,p,C,hLword,hC,ha,hp,hcut1,hcut⟩ :=
    phase32_ten_fourteen_cut_sources L (9::T) u i hL hui hmap
  cases C with
  | nil =>
    have hbad : ([] : List Nat)=T++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hcut
    exact False.elim (append_sixteen_ne_nil T hbad.symm)
  | cons b R =>
    have hb : b≤18 := hC b List.mem_cons_self
    have hR : bounded R := fun x hx => hC x (List.mem_cons_of_mem b hx)
    have hr : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hhead : (b+p/10)%10+(p+(b+exitCarry R.reverse 0)/10)%10=9 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hcut
    have hrow := nine_source_scalar p b (exitCarry R.reverse 0) hp hb hr hhead
    have htail : phase32AfterSecond R b (b/10)=T++[16] := by
      have hh := hcut
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hrow.2] using (List.cons.inj hh).2
    have hb3 : 3≤b%10 := by rcases hrow.1 with rfl | rfl <;> decide
    have hb8 : b%10≤8 := by rcases hrow.1 with rfl | rfl <;> decide
    exact Nat.le_trans hb3
      (phase32_remainder_target_head_lower b (b/10) R T hR hb8 hTne htail)

#print axioms phase32_after_second_cons
#print axioms phase32_remainder_target_head_lower
#print axioms phase32_nine_reverse_zero_target_head_lower
#print axioms phase32_ten_fourteen_cut_sources
#print axioms phase32_ten_fourteen_four_following_lower
#print axioms phase32_ten_fourteen_nine_following_lower

end PhaseThirtyTwoTenFourteenFollowing
end UniformCapLeftTailDynamics
