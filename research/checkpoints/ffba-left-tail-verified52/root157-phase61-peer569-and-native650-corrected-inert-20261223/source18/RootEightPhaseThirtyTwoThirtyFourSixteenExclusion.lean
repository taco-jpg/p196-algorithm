import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourFourteenSources

/-! The same phase32 terminal16 output and phase34 terminal10 source
exclude the source prefix18,18,16 under the actual following-seven cut. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseThirtyTwoTenFourteenFollowing PhaseThirtyTwoThirtyFourFourteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoThirtyFourSixteenExclusion

macro "sixteen32_ten_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenFourteenFollowing.0.UniformCapLeftTailDynamics.PhaseThirtyTwoTenFourteenFollowing.ten_source_scalar)
macro "sixteen32_append_ne_nil" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenFourteenFollowing.0.UniformCapLeftTailDynamics.PhaseThirtyTwoTenFourteenFollowing.append_sixteen_ne_nil)

private theorem eighteen_same_source_scalar
    (p a r : Nat) (hp : p=9 ∨ p=18) (ha : a≤18) (hr : r≤1)
    (hhead : (a+p/10)%10+(p+(a+r)/10)%10=18) :
    a=p ∧ (a+p/10)/10=a/10 := by
  rcases hp with rfl | rfl
  · have hq0 : (a+r)/10=0 := by omega
    have hcell : a%10+9=18 := by
      simpa only [hq0,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] using hhead
    have ha9 : a=9 := thirtytwo_nine_source a r 18 hq0 hcell
    subst a
    exact ⟨rfl,by decide⟩
  · have ha18 : a=18 := thirtyfour_eighteen_next_source a r ha hr
      (by simpa only [Nat.reduceDiv] using hhead)
    subst a
    exact ⟨rfl,by decide⟩

private theorem sixteen_source_scalar
    (p a r : Nat) (hp : p=9 ∨ p=18) (ha : a≤18) (hr : r≤1)
    (hhead : (a+p/10)%10+(p+(a+r)/10)%10=16) :
    (a=7 ∨ a=16) ∧ (a+p/10)/10=a/10 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hp with rfl | rfl <;> rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead ⊢
  all_goals first | decide | omega

/-- The complete terminal16 map selects the same preceding coefficient
again. Its output suffix is kept as a word, including the terminal cell. -/
theorem phase32_eighteen_complete_peel
    (p : Nat) (L T : List Nat) (hp : p=9 ∨ p=18) (hL : bounded L)
    (hmap : phase32AfterSecond L p (p/10)=(18::T)++[16]) :
    ∃ C, L=p::C ∧ bounded C ∧
      phase32AfterSecond C p (p/10)=T++[16] := by
  cases L with
  | nil =>
    have hbad : ([] : List Nat)=T++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    exact False.elim (sixteen32_append_ne_nil T hbad.symm)
  | cons a C =>
    have ha : a≤18 := hL a List.mem_cons_self
    have hC : bounded C := fun x hx => hL x (List.mem_cons_of_mem a hx)
    have hr : exitCarry C.reverse 0≤1 :=
      exit_bound C.reverse 0 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
    have hhead : (a+p/10)%10+(p+(a+exitCarry C.reverse 0)/10)%10=18 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hmap
    have hrow := eighteen_same_source_scalar p a (exitCarry C.reverse 0)
      hp ha hr hhead
    have htail : phase32AfterSecond C p (p/10)=T++[16] := by
      have hh := hmap
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hrow.2,hrow.1] using (List.cons.inj hh).2
    exact ⟨C,by simpa only [hrow.1],hC,htail⟩

/-- Both18 output cells are peeled on the same true low inlet. -/
theorem phase32_ten_eighteen_eighteen_complete_cut
    (L T : List Nat) (u i : Nat) (hL : bounded L)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::18::18::T)++[16]) :
    ∃ p C, (p=9 ∨ p=18) ∧ L=p::p::p::C ∧ bounded C ∧
      phase32AfterSecond C p (p/10)=T++[16] := by
  cases L with
  | nil =>
    have hbad : ([] : List Nat)=(18::18::T)++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    exact False.elim (sixteen32_append_ne_nil (18::18::T) hbad.symm)
  | cons p A =>
    have hp : p≤18 := hL p List.mem_cons_self
    have hA : bounded A := fun x hx => hL x (List.mem_cons_of_mem p hx)
    have hrA : exitCarry A.reverse 0≤1 :=
      exit_bound A.reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hhead : (p+i)%10+(u+(p+exitCarry A.reverse 0)/10)%10=10 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hmap
    have hfirst := sixteen32_ten_source u i p (exitCarry A.reverse 0)
      hui hp hrA hhead
    have hpset : p=9 ∨ p=18 :=
      hfirst.1.elim (fun hh => Or.inl hh.1) Or.inr
    have hcut : phase32AfterSecond A p (p/10)=(18::18::T)++[16] := by
      have hh := hmap
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hfirst.2] using (List.cons.inj hh).2
    obtain ⟨B,hAword,hB,hCutB⟩ :=
      phase32_eighteen_complete_peel p A (18::T) hpset hA hcut
    obtain ⟨C,hBword,hC,hCutC⟩ :=
      phase32_eighteen_complete_peel p B T hpset hB hCutB
    exact ⟨p,C,hpset,by simp only [hAword,hBword],hC,hCutC⟩

/-- The bound is on the actual nonempty remaining output T.
The terminal16 coefficient is not used as T's head. -/
theorem phase32_ten_eighteen_eighteen_sixteen_following_lower
    (L T : List Nat) (u i : Nat) (hL : bounded L) (hTne : T≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::18::18::16::T)++[16]) :
    6≤T.headD 0 := by
  obtain ⟨p,C,hp,hLword,hC,hCut⟩ :=
    phase32_ten_eighteen_eighteen_complete_cut L (16::T) u i hL hui hmap
  cases C with
  | nil =>
    have hbad : ([] : List Nat)=T++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hCut
    exact False.elim (sixteen32_append_ne_nil T hbad.symm)
  | cons a R =>
    have ha : a≤18 := hC a List.mem_cons_self
    have hR : bounded R := fun x hx => hC x (List.mem_cons_of_mem a hx)
    have hr : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hhead : (a+p/10)%10+(p+(a+exitCarry R.reverse 0)/10)%10=16 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hCut
    have hrow := sixteen_source_scalar p a (exitCarry R.reverse 0) hp ha hr hhead
    have htail : phase32AfterSecond R a (a/10)=T++[16] := by
      have hh := hCut
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hrow.2] using (List.cons.inj hh).2
    have hmod6 : 6≤a%10 := by rcases hrow.1 with rfl | rfl <;> decide
    have hmod8 : a%10≤8 := by rcases hrow.1 with rfl | rfl <;> decide
    exact Nat.le_trans hmod6
      (phase32_remainder_target_head_lower a (a/10) R T hR hmod8 hTne htail)

private theorem thirteen_seven_zero_source_scalar
    (d r e : Nat) (hr : r≤1) (he : e≤1)
    (hzero : (d+r)/10=0)
    (hhead :
      (((d+1)%10+(d+r)%10)+1)%10+
        (13+(((d+1)%10+(d+r)%10)+e)/10)%10=7) :
    d≤5 := by
  have hd9 : d≤9 := by omega
  have hds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨
      d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hes : e=0 ∨ e=1 := by omega
  rcases hrs with rfl | rfl <;> rcases hes with rfl | rfl <;>
    rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hzero hhead ⊢
  all_goals first | decide | omega

/-- The zero exit belongs to the same C aligned at low1/high1.
The following7 is taken from the complete terminal10 equation. -/
theorem phase34_thirteen_seven_aligned_zero_head_upper
    (C X R : List Nat) (hC : bounded C) (hX : bounded X)
    (hCr : exitCarry C.reverse 1=0)
    (hXword : X=aligned C 1 1)
    (hmap : phase34AfterCell 13 X=(7::R)++[10]) :
    C.headD 0≤5 := by
  cases C with
  | nil => decide
  | cons d D =>
    have hD : bounded D := fun x hx => hC x (List.mem_cons_of_mem d hx)
    have hr : exitCarry D.reverse 1≤1 :=
      exit_bound D.reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
    let w := (d+1)%10+(d+exitCarry D.reverse 1)%10
    let Y := aligned D ((d+1)/10) 1
    have hXform : X=w::Y := by
      simpa only [aligned_cons,w,Y] using hXword
    have hY : bounded Y := fun x hx => hX x
      (by rw [hXform]; exact List.mem_cons_of_mem w hx)
    have he : exitCarry Y.reverse 1≤1 :=
      exit_bound Y.reverse 1 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
    have hzero : (d+exitCarry D.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    have hhead : (w+1)%10+(13+(w+exitCarry Y.reverse 1)/10)%10=7 := by
      simpa only [hXform,phase34AfterCell,digits,List.reverse_cons,
        exit_append,exitCarry,Nat.reduceDiv,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hmap
    exact thirteen_seven_zero_source_scalar d (exitCarry D.reverse 1)
      (exitCarry Y.reverse 1) hr he hzero
      (by simpa only [w] using hhead)

private theorem sixteen_aligned_target_scalar
    (r s z t : Nat) (hr : r≤1) (hs : s≤1)
    (hz : z=(16+1)%10+(16+r)%10)
    (ht : t=13 ∨ t=17)
    (hhead : (z+1)%10+(18+(z+s)/10)%10=t) :
    r=0 ∧ z=13 ∧ t=13 := by
  have hrs : r=0 ∨ r=1 := by omega
  have hss : s=0 ∨ s=1 := by omega
  rcases hrs with rfl | rfl <;> rcases hss with rfl | rfl <;>
    rcases ht with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hz
  all_goals subst z
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead ⊢
  all_goals first | decide | omega

/-- Source16 and the actual13/17 target alternatives select the full
following cut at13, including the original terminal10. -/
theorem phase34_sixteen_aligned_complete_cut
    (C H T : List Nat) (hC : bounded C) (hH : bounded H)
    (hHword : H=aligned (16::C) 1 1)
    (hThead : T.headD 0=13 ∨ T.headD 0=17)
    (hmap : phase34AfterCell 18 H=T++[10]) :
    exitCarry C.reverse 1=0 ∧
      ∃ X R, H=13::X ∧ T=13::R ∧ bounded X ∧
        X=aligned C 1 1 ∧ phase34AfterCell 13 X=R++[10] := by
  cases T with
  | nil =>
    rcases hThead with h13 | h17
    · exact False.elim ((by decide : ¬(0:Nat)=13) h13)
    · exact False.elim ((by decide : ¬(0:Nat)=17) h17)
  | cons t R =>
    have ht : t=13 ∨ t=17 := by
      simpa only [List.headD_cons] using hThead
    have hr : exitCarry C.reverse 1≤1 :=
      exit_bound C.reverse 1 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
    let z := (16+1)%10+(16+exitCarry C.reverse 1)%10
    let X := aligned C 1 1
    have hHform : H=z::X := by
      simpa only [aligned_cons,Nat.reduceAdd,Nat.reduceDiv,z,X] using hHword
    have hX : bounded X := fun x hx => hH x
      (by rw [hHform]; exact List.mem_cons_of_mem z hx)
    have hs : exitCarry X.reverse 1≤1 :=
      exit_bound X.reverse 1 (by decide)
        (fun x hx => hX x (List.mem_reverse.mp hx))
    have hhead : (z+1)%10+(18+(z+exitCarry X.reverse 1)/10)%10=t := by
      simpa only [hHform,phase34AfterCell,digits,List.reverse_cons,
        exit_append,exitCarry,Nat.reduceDiv,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hmap
    have hrow := sixteen_aligned_target_scalar (exitCarry C.reverse 1)
      (exitCarry X.reverse 1) z t hr hs rfl ht hhead
    have hquot : (z+18/10)/10=z/10 := by
      simpa only [hrow.2.1] using
        (show ((13:Nat)+18/10)/10=13/10 by decide)
    have htail : phase34AfterCell 13 X=R++[10] := by
      have hh := hmap
      rw [hHform,fifth18_phase34_cell_cons 18 z X hquot] at hh
      simpa only [List.cons_append,hrow.2.1] using (List.cons.inj hh).2
    exact ⟨hrow.1,X,R,by simpa only [hrow.2.1] using hHform,
      by simpa only [hrow.2.2],hX,rfl,htail⟩

/-- This contradiction joins two complete maps on the identical C.
The empty C border is discharged by the terminal10 map before the
phase32 lower bound is applied. -/
theorem phase32_phase34_sixteen_following_impossible
    (C X R L : List Nat) (u i : Nat)
    (hC : bounded C) (hX : bounded X) (hL : bounded L)
    (hCr : exitCarry C.reverse 1=0)
    (hXword : X=aligned C 1 1)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (h32 : phase32AfterSecond L u i=(10::18::18::16::C)++[16])
    (h34 : phase34AfterCell 13 X=(7::R)++[10]) :
    False := by
  have hCne : C≠[] := by
    intro hn
    have hXnil : X=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hXword
    have hbad : ([] : List Nat)=R++[10] := by
      simpa only [hXnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail h34
    exact thirtyfour_append_ten_ne_nil R hbad.symm
  have hlow : 6≤C.headD 0 :=
    phase32_ten_eighteen_eighteen_sixteen_following_lower L C u i
      hL hCne hui h32
  have hhigh : C.headD 0≤5 :=
    phase34_thirteen_seven_aligned_zero_head_upper C X R hC hX hCr hXword h34
  exact (by decide : ¬(6:Nat)≤5) (Nat.le_trans hlow hhigh)

#print axioms phase32_eighteen_complete_peel
#print axioms phase32_ten_eighteen_eighteen_complete_cut
#print axioms phase32_ten_eighteen_eighteen_sixteen_following_lower
#print axioms phase34_thirteen_seven_aligned_zero_head_upper
#print axioms phase34_sixteen_aligned_complete_cut
#print axioms phase32_phase34_sixteen_following_impossible

end PhaseThirtyTwoThirtyFourSixteenExclusion
end UniformCapLeftTailDynamics
