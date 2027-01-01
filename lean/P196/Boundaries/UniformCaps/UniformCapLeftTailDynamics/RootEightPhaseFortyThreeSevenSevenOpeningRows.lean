import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenEarlier

/-! Opening restrictions from the same three complete head7 residuals.
The original637 wall timeout is retained. This revision isolates scalar
proof contexts without changing any public statement or resource guard.
Source only until the new native compilation and kernel replay pass. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenSevenOpeningRows

def SevenSevenOpeningRows (l t m u w : Nat) : Prop :=
  (l=9 ∧ t=1 ∧ m=9 ∧ u=0 ∧ w=5) ∨
  (l=10 ∧ t=1 ∧ m=1 ∧ u=0 ∧ w=7) ∨
  (l=11 ∧ t=0 ∧ m=2 ∧ u=0 ∧ w=8) ∨
  (l=14 ∧ t=1 ∧ m=9 ∧ u=0 ∧ w=5) ∨
  (l=15 ∧ t=0 ∧ m=10 ∧ u=1 ∧ w=7) ∨
  (l=15 ∧ t=1 ∧ m=11 ∧ u=1 ∧ w=8)

private theorem opening_residual_lower (m u w : Nat)
    (hw : w=(m+1)%10+5+u) : 5≤w := by omega

private theorem opening_zero_carry_sum (w q : Nat)
    (hwr : (w+q)/10=0) : w+q≤9 := by omega

private theorem opening_aligned_linear (w q n : Nat)
    (hwhi : w+q≤9) (hn : n=w%10+(w+q)%10) :
    n=w+w+q := by
  have hwm : w%10=w := by omega
  have hwqm : (w+q)%10=w+q := by omega
  rw [hwm,hwqm] at hn
  omega

private theorem opening_aligned_range (w q n : Nat)
    (hwlo : 5≤w) (hwhi : w+q≤9) (hn : n=w+w+q) :
    10≤n ∧ n≤18 := by omega

private theorem opening_phase46_head (n e z : Nat)
    (hnlo : 10≤n) (hnhi : n≤18) (he : e≤1)
    (hz : z=(n+1)%10+8+(n+e)/10) : z=n := by
  have hnm : (n+1)%10+10=n+1 := by omega
  have hnd : (n+e)/10=1 := by omega
  omega

private theorem opening_phase48_linear (z r y : Nat)
    (hzlo : 10≤z) (hzhi : z≤18) (hr : r≤1)
    (hy : y=(z+1)%10+(z+r)%10) :
    y+19=z+z+r ∧ y≤18 := by
  have hzm : (z+1)%10+10=z+1 := by omega
  have hzrm : (z+r)%10+10=z+r := by omega
  omega

private theorem opening_twice_aligned_linear (w q n r y : Nat)
    (hn : n=w+w+q) (hy : y+19=n+n+r) :
    y+19=4*w+2*q+r := by omega

/-- Only the last scalar cell and its actual carry enter this range proof. -/
private theorem opening_last_head_range (y f v h : Nat)
    (hyhi : y≤18) (hf : f≤1) (hv : v=(y+f)/10)
    (hh : h=(y+1)%10+4+v) (hh9 : h≤9) :
    y≤4 ∨ (9≤y ∧ y≤13) := by
  by_cases hy8 : y≤8
  · have hv0 : v=0 := by omega
    have hym : (y+1)%10=y+1 := by omega
    exact Or.inl (by omega)
  · have hy9 : 9≤y := by omega
    by_cases hyEq : y=9
    · exact Or.inr ⟨hy9,by omega⟩
    · have hy10 : 10≤y := by omega
      have hv1 : v=1 := by omega
      have hym : (y+1)%10+10=y+1 := by omega
      exact Or.inr ⟨hy9,by omega⟩

private theorem opening_w_choices (w q r y : Nat)
    (hwlo : 5≤w) (hwhi : w+q≤9) (hq : q≤1) (hr : r≤1)
    (hy : y+19=4*w+2*q+r)
    (hrange : y≤4 ∨ (9≤y ∧ y≤13)) :
    w=5 ∨ w=7 ∨ w=8 := by
  rcases hrange with hlow | ⟨hlow,hhigh⟩ <;> omega

private theorem opening_eight_parameters (w q r y : Nat)
    (hw8 : w=8) (hy : y+19=4*w+2*q+r)
    (hrange : y≤4 ∨ (9≤y ∧ y≤13)) :
    q=0 ∧ r=0 ∧ y=13 := by
  rcases hrange with hlow | ⟨hlow,hhigh⟩ <;> omega

private theorem opening_thirteen_output (f v h : Nat)
    (hf : f≤1) (hv : v=(13+f)/10)
    (hh : h=(13+1)%10+4+v) : v=1 ∧ h=9 := by omega

/-- The source row has only its own six scalars; later cells are absent. -/
private theorem opening_source_rows (l t m d u w : Nat)
    (hl : l≤15) (ht : t≤1) (hd : d≤1)
    (hlr : (l+t)/10=1) (hm : m=l%10+(l+t)%10)
    (hu : u=(m+d)/10) (hw : w=(m+1)%10+5+u)
    (hwset : w=5 ∨ w=7 ∨ w=8) :
    SevenSevenOpeningRows l t m u w := by
  have hlcases : l=9 ∨ l=10 ∨ l=11 ∨ l=12 ∨ l=13 ∨ l=14 ∨ l=15 := by omega
  rcases hlcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases (show t=0 ∨ t=1 by omega) with rfl | rfl
  all_goals rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
  all_goals
    rcases hm with rfl
    rcases hu with rfl
    rcases hw with rfl
    simp only [SevenSevenOpeningRows,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hlr hwset ⊢ <;> (first | decide | omega)

private theorem opening_scalar
    (l t m d u w q n e z r y f v h : Nat)
    (hl : l≤15) (ht : t≤1) (hd : d≤1) (hq : q≤1)
    (he : e≤1) (hr : r≤1) (hf : f≤1)
    (hlr : (l+t)/10=1)
    (hm : m=l%10+(l+t)%10)
    (hu : u=(m+d)/10)
    (hw : w=(m+1)%10+5+u)
    (hwr : (w+q)/10=0)
    (hn : n=w%10+(w+q)%10)
    (hz : z=(n+1)%10+8+(n+e)/10)
    (hy : y=(z+1)%10+(z+r)%10)
    (hv : v=(y+f)/10)
    (hh : h=(y+1)%10+4+v) (hh9 : h≤9) :
    SevenSevenOpeningRows l t m u w ∧
      (w=5 ∨ w=7 ∨ w=8) ∧ z=n ∧
      (w=8 → q=0 ∧ r=0 ∧ y=13 ∧ v=1 ∧ h=9) := by
  have hwlo := opening_residual_lower m u w hw
  have hwhi := opening_zero_carry_sum w q hwr
  have hnlin := opening_aligned_linear w q n hwhi hn
  have hnrange := opening_aligned_range w q n hwlo hwhi hnlin
  have hzn := opening_phase46_head n e z hnrange.1 hnrange.2 he hz
  have hny := opening_phase48_linear n r y hnrange.1 hnrange.2 hr
    (by simpa only [hzn] using hy)
  have hylinear := opening_twice_aligned_linear w q n r y hnlin hny.1
  have hyrange := opening_last_head_range y f v h hny.2 hf hv hh hh9
  have hwset := opening_w_choices w q r y hwlo hwhi hq hr hylinear hyrange
  have hrows := opening_source_rows l t m d u w hl ht hd hlr hm hu hw hwset
  refine ⟨hrows,hwset,hzn,?_⟩
  intro hw8
  have hparameters := opening_eight_parameters w q r y hw8 hylinear hyrange
  have hlast := opening_thirteen_output f v h hf
    (by simpa only [hparameters.2.2] using hv)
    (by simpa only [hparameters.2.2] using hh)
  exact ⟨hparameters.1,hparameters.2.1,hparameters.2.2,hlast.1,hlast.2⟩

private theorem opening_fourteen_remainder (v : Nat) (hv : v≤1) :
    (14+v)%10=4+v := by omega

private theorem opening_head_zero_carry (h q : Nat)
    (hquot : (h+q)/10=0) : h≤9 := by omega

private theorem opening_first_choices (l t m u w : Nat)
    (hrows : SevenSevenOpeningRows l t m u w) :
    l=9 ∨ l=10 ∨ l=11 ∨ l=14 ∨ l=15 := by
  rcases hrows with h9 | h10 | h11 | h14 | h15 | h15
  all_goals omega

private theorem tail_reverse_bound (A : List Nat) (c : Nat)
    (hA : bounded A) (hc : c≤1) : exitCarry A.tail.reverse c≤1 := by
  have hTail : bounded A.tail := by
    intro x hx
    cases A with
    | nil => cases hx
    | cons a T => exact hA x (List.mem_cons_of_mem a hx)
  exact exit_bound A.tail.reverse c hc
    (fun x hx => hTail x (List.mem_reverse.mp hx))

private theorem reverse_head (A : List Nat) (c : Nat) (hAne : A≠[]) :
    exitCarry A.reverse c=(A.headD 0+exitCarry A.tail.reverse c)/10 := by
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a T =>
    simp only [List.reverse_cons,exit_append,exitCarry,List.headD_cons,List.tail_cons]

private theorem aligned_head (A B : List Nat) (i j : Nat) (hAne : A≠[])
    (hB : B=aligned A i j) :
    B.headD 0=(A.headD 0+i)%10+(A.headD 0+exitCarry A.tail.reverse j)%10 := by
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a T =>
    simpa only [aligned_cons,List.headD_cons,List.tail_cons] using
      congrArg (fun X : List Nat => X.headD 0) hB

private theorem padded_head (A B : List Nat) (i j lead out terminal : Nat)
    (hAne : A≠[]) (hBne : B≠[])
    (hmap : List.zipWith (·+·) (digits A i++[out])
      (lead::(digits A.reverse j).reverse)=B++[terminal]) :
    (A.headD 0+i)%10+lead=B.headD 0 := by
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a T =>
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons b U =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [digits,List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh

/-- Necessary opening rows of the complete same-word chain. The following
outlets are literal outlets of the original suffixes. -/
theorem seven_seven_opening_rows (L M W N Z Y H : List Nat)
    (hL : bounded L) (hM : bounded M) (hW : bounded W)
    (hN : bounded N) (hZ : bounded Z) (hY : bounded Y)
    (hLne : L≠[]) (hMne : M≠[]) (hWne : W≠[])
    (hNne : N≠[]) (hZne : Z≠[]) (hYne : Y≠[]) (hHne : H≠[])
    (hL15 : L.headD 0≤15)
    (hLr : exitCarry L.reverse 0=1)
    (hWr : exitCarry W.reverse 1=0)
    (hHr : exitCarry H.reverse 0=0)
    (hMdef : M=aligned L 0 0)
    (hNdef : N=aligned W 0 1)
    (hYdef : Y=aligned Z 1 1)
    (h44 : sevenFollowingResidual M 1=W++[16])
    (h46 : Z=sevenPhase46Residual N 1 0)
    (h48 : sevenPhase48Residual Y 14=H++[4]) :
    SevenSevenOpeningRows (L.headD 0) (exitCarry L.tail.reverse 0)
      (M.headD 0) (exitCarry M.reverse 0) (W.headD 0) ∧
    (W.headD 0=5 ∨ W.headD 0=7 ∨ W.headD 0=8) ∧
    Z.headD 0=N.headD 0 ∧
    (W.headD 0=8 →
      exitCarry W.tail.reverse 1=0 ∧ exitCarry Z.tail.reverse 1=0 ∧
      Y.headD 0=13 ∧ exitCarry Y.reverse 0=1 ∧ H.headD 0=9) := by
  have ht := tail_reverse_bound L 0 hL (by decide)
  have hd := tail_reverse_bound M 0 hM (by decide)
  have hq := tail_reverse_bound W 1 hW (by decide)
  have he := tail_reverse_bound N 1 hN (by decide)
  have hr := tail_reverse_bound Z 1 hZ (by decide)
  have hf := tail_reverse_bound Y 0 hY (by decide)
  have hLquot := (reverse_head L 0 hLne).symm.trans hLr
  have hWquot := (reverse_head W 1 hWne).symm.trans hWr
  have hm : M.headD 0=L.headD 0%10+
      (L.headD 0+exitCarry L.tail.reverse 0)%10 := by
    simpa only [Nat.add_zero] using aligned_head L M 0 0 hLne hMdef
  have hu := reverse_head M 0 hMne
  have hw : W.headD 0=(M.headD 0+1)%10+5+exitCarry M.reverse 0 := by
    have hh := padded_head M W 1 0 (4+1+exitCarry M.reverse 0)
      (8+exitCarry M 1) 16 hMne hWne h44
    simpa only [Nat.reduceAdd,Nat.add_assoc] using hh.symm
  have hn : N.headD 0=W.headD 0%10+
      (W.headD 0+exitCarry W.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using aligned_head W N 0 1 hWne hNdef
  have hNreverse := reverse_head N 1 hNne
  have hz : Z.headD 0=(N.headD 0+1)%10+8+
      (N.headD 0+exitCarry N.tail.reverse 1)/10 := by
    have hh : Z.headD 0=(N.headD 0+1)%10+8+exitCarry N.reverse 1 := by
      cases N with
      | nil => exact False.elim (hNne rfl)
      | cons n A =>
        simpa only [sevenPhase46Residual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.reduceMul,Nat.reduceAdd,
          Nat.add_zero,Nat.add_assoc] using
          congrArg (fun X : List Nat => X.headD 0) h46
    simpa only [hNreverse] using hh
  have hy := aligned_head Z Y 1 1 hZne hYdef
  have hv := reverse_head Y 0 hYne
  have hyout : exitCarry Y.reverse 0≤1 :=
    exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
  have hpad := opening_fourteen_remainder (exitCarry Y.reverse 0) hyout
  have hh : H.headD 0=(Y.headD 0+1)%10+4+exitCarry Y.reverse 0 := by
    have hh := padded_head Y H 1 0 ((14+exitCarry Y.reverse 0)%10)
      (2+exitCarry Y 1) 4 hYne hHne h48
    simpa only [hpad,Nat.add_assoc] using hh.symm
  have hHquot := (reverse_head H 0 hHne).symm.trans hHr
  have hH9 := opening_head_zero_carry (H.headD 0) (exitCarry H.tail.reverse 0) hHquot
  exact opening_scalar (L.headD 0) (exitCarry L.tail.reverse 0)
    (M.headD 0) (exitCarry M.tail.reverse 0) (exitCarry M.reverse 0)
    (W.headD 0) (exitCarry W.tail.reverse 1) (N.headD 0)
    (exitCarry N.tail.reverse 1) (Z.headD 0) (exitCarry Z.tail.reverse 1)
    (Y.headD 0) (exitCarry Y.tail.reverse 0) (exitCarry Y.reverse 0) (H.headD 0)
    hL15 ht hd hq he hr hf hLquot hm hu hw hWquot hn hz hy hv hh hH9

abbrev SevenSevenOpeningFacts (Q : Nat → List Nat) : Prop :=
  SevenSevenOpeningRows ((Q 43).tail.tail.headD 0)
    (exitCarry (Q 43).tail.tail.tail.reverse 0)
    ((Q 44).tail.tail.headD 0) (exitCarry (Q 44).tail.tail.reverse 0)
    ((Q 45).tail.tail.headD 0) ∧
  ((Q 43).tail.tail.headD 0=9 ∨ (Q 43).tail.tail.headD 0=10 ∨
    (Q 43).tail.tail.headD 0=11 ∨ (Q 43).tail.tail.headD 0=14 ∨
    (Q 43).tail.tail.headD 0=15) ∧
  ((Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=7 ∨
    (Q 45).tail.tail.headD 0=8) ∧
  (Q 47).tail.headD 0=(aligned (Q 45).tail.tail 0 1).headD 0 ∧
  ((Q 45).tail.tail.headD 0=8 →
    exitCarry (Q 45).tail.tail.tail.reverse 1=0 ∧
    exitCarry (Q 47).tail.tail.reverse 1=0 ∧
    (Q 48).tail.headD 0=13 ∧ exitCarry (Q 48).tail.reverse 0=1 ∧
    (Q 49).tail.headD 0=9)

/-- The whole earlier record is returned before its same-word opening facts. -/
theorem seven_seven_earlier_opening (Q : Nat → List Nat)
    (hEarlier : SevenSevenEarlierTrace Q) :
    SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q := by
  have hSaved := hEarlier
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45,h46word,h47,h48word,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46,h48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hZne : Z≠[] := by
    intro hn
    have hbad : (2 : Nat)≤0 := by simpa only [hn,List.length_nil] using hZtwo
    exact (by decide : ¬((2 : Nat)≤0)) hbad
  have hYne : Y≠[] := by
    intro hn
    have hbad : (2 : Nat)≤0 := by simpa only [hn,List.length_nil] using hYtwo
    exact (by decide : ¬((2 : Nat)≤0)) hbad
  have hHne : H≠[] := by
    intro hn
    have hbad : (2 : Nat)≤0 := by simpa only [hn,List.length_nil] using hHtwo
    exact (by decide : ¬((2 : Nat)≤0)) hbad
  have hnew := seven_seven_opening_rows L M W N Z Y H hL hM hW hN hZ hY
    hLne hMne hWne hNne hZne hYne hHne hL15 hLr hWr hHr
    hMdef hNdef hYdef h44 h46 h48
  have hLset : L.headD 0=9 ∨ L.headD 0=10 ∨ L.headD 0=11 ∨
      L.headD 0=14 ∨ L.headD 0=15 := by
    exact opening_first_choices (L.headD 0) (exitCarry L.tail.reverse 0)
      (M.headD 0) (exitCarry M.reverse 0) (W.headD 0) hnew.1
  refine ⟨hSaved,?_⟩
  unfold SevenSevenOpeningFacts
  simpa only [h43,h44word,h45,h47,h48word,h49,List.tail_cons,hNdef] using
    And.intro hnew.1 (And.intro hLset hnew.2)

theorem returning_phase43_seven_seven_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenOpeningFacts Q := by
  have hkeep := returning_phase43_seven_seven_earlier Q h hsix hp hk7
  exact ⟨hkeep,(seven_seven_earlier_opening Q hkeep.2).2⟩

theorem returning_phase12_two_second9_seven_seven_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((PhaseTwelveTwoSecondNineContinuation.SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenOpeningFacts Q := by
  have hkeep := returning_phase12_two_second9_seven_seven_earlier Q h P hrow12 h9 hk7
  exact ⟨hkeep,(seven_seven_earlier_opening Q hkeep.2).2⟩

end PhaseFortyThreeSevenSevenOpeningRows
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.seven_seven_opening_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.seven_seven_earlier_opening
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.returning_phase43_seven_seven_opening
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.returning_phase12_two_second9_seven_seven_opening
