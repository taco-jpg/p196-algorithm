import P196.Direct196Nongrowth.KFourPositiveContinuationCore
import P196.Direct196Nongrowth.KFourPositiveResetCore

/-!
Indexed successor restrictions for the two remaining members of the
positive-second predecessor quartet. Every bit is a true supplied-row carry.
-/
namespace Direct196Nongrowth.KFourPositiveQuartetCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore

set_option autoImplicit false
set_option Elab.async false

structure StepPorts (B G E : Nat → Nat) (U i : Nat) : Prop where
  source_bound : B i≤18
  source_next_low_bound : carry B (i+1)≤1
  source_next_back_bound : backCarry B U (i+1)≤1
  middle_bound : G i≤18
  middle_next_low_bound : carry G (i+1)≤1
  middle_back_bound : backCarry G U i≤1
  middle_next_back_bound : backCarry G U (i+1)≤1
  source_low : carry B (i+1)=(B i+carry B i)/10
  source_back : backCarry B U i=(B i+backCarry B U (i+1))/10
  source_balance : G i+10*(carry B (i+1)+backCarry B U i)=
    2*B i+carry B i+backCarry B U (i+1)
  middle_low : carry G (i+1)=(G i+carry G i)/10
  middle_back : backCarry G U i=(G i+backCarry G U (i+1))/10
  middle_balance : E i+10*(carry G (i+1)+backCarry G U (i-1))=
    G i+G (i-1)+carry G i+backCarry G U i

private theorem same_step_ports (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U) : StepPorts B G E U i := by
  have idx : U-(i+1)=U-1-i := by omega
  have prev : U-(i-1)=U-i+1 := by omega
  have br := (folded_carry_transition B U i hi hC.source_admissible.2.2.2.1).2
  have gr := (folded_carry_transition G U i hi hC.middle_admissible.2.2.2.1).2
  have bc := next_column_no_overflow B U i hi hC.source_admissible.2.2.2.1
    hC.source_nongrowing
  rw [hC.source_columns i hi] at bc
  have gc := next_column_overflow_interior G U i hi0 hi hC.middle_admissible.2.2.2.1
    hC.middle_growing
  rw [hC.middle_columns i (by omega)] at gc
  refine ⟨hC.source_admissible.2.2.1 i hi,
    carry_bounded B U hC.source_admissible.2.2.1 (i+1) (by omega),
    backCarry_bounded B U (i+1) hC.source_admissible.2.2.1,
    hC.middle_admissible.2.2.1 i hi,
    carry_bounded G U hC.middle_admissible.2.2.1 (i+1) (by omega),
    backCarry_bounded G U i hC.middle_admissible.2.2.1,
    backCarry_bounded G U (i+1) hC.middle_admissible.2.2.1,
    rfl, ?_, ?_, rfl, ?_, ?_⟩
  · simpa only [backCarry, idx] using br
  · simpa only [backCarry, idx] using bc
  · simpa only [backCarry, idx] using gr
  · simpa only [backCarry, prev] using gc

/-- Seven correlated source families. The following G reflected bit stays
free; source10/15/16 retain their individually forced B reflected bits. -/
def FifteenOneCases (b r g a l v : Nat) : Prop :=
  (b=10 ∧ r=1 ∧ g=2 ∧ a=0 ∧ l=0 ∧ v=4) ∨
  (b=12 ∧ g=5+r ∧ a=0 ∧ l=0 ∧ v=7+r) ∨
  (b=13 ∧ g=7+r ∧ a=0 ∧ l=0 ∧ v=9+r) ∨
  (b=15 ∧ r=0 ∧ g=11 ∧ a=1 ∧ l=1 ∧ v=4) ∨
  (b=16 ∧ r=1 ∧ g=14 ∧ a=1 ∧ l=1 ∧ v=7) ∨
  (b=17 ∧ g=15+r ∧ a=1 ∧ l=1 ∧ v=8+r) ∨
  (b=18 ∧ g=17+r ∧ a=1 ∧ l=1 ∧ v=10+r)

def FifteenOneNext (B G E : Nat → Nat) (U i : Nat) : Prop :=
  StepPorts B G E U i ∧ carry B (i+1)=1 ∧
    FifteenOneCases (B i) (backCarry B U (i+1)) (G i)
      (backCarry G U i) (carry G (i+1)) (E i)

/-- A source output below nine fixes both true G quotients before any
seven-way conclusion is introduced. -/
private theorem fifteen_low_quotients (g s a l v : Nat)
    (hg : g ≤ 8) (hs : s ≤ 1)
    (hhigh : a = (g + s) / 10) (hlow : l = (g + 1) / 10)
    (hge : v + 10 * (l + 1) = g + 12 + a) :
    a = 0 ∧ l = 0 ∧ v = g + 2 := by
  have ha0 : a = 0 := by omega
  have hl0 : l = 0 := by omega
  exact ⟨ha0, hl0, by omega⟩

/-- A source output from ten through eighteen fixes both true G
quotients; the remaining output equation is linear. -/
private theorem fifteen_high_quotients (g s a l v : Nat)
    (hg0 : 10 ≤ g) (hg1 : g ≤ 18) (hs : s ≤ 1)
    (hhigh : a = (g + s) / 10) (hlow : l = (g + 1) / 10)
    (hge : v + 10 * (l + 1) = g + 12 + a) :
    a = 1 ∧ l = 1 ∧ v + 7 = g := by
  have ha1 : a = 1 := by omega
  have hl1 : l = 1 := by omega
  exact ⟨ha1, hl1, by omega⟩

private theorem fifteen_one_scalar (b r g s a l v : Nat)
    (hb : b≤18) (hr : r≤1) (hs : s≤1) (ha : a≤1)
    (hback : 1=(b+r)/10) (hbg : g+20=2*b+1+r)
    (hhigh : a=(g+s)/10) (hlow : l=(g+1)/10)
    (hge : v+10*(l+1)=g+12+a)
    (hv : 4≤v) (hv5 : v≠5) (hv6 : v≠6) : FifteenOneCases b r g a l v := by
  have blo : 9 ≤ b := by omega
  have hcases : b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨
      b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr1 : r = 1 := by omega
    have hg0 : g = 0 := by omega
    obtain ⟨_, _, hvValue⟩ := fifteen_low_quotients g s a l v
      (by omega) hs hhigh hlow hge
    have hv2 : v = 2 := by omega
    exact False.elim (by omega)
  · have hg : g = 1 + r := by omega
    obtain ⟨ha0, hl0, hvValue⟩ := fifteen_low_quotients g s a l v
      (by omega) hs hhigh hlow hge
    have hr1 : r = 1 := by omega
    exact Or.inl ⟨rfl, hr1, by omega, ha0, hl0, by omega⟩
  · have hg : g = 3 + r := by omega
    obtain ⟨_, _, hvValue⟩ := fifteen_low_quotients g s a l v
      (by omega) hs hhigh hlow hge
    have rbit : r = 0 ∨ r = 1 := by omega
    rcases rbit with hr0 | hr1
    · exact False.elim (hv5 (by omega))
    · exact False.elim (hv6 (by omega))
  · have hg : g = 5 + r := by omega
    obtain ⟨ha0, hl0, hvValue⟩ := fifteen_low_quotients g s a l v
      (by omega) hs hhigh hlow hge
    exact Or.inr (Or.inl ⟨rfl, hg, ha0, hl0, by omega⟩)
  · have hg : g = 7 + r := by omega
    obtain ⟨ha0, hl0, hvValue⟩ := fifteen_low_quotients g s a l v
      (by omega) hs hhigh hlow hge
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hg, ha0, hl0, by omega⟩))
  · have hg : g = 9 + r := by omega
    have hl1 : l = 1 := by omega
    have hv3 : v ≤ 3 := by omega
    exact False.elim (by omega)
  · have hg : g = 11 + r := by omega
    obtain ⟨ha1, hl1, hvValue⟩ := fifteen_high_quotients g s a l v
      (by omega) (by omega) hs hhigh hlow hge
    have hr0 : r = 0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, hr0, by omega, ha1, hl1, by omega⟩)))
  · have hg : g = 13 + r := by omega
    obtain ⟨ha1, hl1, hvValue⟩ := fifteen_high_quotients g s a l v
      (by omega) (by omega) hs hhigh hlow hge
    have hr1 : r = 1 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, hr1, by omega, ha1, hl1, by omega⟩))))
  · have hg : g = 15 + r := by omega
    obtain ⟨ha1, hl1, hvValue⟩ := fifteen_high_quotients g s a l v
      (by omega) (by omega) hs hhigh hlow hge
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, hg, ha1, hl1, by omega⟩)))))
  · have hg : g = 17 + r := by omega
    obtain ⟨ha1, hl1, hvValue⟩ := fifteen_high_quotients g s a l v
      (by omega) (by omega) hs hhigh hlow hge
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, hg, ha1, hl1, by omega⟩)))))

/-- Four successor regions. The two G-nine orientations are retained in
both source4/reflected0 and source9; only the two E9 pairs are excluded. -/
def SixteenCases (b r g s a bl gl v : Nat) : Prop :=
  (b≤3 ∧ bl=0 ∧ g=2*b+1+r ∧ a=0 ∧ gl=0 ∧ v=2*b+4+r ∧
    (b=2 → r=0)) ∨
  (b=4 ∧ bl=0 ∧ g=9+r ∧ gl=1 ∧ v=2+r+a ∧
    (r=1 → a=1) ∧ (r=0 → s=a)) ∨
  (5≤b ∧ b≤8 ∧ bl=0 ∧ g=2*b+1+r ∧ a=1 ∧ gl=1 ∧
    v+5=2*b+r ∧ (b=7 → r=1)) ∨
  (b=9 ∧ r=0 ∧ bl=1 ∧ g=9 ∧ gl=1 ∧ v=2+a ∧ s=a)

def SixteenNext (B G E : Nat → Nat) (U i : Nat) : Prop :=
  StepPorts B G E U i ∧
    SixteenCases (B i) (backCarry B U (i+1)) (G i)
      (backCarry G U (i+1)) (backCarry G U i)
      (carry B (i+1)) (carry G (i+1)) (E i)

private theorem sixteen_scalar (b r g s a bl gl v : Nat)
    (hr : r≤1) (hs : s≤1)
    (hback : 0=(b+r)/10) (hbl : bl=(b+1)/10)
    (hbg : g+10*bl=2*b+1+r)
    (hhigh : a=(g+s)/10) (hlow : gl=(g+1)/10)
    (hge : v+10*(gl+1)=g+13+a) (hv9 : v≠9) :
    SixteenCases b r g s a bl gl v := by
  have hb9 : b≤9 := by omega
  unfold SixteenCases
  by_cases hsmall : b≤3
  · have hbl0 : bl=0 := by omega
    have hg : g=2*b+1+r := by omega
    have ha0 : a=0 := by omega
    have hgl0 : gl=0 := by omega
    exact Or.inl ⟨hsmall, hbl0, hg, ha0, hgl0, by omega, by intro hb2; omega⟩
  · by_cases hb4 : b=4
    · have hbl0 : bl=0 := by omega
      have hg : g=9+r := by omega
      have hgl1 : gl=1 := by omega
      exact Or.inr (Or.inl
        ⟨hb4, hbl0, hg, hgl1, by omega, by intro hr1; omega, by intro hr0; omega⟩)
    · by_cases hb : b=9
      · have hr0 : r=0 := by omega
        have hbl1 : bl=1 := by omega
        have hg9 : g=9 := by omega
        have hgl1 : gl=1 := by omega
        exact Or.inr (Or.inr (Or.inr
          ⟨hb, hr0, hbl1, hg9, hgl1, by omega, by omega⟩))
      · have hb5 : 5≤b := by omega
        have hb8 : b≤8 := by omega
        have hbl0 : bl=0 := by omega
        have hg : g=2*b+1+r := by omega
        have ha1 : a=1 := by omega
        have hgl1 : gl=1 := by omega
        exact Or.inr (Or.inr (Or.inl
          ⟨hb5, hb8, hbl0, hg, ha1, hgl1, by omega, by intro hb7; omega⟩))

/-- The source15/back1 arm is refined from its original reset2 guard.
The successor theorem is indexed; no additional smallness is assumed. -/
theorem fifteen_one_following (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hBl : carry B i=1) (hBb : backCarry B U i=1)
    (hGprev : G (i-1)=11) (hGl : carry G i=1)
    (hGb : backCarry G U (i-1)=1)
    (hReset : ResetGuard E (U+1) (i-1)) (hEprev : E (i-1)=2) :
    (4≤E i ∧ E i≠5 ∧ E i≠6) ∧ FifteenOneNext B G E U i := by
  have idx : i-1+1=i := by omega
  have hE : 4≤E i ∧ E i≠5 ∧ E i≠6 := by
    simpa only [idx] using two_reset_next_restriction E (U+1) (i-1) hReset hEprev
  have p := same_step_ports B G E U i hC hi0 hi
  have br := p.source_back
  rw [hBb] at br
  have bl := p.source_low
  rw [hBl] at bl
  have blo : 9≤B i := by
    have bound := p.source_next_back_bound
    omega
  have bl1 : carry B (i+1)=1 := by
    have bound := p.source_bound
    omega
  have bg := p.source_balance
  rw [bl1, hBb, hBl] at bg
  have bg' : G i+20=2*B i+1+backCarry B U (i+1) := by
    simpa only [Nat.reduceAdd, Nat.reduceMul] using bg
  have gl := p.middle_low
  rw [hGl] at gl
  have ge := p.middle_balance
  rw [hGb, hGprev, hGl] at ge
  have ge' : E i+10*(carry G (i+1)+1)=G i+12+backCarry G U i := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using ge
  refine ⟨hE, p, bl1, ?_⟩
  exact fifteen_one_scalar (B i) (backCarry B U (i+1)) (G i)
    (backCarry G U (i+1)) (backCarry G U i) (carry G (i+1)) (E i)
    p.source_bound p.source_next_back_bound p.middle_next_back_bound p.middle_back_bound
    br bg' p.middle_back gl ge' hE.1 hE.2.1 hE.2.2

/-- The source16 arm retains source9 with both reflected orientations.
The actual reset3 guard removes exactly the two scalar E9 possibilities. -/
theorem sixteen_following (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hBl : carry B i=1) (hBb : backCarry B U i=0)
    (hGprev : G (i-1)=12) (hGl : carry G i=1)
    (hGb : backCarry G U (i-1)=1)
    (hReset : ResetGuard E (U+1) (i-1)) (hEprev : E (i-1)=3) :
    E i≠9 ∧ SixteenNext B G E U i := by
  have idx : i-1+1=i := by omega
  have hE : E i≠9 := by
    simpa only [idx] using three_reset_next_not_nine E (U+1) (i-1) hReset hEprev
  have p := same_step_ports B G E U i hC hi0 hi
  have br := p.source_back
  rw [hBb] at br
  have bl := p.source_low
  rw [hBl] at bl
  have bg := p.source_balance
  rw [hBb, hBl, Nat.add_zero] at bg
  have gl := p.middle_low
  rw [hGl] at gl
  have ge := p.middle_balance
  rw [hGb, hGprev, hGl] at ge
  have ge' : E i+10*(carry G (i+1)+1)=G i+13+backCarry G U i := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using ge
  refine ⟨hE, p, ?_⟩
  exact sixteen_scalar (B i) (backCarry B U (i+1)) (G i)
    (backCarry G U (i+1)) (backCarry G U i) (carry B (i+1))
    (carry G (i+1)) (E i)
    p.source_next_back_bound p.middle_next_back_bound br bl bg p.middle_back gl ge' hE

structure MiddleNineCut (G : Nat → Nat) (U i : Nat) : Prop where
  low : carry G i=1
  back : backCarry G U i=1
  previous : G (i-1)=9

/-- Six exact transitions on the four true source-port states. The
source-nine pauses at (0,1) and (1,0) are distinct and both retained. -/
def SourcePhaseCell (a b x an bn : Nat) : Prop :=
  (a=0 ∧ b=1 ∧ x=9 ∧ an=0 ∧ bn=1) ∨
  (a=0 ∧ b=1 ∧ x=14 ∧ an=1 ∧ bn=1) ∨
  (a=1 ∧ b=1 ∧ x=14 ∧ an=1 ∧ bn=0) ∨
  (a=1 ∧ b=0 ∧ x=9 ∧ an=1 ∧ bn=0) ∨
  (a=1 ∧ b=0 ∧ x=4 ∧ an=0 ∧ bn=0) ∨
  (a=0 ∧ b=0 ∧ x=4 ∧ an=0 ∧ bn=1)

def SourcePhaseExit (a b x an bn g : Nat) : Prop :=
  (a=0 ∧ b=1 ∧ 15≤x ∧ x≤18 ∧ an=1 ∧ g+20=2*x+bn) ∨
  (a=1 ∧ b=1 ∧ 14≤x ∧ x≤18 ∧ an=1 ∧ g+20=2*x+1+bn ∧
    (x=14 → bn=1)) ∨
  (a=1 ∧ b=0 ∧ 4≤x ∧ x≤8 ∧ an=0 ∧ g=2*x+1+bn ∧
    (x=4 → bn=1)) ∨
  (a=0 ∧ b=0 ∧ 5≤x ∧ x≤9 ∧ an=0 ∧ g=2*x+bn ∧
    (x=9 → bn=0))

structure MiddleNineExit (B G E : Nat → Nat) (U i : Nat) : Prop where
  ports : StepPorts B G E U i
  middle_lower : 10≤G i
  middle_upper : G i≤18
  middle_next_low : carry G (i+1)=1
  previous_back : backCarry G U (i-1)=1
  output_balance : E i+9=G i
  output_lower : 1≤E i
  output_upper : E i≤9
  source_exit : SourcePhaseExit (carry B i) (backCarry B U i) (B i)
    (carry B (i+1)) (backCarry B U (i+1)) (G i)

private theorem phase_cell_scalar (a b x an bn : Nat)
    (ha : a≤1) (hb : b≤1) (hbn : bn≤1) (hx : x≤18)
    (han : an=(x+a)/10) (hback : b=(x+bn)/10)
    (hbalance : 9+10*(an+b)=2*x+a+bn) :
    SourcePhaseCell a b x an bn := by
  have abit : a=0 ∨ a=1 := by omega
  have bbit : b=0 ∨ b=1 := by omega
  unfold SourcePhaseCell
  rcases abit with ha0 | ha1 <;> rcases bbit with hb0 | hb1
  · have hx : x=4 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ha0, hb0, hx, by omega, by omega⟩))))
  · have anbit : an=0 ∨ an=1 := by omega
    rcases anbit with hn0 | hn1
    · exact Or.inl ⟨ha0, hb1, by omega, hn0, by omega⟩
    · exact Or.inr (Or.inl ⟨ha0, hb1, by omega, hn1, by omega⟩)
  · have anbit : an=0 ∨ an=1 := by omega
    rcases anbit with hn0 | hn1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨ha1, hb0, by omega, hn0, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨ha1, hb0, by omega, hn1, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl
      ⟨ha1, hb1, by omega, by omega, by omega⟩))

private theorem phase_exit_scalar (a b x an bn g : Nat)
    (ha : a≤1) (hb : b≤1) (hbn : bn≤1) (hx : x≤18) (hg : 10≤g)
    (han : an=(x+a)/10) (hback : b=(x+bn)/10)
    (hbalance : g+10*(an+b)=2*x+a+bn) :
    SourcePhaseExit a b x an bn g := by
  have abit : a=0 ∨ a=1 := by omega
  have bbit : b=0 ∨ b=1 := by omega
  unfold SourcePhaseExit
  rcases abit with ha0 | ha1 <;> rcases bbit with hb0 | hb1
  · have hn : an=0 := by omega
    exact Or.inr (Or.inr (Or.inr
      ⟨ha0, hb0, by omega, by omega, hn, by omega, by intro heq; omega⟩))
  · have hn : an=1 := by omega
    exact Or.inl ⟨ha0, hb1, by omega, hx, hn, by omega⟩
  · have hn : an=0 := by omega
    exact Or.inr (Or.inr (Or.inl
      ⟨ha1, hb0, by omega, by omega, hn, by omega, by intro heq; omega⟩))
  · have hn : an=1 := by omega
    exact Or.inr (Or.inl
      ⟨ha1, hb1, by omega, hx, hn, by omega, by intro heq; omega⟩)

private theorem middle_previous_back (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : MiddleNineCut G U i) : backCarry G U (i-1)=1 := by
  have h := (folded_carry_transition G U (i-1) (by omega)
    hC.middle_admissible.2.2.2.1).2
  have idx : U-1-(i-1)=U-i := by omega
  have hb : carry G (U-i)=1 := hs.back
  simpa only [backCarry, idx, hs.previous, hb] using h

/-- One physical G-nine transition carries the complete source-port
phase and emits zero. No phase or reflected bit is independently chosen. -/
theorem middle_nine_continue (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : MiddleNineCut G U i) (h9 : G i=9) :
    MiddleNineCut G U (i+1) ∧ E i=0 ∧
      SourcePhaseCell (carry B i) (backCarry B U i) (B i)
        (carry B (i+1)) (backCarry B U (i+1)) := by
  have p := same_step_ports B G E U i hC hi0 hi
  have abit := carry_bounded B U hC.source_admissible.2.2.1 i (by omega)
  have bbit := backCarry_bounded B U i hC.source_admissible.2.2.1
  have bg := p.source_balance
  rw [h9] at bg
  have ph := phase_cell_scalar _ _ _ _ _ abit bbit p.source_next_back_bound
    p.source_bound p.source_low p.source_back bg
  have gr := p.middle_back
  rw [hs.back, h9] at gr
  have gn : backCarry G U (i+1)=1 := by
    have bit := p.middle_next_back_bound
    omega
  have gl : carry G (i+1)=1 := by
    simpa only [h9, hs.low] using p.middle_low
  have gb := middle_previous_back B G E U i hC hi0 hi hs
  have ge := p.middle_balance
  rw [h9, hs.previous, hs.low, hs.back, gl, gb] at ge
  refine ⟨⟨gl, gn, ?_⟩, by omega, ph⟩
  simpa only [Nat.add_sub_cancel] using h9

/-- A genuine first G departure is10..18 and emits1..9. Its four
source-phase exit families keep both following reflected carry bounds. -/
theorem middle_nine_depart (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : MiddleNineCut G U i) (hne : G i≠9) : MiddleNineExit B G E U i := by
  have p := same_step_ports B G E U i hC hi0 hi
  have gr := p.middle_back
  rw [hs.back] at gr
  have glo : 10≤G i := by
    have bit := p.middle_next_back_bound
    omega
  have gl : carry G (i+1)=1 := by
    have h := p.middle_low
    rw [hs.low] at h
    have bound := p.middle_bound
    omega
  have gb := middle_previous_back B G E U i hC hi0 hi hs
  have ge := p.middle_balance
  rw [hs.previous, hs.low, hs.back, gl, gb] at ge
  have ge' : E i+9=G i := by omega
  have abit := carry_bounded B U hC.source_admissible.2.2.1 i (by omega)
  have bbit := backCarry_bounded B U i hC.source_admissible.2.2.1
  have ph := phase_exit_scalar _ _ _ _ _ _ abit bbit p.source_next_back_bound
    p.source_bound glo p.source_low p.source_back p.source_balance
  have ghi : G i ≤ 18 := p.middle_bound
  have elo : 1 ≤ E i := by omega
  have ehi : E i ≤ 9 := by omega
  exact ⟨p, glo, ghi, gl, gb, ge', elo, ehi, ph⟩

/-- An arbitrary valid G-nine band transports every one of the six phase
transitions, including both pauses; no bound on the band length is asserted. -/
theorem middle_nine_walk (B G E : Nat → Nat) (U a n : Nat)
    (hC : SameEdges B G E U) (ha : 0<a) (hs : MiddleNineCut G U a)
    (hroom : a+n≤U) (hband : ∀ k, a≤k → k<a+n → G k=9) :
    MiddleNineCut G U (a+n) ∧
      (∀ k, a≤k → k<a+n → E k=0 ∧
        SourcePhaseCell (carry B k) (backCarry B U k) (B k)
          (carry B (k+1)) (backCarry B U (k+1))) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro k hk hk'; omega
  | succ n ih =>
      intro hroom hband
      obtain ⟨hcut, hearly⟩ := ih (by omega) (by
        intro k hk hk'; exact hband k hk (by omega))
      obtain ⟨hnext, hzero, hphase⟩ := middle_nine_continue B G E U (a+n) hC
        (by omega) (by omega) hcut (hband (a+n) (by omega) (by omega))
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hnext
      · intro k hk hk'
        by_cases hlt : k<a+n
        · exact hearly k hk hlt
        · have heq : k=a+n := by omega
          simpa only [heq] using (show E (a+n)=0 ∧
            SourcePhaseCell (carry B (a+n)) (backCarry B U (a+n)) (B (a+n))
              (carry B (a+n+1)) (backCarry B U (a+n+1)) from ⟨hzero, hphase⟩)

private theorem first_middle_not_nine (G : Nat → Nat) (a n : Nat)
    (hstop : G (a+n)≠9) :
    ∃ j, a≤j ∧ j≤a+n ∧ G j≠9 ∧ (∀ k, a≤k → k<j → G k=9) := by
  induction n generalizing a with
  | zero =>
      refine ⟨a, by omega, by omega, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hstop
      · intro k hk hk'; omega
  | succ n ih =>
      by_cases hfirst : G a=9
      · have hlast : G (a+1+n)≠9 := by
          have heq : a+1+n=a+(n+1) := by omega
          simpa only [heq] using hstop
        obtain ⟨j, hj0, hj1, hne, hprior⟩ := ih (a+1) hlast
        refine ⟨j, by omega, by omega, hne, ?_⟩
        intro k hk hk'
        by_cases heq : k=a
        · simpa only [heq] using hfirst
        · exact hprior k (by omega) hk'
      · exact ⟨a, by omega, by omega, hfirst, by intro k hk hk'; omega⟩

def MiddleNineDepartureBeforeHigh (B G E : Nat → Nat) (U : Nat) : Prop :=
  ∃ j k, 2≤j ∧ j<U ∧ 2*j+2≤U ∧
    (∀ r, 2≤r → r<j → G r=9) ∧
    (∀ r, 2≤r → r<j → E r=0 ∧
      SourcePhaseCell (carry B r) (backCarry B U r) (B r)
        (carry B (r+1)) (backCarry B U (r+1))) ∧
    MiddleNineCut G U j ∧ MiddleNineExit B G E U j ∧
    j+1≤k ∧ k<U+1 ∧ 2*k<U+1 ∧ 10≤E k

/-- Reflection supplies a finite endpoint, and the retained earlier-high
word puts the genuine G exit strictly before a later left-half high cell. -/
theorem first_middle_departure_before_high (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 3≤U) (hG0 : G 0=10)
    (hs : MiddleNineCut G U 2) (haE : Admissible (U+1) E)
    (hE0 : E 0=1) (hE1 : E 1=1)
    (hhigh : ∃ i, i<U+1 ∧ 10≤E i) : MiddleNineDepartureBeforeHigh B G E U := by
  have symG := hC.middle_admissible.2.2.2.1 0 (by omega)
  simp only [Nat.sub_zero] at symG
  have last : G (U-1)≠9 := by omega
  have idx : 2+(U-3)=U-1 := by omega
  obtain ⟨j, hj2, hj1, hne, hband⟩ := first_middle_not_nine G 2 (U-3)
    (by simpa only [idx] using last)
  have hju : j<U := by omega
  have ji : 2+(j-2)=j := by omega
  have walk := middle_nine_walk B G E U 2 (j-2) hC (by omega) hs
    (by omega) (by intro r hr hr'; exact hband r hr (by omega))
  rw [ji] at walk
  have hexit := middle_nine_depart B G E U j hC (by omega) hju walk.1 hne
  obtain ⟨i, hi, hh⟩ := hhigh
  have hleft : ∃ k, k<U+1 ∧ 2*k<U+1 ∧ 10≤E k := by
    by_cases hhalf : 2*i<U+1
    · exact ⟨i, hi, hhalf, hh⟩
    · have sym := haE.2.2.2.1 i hi
      have idx : U+1-1-i=U-i := by omega
      rw [idx] at sym
      exact ⟨U-i, by omega, by omega, by omega⟩
  obtain ⟨k, hk, hhalf, hlarge⟩ := hleft
  have hjk : j+1≤k := by
    by_cases hafter : j<k
    · omega
    · have hsmall : E k≤9 := by
        by_cases hk0 : k=0
        · simpa only [hk0, hE0] using (show (1:Nat)≤9 by omega)
        · by_cases hk1 : k=1
          · simpa only [hk1, hE1] using (show (1:Nat)≤9 by omega)
          · by_cases hkj : k=j
            · rw [hkj]; exact hexit.output_upper
            · have hz := (walk.2 k (by omega) (by omega)).1
              omega
      omega
  exact ⟨j, k, hj2, hju, by omega, hband, walk.2, walk.1, hexit,
    hjk, hk, hhalf, hlarge⟩

#print axioms fifteen_one_following
#print axioms sixteen_following
#print axioms middle_nine_continue
#print axioms middle_nine_depart
#print axioms middle_nine_walk
#print axioms first_middle_departure_before_high

end Direct196Nongrowth.KFourPositiveQuartetCore
