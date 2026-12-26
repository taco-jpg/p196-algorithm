import P196.NeutralNineCap.EightBulkFourteenThirteenZeroPredecessors
import P196.NeutralNineCap.EightBulkFourteenThirteenEvenPredecessors
import P196.NeutralNineCap.EightBulkPhaseThreeElevenOneOneObstruction
import P196.NeutralNineCap.EightBulkAlignedZeroNineWindowCarry

/-! The original fourteen-before-fourteen-thirteen branch with its
actual phase1 zero carry forces the predecessor13 and a deeper pair of
zero carries. The same phase3 prefix then has carry one before10,1,1. -/
namespace NeutralNineCap.EightBulkThirteenFourteenZeroOpeningProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def OpeningProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  ∃ W Y N Q7 : List Nat,
    W=window Q 1 1 [3+exitCarry Q 1] [9] [] ∧ exitCarry W 0=0 ∧
    Y=aligned W 0 1 ∧ exitCarry Y 1=0 ∧
    N=window Y 1 0 [9] [9] [] ∧ exitCarry N 0=1 ∧
    word 1++R 1=W++[9,10,9,10,8,3,6,10,10,6,5] ∧
    word 2++R 2=Y++[9,1,0,1,17,6,13,1,1,13,10] ∧
    word 3++R 3=N++[10,1,1,9,14,10,5,2,5,5] ∧
    word 7++R 7=Q7++[14,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=1

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem large_carry (q c : Nat) (hq : 13≤q) (hq18 : q≤18) (hc : c≤1) :
    (q+c)/10=1 := by omega

private theorem zero_five_select (q d : Nat)
    (hq : 13≤q) (hq18 : q≤18)
    (hzero : (5+(q+1)%10+d)/10=0) : q=13 := by
  have hmod : (q+1)%10=q-9 := by omega
  rw [hmod] at hzero
  omega

private theorem zero_nine_select (c : Nat) (hzero : (9+c)/10=0) : c=0 := by
  omega

private theorem thirteen_mod (c : Nat) (hc : c≤1) :
    (13+c)%10=3+c := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem original_nonempty (R P : List Nat)
    (h : word 0++R=P++[14,14,13,6,11,10,5,5,5,1,4]) : P≠[] := by
  intro hp
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  rw [hp] at hh
  change (0:Nat)=14 at hh
  exact (by decide : (0:Nat)≠14) hh

theorem returning_full_fourteen_fourteen_zero_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ OpeningProfile R Q := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPb : bounded P := fun a ha => hW.source_bounded 0 (by decide) a (by
    rw [hroot]
    exact List.mem_append_left _ ha)
  have hPne : P≠[] := original_nonempty (R 0) P hroot
  rcases List.eq_nil_or_concat P with hp|⟨Q,q,hPsplit⟩
  · exact False.elim (hPne hp)
  rw [List.concat_eq_append] at hPsplit
  have hQb : bounded Q := fun a ha => hPb a (by
    rw [hPsplit]
    exact List.mem_append_left [q] ha)
  have hq18 : q≤18 := hPb q (by rw [hPsplit]; simp)
  have hcQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQb
  have hrootq : word 0++R 0=Q++[q,14,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hPsplit,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hlower :=
    EightBulkFourteenThirteenEvenPredecessors.returning_full_fourteen_thirteen_even_predecessor
      k R hk h Q q 7 (by decide) (by decide) hrootq
  have hq13 : 13≤q := by omega
  have hPcarry : exitCarry P 1=1 := by
    have hh := large_carry q (exitCarry Q 1) hq13 hq18 hcQ
    simpa only [hPsplit,exit_append,exitCarry] using hh
  let S1 := window P 1 1 [5] [9] []
  have hS1zero : exitCarry S1 0=0 := by
    simpa only [S1,hPcarry,Nat.reduceAdd,Nat.reduceMod] using hzero
  let W0 := window Q 1 ((q+1)/10) [(q+exitCarry Q 1)%10] [9] []
  have hS1split0 : S1=W0++[5+(q+1)%10] := by
    change window P 1 1 [5] [9] []=W0++[5+(q+1)%10]
    rw [hPsplit,padded_window_append]
  have hqzero : (5+(q+1)%10+exitCarry W0 0)/10=0 := by
    have hh := hS1zero
    rw [hS1split0,exit_append] at hh
    exact hh
  have hq : q=13 := zero_five_select q (exitCarry W0 0) hq13 hq18 hqzero
  subst q
  let W := window Q 1 1 [3+exitCarry Q 1] [9] []
  have hS1split : S1=W++[9] := by
    simpa only [W0,W,thirteen_mod (exitCarry Q 1) hcQ,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hS1split0
  have hcW : exitCarry W 0=0 := by
    have hh := hS1zero
    rw [hS1split,exit_append] at hh
    exact zero_nine_select (exitCarry W 0) hh
  have hrootBase : word 0++R 0=(P++[14])++[14,13,6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨U1,U2,T,_Q5,Q7,_Q8,_P9,h1,_hcU1,hU1,h2,hU2,h3,_hcT,hT,
    _h5,_hcQ5,h7,hcQ7,_h8,_h9,_hcP9,_hinner⟩ :=
    EightBulkFourteenThirteenZeroPredecessors.returning_full_fourteen_thirteen_zero_predecessors
      k R hk h (P++[14]) hrootBase
  have hbasecarry : exitCarry (P++[14]) 1=1 := by
    simp only [exit_append,exitCarry,hPcarry,Nat.reduceAdd,Nat.reduceDiv]
  have hU1split : U1=W++[9,10] := by
    rw [hU1,hbasecarry,padded_window_append]
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hPcarry]
    change S1++[10]=W++[9,10]
    rw [hS1split]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  let Y := aligned W 0 1
  have hU2split : U2=Y++[9,1] := by
    rw [hU2,hU1split,aligned_append]
    simp [Y,NeutralRunInverse.aligned,digits,exitCarry,hcW]
  have hrow1 : word 1++R 1=W++[9,10,9,10,8,3,6,10,10,6,5] := by
    simpa only [hU1split,List.append_assoc,List.cons_append,List.nil_append] using h1
  have hrow2 : word 2++R 2=Y++[9,1,0,1,17,6,13,1,1,13,10] := by
    simpa only [hU2split,List.append_assoc,List.cons_append,List.nil_append] using h2
  have hYb : bounded Y := fun a ha => hW.source_bounded 2 (by decide) a (by
    rw [hrow2]
    exact List.mem_append_left _ ha)
  have hcY : exitCarry Y 1≤1 := exit_bound Y 1 (by decide) hYb
  let N := window Y 1 0 [(9+exitCarry Y 1)%10] [9] []
  have hU2pair : U2=(Y++[9])++[1] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hU2split
  have hTsplit : T=N++[10+exitCarry Y 1,1] := by
    rw [hT,hU2pair,padded_window_append,padded_window_append]
    rcases bit (exitCarry Y 1) hcY with h0|h1
    · simp [N,exit_append,exitCarry,h0,List.append_assoc]
    · simp [N,exit_append,exitCarry,h1,List.append_assoc]
  have hrow3 : word 3++R 3=N++[10+exitCarry Y 1,1,1,9,14,10,5,2,5,5] := by
    simpa only [hTsplit,List.append_assoc,List.cons_append,List.nil_append] using h3
  have h7edge := actual_edge27 k R hk h 7 (by decide)
  have hYzero : exitCarry Y 1=0 := by
    rcases bit (exitCarry Y 1) hcY with h0|h1
    · exact h0
    · have hrow311 : X 3=N++[11,1,1,9,14,10,5,2,5,5] := by
        simpa only [h1,Nat.reduceAdd] using hrow3
      exact False.elim
        (EightBulkPhaseThreeElevenOneOneObstruction.phase3_eleven_one_one_impossible
          X C (fun _ => 9) hW N Q7 (lowInAt 0 7) (lowInAt_le 0 7)
          h7edge.1 hrow311 h7 hcQ7)
  have hNwindow : N=window Y 1 0 [9] [9] [] := by
    simp only [N,hYzero,Nat.add_zero,Nat.reduceMod]
  have hNb : bounded N := fun a ha => hW.source_bounded 3 (by decide) a (by
    rw [hrow3]
    exact List.mem_append_left _ ha)
  have hNcarry : exitCarry N 0=1 :=
    EightBulkAlignedZeroNineWindowCarry.aligned_zero_nine_window_exit_one
      W Y N 9 hcW rfl hYzero hNwindow hNb
  refine ⟨Q,hPsplit,W,Y,N,Q7,rfl,hcW,rfl,hYzero,hNwindow,hNcarry,
    hrow1,hrow2,?_,h7,hcQ7⟩
  simpa only [hYzero,Nat.add_zero] using hrow3

theorem returning_cap_fourteen_fourteen_zero_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ OpeningProfile R Q := by
  have hfull : word 0++R 0=(word 0++P)++[14,14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fourteen_fourteen_zero_profile k R hk h (word 0++P) hfull hzero

#print axioms returning_full_fourteen_fourteen_zero_profile
#print axioms returning_cap_fourteen_fourteen_zero_profile
end NeutralNineCap.EightBulkThirteenFourteenZeroOpeningProfile
