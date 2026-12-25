import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenEarlierEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPhaseFivePredecessor

/-! The same actual phase-two and phase-three full words eliminate the
high phase-three fourth inlet in the root-sixth-eighteen branch. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal RootEightPhaseFiveArithmetic
open ClosingSixEighteenEarlier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem phase5_predecessor_lower (b v k : Nat)
    (h : PhaseFiveSixteenPredecessor b v k) : 9≤v := by
  dsimp only [PhaseFiveSixteenPredecessor] at h
  omega

private theorem earlier_high_rejected (n a m e v : Nat)
    (hn : n≤11) (ha : a≤1) (he : e≤1)
    (hin : (n+a)/10=1) (hm : m=(n+a)%10+n%10)
    (hv : v=(14+(m+e)/10)%10+(m+1)%10)
    (hl : 9≤v) : False := by
  have hn9 : 9≤n := by omega
  by_cases h9 : n=9
  · subst n
    have ha1 : a=1 := by omega
    subst a
    have hm9 : m=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hm
    subst m
    have hq : (9+e)/10≤1 := by omega
    have hr : (14+(9+e)/10)%10=4+(9+e)/10 := by omega
    rw [hr] at hv
    change v=4+(9+e)/10+0 at hv
    omega
  · have hn10 : 10≤n := by omega
    have hr1 : (n+a)%10=n+a-10 := by omega
    have hr2 : n%10=n-10 := by omega
    have hm3 : m≤3 := by
      rw [hr1,hr2] at hm
      omega
    have hq : (m+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hr] at hv
    change v=4+(m+1) at hv
    omega

theorem returning_left_root_eight_fifth_six_eighteen_phase3_inlet_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[18,6,0,8,6,2]) :
    fourthInlet Q 3=0 := by
  obtain ⟨hb1,_,_,hn2,_,hv3,hv4,hw4,hb3,_,_,_⟩ :=
    returning_left_root_eight_fifth_six_eighteen_opening Q h P0 hroot
  change fourthInlet Q 3≤1 at hb3
  change tail3 (Q 4)=13+fourthInlet Q 3 at hv4
  have hroot8 : Q 0=(P0++[18,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hw : 6≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hwidth : ∀ t, t<228 → 6≤(Q t).length := by
    intro t ht
    rw [returning_left_constant_width 0 Q h t ht]
    exact hw
  obtain ⟨_,hw2,hz2,hx2,hz3,hx3,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h (P0++[18,6,0]) hroot8
  have hsix : tail4 (Q 0)=6 := by
    rw [hroot]
    simp [tail4,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have d := returning_left_root_eight_opening_fourth_data
    Q h (P0++[18,6,0]) hroot8
  have hv2 := d.second_fourth
  rw [hsix,hb1] at hv2
  change tail3 (Q 2)=13 at hv2
  have hk2 := d.second_inlet_bound
  have hw3 := d.third_third
  rw [hv2] at hw3
  change tail2 (Q 3)=7+
    (13+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10+4 at hw3
  have hq2 : (13+exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)/10=1 := by
    omega
  rw [hq2] at hw3
  change tail2 (Q 3)=12 at hw3
  have hnP2 : prefix5 (Q 2)≠[] := by
    intro he
    have hl := congrArg List.length he
    have hQ2 := hwidth 2 (by decide)
    simp only [prefix5,prefix4,prefix3,List.length_dropLast,List.length_nil] at hl
    omega
  let A := (prefix5 (Q 2)).dropLast
  let s := (prefix5 (Q 2)).getLastD 0
  have hsp : prefix5 (Q 2)=A++[s] := opening_split_last _ hnP2
  have hs2 := split_five (Q 2) (by have := hwidth 2 (by decide); omega)
  rw [hn2,hv2,hw2,hz2,hx2,hsp] at hs2
  have hrow2 : Q 2=A++[s,11,13,17,8,17] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs2
  have hs3 := split_five (Q 3) (by have := hwidth 3 (by decide); omega)
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  rw [hrow2,hs3] at h2
  have hn3 : tail4 (Q 3)≤11 :=
    phase2_eleven_fifth_bound A (prefix5 (Q 3)) s
      (tail4 (Q 3)) (tail3 (Q 3)) (tail2 (Q 3))
      (tail1 (Q 3)) (tail0 (Q 3))
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
  have hrow3 : Q 3=prefix5 (Q 3)++[tail4 (Q 3),6,12,16,16] := by
    simpa only [hv3,hw3,hz3,hx3] using hs3
  have hs4 := split_five (Q 4) (by have := hwidth 4 (by decide); omega)
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  rw [hrow3,hs4] at h3
  have hn4 := phase3_six_fifth_output (prefix5 (Q 3)) (prefix5 (Q 4))
    (tail4 (Q 3)) (tail4 (Q 4)) (tail3 (Q 4)) (tail2 (Q 4))
    (tail1 (Q 4)) (tail0 (Q 4))
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)

  have hf3 := returning_four_tail 0 Q h (by omega) 3 (by decide)
  have ha3 := hf3.2.1
  change exitCarry (prefix5 (Q 3)) 1≤1 at ha3
  have hp3 := prefix4_exit (Q 3)
    (by have := hwidth 3 (by decide); omega) 1
  change fourthInlet Q 3=(tail4 (Q 3)+exitCarry (prefix5 (Q 3)) 1)/10 at hp3
  have hlower := phase5_predecessor_lower _ _ _
    (returning_left_root_eight_fifth_six_eighteen_phase5_predecessor Q h P0 hroot)
  by_cases hb0 : fourthInlet Q 3=0
  · exact hb0
  · have hbhigh : fourthInlet Q 3=1 := by omega
    have hv4exact : tail3 (Q 4)=14 := by omega
    have hin3 : (tail4 (Q 3)+exitCarry (prefix5 (Q 3)) 1)/10=1 := by omega
    have h4 := returning_four_tail 0 Q h (by omega) 4 (by decide)
    change FourTailStep true false 14 (tail4 (Q 4)) (tail3 (Q 4))
      (tail2 (Q 4)) (tail1 (Q 4)) (tail0 (Q 4))
      (exitCarry (prefix5 (Q 4)) (tableFrame 4).lowIn)
      (tail3 (Q 5)) (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5)) at h4
    rw [hv4exact,hw4,hz4,hx4] at h4
    dsimp only [FourTailStep] at h4
    obtain ⟨_,ha4,_,_,hv5⟩ := h4
    change tail3 (Q 5)=
      (14+(tail4 (Q 4)+exitCarry (prefix5 (Q 4)) (tableFrame 4).lowIn)/10)%10+
      (tail4 (Q 4)+1)%10 at hv5
    exact False.elim (earlier_high_rejected (tail4 (Q 3))
      (exitCarry (prefix5 (Q 3)) 1) (tail4 (Q 4))
      (exitCarry (prefix5 (Q 4)) (tableFrame 4).lowIn) (tail3 (Q 5))
      hn3 ha3 ha4 hin3 hn4 hv5 hlower)

theorem checked_left_root_eight_fifth_six_eighteen_phase3_inlet_zero
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[18,6,0,8,6,2]) :
    fourthInlet (rowFn rows) 3=0 :=
  returning_left_root_eight_fifth_six_eighteen_phase3_inlet_zero (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_phase3_inlet_zero
#print axioms checked_left_root_eight_fifth_six_eighteen_phase3_inlet_zero
end UniformCapLeftTailDynamics
