import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixOriginalElevenSevenRows

/-! The retained original44 source has actual third coefficient9 with reverse
outlet0. Its complete target prefix8,9,5 fixes the residual inlet1/padding9.
That same residual excludes the phase45 predecessor13,2. The original
backward carrier and the forward nine-row relation remain retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyOneFortyFiveComplete
open PhaseFortyEightFiftyOriginalElevenPositiveCoupling
open PhaseFortyEightFiftyOriginalElevenNineRows
open PhaseFortySixOriginalElevenPositivePredecessor
open PhaseFortySixOriginalElevenSevenRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyFourOriginalElevenSixRows

abbrev PositiveC11Earlier46SixRow (v b u beta : Nat) : Prop :=
  (v=10 ∧ b=13 ∧ u=6 ∧ beta=0) ∨
  (v=15 ∧ b=13 ∧ u=8 ∧ beta=1) ∨
  (v=12 ∧ b=13 ∧ u=7 ∧ beta=0) ∨
  (v=10 ∧ b=17 ∧ u=11 ∧ beta=1) ∨
  (v=12 ∧ b=17 ∧ u=12 ∧ beta=1) ∨
  (v=12 ∧ b=17 ∧ u=17 ∧ beta=0)

private theorem phase44_nine_zero_complete_cut
    (D P : List Nat) (hD : bounded D)
    (hNine : D.tail.tail.headD 0=9)
    (hZero : exitCarry D.tail.tail.reverse 0=0)
    (hMap : paddedScan D 1 0 (4+exitCarry D.reverse 0) 8=
      (8::9::5::P)++[16]) :
    bounded (D.drop 3) ∧ exitCarry (D.drop 3).reverse 0=0 ∧
      paddedScan (D.drop 3) 1 0 9 8=P++[16] := by
  cases D with
  | nil =>
    have hh : (0:Nat)=9 := by
      simpa only [List.tail_nil,List.headD_nil] using hNine
    omega
  | cons x D1 =>
    cases D1 with
    | nil =>
      have hh : (0:Nat)=9 := by
        simpa only [List.tail_cons,List.tail_nil,List.headD_nil] using hNine
      omega
    | cons y D2 =>
      cases D2 with
      | nil =>
        have hh : (0:Nat)=9 := by
          simpa only [List.tail_cons,List.headD_nil] using hNine
        omega
      | cons z G =>
        have hz : z=9 := by
          simpa only [List.tail_cons,List.headD_cons] using hNine
        subst z
        change bounded G ∧ exitCarry G.reverse 0=0 ∧
          paddedScan G 1 0 9 8=P++[16]
        have hx : x≤18 := hD x List.mem_cons_self
        have hy : y≤18 := hD y (List.mem_cons_of_mem x List.mem_cons_self)
        have hG : bounded G := by
          intro w hw
          exact hD w (List.mem_cons_of_mem x (List.mem_cons_of_mem y (List.mem_cons_of_mem 9 hw)))
        have hq : exitCarry G.reverse 0≤1 :=
          exit_bound G.reverse 0 (by decide)
            (fun w hw => hG w (List.mem_reverse.mp hw))
        have hPort : (9+exitCarry G.reverse 0)/10=0 := by
          simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry]
            using hZero
        have hGzero : exitCarry G.reverse 0=0 := by omega
        let i := (y+(x+1)/10)/10
        have hiBound : i≤1 := by
          have hxDiv : (x+1)/10≤1 := by omega
          dsimp only [i]
          omega
        have hThird : (9+i)%10+y%10=5 := by
          have hh := congrArg (fun Z : List Nat => Z.tail.tail.headD 0) hMap
          simpa only [padded_scan_cons,List.tail_cons,List.headD_cons,
            List.cons_append,List.reverse_cons,exit_append,exitCarry,hGzero,
            Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,i] using hh
        have hi : i=1 := by
          have hic : i=0 ∨ i=1 := by omega
          rcases hic with hi0|hi1
          · have hh : 9+y%10=5 := by
              simpa only [hi0,Nat.reduceAdd,Nat.reduceMod] using hThird
            omega
          · exact hi1
        have hInlet : (y+(x+1)/10)/10=1 := hi
        have hTail : paddedScan G 1 0 9 8=P++[16] := by
          have hh := congrArg (fun Z : List Nat => Z.tail.tail.tail) hMap
          simpa only [padded_scan_cons,List.tail_cons,List.cons_append,
            List.reverse_cons,exit_append,exitCarry,hGzero,hInlet,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
        exact ⟨hG,hGzero,hTail⟩

private theorem phase44_thirteen_two_impossible
    (G T : List Nat) (hG : bounded G)
    (hReverse : exitCarry G.reverse 0=0)
    (hMap : paddedScan G 1 0 9 8=(13::2::T)++[16]) : False := by
  cases G with
  | nil =>
    have hh : (18:Nat)=13 := by
      have he := congrArg (fun Z : List Nat => Z.headD 0) hMap
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        List.cons_append,Nat.reduceAdd] using he
    omega
  | cons g A =>
    have hA : bounded A := fun x hx => hG x (List.mem_cons_of_mem g hx)
    let r := exitCarry A.reverse 0
    have hr : r≤1 :=
      exit_bound A.reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hPort : (g+r)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hReverse
    have hg9 : g≤9 := by omega
    have hHead : (g+1)%10+9=13 := by
      have hh := congrArg (fun Z : List Nat => Z.headD 0) hMap
      simpa only [padded_scan_cons,List.headD_cons,List.cons_append] using hh
    have hgLt : g+1<10 := by
      by_cases hNine : g=9
      · have hh : (9:Nat)=13 := by
          simpa only [hNine,Nat.reduceAdd,Nat.reduceMod] using hHead
        omega
      · omega
    have hGmod : (g+1)%10=g+1 := Nat.mod_eq_of_lt hgLt
    have hg : g=3 := by
      rw [hGmod] at hHead
      omega
    have hMod : (3+exitCarry A.reverse 0)%10=3+exitCarry A.reverse 0 :=
      Nat.mod_eq_of_lt (by change 3+r<10; omega)
    have hTail : paddedScan A 0 0 (3+exitCarry A.reverse 0) 8=(2::T)++[16] := by
      have hh := congrArg List.tail hMap
      simpa only [hg,padded_scan_cons,List.tail_cons,List.cons_append,
        Nat.reduceAdd,Nat.reduceDiv,hMod,r] using hh
    cases A with
    | nil =>
      have hh : (11:Nat)=2 := by
        have he := congrArg (fun Z : List Nat => Z.headD 0) hTail
        simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
          List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
          List.cons_append,Nat.reduceAdd] using he
      omega
    | cons t U =>
      have hh : (t+0)%10+(3+exitCarry (t::U).reverse 0)=2 := by
        have he := congrArg (fun Z : List Nat => Z.headD 0) hTail
        simpa only [padded_scan_cons,List.headD_cons,List.cons_append] using he
      omega

theorem original_c11_phase45_thirteen_two_impossible
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V P : List Nat) (b u : Nat) (T : List Nat)
    (h : SeventeenElevenPositivePhase46Data Q C D E F K R A B X S W v a V P b u T)
    (hb : b=13) (hu : u=2) : False := by
  obtain ⟨_,U44,h42b,h43b,h44b,h45b,h41f,h42word,h42map,
    h43f,h43r,h44word,h44map,h45even,h45U,hU44,hU44ne,hU44r,h45r,h46U⟩ :=
      h.history44
  have hFull44 : paddedScan (Q 44) 1 0
      (4+exitCarry (Q 44).reverse 0) 8=(8::9::5::P)++[16] := by
    have hh : paddedScan (Q 44) 1 0
        (4+exitCarry (Q 44).reverse 0) 8=Q 45++[16] := h44map
    simpa only [h.word45] using hh
  have hCut := phase44_nine_zero_complete_cut (Q 44) P h44b
    h.earlier.opening.2.2.1 h.earlier.opening.2.2.2.1 hFull44
  have hMap : paddedScan ((Q 44).drop 3) 1 0 9 8=(13::2::T)++[16] := by
    simpa only [h.predecessor45,hb,hu] using hCut.2.2
  exact phase44_thirteen_two_impossible ((Q 44).drop 3) T
    hCut.1 hCut.2.1 hMap

theorem original_c11_positive_phase46_six_predecessor
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V : List Nat)
    (h : SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V) :
    ∃ (P : List Nat) (b u : Nat) (T : List Nat),
      SeventeenElevenPositivePhase46Data Q C D E F K R A B X S W v a V P b u T ∧
      PositiveC11Earlier46SixRow v b u (exitCarry T.reverse 1) ∧
      PositiveElevenNineRow (S.headD 0) v a (exitCarry V.reverse 1)
        (S.tail.headD 0) (exitCarry S.tail.tail.reverse 0) (X.tail.headD 0) := by
  obtain ⟨P,b,u,T,hFull,hSeven,hNine⟩ :=
    original_c11_positive_phase46_seven_predecessor Q C D E F K R A B X S W v a V h
  have hNo : ¬(b=13 ∧ u=2) := by
    rintro ⟨hb,hu⟩
    exact original_c11_phase45_thirteen_two_impossible
      Q C D E F K R A B X S W v a V P b u T hFull hb hu
  have hSix : PositiveC11Earlier46SixRow v b u (exitCarry T.reverse 1) := by
    unfold PositiveC11Earlier46SevenRow at hSeven
    unfold PositiveC11Earlier46SixRow
    omega
  exact ⟨P,b,u,T,hFull,hSix,hNine⟩

#print axioms original_c11_phase45_thirteen_two_impossible
#print axioms original_c11_positive_phase46_six_predecessor

end PhaseFortyFourOriginalElevenSixRows
end UniformCapLeftTailDynamics
