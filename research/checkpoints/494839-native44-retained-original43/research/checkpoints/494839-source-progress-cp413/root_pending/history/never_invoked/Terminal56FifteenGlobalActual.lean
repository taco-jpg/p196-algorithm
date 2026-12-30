import P196.W20ScalarT240.Terminal56SixClosedActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual
import P196.W20ScalarT240.Terminal57FiveReturnGlobalActual
import P196.W20ScalarT240.Terminal57SixtyFiveRefined

namespace W20ScalarT240.Terminal56FifteenGlobal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SelectedSource53 (rows : List (List Nat)) (base : Nat) : Prop :=
  (∃ i : Fin 5, ∃ a b c d : Fin 2,
    Terminal53RemainingReturn.ActualProfile rows base i a b c d ∧
      (i.val=0 ∨ i.val=3)) ∨
  (∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal53SevenReturn.ActualProfile rows base w a b c d)

def Future57 (rows : List (List Nat)) (base : Nat) : Prop :=
  ((rows.getD (base+57) []).getD 2 0=5 ∧
    Terminal57FiveReturnGlobal.ActualProfile rows base) ∨
  ((rows.getD (base+57) []).take 3=[8,9,7] ∧
    Terminal57SixtyFiveRefined.Actual57Profile rows base 9)

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal53RemainingReturn.GlobalProfile rows base
  source53 : SelectedSource53 rows base
  q53 : (rows.getD (base+53) []).take 3=[12,10,2] ∨
    (rows.getD (base+53) []).take 3=[12,10,7] ∨
    (rows.getD (base+53) []).take 3=[12,14,12]
  q56 : (rows.getD (base+56) []).take 3=[14,12,15]
  incoming : ∃ z : Fin 10, ∃ x w : Fin 19, ∃ c d : Fin 2,
    Terminal56FifteenProfile.IncomingProfile rows base z x w c d
  future57 : Future57 rows base

theorem caps_fifteen_global_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ActualProfile rows base := by
  have prior := Terminal53RemainingReturn.caps_phase53_all_return_profile
    width rows hc base hb
  have q56 := Terminal56SixClosed.caps_phase56_fifteen_prefix width rows hc base hb
  have selected : SelectedSource53 rows base := by
    rcases prior.source with
      ⟨i,a,b,c,d,p⟩ | ⟨b,d,p⟩ | ⟨w,a,b,c,d,p⟩ | ⟨w,a,b,c,d,p⟩
    · rcases p.scalar with high | low
      · exact Or.inl ⟨i,a,b,c,d,p,high.1⟩
      · exact False.elim (Terminal56SixClosed.caps_phase56_six_excluded
          width rows hc base hb (p.q56.trans low.2.2.2))
    · exact False.elim (Terminal56SixClosed.caps_phase56_six_excluded
        width rows hc base hb p.q56)
    · exact Or.inr ⟨w,a,b,c,d,p⟩
    · have six : (rows.getD (base+56) []).take 3=[14,12,6] := by
        simpa only [List.take_take] using congrArg (List.take 3) p.fixed56
      exact False.elim
        (Terminal56SixClosed.caps_phase56_six_excluded width rows hc base hb six)
  have q53 :
      (rows.getD (base+53) []).take 3=[12,10,2] ∨
      (rows.getD (base+53) []).take 3=[12,10,7] ∨
      (rows.getD (base+53) []).take 3=[12,14,12] := by
    rcases selected with ⟨i,a,b,c,d,p,indices⟩ | ⟨w,a,b,c,d,p⟩
    · rcases indices with zero | three
      · have index : i=(0 : Fin 5) := Fin.ext zero
        exact Or.inl (by
          simpa only [index,Terminal53RemainingReturn.row53,
            Terminal53RemainingReturn.sourcePair] using p.q53)
      · have index : i=(3 : Fin 5) := Fin.ext three
        exact Or.inr (Or.inr (by
          simpa only [index,Terminal53RemainingReturn.row53,
            Terminal53RemainingReturn.sourcePair] using p.q53))
    · have entry : (rows.getD (base+53) []).take 3=[12,10,7] := by
        simpa only [List.take_take] using congrArg (List.take 3) p.q53
      exact Or.inr (Or.inl entry)
  have incoming := Terminal56FifteenProfile.caps_phase56_fifteen_incoming_profile
    width rows hc base hb q56
  have future : Future57 rows base := by
    rcases Terminal56SixOrFifteen.caps_phase57_five_or_seven
      width rows hc base hb with five | seven
    · exact Or.inl ⟨five,Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
        width rows hc base hb five⟩
    · obtain ⟨u,A,B,C,D,later⟩ := prior.later57
      have entry : (rows.getD (base+57) []).take 3=[8,9,7] :=
        later.prefix57.trans
          (congrArg (fun v : Nat => [8,9,v]) (later.third57_eq.trans seven))
      have refined := Terminal57SixtyFiveRefined.caps_phase57_refined_profile
        width rows hc base hb 9 (Or.inr rfl) entry
      exact Or.inr ⟨entry,refined⟩
  exact ⟨prior,selected,q53,q56,incoming,future⟩

theorem caps_phase53_three_prefixes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+53) []).take 3=[12,10,2] ∨
      (rows.getD (base+53) []).take 3=[12,10,7] ∨
      (rows.getD (base+53) []).take 3=[12,14,12] :=
  (caps_fifteen_global_profile width rows hc base hb).q53

#print axioms caps_fifteen_global_profile
#print axioms caps_phase53_three_prefixes
end W20ScalarT240.Terminal56FifteenGlobal
