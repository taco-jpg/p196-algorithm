import P196.W20ScalarT240.Terminal49LowSixLater53Actual
import P196.W20ScalarT240.Terminal57TwoClosedActual

namespace W20ScalarT240.Terminal49LowSixClosed
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The two exact new57 ranges exhaust the original low49 pair. -/
theorem caps_phase49_low_pair_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+49) []).take 2=[10,6]) : False := by
  have h := Terminal49LowSixLater53.caps_phase49_low_pair_later57
    width rows hc base hb hpair
  rcases h with ⟨_third53,pair57,range57⟩ | ⟨_third53,_fourth53,pair57,range57⟩
  · exact Terminal57TwoNineRange.caps_phase57_nine_new_range_excluded
      width rows hc base hb pair57 range57
  · exact Terminal57TwoClosed.caps_phase57_two_new_range_excluded
      width rows hc base hb pair57 range57

/-- Retain the complete accepted49/53 history with the actual51 cut2 fixed to one. -/
theorem caps_phase49_high51_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u : Fin 2, ∃ x y : Fin 19, ∃ a b c d : Fin 2,
      Terminal49HistoryJoin.JoinedProfile rows base u 1 x y a b c d := by
  obtain ⟨u,v,x,y,a,b,c,d,p⟩ :=
    Terminal49HistoryJoin.caps_phase49_joined_profile width rows hc base hb
  have v1 : v.val=1 := by
    rcases p.joined with ⟨hu,hv,_hx⟩ | ⟨_hu,hv,_hx⟩ | ⟨_hu,hv,_hx⟩
    · have pair : (rows.getD (base+49) []).take 2=[10,6] := by
        have short := congrArg (List.take 2) p.prior.q49
        simpa [List.take_take,hu,hv] using short
      exact False.elim (caps_phase49_low_pair_excluded width rows hc base hb pair)
    · exact hv
    · exact hv
  have ev : v=(1 : Fin 2) := Fin.ext v1
  exact ⟨u,x,y,a,b,c,d,by simpa only [ev] using p⟩

theorem caps_phase49_fixed_later_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2=1 ∧
    (rows.getD (base+51) []).take 2=[6,8] ∧
    (rows.getD (base+52) []).take 2=[13,17] := by
  obtain ⟨u,x,y,a,b,c,d,p⟩ := caps_phase49_high51_profile width rows hc base hb
  exact ⟨p.prior.vcut.symm,p.prior.pair51,p.prior.pair52⟩

theorem caps_phase49_remaining_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ((rows.getD (base+49) []).take 2=[10,8] ∧
      highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=0) ∨
    ((rows.getD (base+49) []).take 3=[10,3,9] ∧
      highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=1) := by
  obtain ⟨u,x,y,a,b,c,d,p⟩ := caps_phase49_high51_profile width rows hc base hb
  rcases p.joined with ⟨_hu,hv,_hx⟩ | ⟨hu,_hv,_hx⟩ | ⟨hu,_hv,hx⟩
  · have impossible : (1 : Nat)=0 := hv
    omega
  · apply Or.inl
    constructor
    · have short := congrArg (List.take 2) p.prior.q49
      simpa [List.take_take,hu] using short
    · exact p.prior.ucut.symm.trans hu
  · apply Or.inr
    constructor
    · have short := congrArg (List.take 3) p.prior.q49
      simpa [List.take_take,hu,hx] using short
    · exact p.prior.ucut.symm.trans hu

#print axioms caps_phase49_low_pair_excluded
#print axioms caps_phase49_high51_profile
#print axioms caps_phase49_fixed_later_pairs
#print axioms caps_phase49_remaining_pairs
end W20ScalarT240.Terminal49LowSixClosed
