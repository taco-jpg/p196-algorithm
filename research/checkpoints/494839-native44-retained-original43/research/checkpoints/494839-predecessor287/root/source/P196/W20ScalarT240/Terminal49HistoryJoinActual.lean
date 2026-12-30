import P196.W20ScalarT240.Terminal49HistoryJoinAlgebra
import P196.W20ScalarT240.Terminal49FourthFutureActual
import P196.W20ScalarT240.Terminal53Caps
import P196.W20ScalarT240.Terminal53CarryDomain

namespace W20ScalarT240.Terminal49HistoryJoin
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem shorten_four (q : List Nat) (a b c d : Nat)
    (h : q.take 4=[a,b,c,d]) : q.take 3=[a,b,c] := by
  have small := congrArg (fun p : List Nat => p.take 3) h
  simpa only [List.take_take] using small

structure JoinedProfile (rows : List (List Nat)) (base : Nat)
    (u v : Fin 2) (x y : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal49FourthFuture.ActualProfile rows base u v x y a b c d
  history : PrefixWindow45.Terminal53.TerminalOffsetProfile rows base
  joined : JoinedThird u.val v.val x.val
  pair53 : ((rows.getD (base+53) []).getD 1 0,
    (rows.getD (base+53) []).getD 2 0)∈Terminal53CarryDomain.pairDomain

theorem caps_phase49_joined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u v : Fin 2, ∃ x y : Fin 19, ∃ a b c d : Fin 2,
      JoinedProfile rows base u v x y a b c d := by
  obtain ⟨u,v,x,y,a,b,c,d,p⟩ :=
    Terminal49FourthFuture.caps_phase49_fourth_profile width rows hc base hb
  have history := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc base hb
  have member := history 49 (by decide) (by decide)
  change (rows.getD (base+49) []).take 3∈
    PrefixWindow45.Terminal53.terminalDomain 49 at member
  have q49 : (rows.getD (base+49) []).take 3=[10,6+2*v.val-5*u.val,x.val] :=
    shorten_four _ _ _ _ _ p.q49
  rw [q49] at member
  have excluded : [10,6+2*v.val-5*u.val,x.val]≠[10,6,4] := by
    intro h
    exact Terminal49Four.caps_phase49_four_excluded
      width rows hc base hb (q49.trans h)
  have joined := table_join u v x.val member excluded
  have pair53 := Terminal53CarryDomain.caps_phase53_pair_domain
    width rows hc base hb
  exact ⟨u,v,x,y,a,b,c,d,⟨p,history,joined,pair53⟩⟩

theorem caps_phase49_third_range
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+49) []).getD 2 0∈[5,6,7,8,9] := by
  obtain ⟨u,v,x,y,a,b,c,d,p⟩ :=
    caps_phase49_joined_profile width rows hc base hb
  have h := joined_third_range u.val v.val x.val p.joined
  simpa only [p.prior.xval] using h

theorem caps_phase49_high_cut_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hcut : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=1) :
    (rows.getD (base+49) []).take 3=[10,3,9] := by
  obtain ⟨u,v,x,y,a,b,c,d,p⟩ :=
    caps_phase49_joined_profile width rows hc base hb
  have hu : u.val=1 := p.prior.ucut.trans hcut
  obtain ⟨hv,hx⟩ := joined_one_nine u.val v.val x.val p.joined hu
  have q49 := shorten_four _ _ _ _ _ p.prior.q49
  simpa only [hu,hv,hx] using q49

#print axioms caps_phase49_joined_profile
#print axioms caps_phase49_third_range
#print axioms caps_phase49_high_cut_nine
end W20ScalarT240.Terminal49HistoryJoin
