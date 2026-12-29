import P196.W20ScalarT240.Terminal13TwelveSixJoinedActual
import P196.W20ScalarT240.Terminal45TripleFutureActual
import P196.W20ScalarT240.Terminal49LowSixClosed
import P196.W20ScalarT240.PrefixWindowNoWidth

namespace W20ScalarT240.Terminal33HighFortyNineReused
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Port (x a p c : Nat) : Prop :=
  (x=2 ∧ a=0 ∧ p=1 ∧ c=0) ∨
  (x=3 ∧ a=0 ∧ p=0 ∧ c=1) ∨
  (x=4 ∧ a=0 ∧ p=1 ∧ c=1) ∨
  (x=6 ∧ a=1 ∧ p=1 ∧ c=0) ∨
  (x=7 ∧ a=1 ∧ p=0 ∧ c=1)

private theorem row47_no_nine (q : List Nat)
    (member : q.take 4∈PrefixWindow45.domain47) :
    q.take 3≠[13,5,9] := by
  have mapped : (q.take 4).take 3∈PrefixWindow45.domain47.map (List.take 3) :=
    List.mem_map.mpr ⟨q.take 4,member,rfl⟩
  have reduced : q.take 3∈PrefixWindow45.domain47.map (List.take 3) := by
    simpa only [List.take_take] using mapped
  intro bad
  rw [bad] at reduced
  exact (by decide +kernel :
    ¬ [13,5,9]∈PrefixWindow45.domain47.map (List.take 3)) reduced

private theorem select_tail (x a b c p : Nat) (q47 q48 q49 : List Nat)
    (allowed : x∈[2,3,4,6,7]) (no9 : q47≠[13,5,9])
    (tail : Terminal45TripleFuture.TailProfile 1 1 x a b c p 1 q47 q48 q49) :
    Port x a p c := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  simp only [Port]
  rcases tail with h | h | h | h | h | h | h | h | h
  · have bad := h.1
    omega
  · have bad := h.1
    omega
  · have bad := h.1
    omega
  · have bad := h.1
    omega
  · have bad := h.2.2.2.1
    omega
  · obtain ⟨_,hp,hc,_,choice,_,_,_⟩ := h
    rcases choice with ⟨hx,ha⟩ | ⟨hx,ha⟩ <;> omega
  · obtain ⟨_,_,_,_,_,q47,_,_⟩ := h
    exact False.elim (no9 q47)
  · obtain ⟨_,hp,hc,_,choice,_,_,_⟩ := h
    rcases choice with ⟨hx,ha⟩ | ⟨hx,ha⟩ <;> omega
  · obtain ⟨_,hp,hc,_,choice,_,_,_⟩ := h
    rcases choice with ⟨hx,ha⟩ | ⟨hx,ha⟩ <;> omega

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal33HighFortyFiveReused.ActualProfile rows base
  middle : ∃ j r : Fin 2, ∃ x : Fin 19, ∃ a b c d p h : Fin 2,
    Terminal45TripleFuture.ActualProfile rows base j r x a b c d p h
  late : ∃ u : Fin 2, ∃ x y : Fin 19, ∃ a b c d : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base u 1 x y a b c d
  windows : PrefixWindow45.OffsetProfile rows base
  selected : Port
    ((rows.getD (base+45) []).getD 2 0)
    (highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 3)
    (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2)
    (highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 3)
  cut51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2=1
  q51 : (rows.getD (base+51) []).take 2=[6,8]
  q52 : (rows.getD (base+52) []).take 2=[13,17]
  third49 : (rows.getD (base+49) []).getD 2 0∈[5,6,7,8,9]
  alternatives49 :
    ((rows.getD (base+49) []).take 2=[10,8] ∧
      highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=0) ∨
    ((rows.getD (base+49) []).take 3=[10,3,9] ∧
      highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=1)

theorem caps_phase33_high_forty_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ActualProfile rows base := by
  have prior := Terminal33HighFortyFiveReused.caps_phase33_high_forty_five_profile
    width rows hc base hb entry
  obtain ⟨j,r,x,a,b,c,d,p,h,middle⟩ :=
    Terminal45TripleFuture.caps_phase45_triple_profile width rows hc base hb
  have j1 : j.val=1 := middle.jcut.trans prior.cut43_two
  have r1 : r.val=1 := middle.rcut.trans prior.cut47_two
  have later := Terminal49LowSixClosed.caps_phase49_fixed_later_pairs width rows hc base hb
  have h1 : h.val=1 := middle.hcut.trans later.1
  have windows := PrefixWindow45.caps_offset_profile width rows
    (caps_width_four width rows hc) hc base hb
  have no9 := row47_no_nine _ windows.phase47
  have allowed : x.val∈[2,3,4,6,7] := by
    simpa only [middle.xval] using prior.third45
  have tail : Terminal45TripleFuture.TailProfile 1 1 x.val a.val b.val c.val p.val 1
      ((rows.getD (base+47) []).take 3) ((rows.getD (base+48) []).take 3)
      ((rows.getD (base+49) []).take 2) := by
    simpa only [j1,r1,h1] using middle.reduced.2.2
  have selected := select_tail _ _ _ _ _ _ _ _ allowed no9 tail
  exact {
    prior := prior
    middle := ⟨j,r,x,a,b,c,d,p,h,middle⟩
    late := Terminal49LowSixClosed.caps_phase49_high51_profile width rows hc base hb
    windows := windows
    selected := by
      simpa only [middle.xval,middle.acut,middle.pcut,middle.ccut] using selected
    cut51 := later.1
    q51 := later.2.1
    q52 := later.2.2
    third49 := Terminal49HistoryJoin.caps_phase49_third_range width rows hc base hb
    alternatives49 := Terminal49LowSixClosed.caps_phase49_remaining_pairs width rows hc base hb }

theorem caps_phase33_six_requires_high45
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11])
    (six : (rows.getD (base+45) []).getD 2 0=6) :
    highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 3=1 := by
  have p := (caps_phase33_high_forty_nine_profile width rows hc base hb entry).selected
  simp only [Port] at p
  rcases p with h | h | h | h | h <;>
    rcases h with ⟨hx,ha,hp,hc⟩ <;> omega

theorem caps_original_forty_nine_joined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ Terminal13TwelveSixJoined.ActualProfile rows base k11 ∧
      ActualProfile rows base := by
  obtain ⟨hw,prior⟩ := Terminal13TwelveSixJoined.caps_original_joined_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  exact ⟨hw,prior,caps_phase33_high_forty_nine_profile width rows hc base hb prior.q33⟩

#print axioms caps_phase33_high_forty_nine_profile
#print axioms caps_phase33_six_requires_high45
#print axioms caps_original_forty_nine_joined
end W20ScalarT240.Terminal33HighFortyNineReused
