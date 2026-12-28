import P196.W20ScalarT240.Terminal49ZeroNineAlgebra
import P196.W20ScalarT240.Terminal49FiveTwoActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal49ZeroNine
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤57) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

/-- Both complete profiles use the original rows and the same base. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  earlier : ∃ a b c d e f g h : Fin 2,
    Terminal49FiveTwo.ActualProfile rows base 9 0 a b c d e f g h
  later : ∃ b c d : Fin 2, Terminal53TwoFourth.ActualProfile rows base 9 1 b c d
  q49 : (rows.getD (base+49) []).take 5=[10,6,5,9,0]
  q51 : (rows.getD (base+51) []).take 5=[6,4,5,10,9]
  q52 : (rows.getD (base+52) []).take 5=[13,8,11,0,9]
  q53 : (rows.getD (base+53) []).take 4=[12,10,2,9]
  cut49 : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5=0
  cut51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5=0
  cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=0
  cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1
  q55 : (rows.getD (base+55) []).take 3=[7,6,7]
  q56 : (rows.getD (base+56) []).take 3=[14,12,15]
  q57 : (rows.getD (base+57) []).take 2=[8,9]

theorem caps_phase49_zero_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 5=[10,6,5,9,0]) :
    ActualProfile rows base := by
  have hw : 5≤width := caps_width_five width rows hc
  have hthird : (rows.getD (base+49) []).getD 2 0=5 :=
    take_value _ _ 5 2 (by decide) hentry
  have hfourth : (rows.getD (base+49) []).getD 3 0=9 :=
    take_value _ _ 5 3 (by decide) hentry
  have hfifth : (rows.getD (base+49) []).getD 4 0=0 :=
    take_value _ _ 5 4 (by decide) hentry
  obtain ⟨y,z,a,b,c,d,e,f,g,h,old⟩ :=
    Terminal49FiveTwo.caps_phase49_five_two_profile width rows hc base hb hthird
  have ey : y=(9 : Fin 19) := Fin.ext (old.prior.prior.yval.trans hfourth)
  have ez : z=(0 : Fin 19) := Fin.ext (old.zval.trans hfifth)
  have prior : Terminal49FiveTwo.ActualProfile rows base 9 0 a b c d e f g h := by
    simpa only [ey,ez] using old
  have fourth53 : (rows.getD (base+53) []).getD 3 0=9 := by
    have selected : Terminal49FiveTwo.Selection 9 0 ((rows.getD (base+53) []).getD 3 0) := prior.selected
    simpa [Terminal49FiveTwo.Selection] using selected
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have q53 : (rows.getD (base+53) []).take 4=[12,10,2,9] := by
    calc
      _ = (rows.getD (base+53) []).take 3 ++
          [(rows.getD (base+53) []).getD 3 0] :=
        take_succ_getD _ 3 (by rw [ports53.1]; omega)
      _ = [12,10,2,9] := by
        rw [prior.entry53,fourth53]
        rfl
  have computed53 : Terminal49FiveTwo.row53 9 0 e f g h=[12,10,2,9] :=
    prior.q53.symm.trans q53
  obtain ⟨e0,g0,h0,computed51,computed52⟩ := zero_trace e f g h computed53
  have q51 : (rows.getD (base+51) []).take 5=[6,4,5,10,9] :=
    prior.q51.trans computed51
  have q52 : (rows.getD (base+52) []).take 5=[13,8,11,0,9] :=
    prior.q52.trans computed52
  have cut49 : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5=0 :=
    prior.ecut.symm.trans e0
  have cut51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5=0 :=
    prior.gcut.symm.trans g0
  have cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=0 :=
    prior.hcut.symm.trans h0
  have low51 : lowCarryAt (rows.getD (base+51) []) (leftLow (base+51) (cut (base+51))) 5=1 := by
    unfold lowCarryAt
    rw [q51]
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low52 : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 5=0 := by
    unfold lowCarryAt
    rw [q52]
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have next51 : (base+51+1)%240=base+52 := by omega
  have next52 : (base+52+1)%240=base+53 := by omega
  have prev52 : base+52-1=base+51 := by omega
  have edge51 : edgeB width (base+51) (rows.getD (base+51) []) (rows.getD (base+52) [])=true := by
    simpa only [next51] using
      actual_edge width rows hc (base+51) (phase_lt base 51 hb (by decide))
  have edge52 : edgeB width (base+52) (rows.getD (base+52) []) (rows.getD (base+53) [])=true := by
    simpa only [next52] using
      actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide))
  have ports52 := edge_ports width (base+52) _ _ edge52
  have fifth52 : (rows.getD (base+52) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q52
  have digit52 : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 4=9 := by
    rw [highDigitAt_eq _ _ _ (by rw [ports52.1]; omega),fifth52,cut52]
  have cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1 := by
    have bound := ports53.2.2.2.2.1 4
    have nonzero : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4≠0 := by
      intro zero
      exact MovingColumnDeadEnds.moving_no_low_dead_end width (base+52)
        (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
        (by simpa only [prev52] using edge51) edge52
        (by rw [prev52]; rcases hb with rfl | rfl | rfl <;> decide +kernel)
        (by rw [prev52]; rcases hb with rfl | rfl | rfl <;> decide +kernel)
        (by rcases hb with rfl | rfl | rfl <;> decide +kernel)
        (by rcases hb with rfl | rfl | rfl <;> decide +kernel)
        5 (by decide) hw
        (by simpa only [prev52] using low51)
        (by simpa only [prev52] using cut51) low52 cut52
        (by simpa only [next52] using zero) digit52
    omega

  obtain ⟨x,u,v,w,j,late⟩ := Terminal53TwoFourth.caps_phase53_two_fourth_profile
    width rows hc base hb (by omega) prior.entry53
  have ex : x=(9 : Fin 19) := Fin.ext (late.xval.trans fourth53)
  have eu : u=(1 : Fin 2) := Fin.ext (late.acut.trans cut53)
  have later : Terminal53TwoFourth.ActualProfile rows base 9 1 v w j := by
    simpa only [ex,eu] using late
  obtain ⟨future55,future56,future57⟩ := high_nine_future v w j later.gate55
  have q55 : (rows.getD (base+55) []).take 3=[7,6,7] := by
    have projected := congrArg (List.take 3) later.q55
    simp only [List.take_take] at projected
    exact projected.trans future55
  have q56 : (rows.getD (base+56) []).take 3=[14,12,15] := by
    have projected := congrArg (List.take 3) later.q56
    simp only [List.take_take] at projected
    exact projected.trans future56
  have q57 : (rows.getD (base+57) []).take 2=[8,9] := by
    have projected := congrArg (List.take 2) later.q57
    simp only [List.take_take] at projected
    exact projected.trans future57
  exact {
    earlier := ⟨a,b,c,d,e,f,g,h,prior⟩, later := ⟨v,w,j,later⟩,
    q49 := hentry, q51 := q51, q52 := q52, q53 := q53,
    cut49 := cut49, cut51 := cut51, cut52 := cut52, cut53 := cut53,
    q55 := q55, q56 := q56, q57 := q57 }

theorem caps_phase49_zero_nine_cut53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 5=[10,6,5,9,0]) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1 :=
  (caps_phase49_zero_nine_profile width rows hc base hb hentry).cut53

theorem caps_phase49_zero_nine_pair57
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 5=[10,6,5,9,0]) :
    (rows.getD (base+57) []).take 2=[8,9] :=
  (caps_phase49_zero_nine_profile width rows hc base hb hentry).q57

#print axioms caps_phase49_zero_nine_profile
#print axioms caps_phase49_zero_nine_cut53
#print axioms caps_phase49_zero_nine_pair57
end W20ScalarT240.Terminal49ZeroNine
