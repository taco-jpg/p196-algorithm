import P196.W20ScalarT240.Terminal57NineThirdActual
import P196.W20ScalarT240.Terminal49ZeroNineActual

namespace W20ScalarT240.Terminal49ZeroNine
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem previous_third_values (b c : Fin 2) :
    7+2*b.val+c.val∈[7,8,9,10] := by
  have hb := b.isLt
  have hc := c.isLt
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem seven_sum_zero (b c : Nat) (h : 7+2*b+c=7) :
    b=0 ∧ c=0 := by omega

/-- The original49/53 profiles are retained together with the refined53 and
the complete57/61 profiles. Only actual54/55 cut4 values are forced to zero. -/
structure ClosedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ActualProfile rows base
  later53 : ∃ d : Fin 2, Terminal53TwoFourth.ActualProfile rows base 9 1 0 0 d
  future57 : ∃ a b c d : Fin 2,
    Terminal57NineThird.ActualProfile rows base 7 a b c d
  cut54_zero : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=0
  cut55_zero : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0
  q54 : (rows.getD (base+54) []).take 4=[5,1,6,9]
  q55 : (rows.getD (base+55) []).take 4=[7,6,7,15]
  q56 : (rows.getD (base+56) []).take 4=[14,12,15,10]
  q57 : (rows.getD (base+57) []).take 3=[8,9,7]
  second61_values : (rows.getD (base+61) []).getD 1 0∈[4,6,8]
  correlated61 : Terminal57NineThird.Selection
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3)
    (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3)
    (highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3)
    ((rows.getD (base+61) []).getD 1 0)

theorem caps_phase49_zero_nine_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 5=[10,6,5,9,0]) :
    ClosedProfile rows base := by
  have prior := caps_phase49_zero_nine_profile width rows hc base hb hentry
  obtain ⟨b,c,d,old53⟩ := prior.later
  have formulas := Terminal57NineThird.previous_rows b c d
  have q57raw : (rows.getD (base+57) []).take 3=[8,9,7+2*b.val+c.val] :=
    old53.q57.trans formulas.2.2.2
  have third57 : (rows.getD (base+57) []).getD 2 0=7+2*b.val+c.val :=
    take_value _ _ 3 2 (by decide) q57raw
  have hthird : (rows.getD (base+57) []).getD 2 0∈[7,8,9,10] := by
    rw [third57]
    exact previous_third_values b c
  obtain ⟨x,u,v,w,j,future⟩ :=
    Terminal57NineThird.caps_phase57_nine_third_profile width rows hc base hb prior.q57 hthird
  have third_seven : (rows.getD (base+57) []).getD 2 0=7 :=
    future.third57_eq.symm.trans future.third57_seven
  obtain ⟨bzero,czero⟩ := seven_sum_zero b.val c.val (third57.symm.trans third_seven)
  have eb : b=(0 : Fin 2) := Fin.ext bzero
  have ec : c=(0 : Fin 2) := Fin.ext czero
  have later : Terminal53TwoFourth.ActualProfile rows base 9 1 0 0 d := by
    simpa only [eb,ec] using old53
  have ex : x=(7 : Fin 19) := Fin.ext future.third57_seven
  have selected : Terminal57NineThird.ActualProfile rows base 7 u v w j := by
    simpa only [ex] using future
  have fixed := Terminal57NineThird.previous_rows (0 : Fin 2) (0 : Fin 2) d
  exact {
    prior := prior
    later53 := ⟨d,later⟩
    future57 := ⟨u,v,w,j,selected⟩
    cut54_zero := later.bcut.symm
    cut55_zero := later.ccut.symm
    q54 := later.q54.trans fixed.1
    q55 := later.q55.trans fixed.2.1
    q56 := later.q56.trans fixed.2.2.1
    q57 := later.q57.trans fixed.2.2.2
    second61_values := selected.second61_values
    correlated61 := by
      simpa only [selected.carry57_eq,selected.carry59_eq,selected.carry60_eq]
        using selected.selection
  }

theorem caps_phase49_zero_nine_cut54_cut55
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 5=[10,6,5,9,0]) :
    highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=0 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 := by
  have p := caps_phase49_zero_nine_closed_profile width rows hc base hb hentry
  exact ⟨p.cut54_zero,p.cut55_zero⟩

theorem caps_phase49_zero_nine_prefixes55_57
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 5=[10,6,5,9,0]) :
    (rows.getD (base+55) []).take 4=[7,6,7,15] ∧
    (rows.getD (base+56) []).take 4=[14,12,15,10] ∧
    (rows.getD (base+57) []).take 3=[8,9,7] := by
  have p := caps_phase49_zero_nine_closed_profile width rows hc base hb hentry
  exact ⟨p.q55,p.q56,p.q57⟩

theorem caps_phase49_zero_nine_second61_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 5=[10,6,5,9,0]) :
    (rows.getD (base+61) []).getD 1 0∈[4,6,8] :=
  (caps_phase49_zero_nine_closed_profile width rows hc base hb hentry).second61_values

#print axioms caps_phase49_zero_nine_closed_profile
#print axioms caps_phase49_zero_nine_cut54_cut55
#print axioms caps_phase49_zero_nine_prefixes55_57
#print axioms caps_phase49_zero_nine_second61_values
end W20ScalarT240.Terminal49ZeroNine
