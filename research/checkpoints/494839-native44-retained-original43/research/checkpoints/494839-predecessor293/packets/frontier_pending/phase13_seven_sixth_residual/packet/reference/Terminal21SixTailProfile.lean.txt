import P196.W20ScalarT240.Terminal17FifteenFutureActual
import P196.W20ScalarT240.Terminal21ThirteenLowFourthReduced

namespace W20ScalarT240.Terminal21SixTail
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal17FifteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem six_small (x : Nat) (hx : x≤1) : (6+x)/10=0 := by omega

private theorem six_profile (a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.ReducedProfile 6 a b c d q22 q23 q24 q25) :
    a=0 ∧ c=1 ∧ q25=[8,12,10] := by
  rcases p.2.2.2 with p | p | p
  · rcases p.1 with bad | good
    · omega
    · exact ⟨good.2.1,p.2.1,p.2.2.2.2⟩
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s | s <;> omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (e f g h : Fin 2) : Prop where
  tval : t.val=(rows.getD (base+21) []).getD 4 0
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5
  fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5
  gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5
  hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,6,t.val]
  q22 : (rows.getD (base+22) []).take 5=tail22 0 t e
  q23 : (rows.getD (base+23) []).take 5=tail23 0 t e f
  q24 : (rows.getD (base+24) []).take 5=tail24 0 t e f g
  q25 : (rows.getD (base+25) []).take 4=tail25 0 t e f g h
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=0
  cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=1
  prior21 : Terminal21ThirteenLowFourth.ActualProfile rows base
  future25 : Terminal25TenFull.ActualProfile rows base
  selected : TailSelected 0 t.val e.val f.val g.val h.val

/-- Actual phase21 transport for the fourth6 branch. The earlier phase21
profile, later phase25 profile, and all four new suffixes are retained. -/
theorem caps_phase21_six_tail_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (t : Fin 19)
    (q21 : (rows.getD (base+21) []).take 5=[9,5,13,6,t.val]) :
    ∃ e f g h : Fin 2, ActualProfile rows base t e f g h := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  have value3 : (rows.getD (base+21) []).getD 3 0=6 :=
    take_value _ _ 5 3 (by decide) q21
  have value4 : (rows.getD (base+21) []).getD 4 0=t.val :=
    take_value _ _ 5 4 (by decide) q21
  have rec3 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=
      ((rows.getD (base+21) []).getD 3 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)/10 :=
    highCarryAt_eq _ _ 3
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  rw [value3] at rec3
  have cut3 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    rec3.trans (six_small _ (ports21.2.2.2.2.1 4))
  have q21three : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have crop := congrArg (List.take 3) q21
    simpa only [List.take_take] using crop
  have prior := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_profile
    width rows hc base hb hw4 q21three cut3
  have fixed := prior.1
  rw [value3] at fixed
  have cover25 : ((rows.getD (base+25) []).take 3).getD 2 0=10 ∨
      ((rows.getD (base+25) []).take 3).getD 2 0=14 := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,↓reduceIte] using
      (Terminal25TwoValues.caps_phase25_two_values width rows hc base hb)
  have reduced := Terminal21ThirteenLowFourth.profile_reduce
    6 _ _ _ _ _ _ _ _ fixed cover25
  obtain ⟨cut21,cut23,q25three⟩ := six_profile _ _ _ _ _ _ _ _ reduced
  have value25 : (rows.getD (base+25) []).getD 2 0=10 :=
    take_value _ _ 3 2 (by decide) q25three
  have future := Terminal25TenFull.caps_phase25_ten_full_profile
    width rows hc base hb value25
  obtain ⟨e,ee,f21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5 := ee
  have q22 : (rows.getD (base+22) []).take 5=tail22 0 t e := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) e.val).take 5 at f21
    simpa only [q21,tail22] using f21
  obtain ⟨f,ff,f22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5 := ff
  have q23 : (rows.getD (base+23) []).take 5=tail23 0 t e f := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) f.val).take 5 at f22
    simpa only [q22,tail23] using f22
  obtain ⟨g,gg,f23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5 := gg
  have q24 : (rows.getD (base+24) []).take 5=tail24 0 t e f g := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at f23
    simpa only [q23,tail24] using f23
  obtain ⟨h,hh,f24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5 := hh
  have q25 : (rows.getD (base+25) []).take 4=tail25 0 t e f g h := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at f24
    simpa only [q24,tail25] using f24
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
  rw [value4,←ecut,cut21] at rec21
  have gate21 : (t.val+e.val)/10=0 := rec21.symm
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc _ (phase_lt base 23 hb (by decide)))
  have v23 : (rows.getD (base+23) []).getD 4 0=(tail23 0 t e f).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((rows.getD (base+23) []).getD 4 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5)/10 :=
    highCarryAt_eq _ _ 4
      (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
  rw [v23,←gcut,cut23] at rec23
  have gate23 : ((tail23 0 t e f).getD 4 0+g.val)/10=1 := rec23.symm
  have values := ten_fourth_values (0 : Fin 3) (by decide)
    _ _ _ _ _ _ _ _ future
  have v25 : (rows.getD (base+25) []).getD 3 0=(tail25 0 t e f g h).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q25
  rw [v25] at values
  have selected := tail_certificate (0 : Fin 3) t e f g h gate21 gate23 values
  exact ⟨e,f,g,h,{
    tval := value4.symm
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    q21 := q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    cut21 := cut21
    cut23 := cut23
    prior21 := prior
    future25 := future
    selected := selected }⟩

#print axioms caps_phase21_six_tail_profile
end W20ScalarT240.Terminal21SixTail
