import P196.W20ScalarT240.Terminal76FifthThirteenDirectAlgebra
import P196.W20ScalarT240.Terminal77FourEightDirect
import P196.W20ScalarT240.Terminal77FourFifthFourExclusion
import P196.W20ScalarT240.Terminal77FourFifthFiveExclusionActual

/-! General late-phase77 selection from the true actual return cuts. -/
namespace W20ScalarT240.Terminal77FourEightFifth
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary Terminal76FifthThirteenDirect
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem residue_sum_bound (t b : Nat) :
    t%10+(t+b)%10≤18 := by
  have r := Nat.mod_lt t (by decide : 0<10)
  have s := Nat.mod_lt (t+b) (by decide : 0<10)
  omega

private theorem return_gate (t b c e u v : Nat)
    (ht : 3≤t) (hb : b≤1) (hc : c≤1) (he : e≤1)
    (qt : (t+b)/10=0) (eu : u=t%10+(t+b)%10)
    (ev : v=(u+1)%10+6+(u+c)/10) (qv : (v+e)/10=0) :
    (t=4 ∧ b=1) ∨ t=5 := by
  have tr : t%10=t := by omega
  have tbr : (t+b)%10=t+b := by omega
  have ur : u=2*t+b := by omega
  have ub : u≤18 := by omega
  have ul : 6≤u := by omega
  have uc : 9≤u ∧ u≤11 := by omega
  omega

private theorem sixth_lower (z d : Nat) (hd : d≤1) (h : 1=(z+d)/10) :
    9≤z := by omega

theorem caps_phase77_3248_fifth_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (t : Nat) (ht : 3≤t)
    (hentry : (rows.getD (base+77) []).take 5=[3,2,4,8,t]) :
    t=4 ∧ highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 := by
  have entry4 : (rows.getD (base+77) []).take 4=[3,2,4,8] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  have cuts := Terminal77FourEightDirect.caps_phase77_3248_direct_cuts
    width rows hc base hb (by omega) entry4
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5
  let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5
  let u := t%10+(t+b)%10
  let v := (u+1)%10+6+(u+c)/10
  have edge77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 5 (by decide) hw
  have edge78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 5 (by decide) hw
  have edge79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc base hb 5 (by decide) hw
  have f77 := partial_edge_forward 77 _ _ b edge77
  have f78 := partial_edge_forward 78 _ _ c edge78
  have eb : e≤1 := (partial_edge_forward 79 _ _ e edge79).1
  have col77 : (rows.getD (base+77) []).getD 4 0=t := by
    have h : ((rows.getD (base+77) []).take 5).getD 4 0=t :=
      congrArg (fun q : List Nat => q.getD 4 0) hentry
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len77 := (caps_head_data width rows hc (base+77) (by omega)).source_length
  have qt : (t+b)/10=0 := by
    have h := highCarryAt_eq (rows.getD (base+77) []) (scalarCarry (base+77)) 4 (by omega)
    change highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 4=
      ((rows.getD (base+77) []).getD 4 0+b)/10 at h
    rw [cuts.1,col77] at h
    exact h.symm
  have q78 : (rows.getD (base+78) []).take 5=[7,4,8,16,u] := by
    have h := f77.2
    change (rows.getD (base+78) []).take 5=
      step 77 ((rows.getD (base+77) []).take 5) b at h
    rw [hentry,thirteen_step77_general t b f77.1 qt] at h
    exact h
  have ub : u≤18 := residue_sum_bound t b
  have q79 : (rows.getD (base+79) []).take 5=[8,11,12,15,v] := by
    have h := f78.2
    change (rows.getD (base+79) []).take 5=
      step 78 ((rows.getD (base+78) []).take 5) c at h
    rw [q78,thirteen_step78_general u c ub f78.1] at h
    exact h
  have col79 : (rows.getD (base+79) []).getD 4 0=v := by
    have h : ((rows.getD (base+79) []).take 5).getD 4 0=v :=
      congrArg (fun q : List Nat => q.getD 4 0) q79
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len79 := (caps_head_data width rows hc (base+79) (by omega)).source_length
  have qv : (v+e)/10=0 := by
    have h := highCarryAt_eq (rows.getD (base+79) []) (scalarCarry (base+79)) 4 (by omega)
    change highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4=
      ((rows.getD (base+79) []).getD 4 0+e)/10 at h
    rw [cuts.2.1,col79] at h
    exact h.symm
  rcases return_gate t b c e u v ht f77.1 f78.1 eb qt rfl rfl qv with h4 | h5
  · exact h4
  · have entry5 := hentry
    rw [h5] at entry5
    exact False.elim (Terminal77FourFifthFiveExclusionActual.caps_phase77_32485_excluded
      width rows hc base hb hw entry5)

theorem caps_phase77_3248_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (t z : Nat) (ht : 3≤t)
    (hentry : (rows.getD (base+77) []).take 6=[3,2,4,8,t,z]) : 11≤z := by
  have entry5 : (rows.getD (base+77) []).take 5=[3,2,4,8,t] := by
    have h := congrArg (fun q : List Nat => q.take 5) hentry
    simpa only [List.take_take] using h
  have selected := caps_phase77_3248_fifth_selected
    width rows hc base hb (by omega) t ht entry5
  let d := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6
  have edge77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 6 (by decide) hw
  have db : d≤1 := (partial_edge_forward 77 _ _ d edge77).1
  have col : (rows.getD (base+77) []).getD 5 0=z := by
    have h : ((rows.getD (base+77) []).take 6).getD 5 0=z :=
      congrArg (fun q : List Nat => q.getD 5 0) hentry
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len77 := (caps_head_data width rows hc (base+77) (by omega)).source_length
  have rec77 : 1=(z+d)/10 := by
    have h := highCarryAt_eq (rows.getD (base+77) []) (scalarCarry (base+77)) 5 (by omega)
    change highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=
      ((rows.getD (base+77) []).getD 5 0+d)/10 at h
    rw [selected.2,col] at h
    exact h
  have lower := sixth_lower z d db rec77
  have alternatives : z=9 ∨ z=10 ∨ 11≤z := by omega
  rcases alternatives with h9 | h10 | done
  · have entry9 := hentry
    rw [selected.1,h9] at entry9
    exact False.elim (Terminal77FourFifthFourExclusion.caps_phase77_32484_high_sixth_false
      width rows hc base hb hw 0 (by decide) entry9 selected.2)
  · have entry10 := hentry
    rw [selected.1,h10] at entry10
    exact False.elim (Terminal77FourFifthFourExclusion.caps_phase77_32484_high_sixth_false
      width rows hc base hb hw 1 (by decide) entry10 selected.2)
  · exact done

#print axioms caps_phase77_3248_fifth_selected
#print axioms caps_phase77_3248_sixth_lower
end W20ScalarT240.Terminal77FourEightFifth
