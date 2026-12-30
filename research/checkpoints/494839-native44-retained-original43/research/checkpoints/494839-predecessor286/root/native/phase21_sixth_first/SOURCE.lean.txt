import P196.W20ScalarT240.Terminal21TenNineExcluded
import P196.W20ScalarT240.Terminal17FifteenEightTenActual

namespace W20ScalarT240.Terminal17ElevenPhase21Sixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤21) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

private theorem image_lower (v a : Nat) : 5≤v%10+5+(v+a)/10 := by omega

private theorem between_six_eight (y : Nat) (lo : 5≤y) (hi : y≤8) (hne : y≠5) :
    y=6 ∨ y=7 ∨ y=8 := by omega

private theorem image_correlation (v a y h : Nat) (hv : v≤18) (ha : a≤1)
    (hy : y=6 ∨ y=7 ∨ y=8) (eqy : y=v%10+5+(v+a)/10)
    (eqh : h=(v+a)/10) :
    v+5=y+9*h ∧ (v=1 ∨ v=2 ∨ v=3 ∨ v=10 ∨ v=11 ∨ v=12) := by
  have qv : v/10=0 ∨ v/10=1 := by omega
  have qa : (v+a)/10=0 ∨ (v+a)/10=1 := by omega
  rcases qv with qv | qv <;> rcases qa with qa | qa <;> omega

theorem step20_sixth_five (v a : Nat) (hv : v≤18) (ha : a≤1) :
    (step 20 [12,15,9,3,14,5,v] a).getD 5 0=v%10+5+(v+a)/10 := by
  change v%10+(5+(v+a)/10)%10=v%10+5+(v+a)/10
  have q : (v+a)/10≤1 := by omega
  omega

theorem caps_phase20_sixth_five_link
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q20six : (rows.getD (base+20) []).take 6=[12,15,9,3,14,5]) :
    ∃ v : Fin 19, ∃ a : Fin 2,
      v.val=(rows.getD (base+20) []).getD 6 0 ∧
      a.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7 ∧
      highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=(v.val+a.val)/10 ∧
      (rows.getD (base+21) []).getD 5 0=v.val%10+5+(v.val+a.val)/10 ∧
      5≤(rows.getD (base+21) []).getD 5 0 := by
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have lt6 : 6<width := Nat.lt_of_lt_of_le (by decide : 6<7) hw
  let v0 := (rows.getD (base+20) []).getD 6 0
  have q20seven0 : (rows.getD (base+20) []).take 7=[12,15,9,3,14,5,v0] := by
    calc
      _ = (rows.getD (base+20) []).take 6 ++ [v0] :=
        take_succ_getD _ 6 (by rw [ports20.1]; exact lt6)
      _ = [12,15,9,3,14,5,v0] := congrArg (fun p : List Nat => p ++ [v0]) q20six
  have vb : v0≤18 := ports20.2.2.1 v0
    (List.mem_of_mem_take (by rw [q20seven0]; simp))
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vb⟩
  have vval : v.val=(rows.getD (base+20) []).getD 6 0 := rfl
  have q20seven : (rows.getD (base+20) []).take 7=[12,15,9,3,14,5,v.val] := q20seven0
  obtain ⟨a,araw,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 7 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7 := araw
  have recurrence := highCarryAt_eq (rows.getD (base+20) [])
    (scalarCarry (base+20)) 6 (by rw [ports20.1]; exact lt6)
  rw [←vval,←acut] at recurrence
  change (rows.getD (base+21) []).take 6=
    (step 20 ((rows.getD (base+20) []).take 7) a.val).take 6 at e20
  rw [q20seven] at e20
  have value : (rows.getD (base+21) []).getD 5 0=
      (step 20 [12,15,9,3,14,5,v.val] a.val).getD 5 0 := by
    have h := congrArg (fun p : List Nat => p.getD 5 0) e20
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 5<6 from by decide,↓reduceIte] using h
  have image := value.trans
    (step20_sixth_five v.val a.val (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ a.isLt))
  refine ⟨v,a,vval,acut,recurrence,image,?_⟩
  rw [image]
  exact image_lower v.val a.val

theorem caps_low11_high13_eleven_phase20_six_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+20) []).take 6=[12,15,9,3,14,5] := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal17ElevenCommonFuture.caps_low11_high13_eleven_common_future
      width rows hc base hb k11 hentry h13one hv
  have c1 := p.original.ccut.trans
    (Terminal21NineSmall.caps_low11_high13_eleven_cut19_six_one
      width rows hc base hb k11 hentry h13one hv)
  rcases p.source with s | s
  · have xx : x=(8 : Fin 19) := Fin.ext s.1
    have aa : a=(1 : Fin 2) := Fin.ext s.2
    have q := p.original.q20
    rw [xx,aa] at q
    have literal := q.trans (Terminal17ElevenCommonFuture.eight_rows b c d).2.2.1
    simpa only [c1] using literal
  · exact (Terminal17ElevenNinePorts.caps_low11_high13_eleven_sixth_nine_profile
      width rows hc base hb k11 hentry h13one hv
      (p.original.xval.symm.trans s.1)).q20

theorem caps_low11_high13_eleven_phase21_sixth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+21) []).getD 5 0=6 ∨
    (rows.getD (base+21) []).getD 5 0=7 ∨
    (rows.getD (base+21) []).getD 5 0=8 := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have q20 := caps_low11_high13_eleven_phase20_six_prefix
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨v,a,_vval,_acut,_recurrence,_image,lower⟩ :=
    caps_phase20_sixth_five_link width rows hc base hb hw7 q20
  have upper := Terminal21TenNine.caps_low11_high13_eleven_phase21_sixth_le_eight
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨q21five,_cut21,_cut23,cut24⟩ :=
    Terminal21NineSmall.caps_low11_high13_eleven_phase21_ten
      width rows hc base hb k11 hentry h13one hv
  have ne5 : (rows.getD (base+21) []).getD 5 0≠5 := by
    intro hz
    have ports21 := edge_ports width (base+21) _ _
      (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
    have q21six : (rows.getD (base+21) []).take 6=[9,5,13,8,10,5] := by
      calc
        _ = (rows.getD (base+21) []).take 5 ++ [(rows.getD (base+21) []).getD 5 0] :=
          take_succ_getD _ 5 (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
        _ = [9,5,13,8,10,5] := by rw [q21five,hz]; rfl
    exact Terminal17FifteenEightTen.caps_phase21_ten_five_cut_one_excluded
      width rows hc base hb hw6 q21six cut24
  exact between_six_eight _ lower upper ne5

theorem caps_low11_high13_eleven_phase20_seventh_correlation
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+20) []).getD 6 0+5=
      (rows.getD (base+21) []).getD 5 0+
        9*highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 ∧
    ((rows.getD (base+20) []).getD 6 0=1 ∨
     (rows.getD (base+20) []).getD 6 0=2 ∨
     (rows.getD (base+20) []).getD 6 0=3 ∨
     (rows.getD (base+20) []).getD 6 0=10 ∨
     (rows.getD (base+20) []).getD 6 0=11 ∨
     (rows.getD (base+20) []).getD 6 0=12) := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have q20 := caps_low11_high13_eleven_phase20_six_prefix
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨v,a,vval,_acut,recurrence,image,_lower⟩ :=
    caps_phase20_sixth_five_link width rows hc base hb hw7 q20
  have cover := caps_low11_high13_eleven_phase21_sixth_cover
    width rows hc base hb k11 hentry h13one hv
  have result := image_correlation v.val a.val _ _
    (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ a.isLt) cover image recurrence
  simpa only [vval] using result

#print axioms step20_sixth_five
#print axioms caps_phase20_sixth_five_link
#print axioms caps_low11_high13_eleven_phase20_six_prefix
#print axioms caps_low11_high13_eleven_phase21_sixth_cover
#print axioms caps_low11_high13_eleven_phase20_seventh_correlation
end W20ScalarT240.Terminal17ElevenPhase21Sixth
