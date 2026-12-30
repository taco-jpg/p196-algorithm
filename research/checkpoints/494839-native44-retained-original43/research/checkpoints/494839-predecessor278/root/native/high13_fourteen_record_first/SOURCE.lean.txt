import P196.W20ScalarT240.Terminal13HighEarlyInverse
import P196.W20ScalarT240.ShiftedColumnTrap

/-! Same-row refinement of the sixth-fourteen arm.
The core theorem retains an explicit EarlyInverse premise and the full
ActualProfile. The original-caps wrapper reuses the accepted late supplier. -/
namespace W20ScalarT240.Terminal13FourteenSixth
open ExceptionalPrefix Terminal76Boundary ColumnNormalization
open Terminal13TwelveSixth Terminal13TwelveConditional
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤17) : base+phase<240 := by
  omega

private theorem previous14 (base : Nat) : base+14-1=base+13 := by omega

private theorem bit_cases (n : Nat) (hn : n≤1) : n=0 ∨ n=1 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem low14_six (l : Nat) (hl : l≤1) :
    (norm [17,12,12,17,5,9] l).2=0 := by
  rcases bit_cases l hl with rfl | rfl <;> rfl

private theorem fourteen_fifth (d : Nat) (hd : d≤1) :
    fifth17 14 0 1 0 d=10 := by
  change 1+8+(11+d)/10=10
  omega

private theorem fourteen_seventh (y e g : Nat) (he : e≤1) (hg : g≤1)
    (link13 : 0=(y+e)/10)
    (link14 : 1=((y+1)%10+(y+e)%10+g)/10) :
    4≤y ∧ y≤9 ∧ (y=9 → e=0 ∧ g=1) := by
  have hy : y≤9 := by omega
  by_cases hy9 : y=9
  · have ez : e=0 := by omega
    have gg : g=1 := by
      rw [hy9,ez] at link14
      change 1=(9+g)/10 at link14
      omega
    exact ⟨by omega,hy,fun _ => ⟨ez,gg⟩⟩
  · have rem1 : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    have rem2 : (y+e)%10=y+e := Nat.mod_eq_of_lt (by omega)
    rw [rem1,rem2] at link14
    exact ⟨by omega,hy,fun h => False.elim (hy9 h)⟩

private theorem cut15_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q14 : (rows.getD (base+14) []).take 6=[17,12,12,17,5,9])
    (high14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 := by
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  rcases bit_cases _ (ports15.2.2.2.2.1 6) with hz | ho
  · exact hz
  · have value14 : (rows.getD (base+14) []).getD 5 0=9 := by
      have h : ((rows.getD (base+14) []).take 6).getD 5 0=9 :=
        congrArg (fun q : List Nat => q.getD 5 0) q14
      rw [take_getD _ 6 5 (by decide)] at h
      exact h
    have low14 : lowCarryAt (rows.getD (base+14) [])
        (leftLow (base+14) (cut (base+14))) 6=0 := by
      change (norm ((rows.getD (base+14) []).take 6)
        (leftLow (base+14) (cut (base+14)))).2=0
      rw [q14]
      exact low14_six _ (leftLow_le_one _ _)
    have digit14 : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 5=0 := by
      have h := highDigitAt_eq (rows.getD (base+14) []) (scalarCarry (base+14)) 5
        (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
      rw [value14,high14] at h
      exact h
    have mod13 : (base+13+1)%240=base+14 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have mod14 : (base+14+1)%240=base+15 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have edge13 : edgeB width (base+13)
        (rows.getD (base+13) []) (rows.getD (base+14) [])=true := by
      simpa only [mod13] using
        actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide))
    have edge14 : edgeB width (base+14)
        (rows.getD (base+14) []) (rows.getD (base+15) [])=true := by
      simpa only [mod14] using
        actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide))
    exact False.elim (ShiftedColumnTrap.shifted_no_trap width (base+14)
      (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
      (by simpa only [previous14] using edge13) edge14
      (by rw [previous14]; rcases hb with rfl | rfl | rfl <;> decide)
      (by rw [previous14]; rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      6 (by decide) hw low14 high14
      (by simpa only [mod14] using ho) digit14)

structure RefinedProfile (rows : List (List Nat)) (base y a b c d e f g : Nat) : Prop
    extends ActualProfile rows base 14 y a b c d e f where
  a_zero : a=0
  b_one : b=1
  c_zero : c=0
  gcut : g=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7
  next_seventh_link : 1=((y+1)%10+(y+e)%10+g)/10
  seventh_lower : 4≤y
  seventh_upper : y≤9
  endpoint_nine : y=9 → e=0 ∧ g=1
  q17ten : (rows.getD (base+17) []).take 5=[10,7,8,11,10]

theorem profile_fourteen_refinement
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (y : Fin 19) (a b c d e f : Fin 2)
    (p : ActualProfile rows base 14 y.val a.val b.val c.val d.val e.val f.val)
    (inv : EarlyInverse 14 a.val b.val c.val) :
    ∃ g : Fin 2,
      RefinedProfile rows base y.val a.val b.val c.val d.val e.val f.val g.val := by
  have selected := sixth_selection 14 a.val b.val c.val (by decide)
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) p.gate13 p.gate15
  have a0 : a.val=0 := selected.2.2.2.2.1 rfl
  have b1 : b.val=1 := inv.1 rfl
  have q14 : (rows.getD (base+14) []).take 6=[17,12,12,17,5,9] := by
    have h := p.q14six
    rw [a0] at h
    exact h
  have high14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1 :=
    p.bcut.symm.trans b1
  have c0 : c.val=0 := p.ccut.trans
    (cut15_zero width rows hc base hb (Nat.le_trans (by decide : 6≤7) hw) q14 high14)
  have v10 : fifth17 14 a.val b.val c.val d.val=10 := by
    simpa only [a0,b1,c0] using fourteen_fifth d.val (Nat.le_of_lt_succ d.isLt)
  have q17 : (rows.getD (base+17) []).take 5=[10,7,8,11,10] := by
    have h := p.q17five
    rw [v10] at h
    exact h
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7,
    Nat.lt_succ_of_le (ports14.2.2.2.2.1 7)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 := rfl
  have cell14 : (rows.getD (base+14) []).getD 6 0=(y.val+1)%10+(y.val+e.val)%10 := by
    have h : ((rows.getD (base+14) []).take 7).getD 6 0=
        (y.val+1)%10+(y.val+e.val)%10 :=
      congrArg (fun q : List Nat => q.getD 6 0) p.q14seven
    rw [take_getD _ 7 6 (by decide)] at h
    exact h
  have rec14 := highCarryAt_eq (rows.getD (base+14) []) (scalarCarry (base+14)) 6
    (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
  rw [cell14,←gcut] at rec14
  have link14 : 1=((y.val+1)%10+(y.val+e.val)%10+g.val)/10 :=
    high14.symm.trans rec14
  have link13 : 0=(y.val+e.val)/10 := a0.symm.trans p.seventh_link
  obtain ⟨lower,upper,last⟩ := fourteen_seventh y.val e.val g.val
    (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ g.isLt) link13 link14
  refine ⟨g, ?_⟩
  exact {
    toActualProfile := p
    a_zero := a0
    b_one := b1
    c_zero := c0
    gcut := gcut
    next_seventh_link := link14
    seventh_lower := lower
    seventh_upper := upper
    endpoint_nine := last
    q17ten := q17
  }


theorem caps_low11_high13_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=14) :
    ∃ y : Fin 19, ∃ a b c d e f g : Fin 2,
      RefinedProfile rows base y.val a.val b.val c.val d.val e.val f.val g.val := by
  obtain ⟨x,y,a,b,c,d,e,f,p,inv⟩ :=
    Terminal13HighEarlyInverse.caps_low11_high13_early_profile
      width rows hc base hb k11 hentry h13one
  have x14 : x.val=14 := p.xval.trans hx
  have p14 : ActualProfile rows base 14 y.val a.val b.val c.val d.val e.val f.val := by
    simpa only [x14] using p
  have inv14 : EarlyInverse 14 a.val b.val c.val := by
    simpa only [x14] using inv
  have hw := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  obtain ⟨g,result⟩ := profile_fourteen_refinement width rows hc base hb hw y a b c d e f p14 inv14
  exact ⟨y,a,b,c,d,e,f,g,result⟩

theorem caps_low11_high13_fourteen_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=14) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 ∧
    highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 ∧
    (rows.getD (base+17) []).getD 4 0=10 := by
  obtain ⟨y,a,b,c,d,e,f,g,p⟩ :=
    caps_low11_high13_fourteen_profile width rows hc base hb k11 hentry h13one hx
  have value : (rows.getD (base+17) []).getD 4 0=10 := by
    have h : ((rows.getD (base+17) []).take 5).getD 4 0=10 :=
      congrArg (fun q : List Nat => q.getD 4 0) p.q17ten
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  exact ⟨p.toActualProfile.acut.symm.trans p.a_zero,
    p.toActualProfile.bcut.symm.trans p.b_one,
    p.toActualProfile.ccut.symm.trans p.c_zero,value⟩

theorem caps_low11_high13_fourteen_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=14) :
    4≤(rows.getD (base+13) []).getD 6 0 ∧
    (rows.getD (base+13) []).getD 6 0≤9 ∧
    ((rows.getD (base+13) []).getD 6 0=9 →
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=0 ∧
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7=1) := by
  obtain ⟨y,a,b,c,d,e,f,g,p⟩ :=
    caps_low11_high13_fourteen_profile width rows hc base hb k11 hentry h13one hx
  refine ⟨?_,?_,?_⟩
  · simpa only [p.toActualProfile.yval] using p.seventh_lower
  · simpa only [p.toActualProfile.yval] using p.seventh_upper
  · intro hy9
    obtain ⟨e0,g1⟩ := p.endpoint_nine (p.toActualProfile.yval.trans hy9)
    exact ⟨p.toActualProfile.ecut.symm.trans e0,p.gcut.symm.trans g1⟩

#print axioms profile_fourteen_refinement
#print axioms caps_low11_high13_fourteen_profile
#print axioms caps_low11_high13_fourteen_cuts
#print axioms caps_low11_high13_fourteen_seventh
end W20ScalarT240.Terminal13FourteenSixth
