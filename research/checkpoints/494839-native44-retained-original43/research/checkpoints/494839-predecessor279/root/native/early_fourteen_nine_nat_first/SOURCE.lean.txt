import P196.W20ScalarT240.Terminal13FourteenSixthRefined
import P196.W20ScalarT240.Terminal17HighSixthActual

namespace W20ScalarT240.Terminal13FourteenNine
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem prefix_trace : ∀ i : Fin 2,
    (step 14 [17,12,12,17,5,9,9] 1).take 7=[8,11,6,11,13,15,9] ∧
    (step 15 [8,11,6,11,13,15,9] 0).take 7=[17,2,14,3,8,11,9] ∧
    (step 16 [17,2,14,3,8,11,9] i.val).take 6=[10,7,8,11,10,1+i.val] := by
  decide +kernel

private theorem cover_ten_lower (x a : Nat)
    (h : Terminal17HighSixth.SixthCover 10 x a) : 3≤x := by
  simp only [Terminal17HighSixth.SixthCover,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  omega

private theorem below_nine (n : Nat) (hn : n≤9) (hne : n≠9) : n≤8 := by
  omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_low11_high13_fourteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=14)
    (hy : (rows.getD (base+13) []).getD 6 0=9) : False := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  obtain ⟨y,a,b,c,d,e,f,g,p⟩ :=
    Terminal13FourteenSixth.caps_low11_high13_fourteen_profile
      width rows hc base hb k11 hentry h13one hx
  have y9 := p.toActualProfile.yval.trans hy
  obtain ⟨e0,g1⟩ := p.endpoint_nine y9
  have q14 : (rows.getD (base+14) []).take 7=[17,12,12,17,5,9,9] := by
    simpa only [p.a_zero,y9,e0,Terminal13TwelveSixth.sixth14] using
      p.toActualProfile.q14seven
  have cut14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7=1 :=
    p.gcut.symm.trans g1
  have cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 :=
    p.toActualProfile.ccut.symm.trans p.c_zero
  obtain ⟨u,ua,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 7 (by decide) hw7 7 (by decide)
  have ucut : u.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 7 := ua
  have u1 : u.val=1 := ucut.trans cut14
  have q15 : (rows.getD (base+15) []).take 7=[8,11,6,11,13,15,9] := by
    change (rows.getD (base+15) []).take 7=
      (step 14 ((rows.getD (base+14) []).take 7) u.val).take 7 at e14
    rw [q14,u1] at e14
    exact e14.trans (prefix_trace 0).1
  obtain ⟨h,ha,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 7 (by decide) hw7 7 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 7 := ha
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (by omega))
  have value15 : (rows.getD (base+15) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q15
  have rec15 := highCarryAt_eq (rows.getD (base+15) []) (scalarCarry (base+15)) 6
    (by rw [ports15.1]; omega)
  change highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=
    ((rows.getD (base+15) []).getD 6 0+
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)/10 at rec15
  rw [cut15,value15,←hcut] at rec15
  have h0 : h.val=0 := by omega
  have q16 : (rows.getD (base+16) []).take 7=[17,2,14,3,8,11,9] := by
    change (rows.getD (base+16) []).take 7=
      (step 15 ((rows.getD (base+15) []).take 7) h.val).take 7 at e15
    rw [q15,h0] at e15
    exact e15.trans (prefix_trace 0).2.1
  obtain ⟨i,ia,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 7 (by decide) hw7 6 (by decide)
  have icut : i.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 7 := ia
  have q17 : (rows.getD (base+17) []).take 6=[10,7,8,11,10,1+i.val] := by
    change (rows.getD (base+17) []).take 6=
      (step 16 ((rows.getD (base+16) []).take 7) i.val).take 6 at e16
    rw [q16] at e16
    exact e16.trans (prefix_trace i).2.2
  have v17 : (rows.getD (base+17) []).getD 4 0=10 :=
    take_value _ _ 6 4 (by decide) q17
  have x17 : (rows.getD (base+17) []).getD 5 0=1+i.val :=
    take_value _ _ 6 5 (by decide) q17
  have cover := Terminal17HighSixth.caps_low11_high13_sixth_cover
    width rows hc base hb k11 hentry h13one
  rw [v17,x17] at cover
  have lower := cover_ten_lower _ _ cover
  have ib := i.isLt
  omega

theorem caps_low11_high13_fourteen_seventh_sharp
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=14) :
    4≤(rows.getD (base+13) []).getD 6 0 ∧
    (rows.getD (base+13) []).getD 6 0≤8 := by
  have prior := Terminal13FourteenSixth.caps_low11_high13_fourteen_seventh
    width rows hc base hb k11 hentry h13one hx
  have nine := caps_low11_high13_fourteen_nine_excluded
    width rows hc base hb k11 hentry h13one hx
  exact ⟨prior.1,below_nine _ prior.2.1 nine⟩

#print axioms prefix_trace
#print axioms caps_low11_high13_fourteen_nine_excluded
#print axioms caps_low11_high13_fourteen_seventh_sharp
end W20ScalarT240.Terminal13FourteenNine
