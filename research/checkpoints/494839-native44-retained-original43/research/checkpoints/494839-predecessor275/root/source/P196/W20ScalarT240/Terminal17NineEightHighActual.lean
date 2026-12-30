import P196.W20ScalarT240.Terminal17NineEightHighAlgebra
import P196.W20ScalarT240.Terminal21TripleFutureActual

/-! A SAME-row depth5 phase17 branch is excluded by its actual future cut24.
The phase21 triple supplier discharges that cut internally from original caps. -/
namespace W20ScalarT240.Terminal17NineEightHigh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_phase21_fifteen_eleven_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (j : Fin 2)
    (hentry : (rows.getD (base+21) []).take 4=[9,5,15,11+j.val]) : False := by
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 4 (by decide) hw 4 (by decide)
  have q22 : (rows.getD (base+22) []).take 4=later22 j a := by
    change (rows.getD (base+22) []).take 4=
      (step 21 ((rows.getD (base+21) []).take 4) a.val).take 4 at e21
    simpa only [hentry,later22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 4 (by decide) hw 4 (by decide)
  have q23 : (rows.getD (base+23) []).take 4=later23 j a b := by
    change (rows.getD (base+23) []).take 4=
      (step 22 ((rows.getD (base+22) []).take 4) b.val).take 4 at e22
    simpa only [q22,later23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 4 (by decide) hw 4 (by decide)
  have q24 : (rows.getD (base+24) []).take 4=later24 j a b c := by
    change (rows.getD (base+24) []).take 4=
      (step 23 ((rows.getD (base+23) []).take 4) c.val).take 4 at e23
    simpa only [q23,later24] using e23
  have checked := twenty_one_obstruction j a b c
  have q23three : (rows.getD (base+23) []).take 3=[16,11,4] := by
    have h : ((rows.getD (base+23) []).take 4).take 3=(later23 j a b).take 3 :=
      congrArg (fun q : List Nat => q.take 3) q23
    simpa only [List.take_take] using h.trans checked.1
  have profile := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
  have cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3=0 := by
    rcases profile.2.2.2.1 with p | p | p
    · exact p.2.2.2
    · have bad := q23three.symm.trans p.1
      simp at bad
    · have bad := q23three.symm.trans p.1
      simp at bad
  have value24 : (rows.getD (base+24) []).getD 3 0=(later24 j a b c).getD 3 0 := by
    have h : ((rows.getD (base+24) []).take 4).getD 3 0=
        (later24 j a b c).getD 3 0 :=
      congrArg (fun q : List Nat => q.getD 3 0) q24
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have lower : 10≤(rows.getD (base+24) []).getD 3 0 := by
    rw [value24]
    exact checked.2
  have len24 := (edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (by omega))).1
  have rec24 := highCarryAt_eq (rows.getD (base+24) [])
    (scalarCarry (base+24)) 3 (by rw [len24]; omega)
  rw [cut24] at rec24
  omega

theorem caps_phase17_107698_high_cut_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+17) []).take 5=[10,7,6,9,8])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1) :
    False := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := aa
  have a1 : a.val=1 := acut.trans hcut
  have q18 : (rows.getD (base+18) []).take 5=row18 := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [hentry,a1,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have q19 : (rows.getD (base+19) []).take 5=row19 b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have q20 : (rows.getD (base+20) []).take 5=row20 b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have q21 : (rows.getD (base+21) []).take 4=row21 b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  exact caps_phase21_fifteen_eleven_twelve_excluded width rows hc base hb (by omega)
    c (q21.trans (seventeen_return b c d))

theorem caps_phase17_107698_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+17) []).take 5=[10,7,6,9,8]) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0 := by
  have bound := (edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))).2.2.2.2.1 5
  by_cases h0 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0
  · exact h0
  · have h1 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1 := by omega
    exact False.elim (caps_phase17_107698_high_cut_excluded width rows hc base hb hw hentry h1)

#print axioms caps_phase21_fifteen_eleven_twelve_excluded
#print axioms caps_phase17_107698_high_cut_excluded
#print axioms caps_phase17_107698_cut_zero
end W20ScalarT240.Terminal17NineEightHigh
