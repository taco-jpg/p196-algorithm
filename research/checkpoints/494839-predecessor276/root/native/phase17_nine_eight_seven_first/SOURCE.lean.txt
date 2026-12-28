import P196.W20ScalarT240.Terminal21FifteenFourthActual

/-! A new six-coefficient obstruction on the phase17 third6/fourth9 route.
The four actual omitted suffixes remain separate. -/
namespace W20ScalarT240.Terminal17NineEightSeven
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,9,8,7] a.val).take 6
def row19 (a b : Fin 2) : List Nat :=
  (step 18 (row18 a) b.val).take 6
def row20 (a b c : Fin 2) : List Nat :=
  (step 19 (row19 a b) c.val).take 6
def row21 (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 a b c) d.val).take 5

theorem seventeen_trace : ∀ a b c d : Fin 2,
    row18 a=[1,15,12,18,16,14+a.val] ∧
    row19 a b=[6,7,9,12,16,12+a.val] ∧
    row20 a b c=[12,15,9,5,14,5+2*a.val+c.val] ∧
    row21 a b c d=[9,5,15,10,10+2*a.val+c.val] := by
  decide +kernel

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_phase17_1076987_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+17) []).take 6=[10,7,6,9,8,7]) : False := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have q18 : (rows.getD (base+18) []).take 6=row18 a := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at e17
    simpa only [hentry,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have q19 : (rows.getD (base+19) []).take 6=row19 a b := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) b.val).take 6 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have q20 : (rows.getD (base+20) []).take 6=row20 a b c := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) c.val).take 6 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have q21raw : (rows.getD (base+21) []).take 5=row21 a b c d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at e20
    simpa only [q20,row21] using e20
  have q21 : (rows.getD (base+21) []).take 5=[9,5,15,10,10+2*a.val+c.val] :=
    q21raw.trans (seventeen_trace a b c d).2.2.2
  have q21three : (rows.getD (base+21) []).take 3=[9,5,15] := by
    have h : ((rows.getD (base+21) []).take 5).take 3=[9,5,15] :=
      congrArg (fun q : List Nat => q.take 3) q21
    simpa only [List.take_take] using h
  have fourth : (rows.getD (base+21) []).getD 3 0=10 := by
    have h : ((rows.getD (base+21) []).take 5).getD 3 0=10 :=
      congrArg (fun q : List Nat => q.getD 3 0) q21
    rw [take_getD _ 5 3 (by decide)] at h
    exact h
  have fifth : (rows.getD (base+21) []).getD 4 0=10+2*a.val+c.val := by
    have h : ((rows.getD (base+21) []).take 5).getD 4 0=10+2*a.val+c.val :=
      congrArg (fun q : List Nat => q.getD 4 0) q21
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have cover := Terminal21FifteenFourth.caps_phase21_fifteen_fourth_cover
    width rows hc base hb (by omega) q21three
  rw [fourth] at cover
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=0 := by
    rcases cover with p | p | p | p <;> omega
  have len21 := (edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))).1
  have rec21 := highCarryAt_eq (rows.getD (base+21) [])
    (scalarCarry (base+21)) 4 (by rw [len21]; omega)
  rw [cut21,fifth] at rec21
  omega

#print axioms seventeen_trace
#print axioms caps_phase17_1076987_excluded
end W20ScalarT240.Terminal17NineEightSeven
