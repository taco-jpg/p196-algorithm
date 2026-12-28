import P196.W20ScalarT240.Terminal11LowSixthAlgebra
import P196.W20ScalarT240.Terminal13LowFifthActual

namespace W20ScalarT240.Terminal11LowSixth
open ColumnNormalization ActualPrefixForward ExceptionalPrefix Terminal76Boundary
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

private theorem take_six_from_five (q : List Nat) (hq : 6≤q.length) :
    q.take 6=q.take 5 ++ [q.getD 5 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q => rfl

theorem caps_low11_template
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ j : Fin 4,
      (rows.getD (base+11) []).take 5=prefix11 k.val j.val ∧
      highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 5=sourceCut k.val j.val ∧
      (rows.getD (base+12) []).take 5=prefix12 k.val j.val := by
  obtain ⟨j,y,a,_b,_c,_d,_yy,aa,_ba,_ca,_da,q11,_h11,_h13,p,_q13,_q14,_q15,_h14⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase11_zero_five_good_profile
      width rows hc base hb hw k hentry
  rcases p with p | p | p | p
  · rcases p with ⟨j1,y11,ak,q12⟩
    refine ⟨0,?_,?_,?_⟩
    · simpa [prefix11,Terminal11ZeroFiveFifth.offset,j1,y11] using q11
    · simpa [sourceCut] using aa.symm.trans ak
    · simpa [prefix12] using q12
  · rcases p with ⟨j1,ys,ak,q12⟩
    refine ⟨1,?_,?_,?_⟩
    · simpa [prefix11,Terminal11ZeroFiveFifth.offset,j1,ys] using q11
    · simpa [sourceCut] using aa.symm.trans ak
    · simpa [prefix12] using q12
  · rcases p with ⟨j2,y1,ak,q12⟩
    refine ⟨2,?_,?_,?_⟩
    · simpa [prefix11,Terminal11ZeroFiveFifth.offset,j2,y1] using q11
    · simpa [sourceCut] using aa.symm.trans ak
    · simpa [prefix12] using q12
  · rcases p with ⟨j2,ys,ak,q12⟩
    refine ⟨3,?_,?_,?_⟩
    · simpa [prefix11,Terminal11ZeroFiveFifth.offset,j2,ys] using q11
    · simpa [sourceCut] using aa.symm.trans ak
    · simpa [prefix12] using q12

theorem caps_low11_sixth_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ∃ j : Fin 4, ∃ z : Fin 19, ∃ a b c : Fin 2,
      (rows.getD (base+11) []).take 6=prefix11 k.val j.val ++ [z.val] ∧
      z.val=(rows.getD (base+11) []).getD 5 0 ∧
      a.val=highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 6 ∧
      b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
      c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5 ∧
      HighProfile k.val j.val z.val a.val b.val c.val
        ((rows.getD (base+12) []).take 6) ((rows.getD (base+13) []).take 5) := by
  obtain ⟨j,q11five,cut5,_q12five⟩ := caps_low11_template width rows hc base hb (by omega) k hentry
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  let z := (rows.getD (base+11) []).getD 5 0
  have q11 : (rows.getD (base+11) []).take 6=prefix11 k.val j.val ++ [z] := by
    rw [take_six_from_five _ (by rw [ports11.1]; exact hw),q11five]
  have zb : z≤18 := ports11.2.2.1 z (List.mem_of_mem_take (by rw [q11]; simp))
  let Z : Fin 19 := ⟨z,by omega⟩
  obtain ⟨a,aa,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 6 := aa
  have q12 : (rows.getD (base+12) []).take 6=row12 k j Z a := by
    change (rows.getD (base+12) []).take 6=
      (step 11 ((rows.getD (base+11) []).take 6) a.val).take 6 at e11
    simpa only [q11,row12] using e11
  obtain ⟨b,ba,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 6 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 := ba
  have q13 : (rows.getD (base+13) []).take 5=row13 k j Z a b := by
    change (rows.getD (base+13) []).take 5=
      (step 12 ((rows.getD (base+12) []).take 6) b.val).take 5 at e12
    simpa only [q12,row13] using e12
  let c0 := highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5
  have cb : c0≤1 := ports13.2.2.2.2.1 5
  let C : Fin 2 := ⟨c0,by omega⟩
  have rec11 := highCarryAt_eq (rows.getD (base+11) [])
    (scalarCarry (base+11)) 5 (by rw [ports11.1]; omega)
  rw [←acut] at rec11
  have gate11 : (Z.val+a.val)/10=sourceCut k.val j.val := rec11.symm.trans cut5
  have cover := Terminal13LowFifth.caps_phase13_low_fifth_cover
    width rows hc base hb (by omega) k hentry
  rw [h13one] at cover
  have gate13 : Terminal13LowFifth.FifthCover 1 ((row13 k j Z a b).getD 4 0) C.val := by
    rw [←q13,take_getD _ 5 4 (by decide)]
    exact cover
  have result := high_certificate k j Z a b C gate11 gate13
  refine ⟨j,Z,a,b,C,q11,rfl,acut,bcut,rfl,?_⟩
  simpa only [q12,q13] using result

theorem caps_phase13_one_fifth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ((rows.getD (base+13) []).take 5=[8,6,6,8,12] ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=1) ∨
    ((rows.getD (base+13) []).take 5=[8,6,6,8,13] ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=0) := by
  obtain ⟨j,z,a,b,c,_q11,_zz,_aa,_ba,ca,p⟩ :=
    caps_low11_sixth_high_profile width rows hc base hb hw k hentry h13one
  simpa only [ca] using high_tail_thirteen k.val j.val b.val c.val _ _ p.2

#print axioms caps_low11_template
#print axioms caps_low11_sixth_high_profile
#print axioms caps_phase13_one_fifth_refined
end W20ScalarT240.Terminal11LowSixth
