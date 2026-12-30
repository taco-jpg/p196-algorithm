import P196.W20ScalarT240.Terminal13SevenNineIncomingAlgebra
import P196.W20ScalarT240.Terminal11ZeroFiveFifthClosed
import P196.W20ScalarT240.Terminal13SevenNineTenNextActual

namespace W20ScalarT240.Terminal13SevenNineIncoming
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤13) : base+s<240 := by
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

private theorem extend_five (q head : List Nat) (hq : 8≤q.length)
    (hp : q.take 5=head) :
    q.take 8=head ++ [q.getD 5 0,q.getD 6 0,q.getD 7 0] := by
  have t5 := take_succ_getD q 5 (by omega)
  have t6 := take_succ_getD q 6 (by omega)
  have t7 := take_succ_getD q 7 (by omega)
  rw [t6,t5,hp] at t7
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using t7

private theorem source_shape (k j y a : Nat) (q : List Nat)
    (h : Terminal11ZeroFiveFifthClosed.SourceCase k j y a q) :
    ∃ J I : Fin 2, q=[3,14,1+9*k,5+9*J.val,3+9*I.val] := by
  rcases h with h | h | h | h
  · exact ⟨0,0,h.2.2.2⟩
  · exact ⟨0,1,h.2.2.2⟩
  · exact ⟨1,0,h.2.2.2⟩
  · exact ⟨1,1,h.2.2.2⟩

private theorem four_large (x a c n : Nat)
    (h : Terminal13SevenNineTenEleven.FourCases x a c n) : 16≤x := by
  rcases h with h | h | h | h <;> omega

private theorem scalar_thirteen_ne_nine (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : scalar (base+13)≠9 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- Canonical width6 plus the original physical phase13 tail supplies
width7 for this caller. No hypothesis on phase17 sixth is used. -/
private theorem caller_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) : 7≤width := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  by_cases hw7 : 7≤width
  · exact hw7
  · have eq6 : width=6 := by omega
    subst width
    have tail := caps_scalar_tail 6 rows hc (base+13) (phase_lt base 13 hb (by decide))
    change (rows.getD (base+13) []).getD 5 0=scalar (base+13) at tail
    exact False.elim (scalar_thirteen_ne_nine base hb (tail.symm.trans hsixth))

/-- The original moving12 edge retains its actual cut6, cut7 and cut8.
The two middle input coefficients are constrained before the next image
coefficient is bounded. -/
theorem caps_low11_phase13_seven_nine_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ((rows.getD (base+12) []).getD 5 0=4 ∨
      (rows.getD (base+12) []).getD 5 0=13) ∧
    ((rows.getD (base+12) []).getD 6 0=5 ∨
      (rows.getD (base+12) []).getD 6 0=14) ∧
    (rows.getD (base+13) []).getD 6 0≤15 := by
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤8) hw
  obtain ⟨j,y,a0,b0,c0,d0,_yv,_aa,_ba,_ca,_da,_q11,_h11,_h13,
      old,_q13,_q14,_q15,_h14⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase11_zero_five_good_profile
      width rows hc base hb hw5 k11 hentry
  obtain ⟨J,I,q12five⟩ := source_shape k11.val j.val y.val a0.val
    ((rows.getD (base+12) []).take 5) old
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let p0 := (rows.getD (base+12) []).getD 5 0
  let q0 := (rows.getD (base+12) []).getD 6 0
  let r0 := (rows.getD (base+12) []).getD 7 0
  have q12eight0 : (rows.getD (base+12) []).take 8=source12 k11 J I p0 q0 r0 := by
    exact extend_five (rows.getD (base+12) []) _
      (by rw [ports.1]; exact hw) q12five
  have pb : p0≤18 := ports.2.2.1 p0
    (List.mem_of_mem_take (by rw [q12eight0]; simp [source12]))
  have qb : q0≤18 := ports.2.2.1 q0
    (List.mem_of_mem_take (by rw [q12eight0]; simp [source12]))
  have rb : r0≤18 := ports.2.2.1 r0
    (List.mem_of_mem_take (by rw [q12eight0]; simp [source12]))
  let P : Fin 19 := ⟨p0,Nat.lt_succ_of_le pb⟩
  let Q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  let R : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q12eight : (rows.getD (base+12) []).take 8=
      source12 k11 J I P.val Q.val R.val := q12eight0
  let B : Fin 2 := ⟨highCarryAt (rows.getD (base+12) [])
      (scalarCarry (base+12)) 6,Nat.lt_succ_of_le (ports.2.2.2.2.1 6)⟩
  let C : Fin 2 := ⟨highCarryAt (rows.getD (base+12) [])
      (scalarCarry (base+12)) 7,Nat.lt_succ_of_le (ports.2.2.2.2.1 7)⟩
  have bcut : B.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 := rfl
  have ccut : C.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 := rfl
  obtain ⟨D,dd,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : D.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 := dd
  have q13seven : (rows.getD (base+13) []).take 7=
      image13 k11 J I P.val Q.val R.val D.val := by
    change (rows.getD (base+13) []).take 7=
      (step 12 ((rows.getD (base+12) []).take 8) D.val).take 7 at forward12
    simpa only [q12eight,image13] using forward12
  have value6 : (rows.getD (base+12) []).getD 6 0=Q.val :=
    take_value _ _ 8 6 (by decide) q12eight
  have value7 : (rows.getD (base+12) []).getD 7 0=R.val :=
    take_value _ _ 8 7 (by decide) q12eight
  have rec6 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6=
      ((rows.getD (base+12) []).getD 6 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw)
  have rec7 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7=
      ((rows.getD (base+12) []).getD 7 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8)/10 :=
    highCarryAt_eq _ _ 7
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw)
  rw [value6,←bcut,←ccut] at rec6
  rw [value7,←ccut,←dcut] at rec7
  have five : (image13 k11 J I P.val Q.val R.val D.val).getD 4 0=7 :=
    (take_value _ _ 7 4 (by decide) q13seven).symm.trans hfifth
  have six : (image13 k11 J I P.val Q.val R.val D.val).getD 5 0=9 :=
    (take_value _ _ 7 5 (by decide) q13seven).symm.trans hsixth
  have selected := incoming_upper k11 J I P Q R B C D rec6 rec7 five six
  refine ⟨selected.1,selected.2.1,?_⟩
  rw [take_value _ _ 7 6 (by decide) q13seven]
  exact selected.2.2

/-- The whole low13 fifth7/sixth9 branch is incompatible with its own
incoming phase12 image and accepted outgoing seventh16/18 cover. -/
theorem caps_low11_phase13_seven_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) : False := by
  have hw7 := caller_width_seven width rows hc base hb k11 hentry hsixth
  have hw8 := Terminal13SevenNineTenNext.caps_low11_phase13_seven_nine_width_eight
    width rows hc base hb hw7 k11 hentry hfifth hsixth
  have upper := (caps_low11_phase13_seven_nine_incoming_profile
    width rows hc base hb hw8 k11 hentry hfifth hsixth).2.2
  obtain ⟨x,a,b,c,d,e,p,selected⟩ :=
    Terminal13SevenNineTenEleven.caps_low11_phase13_seven_nine_four_profile
      width rows hc base hb hw7 k11 hentry hfifth hsixth
  have lower := four_large x.val a.val c.val
    ((rows.getD (base+17) []).getD 5 0) selected
  have upperX : x.val≤15 := by
    simpa only [p.xval] using upper
  exact (Nat.not_succ_le_self 15) (Nat.le_trans lower upperX)

#print axioms caps_low11_phase13_seven_nine_incoming_profile
#print axioms caps_low11_phase13_seven_nine_excluded
end W20ScalarT240.Terminal13SevenNineIncoming
