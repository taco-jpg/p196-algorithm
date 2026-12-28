import P196.W20ScalarT240.Terminal13FifteenSourceActual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13FifteenSource
open ExceptionalPrefix ColumnNormalization ActualPrefixForward Terminal76Boundary
  Terminal13FifteenSeventh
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
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤15) : base+t<240 := by omega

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

private theorem selected_row14 (i : Fin 2) (y : Fin 19) (e b : Fin 2) (r : Nat)
    (h : EarlySelection i.val y.val e.val b.val r) :
    row14 i y e=[17,12,12,17,5,8+9*i.val,9*i.val] := by
  rcases h with h | h
  · have ii : i=(0 : Fin 2) := Fin.ext h.1
    have yy : y=(9 : Fin 19) := Fin.ext h.2.1
    have ee : e=(1 : Fin 2) := Fin.ext h.2.2.1
    subst i
    subst y
    subst e
    rfl
  · have ii : i=(1 : Fin 2) := Fin.ext h.1
    have ee : e=(0 : Fin 2) := Fin.ext h.2.2.1
    subst i
    subst e
    rcases h.2.1 with y4 | y9
    · have yy : y=(4 : Fin 19) := Fin.ext y4
      subst y
      rfl
    · have yy : y=(9 : Fin 19) := Fin.ext y9
      subst y
      rfl

private def boundary14 (base : Nat) (i : Fin 2) : List Nat :=
  [17,12,12,17,5,8+9*i.val,9*i.val,scalar (base+14)]

private theorem boundary_mismatch (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 2) :
    ((step 14 (boundary14 base i) (scalarCarry (base+14))).take 8).getD 7 0≠
      scalar (base+15) := by
  rcases hb with rfl | rfl | rfl
  all_goals
    revert i
    decide +kernel

private theorem width_eight_excluded
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) : False := by
  obtain ⟨i,y,e,b,c,d,p⟩ :=
    caps_low11_high13_fifteen_source_profile 8 rows hc base hb k11 hentry h13one hv
  have value15 : (rows.getD (base+15) []).getD 6 0=(row15 i y e b).getD 6 0 :=
    take_value (rows.getD (base+15) []) (row15 i y e b) 7 6 (by decide) p.prior.q15
  have small : (row15 i y e b).getD 6 0=7 ∨ (row15 i y e b).getD 6 0=8 := by
    rcases p.prior.selected with h | h
    · exact Or.inl (value15.symm.trans h.1)
    · exact Or.inr (value15.symm.trans h.1)
  have shape := selected_row14 i y e b _
    (early_selection i y e b p.prior.gate13 small)
  have q14seven : (rows.getD (base+14) []).take 7=
      [17,12,12,17,5,8+9*i.val,9*i.val] := p.prior.q14.trans shape
  have edge14 := actual_edge 8 rows hc (base+14) (phase_lt base 14 hb (by decide))
  have len14 := (edge_ports 8 (base+14) _ _ edge14).1
  have tail14 := caps_scalar_tail 8 rows hc (base+14) (phase_lt base 14 hb (by decide))
  change (rows.getD (base+14) []).getD 7 0=scalar (base+14) at tail14
  have q14eight : (rows.getD (base+14) []).take 8=boundary14 base i := by
    simpa only [q14seven,tail14,boundary14,List.cons_append,List.nil_append] using
      (take_succ_getD (rows.getD (base+14) []) 7 (by rw [len14]; decide))
  obtain ⟨A,AA,forward14⟩ := caps_forward_prefix 8 rows hc base hb
    14 (by decide) 8 (by decide) (by decide) 8 (by decide)
  have acut : A.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 8 := AA
  have boundary := highCarryAt_length (rows.getD (base+14) []) (scalarCarry (base+14))
  rw [len14] at boundary
  have aval : A.val=scalarCarry (base+14) := acut.trans boundary
  have q15eight : (rows.getD (base+15) []).take 8=
      (step 14 (boundary14 base i) (scalarCarry (base+14))).take 8 := by
    change (rows.getD (base+15) []).take 8=
      (step 14 ((rows.getD (base+14) []).take 8) A.val).take 8 at forward14
    simpa only [q14eight,aval] using forward14
  have value : (rows.getD (base+15) []).getD 7 0=
      ((step 14 (boundary14 base i) (scalarCarry (base+14))).take 8).getD 7 0 :=
    take_value _ _ 8 7 (by decide) q15eight
  have tail15 := caps_scalar_tail 8 rows hc (base+15) (phase_lt base 15 hb (by decide))
  change (rows.getD (base+15) []).getD 7 0=scalar (base+15) at tail15
  exact boundary_mismatch base hb i (value.symm.trans tail15)

private theorem width_eight_of_not_nine (width : Nat)
    (lower : 8≤width) (upper : ¬9≤width) : width=8 := by omega

theorem caps_low11_high13_fifteen_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) : 9≤width := by
  have hw8 := caps_low11_high13_fifteen_width_eight
    width rows hc base hb k11 hentry h13one hv
  by_cases hw9 : 9≤width
  · exact hw9
  · have eq8 := width_eight_of_not_nine width hw8 hw9
    subst width
    exact False.elim (width_eight_excluded rows hc base hb k11 hentry h13one hv)

#print axioms boundary_mismatch
#print axioms caps_low11_high13_fifteen_width_nine
end W20ScalarT240.Terminal13FifteenSource
