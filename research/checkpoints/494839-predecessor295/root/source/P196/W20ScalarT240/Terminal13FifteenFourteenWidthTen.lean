import P196.W20ScalarT240.Terminal13FifteenFourteenIncomingActual

namespace W20ScalarT240.Terminal13FifteenFourteenIncoming
open ExceptionalPrefix ColumnNormalization ActualPrefixForward Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤19) : base+s<240 := by omega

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

private def boundary15 (base : Nat) (j : Fin 2) : List Nat :=
  [8,11,6,11,13,13,7,13+4*j.val,scalar (base+15)]

private def boundary16 (base : Nat) (j : Fin 2) : List Nat :=
  (step 15 (boundary15 base j) (scalarCarry (base+15))).take 9

private def boundary17small (base : Nat) (j : Fin 2) : List Nat :=
  (step 16 (boundary16 base j) (scalarCarry (base+16))).take 8

private def boundary17 (base : Nat) (j : Fin 2) : List Nat :=
  boundary17small base j ++ [scalar (base+17)]

private def boundary18 (base : Nat) (j : Fin 2) : List Nat :=
  (step 17 (boundary17 base j) (scalarCarry (base+17))).take 9

private def boundary19 (base : Nat) (j : Fin 2) : List Nat :=
  (step 18 (boundary18 base j) (scalarCarry (base+18))).take 9

/-- Six physical endpoint cells, with the scalar restored after the
moving phase16 crop. The actual phase19 scalar disagrees in every cell
that satisfies the two preceding physical carry equations. -/
private theorem boundary_mismatch (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ∀ j : Fin 2,
      (scalar (base+13)+scalarCarry (base+13))/10=0 →
      (scalar (base+15)+scalarCarry (base+15))/10=j.val →
      (boundary19 base j).getD 8 0≠scalar (base+19) := by
  rcases hb with rfl | rfl | rfl
  all_goals decide +kernel

private theorem last_cut (rows : List (List Nat)) (hc : capsB 9 rows=true)
    (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 8=
      (scalar t+scalarCarry t)/10 := by
  have ports := edge_ports 9 t _ _ (actual_edge 9 rows hc t ht)
  have tail := caps_scalar_tail 9 rows hc t ht
  change (rows.getD t []).getD 8 0=scalar t at tail
  have boundary := highCarryAt_length (rows.getD t []) (scalarCarry t)
  rw [ports.1] at boundary
  have link := highCarryAt_eq (rows.getD t []) (scalarCarry t) 8
    (by rw [ports.1]; decide)
  rw [tail,boundary] at link
  exact link

private theorem boundary_forward (rows : List (List Nat))
    (hc : capsB 9 rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤18) (r : Nat) (hr : r≤9-advance s)
    (p : List Nat) (hp : (rows.getD (base+s) []).take 9=p) :
    (rows.getD (base+(s+1)) []).take r=
      (step s p (scalarCarry (base+s))).take r := by
  have hs19 : s≤19 := Nat.le_trans hs (by decide : 18≤19)
  have hs52 : s≤52 := Nat.le_trans hs (by decide : 18≤52)
  have ports := edge_ports 9 (base+s) _ _
    (actual_edge 9 rows hc _ (phase_lt base s hb hs19))
  obtain ⟨a,aa,forward⟩ := caps_forward_prefix 9 rows hc base hb
    s hs52 9 (by decide) (by decide) r hr
  have acut : a.val=highCarryAt (rows.getD (base+s) [])
      (scalarCarry (base+s)) 9 := aa
  have boundary := highCarryAt_length (rows.getD (base+s) []) (scalarCarry (base+s))
  rw [ports.1] at boundary
  have aval : a.val=scalarCarry (base+s) := acut.trans boundary
  change (rows.getD (base+(s+1)) []).take r=
    (step s ((rows.getD (base+s) []).take 9) a.val).take r at forward
  simpa only [hp,aval] using forward

private theorem full_nine (rows : List (List Nat)) (hc : capsB 9 rows=true)
    (t : Nat) (ht : t<240) (p : List Nat)
    (hp : (rows.getD t []).take 8=p) :
    (rows.getD t []).take 9=p ++ [scalar t] := by
  have len := (edge_ports 9 t _ _ (actual_edge 9 rows hc t ht)).1
  have tail := caps_scalar_tail 9 rows hc t ht
  change (rows.getD t []).getD 8 0=scalar t at tail
  simpa only [hp,tail] using
    (take_succ_getD (rows.getD t []) 8 (by rw [len]; decide))

private theorem width_nine_excluded
    (rows : List (List Nat)) (hc : capsB 9 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) : False := by
  obtain ⟨j,_q13,cut13,_q14,q15eight,cut15⟩ :=
    caps_low11_high13_fifteen_fourteen_eighth_columns
      9 rows hc base hb k11 hentry h13one hv hx
  have gate13 : (scalar (base+13)+scalarCarry (base+13))/10=0 :=
    (last_cut rows hc _ (phase_lt base 13 hb (by decide))).symm.trans cut13
  have gate15 : (scalar (base+15)+scalarCarry (base+15))/10=j.val :=
    (last_cut rows hc _ (phase_lt base 15 hb (by decide))).symm.trans cut15
  have q15 : (rows.getD (base+15) []).take 9=boundary15 base j := by
    simpa only [boundary15,List.cons_append,List.nil_append] using
      (full_nine rows hc _ (phase_lt base 15 hb (by decide)) _ q15eight)
  have q16 : (rows.getD (base+16) []).take 9=boundary16 base j :=
    boundary_forward rows hc base hb 15 (by decide) 9 (by decide) _ q15
  have q17eight : (rows.getD (base+17) []).take 8=boundary17small base j :=
    boundary_forward rows hc base hb 16 (by decide) 8 (by decide) _ q16
  have q17 : (rows.getD (base+17) []).take 9=boundary17 base j :=
    full_nine rows hc _ (phase_lt base 17 hb (by decide)) _ q17eight
  have q18 : (rows.getD (base+18) []).take 9=boundary18 base j :=
    boundary_forward rows hc base hb 17 (by decide) 9 (by decide) _ q17
  have q19 : (rows.getD (base+19) []).take 9=boundary19 base j :=
    boundary_forward rows hc base hb 18 (by decide) 9 (by decide) _ q18
  have value : (rows.getD (base+19) []).getD 8 0=(boundary19 base j).getD 8 0 :=
    take_value _ _ 9 8 (by decide) q19
  have tail := caps_scalar_tail 9 rows hc (base+19) (phase_lt base 19 hb (by decide))
  change (rows.getD (base+19) []).getD 8 0=scalar (base+19) at tail
  exact boundary_mismatch base hb j gate13 gate15 (value.symm.trans tail)

private theorem width_nine_of_not_ten (width : Nat)
    (lower : 9≤width) (upper : ¬10≤width) : width=9 := by omega

theorem caps_low11_high13_fifteen_fourteen_width_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) : 10≤width := by
  have lower := Terminal13FifteenSource.caps_low11_high13_fifteen_width_nine
    width rows hc base hb k11 hentry h13one hv
  by_cases upper : 10≤width
  · exact upper
  · have size := width_nine_of_not_ten width lower upper
    subst width
    exact False.elim (width_nine_excluded rows hc base hb k11 hentry h13one hv hx)

#print axioms boundary_mismatch
#print axioms caps_low11_high13_fifteen_fourteen_width_ten
end W20ScalarT240.Terminal13FifteenFourteenIncoming
