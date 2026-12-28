import P196.W20ScalarT240.Terminal13SevenSixthResidual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal13SevenFourteen
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal13SevenSixthResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The two adjacent quotient constraints refer to the same source12 word. -/
theorem fourteen_inputs (k j i : Fin 2) (p q : Fin 19) (b c : Fin 2)
    (hp : p.val=4 ∨ p.val=13) (cut6 : b.val=(q.val+c.val)/10)
    (h : (image6 k j i p.val q.val c.val).getD 5 0=14) :
    p.val=4 ∧ q.val=9 ∧ b.val=1 ∧ c.val=1 := by
  have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have qb : q.val≤18 := Nat.le_of_lt_succ q.isLt
  rw [image6_value,←cut6] at h
  rcases hp with hp | hp
  · rw [hp] at h
    have low : (4+i.val)/10=0 := by omega
    have high : (4+b.val)%10=4+b.val := by omega
    rw [low,Nat.add_zero,high] at h
    have modq : q.val%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have b1 : b.val=1 := by omega
    have q9 : q.val=9 := by omega
    have c1 : c.val=1 := by omega
    exact ⟨hp,q9,b1,c1⟩
  · rw [hp] at h
    have high : (13+b.val)%10≤4 := by
      have bound : ∀ z : Fin 2, (13+z.val)%10≤4 := by decide +kernel
      exact bound b
    have low : (q.val+(13+i.val)/10)%10≤9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega

private theorem bit_cases : ∀ i : Fin 2, i=0 ∨ i=1 := by
  decide +kernel

theorem selected_low_exit (k j i : Fin 2) (l : Nat) (hl : l≤1) :
    (norm (source7 k j i 4 9) l).2=0 := by
  have lc : l=0 ∨ l=1 := by omega
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;>
    rcases lc with rfl | rfl <;> rfl

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤13) : base+s<240 := by omega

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

/-- Both selected source carries remain the genuine cuts6 and7. -/
theorem caps_low11_phase13_seven_fourteen_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=14) :
    ∃ J I : Fin 2,
      (rows.getD (base+12) []).take 7=source7 k11 J I 4 9 ∧
      highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6=1 ∧
      highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7=1 := by
  have hw := caps_low11_phase13_seven_width_seven width rows hc base hb k11 hentry hfifth
  obtain ⟨J,I,P,B,q12six,_pv,bcut,pp⟩ :=
    caps_low11_phase13_seven_incoming width rows hc base hb k11 hentry hfifth
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc _ (phase_lt base 12 hb (by decide)))
  let q0 := (rows.getD (base+12) []).getD 6 0
  have q12seven0 : (rows.getD (base+12) []).take 7=source7 k11 J I P.val q0 := by
    rw [take_succ_getD _ 6
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q12six]
    rfl
  have qb : q0≤18 := ports.2.2.1 q0
    (List.mem_of_mem_take (by rw [q12seven0]; simp [source7]))
  let Q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  have q12seven : (rows.getD (base+12) []).take 7=source7 k11 J I P.val Q.val := q12seven0
  obtain ⟨C,cc,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 7 (by decide) hw 6 (by decide)
  have ccut : C.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 := cc
  have q13six : (rows.getD (base+13) []).take 6=image6 k11 J I P.val Q.val C.val := by
    change (rows.getD (base+13) []).take 6=
      (step 12 ((rows.getD (base+12) []).take 7) C.val).take 6 at forward12
    simpa only [q12seven,image6] using forward12
  have value6 : (rows.getD (base+12) []).getD 6 0=Q.val := rfl
  have rec6 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6=
      ((rows.getD (base+12) []).getD 6 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
  have cut6 : B.val=(Q.val+C.val)/10 := by
    rw [value6,←ccut,←bcut] at rec6
    exact rec6
  have value : (image6 k11 J I P.val Q.val C.val).getD 5 0=14 :=
    (take_value (rows.getD (base+13) []) (image6 k11 J I P.val Q.val C.val)
      6 5 (by decide) q13six).symm.trans hsixth
  obtain ⟨p4,q9,b1,c1⟩ := fourteen_inputs k11 J I P Q B C pp cut6 value
  have fixed : (rows.getD (base+12) []).take 7=source7 k11 J I 4 9 := by
    simpa only [p4,q9] using q12seven
  exact ⟨J,I,fixed,bcut.symm.trans b1,ccut.symm.trans c1⟩

private theorem moving_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+12)-1=base+11 ∧ (base+11+1)%240=base+12 ∧
    (base+12+1)%240=base+13 ∧ base+11<240 ∧ base+12<240 ∧
    clock ((base+12)-1)=0 ∧ advance ((base+12)-1)≠1 ∧
    clock (base+12)=1 ∧ advance (base+12)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem scalar_twelve_ne_nine (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : scalar (base+12)≠9 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- The high-cut alternative is the accepted ordinary moving12 trap.
No actual-row witness or scalar endpoint is replaced. -/
theorem caps_low11_phase13_seven_fourteen_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=14) :
    8≤width ∧ highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 := by
  have hw7 := caps_low11_phase13_seven_width_seven width rows hc base hb k11 hentry hfifth
  obtain ⟨J,I,q12,h6,h7⟩ :=
    caps_low11_phase13_seven_fourteen_incoming width rows hc base hb k11 hentry hfifth hsixth
  have value7 : (rows.getD (base+12) []).getD 6 0=9 := by
    have h := take_value (rows.getD (base+12) []) (source7 k11 J I 4 9)
      7 6 (by decide) q12
    exact h
  have hw8 : 8≤width := by
    by_cases hn : 8≤width
    · exact hn
    · have ew : width=7 := by omega
      subst width
      have tail := caps_scalar_tail 7 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 6 0=scalar (base+12) at tail
      exact False.elim (scalar_twelve_ne_nine base hb (tail.symm.trans value7))
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc _ (phase_lt base 13 hb (by decide)))
  have cb := ports13.2.2.2.2.1 6
  have choices : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 ∨
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 := by omega
  refine ⟨hw8,?_⟩
  rcases choices with zero | one
  · exact zero
  · obtain ⟨prev,next11,next12,lt11,lt12,clockA,advanceA,clockB,advanceB⟩ :=
      moving_phases base hb
    have edgeA0 := actual_edge width rows hc (base+11) lt11
    have edgeA : edgeB width ((base+12)-1) (rows.getD (base+11) [])
        (rows.getD (base+12) [])=true := by
      simpa only [prev,next11] using edgeA0
    have edgeB0 := actual_edge width rows hc (base+12) lt12
    have edgeB' : edgeB width (base+12) (rows.getD (base+12) [])
        (rows.getD (base+13) [])=true := by
      simpa only [next12] using edgeB0
    have low : lowCarryAt (rows.getD (base+12) [])
        (leftLow (base+12) (cut (base+12))) 7=0 := by
      change (norm ((rows.getD (base+12) []).take 7)
        (leftLow (base+12) (cut (base+12)))).2=0
      rw [q12]
      exact selected_low_exit k11 J I _ (leftLow_le_one _ _)
    have ports12 := edge_ports width (base+12) _ _ edgeB'
    have previous : highDigitAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6=0 := by
      rw [highDigitAt_eq _ _ 6
        (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7)]
      change ((rows.getD (base+12) []).getD 6 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7)%10=0
      rw [value7,h7]
    have nextCut : highCarryAt (rows.getD (base+13) [])
        (scalarCarry ((base+12+1)%240)) (7-1)=1 := by
      simpa only [next12] using one
    exact False.elim (MovingColumnTrap.moving_no_trap width (base+12)
      (rows.getD (base+11) []) (rows.getD (base+12) []) (rows.getD (base+13) [])
      edgeA edgeB' clockA advanceA clockB advanceB
      7 (by decide) hw7 low h7 nextCut previous)

#print axioms fourteen_inputs
#print axioms selected_low_exit
#print axioms caps_low11_phase13_seven_fourteen_incoming
#print axioms caps_low11_phase13_seven_fourteen_cut_zero
end W20ScalarT240.Terminal13SevenFourteen
