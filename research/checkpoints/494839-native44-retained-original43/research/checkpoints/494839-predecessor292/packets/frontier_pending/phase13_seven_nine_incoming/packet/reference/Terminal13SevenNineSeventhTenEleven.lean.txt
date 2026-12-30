import P196.W20ScalarT240.Terminal13SevenNineSeventhClosed
import P196.W20ScalarT240.Terminal17SixEightElevenTwelveExcluded
import P196.W20ScalarT240.Terminal17SixEightElevenTenElevenActual

namespace W20ScalarT240.Terminal13SevenNineTenEleven
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def FourCases (x a c n : Nat) : Prop :=
  (x=16 ∧ a=0 ∧ c=0 ∧ n=10) ∨
  (x=16 ∧ a=0 ∧ c=1 ∧ n=11) ∨
  (x=18 ∧ a=0 ∧ c=1 ∧ n=10) ∨
  (x=18 ∧ a=1 ∧ c=0 ∧ n=11)

theorem refined_remove_twelve (x a c n : Nat)
    (h : Terminal13SevenNineSeventh.Refined x a c n) (hne : n≠12) :
    FourCases x a c n := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact False.elim (hne h.2.2.2)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact False.elim (hne h.2.2.2)

private theorem four_values (x a c n : Nat) (h : FourCases x a c n) :
    n=10 ∨ n=11 := by
  rcases h with h | h | h | h <;> omega

private theorem sixteen_zero (x a c n : Nat) (h : FourCases x a c n)
    (hx : x=16) : a=0 := by
  rcases h with h | h | h | h <;> omega

private theorem eighteen_one_zero (x a c n : Nat) (h : FourCases x a c n)
    (hx : x=18) (ha : a=1) : c=0 := by
  rcases h with h | h | h | h <;> omega

private theorem phase_lt (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : base+17<240 := by omega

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

private theorem actual17_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (n : Nat)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11])
    (hn : (rows.getD (base+17) []).getD 5 0=n) :
    (rows.getD (base+17) []).take 6=[10,7,6,8,11,n] := by
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base hb))
  calc
    _ = (rows.getD (base+17) []).take 5 ++
        [(rows.getD (base+17) []).getD 5 0] :=
      take_succ_getD _ 5
        (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
    _ = [10,7,6,8,11,n] := by
      rw [q17,hn]
      rfl

theorem caps_low11_phase13_seven_nine_four_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2,
      Terminal13SevenNineSeventh.ActualProfile rows base x a b c d e ∧
      FourCases x.val a.val c.val ((rows.getD (base+17) []).getD 5 0) := by
  obtain ⟨x,a,b,c,d,e,p,old⟩ :=
    Terminal13SevenNineSeventh.caps_low11_phase13_seven_nine_seventh_refined
      width rows hc base hb hw k11 hentry hfifth hsixth
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  obtain ⟨oldD,_oldCut,_q13,_q14,_q15,_q16,q17five⟩ := p.prior13
  have hne : (rows.getD (base+17) []).getD 5 0≠12 := by
    intro hn
    have q17six := actual17_six width rows hc base hb hw6 12 q17five hn
    exact Terminal17SixEightElevenTwelve.caps_phase17_six_eight_eleven_twelve_excluded
      width rows hc base hb hw6 q17six
  exact ⟨x,a,b,c,d,e,p,refined_remove_twelve _ _ _ _ old hne⟩

structure JoinedProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (x : Fin 19) (a b c d e A B C D : Fin 2)
    (t : Fin 19) (E F G H : Fin 2) : Prop where
  early : Terminal13SevenNineSeventh.ActualProfile rows base x a b c d e
  selected : FourCases x.val a.val c.val ((rows.getD (base+17) []).getD 5 0)
  nval : (rows.getD (base+17) []).getD 5 0=10+i.val
  late : Terminal17SixEightElevenTenEleven.ActualProfile rows base i A B C D t E F G H

theorem caps_low11_phase13_seven_nine_joined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ∃ i : Fin 2, ∃ x : Fin 19, ∃ a b c d e A B C D : Fin 2,
      ∃ t : Fin 19, ∃ E F G H : Fin 2,
        JoinedProfile rows base i x a b c d e A B C D t E F G H := by
  obtain ⟨x,a,b,c,d,e,early,selected⟩ :=
    caps_low11_phase13_seven_nine_four_profile
      width rows hc base hb hw k11 hentry hfifth hsixth
  obtain ⟨i,nval⟩ : ∃ i : Fin 2,
      (rows.getD (base+17) []).getD 5 0=10+i.val := by
    rcases four_values _ _ _ _ selected with hn | hn
    · refine ⟨0,?_⟩
      change (rows.getD (base+17) []).getD 5 0=10
      exact hn
    · refine ⟨1,?_⟩
      change (rows.getD (base+17) []).getD 5 0=11
      exact hn
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  obtain ⟨oldD,_oldCut,_q13,_q14,_q15,_q16,q17five⟩ := early.prior13
  have q17six := actual17_six width rows hc base hb hw6 (10+i.val) q17five nval
  obtain ⟨A,B,C,D,t,E,F,G,H,late⟩ :=
    Terminal17SixEightElevenTenEleven.caps_phase17_six_eight_eleven_ten_eleven_profile
      width rows hc base hb hw6 i q17six
  exact ⟨i,x,a,b,c,d,e,A,B,C,D,t,E,F,G,H,{
    early := early, selected := selected, nval := nval, late := late }⟩

theorem caps_low11_phase13_seven_nine_sixteen_cut7_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (hseventh : (rows.getD (base+13) []).getD 6 0=16) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=0 := by
  obtain ⟨x,a,b,c,d,e,p,selected⟩ := caps_low11_phase13_seven_nine_four_profile
    width rows hc base hb hw k11 hentry hfifth hsixth
  exact p.acut.symm.trans
    (sixteen_zero _ _ _ _ selected (p.xval.trans hseventh))

theorem caps_low11_phase13_seven_nine_eighteen_high_cut15_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (hseventh : (rows.getD (base+13) []).getD 6 0=18)
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0 := by
  obtain ⟨x,a,b,c,d,e,p,selected⟩ := caps_low11_phase13_seven_nine_four_profile
    width rows hc base hb hw k11 hentry hfifth hsixth
  exact p.ccut.symm.trans
    (eighteen_one_zero _ _ _ _ selected
      (p.xval.trans hseventh) (p.acut.trans h13one))

#print axioms refined_remove_twelve
#print axioms caps_low11_phase13_seven_nine_four_profile
#print axioms caps_low11_phase13_seven_nine_joined_profile
#print axioms caps_low11_phase13_seven_nine_sixteen_cut7_zero
#print axioms caps_low11_phase13_seven_nine_eighteen_high_cut15_zero
end W20ScalarT240.Terminal13SevenNineTenEleven
