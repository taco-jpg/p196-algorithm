import P196.W20ScalarT240.Terminal13SevenNineSeventhActual
import P196.W20ScalarT240.Terminal17SixEightElevenNineExcluded

namespace W20ScalarT240.Terminal13SevenNineSeventh
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Refined (x a c n : Nat) : Prop :=
  (x=16 ∧ a=0 ∧ c=0 ∧ n=10) ∨
  (x=16 ∧ a=0 ∧ c=1 ∧ n=11) ∨
  (x=16 ∧ a=1 ∧ c=0 ∧ n=12) ∨
  (x=18 ∧ a=0 ∧ c=1 ∧ n=10) ∨
  (x=18 ∧ a=1 ∧ c=0 ∧ n=11) ∨
  (x=18 ∧ a=1 ∧ c=1 ∧ n=12)

theorem selected_remove_nine (x a c e n : Nat)
    (h : Selected x a c e n) (hne : n≠9) : Refined x a c n := by
  rcases h with h | h | h | h | h | h | h | h
  · exact False.elim (hne h.2.2.2.2)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact False.elim (hne h.2.2.2.2)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem refined_values (x a c n : Nat) (h : Refined x a c n) :
    (x=16 ∨ x=18) ∧ (n=10 ∨ n=11 ∨ n=12) := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem fifteen_impossible (x : Nat) (h : x=16 ∨ x=18) (hx : x=15) :
    False := by omega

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

theorem caps_low11_phase13_seven_nine_seventh_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2,
      ActualProfile rows base x a b c d e ∧
      Refined x.val a.val c.val ((rows.getD (base+17) []).getD 5 0) := by
  obtain ⟨x,a,b,c,d,e,p⟩ := caps_low11_phase13_seven_nine_seventh_profile
    width rows hc base hb hw k11 hentry hfifth hsixth
  have hne : (rows.getD (base+17) []).getD 5 0≠9 := by
    intro hn
    obtain ⟨oldD,_oldCut,_q13,_q14,_q15,_q16,q17five⟩ := p.prior13
    have ports17 := edge_ports width (base+17) _ _
      (actual_edge width rows hc (base+17) (phase_lt base hb))
    have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,11,9] := by
      calc
        _ = (rows.getD (base+17) []).take 5 ++ [(rows.getD (base+17) []).getD 5 0] :=
          take_succ_getD _ 5
            (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw)
        _ = [10,7,6,8,11,9] := by
          rw [q17five,hn]
          rfl
    exact Terminal17SixEightElevenNine.caps_phase17_six_eight_eleven_nine_excluded
      width rows hc base hb (Nat.le_trans (by decide : 6≤7) hw) q17six
  exact ⟨x,a,b,c,d,e,p,selected_remove_nine _ _ _ _ _ p.selected hne⟩

theorem caps_low11_phase13_seven_nine_seventh_two_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    ((rows.getD (base+13) []).getD 6 0=16 ∨
      (rows.getD (base+13) []).getD 6 0=18) ∧
    ((rows.getD (base+17) []).getD 5 0=10 ∨
      (rows.getD (base+17) []).getD 5 0=11 ∨
      (rows.getD (base+17) []).getD 5 0=12) := by
  obtain ⟨x,a,b,c,d,e,p,selected⟩ := caps_low11_phase13_seven_nine_seventh_refined
    width rows hc base hb hw k11 hentry hfifth hsixth
  simpa only [p.xval] using refined_values _ _ _ _ selected

theorem caps_low11_phase13_seven_nine_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (hseventh : (rows.getD (base+13) []).getD 6 0=15) : False := by
  have cover := (caps_low11_phase13_seven_nine_seventh_two_cover
    width rows hc base hb hw k11 hentry hfifth hsixth).1
  exact fifteen_impossible _ cover hseventh

#print axioms selected_remove_nine
#print axioms caps_low11_phase13_seven_nine_seventh_refined
#print axioms caps_low11_phase13_seven_nine_seventh_two_cover
#print axioms caps_low11_phase13_seven_nine_fifteen_excluded
end W20ScalarT240.Terminal13SevenNineSeventh
