import P196.Nondecimal.NeutralBands.Base26.CenterRigidity
import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-!
The missing carry-itinerary bridge in REPORT_213, section 5.
The earlier `Agent213.center_rigidity` proves only the extracted integer
equations. Here the hypotheses are the four actual center normalizations,
their complete carry words, and the prescribed boundary regrouping.
All digit and carry words are least significant first unless stated otherwise.
-/

namespace Paper213

open Agent120.Neutral

/-- All carries of the existing `norm`, including entry and terminal carry. -/
def carries (b : Nat) : List Nat → Nat → List Nat
  | [], c => [c]
  | v :: w, c => c :: carries b w ((v + c) / b)

/-- Exact schoolbook column equations, with the entire carry word retained. -/
def Columns (b : Nat) : List Nat → List Nat → List Nat → Prop
  | [], [], [_] => True
  | v :: w, d :: ds, c :: k :: ks =>
      d < b ∧ v + c = d + b * k ∧ Columns b w ds (k :: ks)
  | _, _, _ => False

theorem actual_columns (b : Nat) (hb : 0 < b) (w : List Nat) (c : Nat) :
    Columns b w (norm b w c).1 (carries b w c) := by
  induction w generalizing c with
  | nil => simp [Columns, norm, carries]
  | cons v w ih =>
      cases w with
      | nil =>
          simp only [norm, carries, Columns]
          exact ⟨Nat.mod_lt _ hb, (Nat.mod_add_div _ _).symm, trivial⟩
      | cons x xs =>
          simp only [norm, carries, Columns] at *
          exact ⟨Nat.mod_lt _ hb, (Nat.mod_add_div _ _).symm, ih _⟩

/-- Precisely REPORT_213 §5. Intermediate center words are most-significant-first.
The equalities use the repository's actual normalizer; the carry lists include
entry and terminal bits. Existential intermediate words avoid expanding the
four deterministic normalizations into one large expression. -/
def Itinerary (b a c d : Nat) : Prop :=
  ∃ w1 w2 w3 : List Nat,
  2 ≤ b ∧ a < b ∧ c < b ∧ d < b ∧
  w1 = (norm b (pairs [b-1,a,c,d]) 0).1.reverse ∧
  w2 = (b-1) :: (norm b (pairs w1) 1).1.reverse ∧
  w3 = (norm b (pairs w2) 0).1.reverse ∧
  carries b (pairs [b-1,a,c,d]) 0 = [0,1,0,0,1] ∧
  carries b (pairs w1) 1 = [1,0,1,1,0] ∧
  carries b (pairs w2) 0 = [0,1,1,1,1,1] ∧
  carries b (pairs w3) 1 = [1,1,0,0,0,0] ∧
  (norm b (pairs w3) 1).1.reverse = [b-1,a,c,d,0]

private theorem list_four (w : List Nat) (h : w.length = 4) :
    ∃ a b c d, w = [a,b,c,d] := by
  cases w with
  | nil => simp at h
  | cons a w => cases w with
    | nil => simp at h
    | cons b w => cases w with
      | nil => simp at h
      | cons c w => cases w with
        | nil => simp at h
        | cons d w =>
            have hw : w = [] := by simpa using h
            subst w
            exact ⟨a,b,c,d,rfl⟩

private theorem list_five (w : List Nat) (h : w.length = 5) :
    ∃ a b c d e, w = [a,b,c,d,e] := by
  cases w with
  | nil => simp at h
  | cons a w =>
      have hw : w.length = 4 := by simpa using h
      obtain ⟨b,c,d,e,rfl⟩ := list_four w hw
      exact ⟨a,b,c,d,e,rfl⟩

private theorem pairs_length (w : List Nat) : (pairs w).length = w.length := by
  simp [pairs]

private theorem finite_columns_rigidity
    (b a c d x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 z4 : Nat)
    (hb : 2 ≤ b)
    (C0 : Columns b (pairs [b-1,a,c,d]) [x3,x2,x1,x0] [0,1,0,0,1])
    (C1 : Columns b (pairs [x0,x1,x2,x3]) [y3,y2,y1,y0] [1,0,1,1,0])
    (C2 : Columns b (pairs [b-1,y0,y1,y2,y3]) [z4,z3,z2,z1,z0] [0,1,1,1,1,1])
    (C3 : Columns b (pairs [z0,z1,z2,z3,z4]) [0,d,c,a,b-1] [1,1,0,0,0,0]) :
    b = 26 ∧ a = 6 ∧ c = 14 ∧ d = 7 := by
  simp [pairs, Columns] at C0 C1 C2 C3
  have E0 : x0+1=d ∧ x3+1=d ∧ x1=a+c ∧ x2=a+c+1 := by
    clear C1 C2 C3
    omega
  clear C0
  have E1 : y0+1=2*d ∧ y3+1=2*d ∧ y1+b=2*(a+c)+2 ∧ y2+b=2*(a+c)+1 := by
    clear C2 C3
    omega
  clear C1 E0
  have E2 : z1+2*b=2*d+2*(a+c)+1 ∧ z2+3*b=4*(a+c)+5 ∧
      z3=z1 ∧ z0+1=2*d ∧ z4+2=2*d := by
    clear C3
    omega
  clear C2 E1
  have he := Agent213.center_rigidity (b : Int) (a : Int) (c : Int) (d : Int)
    (z1 : Int) (z2 : Int) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  omega

/-- Full carry-itinerary rigidity, including the previously missing bridge. -/
theorem itinerary_rigidity (b a c d : Nat) (h : Itinerary b a c d) :
    b = 26 ∧ a = 6 ∧ c = 14 ∧ d = 7 := by
  obtain ⟨w1,w2,w3,hb,ha,hc,hd,E1,E2,E3,h0,h1,h2,h3,hr⟩ := h
  have hb0 : 0 < b := by omega
  have L1 : w1.length = 4 := by
    rw [E1]
    simp [norm_length, pairs_length]
  have L2 : w2.length = 5 := by
    rw [E2]
    simp [norm_length, pairs_length, L1]
  have L3 : w3.length = 5 := by
    rw [E3]
    simp [norm_length, pairs_length, L2]
  have C0 := actual_columns b hb0 (pairs [b-1,a,c,d]) 0
  have C1 := actual_columns b hb0 (pairs w1) 1
  have C2 := actual_columns b hb0 (pairs w2) 0
  have C3 := actual_columns b hb0 (pairs w3) 1
  rw [h0] at C0
  rw [h1] at C1
  rw [h2] at C2
  rw [h3] at C3
  have R1 : (norm b (pairs [b-1,a,c,d]) 0).1 = w1.reverse := by
    simpa using (congrArg List.reverse E1).symm
  have R2 : (norm b (pairs w1) 1).1 = w2.tail.reverse := by
    simpa using (congrArg (fun w : List Nat => w.tail.reverse) E2).symm
  have R3 : (norm b (pairs w2) 0).1 = w3.reverse := by
    simpa using (congrArg List.reverse E3).symm
  have R4 : (norm b (pairs w3) 1).1 = [b-1,a,c,d,0].reverse := by
    simpa using congrArg List.reverse hr
  rw [R1] at C0
  rw [R2] at C1
  rw [R3] at C2
  rw [R4] at C3
  obtain ⟨x0,x1,x2,x3,H1⟩ := list_four w1 L1
  have Lt : w2.tail.length = 4 := by simp [List.length_tail, L2]
  obtain ⟨y0,y1,y2,y3,H2tail⟩ := list_four w2.tail Lt
  have H2 : w2 = [b-1,y0,y1,y2,y3] := by
    have hh : w2 = (b-1) :: w2.tail := by
      simp only [E2, List.tail_cons]
    rw [hh, H2tail]
  obtain ⟨z0,z1,z2,z3,z4,H3⟩ := list_five w3 L3
  rw [H1] at C0
  rw [H1, H2tail] at C1
  rw [H2, H3] at C2
  rw [H3] at C3
  exact finite_columns_rigidity b a c d x0 x1 x2 x3 y0 y1 y2 y3
    z0 z1 z2 z3 z4 hb (by simpa using C0) (by simpa using C1)
    (by simpa using C2) (by simpa using C3)

theorem decimal_itinerary_impossible (a c d : Nat) : ¬ Itinerary 10 a c d := by
  intro h
  have := (itinerary_rigidity 10 a c d h).1
  omega

/-- Nonvacuity and the converse asserted by the paper. -/
theorem base26_itinerary : Itinerary 26 6 14 7 := by
  refine ⟨[6,20,21,6], [25,13,16,15,13], [13,3,7,3,12], ?_⟩
  decide

theorem itinerary_iff (b a c d : Nat) :
    Itinerary b a c d ↔ b = 26 ∧ a = 6 ∧ c = 14 ∧ d = 7 := by
  constructor
  · exact itinerary_rigidity b a c d
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact base26_itinerary

end Paper213
