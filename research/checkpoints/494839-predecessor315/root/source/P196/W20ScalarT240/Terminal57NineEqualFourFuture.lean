import P196.W20ScalarT240.Terminal57NineEqualFutureActual
import P196.W20ScalarT240.Terminal65SeventeenFourthActual

namespace W20ScalarT240.Terminal57NineEqualFourFuture
open ColumnNormalization Terminal57NineEqualFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def Refined (i : Fin 5) (q : List Nat) (h : Nat) : Prop :=
  ((i=1 ∨ i=2) ∧ q.take 4=[5,17,11,12]) ∨
  (i=3 ∧ q.take 4=[5,17,17,3]) ∨
  (i=4 ∧ q.take 4∈[[5,13,8,9],[5,13,8,10]] ∧ (q.getD 3 0=9 → h=1))

def Selected (v u b : Nat) : Prop :=
  (v,u,b)∈[(7,4,0),(3,12,1),(7,14,1),(7,16,1)]

private theorem index_cases (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  revert i
  decide +kernel

private theorem prefix_three (q : List Nat) (a b c d : Nat)
    (hp : q.take 4=[a,b,c,d]) : q.take 3=[a,b,c] := by
  have cropped := congrArg (List.take 3) hp
  simpa only [List.take_take] using cropped

private theorem fourth_value (q : List Nat) (a b c d : Nat)
    (hp : q.take 4=[a,b,c,d]) : q.getD 3 0=d := by
  have same := congrArg (fun z : List Nat => z.getD 3 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
    show 3<4 from by decide,↓reduceIte] using same

theorem caps_future_filter
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 5)
    (h : Allowed i (rows.getD (base+65) [])
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4)) :
    Refined i (rows.getD (base+65) [])
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) := by
  rcases index_cases i with rfl | rfl | rfl | rfl | rfl
  · have cases := h.1
    change (rows.getD (base+65) []).take 4∈[[5,17,17,0],[5,17,17,9]] at cases
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with h0 | h1
    · have values := Terminal65SeventeenFourth.caps_phase65_seventeen_seventeen_fourth_values
        width rows hc base hb (prefix_three _ _ _ _ _ h0)
      rw [fourth_value _ _ _ _ _ h0] at values
      simp at values
    · have values := Terminal65SeventeenFourth.caps_phase65_seventeen_seventeen_fourth_values
        width rows hc base hb (prefix_three _ _ _ _ _ h1)
      rw [fourth_value _ _ _ _ _ h1] at values
      simp at values
  · have cases := h.1
    change (rows.getD (base+65) []).take 4∈[[5,17,11,10],[5,17,11,11],[5,17,11,12]] at cases
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with h0 | h1 | h2
    · have values := Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_fourth_values
        width rows hc base hb (prefix_three _ _ _ _ _ h0)
      rw [fourth_value _ _ _ _ _ h0] at values
      simp at values
    · have values := Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_fourth_values
        width rows hc base hb (prefix_three _ _ _ _ _ h1)
      rw [fourth_value _ _ _ _ _ h1] at values
      simp at values
    · exact Or.inl ⟨Or.inl rfl,h2⟩
  · have cases := h.1
    change (rows.getD (base+65) []).take 4∈[[5,17,11,10],[5,17,11,11],[5,17,11,12]] at cases
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with h0 | h1 | h2
    · have values := Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_fourth_values
        width rows hc base hb (prefix_three _ _ _ _ _ h0)
      rw [fourth_value _ _ _ _ _ h0] at values
      simp at values
    · have values := Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_fourth_values
        width rows hc base hb (prefix_three _ _ _ _ _ h1)
      rw [fourth_value _ _ _ _ _ h1] at values
      simp at values
    · exact Or.inl ⟨Or.inr rfl,h2⟩
  · have cases := h.1
    change (rows.getD (base+65) []).take 4∈[[5,17,17,3],[5,17,17,4]] at cases
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with h0 | h1
    · exact Or.inr (Or.inl ⟨rfl,h0⟩)
    · have values := Terminal65SeventeenFourth.caps_phase65_seventeen_seventeen_fourth_values
        width rows hc base hb (prefix_three _ _ _ _ _ h1)
      rw [fourth_value _ _ _ _ _ h1] at values
      simp at values
  · exact Or.inr (Or.inr ⟨rfl,h.1,h.2⟩)

theorem selected_of_refined (i : Fin 5) (q : List Nat) (h : Nat) (p : Refined i q h) :
    Selected (sourceV i) (sourceU i) (inlet i).val := by
  rcases p with ⟨hi,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_,_⟩
  · rcases hi with rfl | rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem caps_phase57_five_incoming_nine_equal_four_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (heq : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) :
    ∃ i : Fin 5,
      (rows.getD (base+56) []).getD 4 0=sourceV i ∧
      (rows.getD (base+56) []).getD 5 0=sourceU i ∧
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=(inlet i).val ∧
      Refined i (rows.getD (base+65) [])
        (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) := by
  obtain ⟨i,hv,hu,hbeta,p⟩ := caps_phase57_five_incoming_nine_equal_future_profile
    width rows hc base hb hfive hhigh hs heq
  exact ⟨i,hv,hu,hbeta,caps_future_filter width rows hc base hb i p⟩

theorem caps_phase57_five_incoming_nine_equal_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (heq : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) :
    Selected ((rows.getD (base+56) []).getD 4 0) ((rows.getD (base+56) []).getD 5 0)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7) := by
  obtain ⟨i,hv,hu,hbeta,p⟩ := caps_phase57_five_incoming_nine_equal_four_future_profile
    width rows hc base hb hfive hhigh hs heq
  have result := selected_of_refined i _ _ p
  simpa only [hv,hu,hbeta] using result

#print axioms caps_future_filter
#print axioms selected_of_refined
#print axioms caps_phase57_five_incoming_nine_equal_four_future_profile
#print axioms caps_phase57_five_incoming_nine_equal_four
end W20ScalarT240.Terminal57NineEqualFourFuture
