import P196.Boundaries.Seam152.CarrySeparation.SevenFrameEntry

namespace N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
set_option Elab.async false

/-- Terminal guard for the seven-column product. In particular the odd
    discarded border 10 forces the phase5 low exit to be zero. -/
structure End7 (s : State7) : Prop where
  five : EndGuard s.five
  h5 : s.p5.hi = 0
  e5 : s.p5.lo = 0
  h6 : s.p6.hi = 1
  e6 : s.p6.lo + s.p6.prev = 5

structure Column7 (s t : State7) (a b c d e f g h : Nat) : Prop where
  five : ColumnPath s.five t.five a b c d e f
  c5 : column true s.p5 f t.p5.hi = some (t.p5,g)
  c6 : column false s.p6 g t.p6.hi = some (t.p6,h)

inductive Complete7 : State7 → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Prop where
  | end_ {s} (h : End7 s) : Complete7 s [] [] [] [] [] [] [] []
  | cons {s t a b c d e f g h A B C D E F G H}
      (c7 : Column7 s t a b c d e f g h) (tail : Complete7 t A B C D E F G H) :
      Complete7 s (a::A) (b::B) (c::C) (d::D) (e::E) (f::F) (g::G) (h::H)

/-- A full path supplies both complete last windows, and the earlier five
    path, with the actual phase5 low exit. -/
theorem complete7_sound {s A B C D E F G H} (p : Complete7 s A B C D E F G H) :
    Linked7 s A B C D E F G H ∧ exitCarry F s.p5.lo = 0 := by
  induction p with
  | end_ e =>
    refine ⟨⟨CompletePath.end_ e.five,by simp,by simp,e.h5,e.h6,rfl,?_⟩,e.e5⟩
    simpa [emit,window,digits,exitCarry,Nat.add_comm] using e.e6
  | cons cp _ ih =>
    have r5 := column_reverse cp.c5 ih.1.h5 ih.1.w5
    have r6 := column_reverse cp.c6 ih.1.h6 ih.1.w6
    refine ⟨⟨CompletePath.cons cp.five ih.1.path,?_,?_,r5.2.1,r6.2.1,r5.2.2,?_⟩,?_⟩
    · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl|hx
      · exact r5.1
      · exact ih.1.b5 x hx
    · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl|hx
      · exact r6.1
      · exact ih.1.b6 x hx
    · simpa only [List.cons_append] using r6.2.2
    · exact (column_low_exit cp.c5).trans ih.2

/-- Converse: no freedom in the two additional carry guesses survives
    once complete words and the genuine terminal odd exit are imposed. -/
theorem complete7_complete_aux {q A B C D E F} (path : CompletePath q A B C D E F)
    (p5 p6 : Port) (G H : List Nat)
    (p : Linked7 ⟨q,p5,p6⟩ A B C D E F G H)
    (low5 : exitCarry F p5.lo = 0) : Complete7 ⟨q,p5,p6⟩ A B C D E F G H := by
  induction path generalizing p5 p6 G H with
  | end_ e =>
    have lg := congrArg List.length p.w5
    simp only [emit_length,if_true,List.length_nil,Nat.add_zero] at lg
    have gnil : G = [] := List.length_eq_zero_iff.mp lg.symm
    subst G
    have lh := congrArg List.length p.w6
    simp only [emit_length,Bool.false_eq_true,if_false,List.length_nil,Nat.zero_add,List.length_append,List.length_cons] at lh
    have hnil : H = [] := List.length_eq_zero_iff.mp (by omega)
    subst H
    apply Complete7.end_
    refine ⟨e,p.h5,low5,p.h6,?_⟩
    simpa [emit,window,digits,exitCarry,Nat.add_comm] using p.w6
  | @cons s t a b c d e f A B C D E F cp tail ih =>
    have lg := congrArg List.length p.w5
    simp only [emit_length,if_true,Nat.add_zero,List.length_cons] at lg
    have ng : G ≠ [] := by intro h; simp [h] at lg
    obtain ⟨g,G,rfl⟩ := List.exists_cons_of_ne_nil ng
    have lh := congrArg List.length p.w6
    simp only [emit_length,Bool.false_eq_true,if_false,List.length_cons,List.length_append,List.length_nil,Nat.zero_add] at lh
    have nh : H ≠ [] := by intro h; simp [h] at lh
    obtain ⟨h,H,rfl⟩ := List.exists_cons_of_ne_nil nh
    let k5 := exitCarry F.reverse 0
    let k6 := exitCarry G.reverse 1
    let t5 := advance true p5 f k5
    let t6 := advance false p6 g k6
    have w5 := p.w5
    have w6 := p.w6
    rw [emit_cons] at w5 w6
    simp only [List.cons_append,List.cons.injEq] at w5 w6
    have c5 := column_actual true p5 f F 0 (p.b5 f (by simp)) p.h5
    have c6 := column_actual false p6 g G 1 (p.b6 g (by simp)) p.h6
    have cp7 : Column7 ⟨s,p5,p6⟩ ⟨t,t5,t6⟩ a b c d e f g h := by
      exact ⟨cp,by simpa [t5,k5,w5.1] using c5,by simpa [t6,k6,w6.1] using c6⟩
    apply Complete7.cons cp7
    apply ih t5 t6 G H ?_ ((column_low_exit cp7.c5).symm.trans low5)
    exact ⟨tail,fun x hx => p.b5 x (by simp [hx]),fun x hx => p.b6 x (by simp [hx]),rfl,rfl,w5.2,w6.2⟩

theorem complete7_complete {s A B C D E F G H} (p : Linked7 s A B C D E F G H)
    (low5 : exitCarry F s.p5.lo = 0) : Complete7 s A B C D E F G H := by
  cases s with
  | mk q p5 p6 => exact complete7_complete_aux p.path p5 p6 G H p low5

/-- The exact starting state is obtained from the four actual reverse exits. -/
def initial7 (a c e j : Nat) : State7 := ⟨initial a c e,⟨1,0,0⟩,⟨0,j,1+j⟩⟩

/-- Complete seven-frame arithmetic, including the two discarded borders.
    No fixed width, independently selected carry, or fixed leading word.
    The terminal guard makes the column product a constructive converse. -/
theorem raw_seven_iff_complete (A B C D E F G H : List Nat) :
    (RawFive A B C D E F ∧ (∀ x∈F,x≤18) ∧ (∀ x∈G,x≤18) ∧
      exitCarry F.reverse 0 = 0 ∧
      window F 1 0 [5+exitCarry F 1] [] [5] = G++[10] ∧
      window G 0 1 [exitCarry G 0] [1+exitCarry G.reverse 1] [] = H++[5]) ↔
    (∃ a c e j : Nat, a≤1 ∧ c≤1 ∧ e≤1 ∧ j≤1 ∧
      Complete7 (initial7 a c e j) A B C D E F G H) := by
  constructor
  · rintro ⟨hf,b5,b6,h5,w5,w6⟩
    obtain ⟨a,c,e,ha,hc,he,hp⟩ := (raw_five_iff_path A B C D E F).mp hf
    let j := exitCarry G.reverse 1
    have hj : j≤1 := exit_bound _ _ (by decide) (by simpa using b6)
    have ho := odd_window_inverse F G 5 w5
    refine ⟨a,c,e,j,ha,hc,he,hj,complete7_complete ?_ ho.2⟩
    exact ⟨hp,b5,b6,h5.symm,rfl,by simpa [initial7,emit] using ho.1,
      by simpa [initial7,emit,j] using w6⟩
  · rintro ⟨a,c,e,j,ha,hc,he,hj,hp⟩
    have hl := complete7_sound hp
    have hf := (raw_five_iff_path A B C D E F).mpr ⟨a,c,e,ha,hc,he,hl.1.path⟩
    have hz : exitCarry F 1 = 0 := hl.2
    have hj' : j = exitCarry G.reverse 1 := hl.1.h6
    refine ⟨hf,hl.1.b5,hl.1.b6,hl.1.h5.symm,?_,?_⟩
    · rw [odd_window,hz]
      simpa [initial7,emit] using hl.1.w5
    · simpa [initial7,emit,hj'] using hl.1.w6

#print axioms complete7_complete_aux
#print axioms raw_seven_iff_complete

#print axioms complete7_sound
#print axioms complete7_complete
end N152CarrySeparation.TerminalPrefixProduct
