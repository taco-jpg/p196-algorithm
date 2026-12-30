import P196.W20ScalarT240.Terminal5TenSixFutureActual
import P196.W20ScalarT240.Terminal2ElevenFourThirteenActual
import P196.W20ScalarT240.Terminal2ElevenNineFifthActual

namespace W20ScalarT240.Terminal2ElevenSixFuture
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev four_thirteen_w (p z a2 a3 a4 : Nat) : Nat :=
  Terminal2ElevenFourThirteen.u5
    (Terminal2ElevenFourThirteen.y4
      (Terminal2ElevenFourThirteen.x3 p z a2) a3) a4

abbrev nine_w (z a3 a4 : Nat) : Nat :=
  Terminal2ElevenNineFifth.u5
    (Terminal2ElevenNineFifth.y4 (Terminal2ElevenNineFifth.x3 z) a3) a4

/-- A symbolic correlation inside the already retained four-value source
cover; it neither introduces a fresh inlet nor repeats its classifier. -/
theorem four_thirteen_fiber (p z a2 : Nat) (hp : p=4 ∨ p=13)
    (ha2 : a2≤1) (zs : z∈[1,2,10,11]) :
    (Terminal2ElevenFourThirteen.x3 p z a2=5 ↔ z∈[1,10]) ∧
    (Terminal2ElevenFourThirteen.x3 p z a2=6 ↔ z∈[2,11]) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zs ⊢
  unfold Terminal2ElevenFourThirteen.x3
  rcases hp with rfl | rfl <;> omega

theorem phase11_five_cut_zero
    (rows : List (List Nat)) (base : Nat) (c : Fin 2)
    (six_row : c.val=1 → (rows.getD (base+11) []).take 3=[1,7,6])
    (five_row : (rows.getD (base+11) []).take 3=[1,7,5]) : c.val=0 := by
  by_cases c0 : c.val=0
  · exact c0
  have c1 : c.val=1 := by have h := c.isLt; omega
  have bad : [1,7,6]=([1,7,5] : List Nat) := (six_row c1).symm.trans five_row
  have value : (6 : Nat)=5 := congrArg (fun q : List Nat => q.getD 2 0) bad
  omega

structure FourThirteenProfile (width : Nat) (rows : List (List Nat)) (base p z : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2) : Prop where
  prior : Terminal2ElevenFourThirteen.FifthProfile width rows base p z
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
  future : Terminal5TenSixFuture.FutureProfile width rows base
    (four_thirteen_w p z A2.val A3.val A4.val)
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
  source_fiber :
    (z∈[1,10] ∧ A3.val=1 ∧ four_thirteen_w p z A2.val A3.val A4.val=5) ∨
    (z∈[2,11] ∧ A3.val=0 ∧ four_thirteen_w p z A2.val A3.val A4.val=6)
  five_source : A7.val=0 → z∈[1,10] ∧ A3.val=1
  five_row_source : (rows.getD (base+11) []).take 3=[1,7,5] →
    z∈[1,10] ∧ A3.val=1
  six_from_source : z∈[2,11] →
    A7.val=1 ∧ Terminal5TenSixFuture.SixReturn width rows base

structure NineProfile (width : Nat) (rows : List (List Nat)) (base z : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2) : Prop where
  prior : Terminal2ElevenNineFifth.FifthProfile width rows base z
    b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10
  future : Terminal5TenSixFuture.FutureProfile width rows base
    (nine_w z A3.val A4.val)
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
  five_source : A7.val=0 → (z=1 ∧ A3.val=0) ∨ (z=5 ∧ A3.val=1)
  five_row_source : (rows.getD (base+11) []).take 3=[1,7,5] →
    (z=1 ∧ A3.val=0) ∨ (z=5 ∧ A3.val=1)
  six_from_source : z=6 →
    A7.val=1 ∧ Terminal5TenSixFuture.SixReturn width rows base

theorem profile_four_thirteen_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p z : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal2ElevenFourThirteen.FifthProfile width rows base p z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10) :
    FourThirteenProfile width rows base p z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 := by
  have scope : four_thirteen_w p z A2.val A3.val A4.val=5 ∨
      four_thirteen_w p z A2.val A3.val A4.val=6 := by
    rcases old.selected.2.2 with h | h
    · exact Or.inl h.2.2.2
    · exact Or.inr h.2.2.2
  have future := Terminal5TenSixFuture.profile_future width rows hc base hb
    (four_thirteen_w p z A2.val A3.val A4.val)
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old.six scope
  have fiber := four_thirteen_fiber p z A2.val old.source_choices
    (Nat.le_of_lt_succ A2.isLt) old.selected.1
  have sourceFiber :
      (z∈[1,10] ∧ A3.val=1 ∧ four_thirteen_w p z A2.val A3.val A4.val=5) ∨
      (z∈[2,11] ∧ A3.val=0 ∧ four_thirteen_w p z A2.val A3.val A4.val=6) := by
    rcases old.selected.2.2 with h | h
    · exact Or.inl ⟨fiber.1.mp h.1,h.2.1,h.2.2.2⟩
    · exact Or.inr ⟨fiber.2.mp h.1,h.2.1,h.2.2.2⟩
  have fiveSource : A7.val=0 → z∈[1,10] ∧ A3.val=1 := by
    intro c0
    have w5 := ((Terminal5TenSixFuture.port_values _ _ _ _ future.selected).2.1 c0).1
    rcases sourceFiber with h | h
    · exact ⟨h.1,h.2.1⟩
    · omega
  have sixSource : z∈[2,11] →
      A7.val=1 ∧ Terminal5TenSixFuture.SixReturn width rows base := by
    intro zs
    have w6 : four_thirteen_w p z A2.val A3.val A4.val=6 := by
      rcases sourceFiber with h | h
      · have bad := h.1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at zs bad
        omega
      · exact h.2.2
    have c1 := ((Terminal5TenSixFuture.port_values _ _ _ _ future.selected).2.2.1 w6).1
    exact ⟨c1,future.six_return c1⟩
  exact ⟨old,future,sourceFiber,fiveSource,
    fun q11 => fiveSource (phase11_five_cut_zero rows base A7 future.six_row q11),sixSource⟩

theorem profile_nine_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal2ElevenNineFifth.FifthProfile width rows base z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10) :
    NineProfile width rows base z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 := by
  have scope : nine_w z A3.val A4.val=5 ∨ nine_w z A3.val A4.val=6 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using old.fourth5_values
  have future := Terminal5TenSixFuture.profile_future width rows hc base hb
    (nine_w z A3.val A4.val)
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old.six scope
  have fiveSource : A7.val=0 → (z=1 ∧ A3.val=0) ∨ (z=5 ∧ A3.val=1) := by
    intro c0
    have w5 := ((Terminal5TenSixFuture.port_values _ _ _ _ future.selected).2.1 c0).1
    change Terminal2ElevenNineFifth.u5
      (Terminal2ElevenNineFifth.y4 (Terminal2ElevenNineFifth.x3 z) A3.val) A4.val=5 at w5
    have port := old.selected
    unfold Terminal2ElevenNineFifth.Port at port
    rcases port with h | h | h <;> omega
  have sixSource : z=6 →
      A7.val=1 ∧ Terminal5TenSixFuture.SixReturn width rows base := by
    intro z6
    have w6 : nine_w z A3.val A4.val=6 := by
      change Terminal2ElevenNineFifth.u5
        (Terminal2ElevenNineFifth.y4 (Terminal2ElevenNineFifth.x3 z) A3.val) A4.val=6
      have port := old.selected
      unfold Terminal2ElevenNineFifth.Port at port
      rcases port with h | h | h <;> omega
    have c1 := ((Terminal5TenSixFuture.port_values _ _ _ _ future.selected).2.2.1 w6).1
    exact ⟨c1,future.six_return c1⟩
  exact ⟨old,future,fiveSource,
    fun q11 => fiveSource (phase11_five_cut_zero rows base A7 future.six_row q11),sixSource⟩

theorem caps_phase2_eleven_four_thirteen_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (hp : p=4 ∨ p=13)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,p]) :
    ∃ b c d B C D : Fin 2, ∃ z : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2,
      FourThirteenProfile width rows base p z b c d B C D
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 := by
  obtain ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal2ElevenFourThirteen.caps_phase2_eleven_four_thirteen_profile
      width rows hc base hb p hp entry
  exact ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,
    profile_four_thirteen_future width rows hc base hb p z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 old⟩

theorem caps_phase2_eleven_nine_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,9]) :
    ∃ b c d B C D : Fin 2, ∃ z : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2,
      NineProfile width rows base z b c d B C D
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 := by
  obtain ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal2ElevenNineFifth.caps_phase2_eleven_nine_fifth_profile
      width rows hc base hb entry
  exact ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,
    profile_nine_future width rows hc base hb z
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 old⟩

#print axioms four_thirteen_fiber
#print axioms phase11_five_cut_zero
#print axioms profile_four_thirteen_future
#print axioms profile_nine_future
#print axioms caps_phase2_eleven_four_thirteen_future_profile
#print axioms caps_phase2_eleven_nine_future_profile
end W20ScalarT240.Terminal2ElevenSixFuture
