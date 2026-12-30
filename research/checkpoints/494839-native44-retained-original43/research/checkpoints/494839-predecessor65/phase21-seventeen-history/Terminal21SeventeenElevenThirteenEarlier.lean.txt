import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal20To22Profile
import P196.W20ScalarT240.Terminal20SevenFourCut

/-!
Shared original20 histories before actual21 [9,5,17,11,V], V=12 or13.
The accepted20 profile fixes the original three-prefix and actual H20(3).
One original moving20 depth4/5/6 adapter forces fourth7, fifth13, and
the paired sixth/actual-H20(5) alternatives (8,0),(17,1),(18,1).
The last alternative is paired with V=13; the first two with V=12.
Actual H20(4)=1 is common. The original B13 statement is retained as
a thin specialization. Exact original sourcea06 and its packet are preserved.
Eight complete helpers from reviewed2b99 and the original scalar inverse
remain byte-identical. One generalized scalar inverse is added.
Source-only: no compiler, solver, census or canonical replay.
-/
namespace W20ScalarT240.Terminal21SeventeenElevenThirteenEarlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem phase20_third_zero_profiles (p c Z : Nat)
    (hp : p≤18) (hc : c≤1) (hZ : Z=13 ∨ Z=17)
    (hq : (p+c)/10=0)
    (he : (p+1)%10+(9+(p+c)/10)%10=Z) :
    (Z=13 ∧ p=3) ∨ (Z=17 ∧ p=7) := by
  rw [hq] at he
  simp at he
  rcases hZ with thirteen | seventeen <;> omega

private theorem phase20_seven_eleven_fifth (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : q%10+(7+(q+c)/10)%10=11) :
    q=4 ∨ q=13 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_thirteen_thirteen_sixth (f c : Nat)
    (hf : f≤18) (hc : c≤1)
    (he : (f+1)%10+(13+(f+c)/10)%10=13) :
    f=18 ∧ (f+c)/10=1 := by
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_thirteen_twelve_or_thirteen_sixth (f c V : Nat)
    (hf : f≤18) (hc : c≤1) (hV : V=12 ∨ V=13)
    (he : (f+1)%10+(13+(f+c)/10)%10=V) :
    (V=12 ∧ f=8 ∧ (f+c)/10=0) ∨
    (V=12 ∧ f=17 ∧ (f+c)/10=1) ∨
    (V=13 ∧ f=18 ∧ (f+c)/10=1) := by
  rcases hV with twelve | thirteen
  · rw [twelve] at he
    have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at he <;> omega
  · rw [thirteen] at he
    have result := phase20_thirteen_thirteen_sixth f c hf hc he
    exact Or.inr (Or.inr ⟨thirteen,result.1,result.2⟩)

theorem caps_phase21_seventeen_eleven_earlier_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (V : Nat) (hV : V=12 ∨ V=13)
    (h21 : (rows.getD (b+21) []).take 5=[9,5,17,11,V]) :
    highCarry (b+20) (rows.getD (b+20) []) 4=1 ∧
    ((V=12 ∧ (rows.getD (b+20) []).take 6=[12,15,9,7,13,8] ∧
      highCarry (b+20) (rows.getD (b+20) []) 5=0) ∨
    (V=12 ∧ (rows.getD (b+20) []).take 6=[12,15,9,7,13,17] ∧
      highCarry (b+20) (rows.getD (b+20) []) 5=1) ∨
    (V=13 ∧ (rows.getD (b+20) []).take 6=[12,15,9,7,13,18] ∧
      highCarry (b+20) (rows.getD (b+20) []) 5=1)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 21).take 5=[9,5,17,11,V] at h21
  change c 20 4=1 ∧
    ((V=12 ∧ (Q 20).take 6=[12,15,9,7,13,8] ∧ c 20 5=0) ∨
    (V=12 ∧ (Q 20).take 6=[12,15,9,7,13,17] ∧ c 20 5=1) ∨
    (V=13 ∧ (Q 20).take 6=[12,15,9,7,13,18] ∧ c 20 5=1))
  have hw6 := caps_width_six width rows hc
  have original := Terminal20To22Profile.caps_phase20_to22_profile
    width rows hc b hb
  have second20 : a 20 1=15 := original.1
  have third20 : a 20 2=9 := original.2.1
  have high20three : c 20 3=0 := original.2.2.1
  have len20 : (Q 20).length=width :=
    (caps_head_data width rows hc (b+20) (by omega)).source_length
  have head20 : a 20 0=12 := by
    have head := caps_head_bulk_except45 width rows hc (b+20) (by omega) (by omega)
    change a 20 0=(leftRow (b+20)).getD (cut (b+20)%20) 0 at head
    have fixed : (leftRow (b+20)).getD (cut (b+20)%20) 0=12 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact head.trans fixed
  have p20three : (Q 20).take 3=[12,15,9] := by
    have hh := three_prefix (Q 20) (by omega)
    change (Q 20).take 3=[a 20 0,a 20 1,a 20 2] at hh
    simpa only [head20,second20,third20] using hh
  have p20four : (Q 20).take 4=[12,15,9,a 20 3] := by
    rw [take_succ_getD (Q 20) 3 (by omega),p20three] <;> rfl
  have p20five : (Q 20).take 5=[12,15,9,a 20 3,a 20 4] := by
    rw [take_succ_getD (Q 20) 4 (by omega),p20four] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,a 20 3,a 20 4,a 20 5] := by
    rw [take_succ_getD (Q 20) 5 (by omega),p20five] <;> rfl
  have p21three : (Q 21).take 3=[9,5,17] := by
    simpa only [List.take_take] using congrArg (List.take 3) h21
  have p21four : (Q 21).take 4=[9,5,17,11] := by
    simpa only [List.take_take] using congrArg (List.take 4) h21

  have e20four := caps_window_partial_edge width rows hc b hb
    20 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 4) ((Q 21).take 3) (c 20 4)=true at e20four
  rw [p20four,p21three] at e20four
  have g20four := partial_bounds _ _ _ _ e20four
  have out20four := moving_output 20 _ _ _ (by decide) e20four
  have third_eq := congrArg (fun P : List Nat => P.getD 2 0) out20four
  change (a 20 3+1)%10+(9+(a 20 3+c 20 4)/10)%10=17 at third_eq
  have step20three := high_carry_step (b+20) (Q 20) 3 (by omega)
  change c 20 3=(a 20 3+c 20 4)/10 at step20three
  have quotient_zero : (a 20 3+c 20 4)/10=0 :=
    step20three.symm.trans high20three
  have fourth_choices := phase20_third_zero_profiles
    (a 20 3) (c 20 4) 17
    (g20four.1 _ (by simp)) g20four.2 (Or.inr rfl)
    quotient_zero third_eq
  have fourth20 : a 20 3=7 := by
    rcases fourth_choices with three | seven <;> omega
  rw [fourth20] at p20four p20five p20six

  have e20five := caps_window_partial_edge width rows hc b hb
    20 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 5) ((Q 21).take 4) (c 20 5)=true at e20five
  rw [p20five,p21four] at e20five
  have g20five := partial_bounds _ _ _ _ e20five
  have out20five := moving_output 20 _ _ _ (by decide) e20five
  have fourth_eq := congrArg (fun P : List Nat => P.getD 3 0) out20five
  change (a 20 4)%10+(7+(a 20 4+c 20 5)/10)%10=11 at fourth_eq
  have fifth_choices := phase20_seven_eleven_fifth (a 20 4) (c 20 5)
    (g20five.1 _ (by simp)) g20five.2 fourth_eq
  have not_four : a 20 4≠4 := by
    intro four
    apply Terminal20SevenFourCut.caps_phase20_prefix_ne_seven_four
      width rows hc b hb
    change (Q 20).take 5=[12,15,9,7,4]
    simpa only [four] using p20five
  have fifth20 : a 20 4=13 := by
    rcases fifth_choices with four | thirteen <;> omega
  rw [fifth20] at p20five p20six

  have e20six := caps_window_partial_edge width rows hc b hb
    20 (by decide) 6 (by decide) hw6
  change partialEdgeB 20 ((Q 20).take 6) ((Q 21).take 5) (c 20 6)=true at e20six
  rw [p20six,h21] at e20six
  have g20six := partial_bounds _ _ _ _ e20six
  have out20six := moving_output 20 _ _ _ (by decide) e20six
  have fifth_eq := congrArg (fun P : List Nat => P.getD 4 0) out20six
  change (a 20 5+1)%10+(13+(a 20 5+c 20 6)/10)%10=V at fifth_eq
  have tail20 := phase20_thirteen_twelve_or_thirteen_sixth
    (a 20 5) (c 20 6) V (g20six.1 _ (by simp)) g20six.2 hV fifth_eq
  have step20five := high_carry_step (b+20) (Q 20) 5 (by omega)
  change c 20 5=(a 20 5+c 20 6)/10 at step20five
  have step20four := high_carry_step (b+20) (Q 20) 4 (by omega)
  change c 20 4=(a 20 4+c 20 5)/10 at step20four
  have high20four : c 20 4=1 := by
    have bits : c 20 5=0 ∨ c 20 5=1 := by
      have bound := g20five.2
      omega
    rcases bits with bit | bit <;>
      simpa only [fifth20,bit] using step20four
  refine ⟨high20four,?_⟩
  rcases tail20 with small | middle | large
  · rcases small with ⟨hV12,hf,hq⟩
    refine Or.inl ⟨hV12,?_,step20five.trans hq⟩
    simpa only [hf] using p20six
  · rcases middle with ⟨hV12,hf,hq⟩
    refine Or.inr (Or.inl ⟨hV12,?_,step20five.trans hq⟩)
    simpa only [hf] using p20six
  · rcases large with ⟨hV13,hf,hq⟩
    refine Or.inr (Or.inr ⟨hV13,?_,step20five.trans hq⟩)
    simpa only [hf] using p20six

theorem caps_phase21_seventeen_eleven_thirteen_earlier_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h21 : (rows.getD (b+21) []).take 5=[9,5,17,11,13]) :
    (rows.getD (b+20) []).take 6=[12,15,9,7,13,18] ∧
      highCarry (b+20) (rows.getD (b+20) []) 4=1 ∧
      highCarry (b+20) (rows.getD (b+20) []) 5=1 := by
  have earlier := caps_phase21_seventeen_eleven_earlier_six
    width rows hc b hb 13 (Or.inr rfl) h21
  rcases earlier.2 with small | middle | large
  · have impossible : 13=12 := small.1
    omega
  · have impossible : 13=12 := middle.1
    omega
  · exact ⟨large.2.1,earlier.1,large.2.2⟩

#print axioms caps_phase21_seventeen_eleven_earlier_six
#print axioms caps_phase21_seventeen_eleven_thirteen_earlier_six
end W20ScalarT240.Terminal21SeventeenElevenThirteenEarlier
