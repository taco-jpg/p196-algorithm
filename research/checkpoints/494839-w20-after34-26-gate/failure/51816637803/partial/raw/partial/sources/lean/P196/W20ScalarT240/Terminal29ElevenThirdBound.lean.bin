import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal28ThirdLowerBound

/-!
Original29 second11 implies third<=13; original30 second4 implies third<=8.
The sharper bound uses the SAME actual28 third>=9 theorem to remove the
old source-third4 arm. The valid coefficient9/one-inlet wrap at actual29
is retained when proving the actual30 bound. Eight private helpers are
exact copies of reviewed sourced1d853d7, without private-name imports.
Original rows and actual carries remain distinct at offsets0/80/160.
SOURCE ONLY: independent review, compilation, replay and audits pending.
-/
namespace W20ScalarT240.Terminal29ElevenThirdBound
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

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

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem digit_high_one (x c T : Nat)
    (hx : x≤18) (hc : c≤1) (hhigh : (x+c)/10=1) (hT : T≠0)
    (he : (x+1)%10+(x+c)%10=T) :
    10≤x ∧ T+19=2*x+c := by
  have xne9 : x≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    omega
  have large : 10≤x := by omega
  have low : (x+1)%10=x-9 := by omega
  have high : (x+c)%10=x+c-10 := by omega
  rw [low,high] at he
  exact ⟨large,by omega⟩

private theorem phase28_head_seventeen (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (e : (p+1)%10+(9+(p+k)/10)%10=17) :
    p=7 := by
  have hj : (p+k)/10≤1 := by omega
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e <;> omega

private theorem phase28_eleven_upper (q r c B : Nat)
    (hq : q≤18) (hr : r≤18) (hc : c≤1) (qlower : 9≤q)
    (e1 : q%10+(7+(q+(r+c)/10)/10)%10=11)
    (e2 : (r+q/10)%10+(q+(r+c)/10)%10=B) : B≤13 := by
  have hj : (r+c)/10≤1 := by omega
  have hm : (q+(r+c)/10)/10≤1 := by omega
  have outer_small : 7+(q+(r+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt outer_small] at e1
  have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
  have qeq : q=13 := by
    rcases bits with bit | bit <;> rw [bit] at e1 <;> omega
  rw [qeq] at e2
  change (r+1)%10+(13+(r+c)/10)%10=B at e2
  have inner : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  have high : (13+(r+c)/10)%10≤4 := by
    rcases inner with bit | bit <;> simp [bit]
  have low : (r+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem phase29_four_inverse (A B c T : Nat)
    (hA : A≤18) (hB : B≤18) (hc : c≤1)
    (he : partialEdgeB 29 [17,A,B] [15,4,T] c=true) :
    A=11 ∧ (B+c)/10=1 ∧ (B+1)%10+(B+c)%10=T := by
  have out := stationary_output 29 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(17+(A+(B+c)/10)/10)%10=15 at e0
  change (A+1)%10+(A+(B+c)/10)%10=4 at e1
  change (B+(A+1)/10)%10+(B+c)%10=T at e2
  have hj : (B+c)/10≤1 := by omega
  have hm : (A+(B+c)/10)/10≤1 := by omega
  have outer : (A+(B+c)/10)/10=1 := by
    have bits : (A+(B+c)/10)/10=0 ∨ (A+(B+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one A ((B+c)/10) 4 hA hj outer (by decide) e1
  have pair : A=11 ∧ (B+c)/10=1 := by omega
  rw [pair.1] at e2
  change (B+1)%10+(B+c)%10=T at e2
  exact ⟨pair.1,pair.2,e2⟩

private theorem high_one_output_upper (B c T : Nat)
    (hB : B≤13) (hc : c≤1) (hhigh : (B+c)/10=1)
    (e : (B+1)%10+(B+c)%10=T) : T≤8 := by
  by_cases hB9 : B=9
  · have hc1 : c=1 := by omega
    simp [hB9,hc1] at e
    omega
  · have large : 10≤B := by omega
    have low : (B+1)%10=B-9 := by omega
    have high : (B+c)%10=B+c-10 := by omega
    rw [low,high] at e
    omega

/-- Original29 second11 forces third at most13 through the SAME moving28 edge. -/
theorem caps_phase29_second_eleven_third_le_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hsecond : (rows.getD (b+29) []).getD 1 0=11) :
    (rows.getD (b+29) []).getD 2 0≤13 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c := highCarry (b+28) (Q 28) 4
  change a 29 1=11 at hsecond
  change a 29 2≤13
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤29) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have fixed :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 : a 28 0=9 :=
    (caps_head_bulk_except45 width rows hc (b+28) (by omega) (by omega)).trans fixed.1
  have head29 : a 29 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+29) (by omega) (by omega)).trans fixed.2
  have p28 : (Q 28).take 4=[9,a 28 1,a 28 2,a 28 3] := by
    have h := four_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 4=[a 28 0,a 28 1,a 28 2,a 28 3] at h
    simpa only [head28] using h
  have p29 : (Q 29).take 3=[17,11,a 29 2] := by
    have h := three_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 3=[a 29 0,a 29 1,a 29 2] at h
    simpa only [head29,hsecond] using h
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 4 (by decide) hw4
  change partialEdgeB 28 ((Q 28).take 4) ((Q 29).take 3) c=true at e28
  rw [p28,p29] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have out := moving_output 28 _ _ _ (by decide) e28
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (a 28 1+1)%10+(9+(a 28 1+(a 28 2+(a 28 3+c)/10)/10)/10)%10=17 at e0
  have hp : a 28 1≤18 := g28.1 _ (by simp)
  have hq : a 28 2≤18 := g28.1 _ (by simp)
  have hr : a 28 3≤18 := g28.1 _ (by simp)
  have hcarry : c≤1 := g28.2
  have hj : (a 28 3+c)/10≤1 := by omega
  have hm : (a 28 2+(a 28 3+c)/10)/10≤1 := by omega
  have second := phase28_head_seventeen (a 28 1)
    ((a 28 2+(a 28 3+c)/10)/10) hp hm e0
  rw [second] at e1 e2
  change a 28 2%10+(7+(a 28 2+(a 28 3+c)/10)/10)%10=11 at e1
  change (a 28 3+a 28 2/10)%10+(a 28 2+(a 28 3+c)/10)%10=a 29 2 at e2
  have qlower := Terminal28ThirdLowerBound.caps_phase28_third_ge_nine width rows hc b hb
  change 9≤a 28 2 at qlower
  exact phase28_eleven_upper (a 28 2) (a 28 3) c (a 29 2)
    hq hr g28.2 qlower e1 e2

/-- Original30 second4 forces third at most8, using the SAME actual29 predecessor. -/
theorem caps_phase30_second_four_third_le_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hsecond : (rows.getD (b+30) []).getD 1 0=4) :
    (rows.getD (b+30) []).getD 2 0≤8 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c := highCarry (b+29) (Q 29) 3
  change a 30 1=4 at hsecond
  change a 30 2≤8
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤30) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have fixed :
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 ∧
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head29 : a 29 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+29) (by omega) (by omega)).trans fixed.1
  have head30 : a 30 0=15 :=
    (caps_head_bulk_except45 width rows hc (b+30) (by omega) (by omega)).trans fixed.2
  have p29 : (Q 29).take 3=[17,a 29 1,a 29 2] := by
    have h := three_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 3=[a 29 0,a 29 1,a 29 2] at h
    simpa only [head29] using h
  have p30 : (Q 30).take 3=[15,4,a 30 2] := by
    have h := three_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 3=[a 30 0,a 30 1,a 30 2] at h
    simpa only [head30,hsecond] using h
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 3 (by decide) hw3
  change partialEdgeB 29 ((Q 29).take 3) ((Q 30).take 3) c=true at e29
  rw [p29,p30] at e29
  have g29 := partial_bounds 29 _ _ _ e29
  have data := phase29_four_inverse (a 29 1) (a 29 2) c (a 30 2)
    (g29.1 _ (by simp)) (g29.1 _ (by simp)) g29.2 e29
  have bound := caps_phase29_second_eleven_third_le_thirteen width rows hc b hb data.1
  change a 29 2≤13 at bound
  exact high_one_output_upper (a 29 2) c (a 30 2) bound g29.2 data.2.1 data.2.2

#print axioms caps_phase29_second_eleven_third_le_thirteen
#print axioms caps_phase30_second_four_third_le_eight
end W20ScalarT240.Terminal29ElevenThirdBound
