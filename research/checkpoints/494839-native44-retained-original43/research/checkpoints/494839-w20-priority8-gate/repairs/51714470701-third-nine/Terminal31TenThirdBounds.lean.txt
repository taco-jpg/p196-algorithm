import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal32SecondOne
import P196.W20ScalarT240.Terminal29ElevenThirdBound

/-!
Original caps force actual31 second10 and third between9 and13.
The actual31 depth2 inverse uses the reviewed unconditional
actual32 second1 theorem. The lower third bound uses a separate
actual31 depth3 projection; no depth2/depth3 carry is identified.
The existing actual30 inverse gives third31<=14; equality14 would
force actual30 second4/third9, excluded by the new actual30 bound.

Seven private declarations are exact credited copies from corrected
ThirdNine source1feac959: stationary_output, partial_bounds,
take_succ_getD, two_prefix, three_prefix, phase31_one_inverse,
phase30_ten_third_bound. Only the lower scalar lemma and actual
composition are new. All research imports remain canonical-pending.
SOURCE ONLY: independent review, compilation, replay and audit pending.
-/
namespace W20ScalarT240.Terminal31TenThirdBounds
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem phase31_one_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,a] [18,1] c=true) :
    a=10 ∧ c=1 := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 9+(8+(a+c)/10)%10=18 at e0
  change a%10+(a+c)%10=1 at e1
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have outer : (a+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have anine : a≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e1
  have large : 10≤a := by omega
  have low : a%10=a-10 := by omega
  have high : (a+c)%10=a+c-10 := by omega
  rw [low,high] at e1
  exact ⟨by omega,by omega⟩

private theorem phase30_ten_third_bound (a z c T : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z] [8,10,T] c=true) :
    T≤14 ∧ (T=14 → a=4 ∧ z=9 ∧ c=1) := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (a+1)%10+(15+(a+(z+c)/10)/10)%10=10 at e1
  change (z+(a+1)/10)%10+(a+(z+c)/10)%10=T at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have choices : a=4 ∨ a=13 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  rcases choices with ha4 | ha13
  · rw [ha4] at e2
    change z%10+(4+(z+c)/10)%10=T at e2
    rw [Nat.mod_eq_of_lt (show 4+(z+c)/10<10 by omega)] at e2
    have low : z%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro h14
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit,h14] at e2
      omega
    · simp [bit,h14] at e2
      have hz9 : z=9 := by omega
      have hc1 : c=1 := by
        rw [hz9] at bit
        omega
      exact ⟨ha4,hz9,hc1⟩
  · rw [ha13] at e2
    change (z+1)%10+(13+(z+c)/10)%10=T at e2
    have high : (13+(z+c)/10)%10≤4 := by
      have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
      rcases bits with bit | bit <;> simp [bit]
    have low : (z+1)%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro h14
    omega

private theorem phase31_ten_third_lower (z c T : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,10,z] [18,1,T] c=true) :
    9≤z := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 0+(10+(z+c)/10)%10=1 at e1
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  have high : (z+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e1
    · exact bit
  omega

/-- Original caps force actual31 second10 and a third coordinate in[9,13]. -/
theorem caps_phase31_second_ten_third_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+31) []).getD 1 0=10 ∧
    9≤(rows.getD (b+31) []).getD 2 0 ∧
    (rows.getD (b+31) []).getD 2 0≤13 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 31 1=10 ∧ 9≤a 31 2 ∧ a 31 2≤13
  have h32one := Terminal32SecondOne.caps_phase32_second_eq_one width rows hc b hb
  change a 32 1=1 at h32one
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤32) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 30≤s) (hs1 : s≤32) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 ∧
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head30 := (hhead 30 (by decide) (by decide)).trans ports.1
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.2.1
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.2.2
  have p32two : (Q 32).take 2=[18,1] := by
    have hh := two_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 2=[a 32 0,a 32 1] at hh
    simpa only [head32,h32one] using hh
  have p32three : (Q 32).take 3=[18,1,a 32 2] := by
    have hh := three_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 3=[a 32 0,a 32 1,a 32 2] at hh
    simpa only [head32,h32one] using hh
  have p31two : (Q 31).take 2=[8,a 31 1] := by
    have hh := two_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 2=[a 31 0,a 31 1] at hh
    simpa only [head31] using hh
  have e31two := caps_window_partial_edge width rows hc b hb
    31 (by decide) 2 (by decide) hw2
  change partialEdgeB 31 ((Q 31).take 2) ((Q 32).take 2) (c 31 2)=true at e31two
  rw [p31two,p32two] at e31two
  have g31two := partial_bounds 31 _ _ _ e31two
  obtain ⟨h31ten,h31actual2⟩ := phase31_one_inverse (a 31 1) (c 31 2)
    (g31two.1 _ (by simp)) g31two.2 e31two
  have p31three : (Q 31).take 3=[8,10,a 31 2] := by
    have hh := three_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 3=[a 31 0,a 31 1,a 31 2] at hh
    simpa only [head31,h31ten] using hh
  have p30three : (Q 30).take 3=[15,a 30 1,a 30 2] := by
    have hh := three_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 3=[a 30 0,a 30 1,a 30 2] at hh
    simpa only [head30] using hh
  have e30three := caps_window_partial_edge width rows hc b hb
    30 (by decide) 3 (by decide) hw3
  change partialEdgeB 30 ((Q 30).take 3) ((Q 31).take 3) (c 30 3)=true at e30three
  rw [p30three,p31three] at e30three
  have g30three := partial_bounds 30 _ _ _ e30three
  have bound30 := phase30_ten_third_bound
    (a 30 1) (a 30 2) (c 30 3) (a 31 2)
    (g30three.1 _ (by simp)) (g30three.1 _ (by simp)) g30three.2 e30three
  have not_fourteen : a 31 2≠14 := by
    intro h14
    obtain ⟨h30four,h30nine,h30actual3⟩ := bound30.2 h14
    have h30bound := Terminal29ElevenThirdBound.caps_phase30_second_four_third_le_eight
      width rows hc b hb h30four
    change a 30 2≤8 at h30bound
    omega
  have upper : a 31 2≤13 := by omega
  have e31three := caps_window_partial_edge width rows hc b hb
    31 (by decide) 3 (by decide) hw3
  change partialEdgeB 31 ((Q 31).take 3) ((Q 32).take 3) (c 31 3)=true at e31three
  rw [p31three,p32three] at e31three
  have g31three := partial_bounds 31 _ _ _ e31three
  have lower := phase31_ten_third_lower (a 31 2) (c 31 3) (a 32 2)
    (g31three.1 _ (by simp)) g31three.2 e31three
  exact ⟨h31ten,lower,upper⟩

#print axioms caps_phase31_second_ten_third_bounds
end W20ScalarT240.Terminal31TenThirdBounds
