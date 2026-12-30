import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal20To22Profile
import P196.W20ScalarT240.Terminal21SeventeenElevenThirteenEarlier
import P196.W20ScalarT240.Terminal23EightTenElevenPriorFive
import P196.W20ScalarT240.Terminal31TenNineThirteenAThirdSeventhHistory

/-!
The original A3 case has a single earlier21/22 six-prefix history.
The prior21 fifth3 case has actual21 sixth at least13 but at most10.
The prior21 fifth13 case has actual21 sixth2/7 but at least8.
The remaining fifth8 case forces21six7/H21(6)=1 and22six15,
with original20 fourth3, fifth3/12, sixth5/14, seventh2/11.
The width8 conclusion follows from original23 scalar tails.
All original rows and independent offsets are retained. No new public
width, carry, selected earlier history, or physical realization premise.
Nine complete existing helper/scalar blocks are preserved unchanged.
The ten new scalar lemmas are copied from their saved stage.
This is complete source only; native verification remains pending.
-/
namespace W20ScalarT240.Terminal31AThirdBackwardHistory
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

private theorem phase22_eleven_thirteen_sixth (q r s f c : Nat)
    (hq : q=6 ∨ q=15) (hr : r=4 ∨ r=13)
    (hs : s=7 ∨ s=16) (hf : f≤18) (hc : c≤1)
    (he : (f+(s+(r+(q+1)/10)/10)/10)%10+
      (s+(f+c)/10)%10=13) : f=6 ∨ f=15 := by
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_three_six_fifth (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : q%10+(3+(q+c)/10)%10=6) : q=3 ∨ q=12 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_three_twelve_to_three (q r c : Nat)
    (hq : q=3 ∨ q=12) (hr : r≤18) (hc : c≤1)
    (he : (r+q/10)%10+(q+(r+c)/10)%10=3) :
    r=0 ∨ (q=12 ∧ r=9 ∧ c=1) := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_three_twelve_to_eight (q r c : Nat)
    (hq : q=3 ∨ q=12) (hr : r≤18) (hc : c≤1)
    (he : (r+q/10)%10+(q+(r+c)/10)%10=8) :
    r=5 ∨ r=14 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase21_zero_low_high_sixth (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=6 ∨ F=15)
    (hq : (u+c)/10=1) (he : u%10+(u+c)%10=F) :
    13≤u := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_zero_low_zero_sixth (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=6 ∨ F=15)
    (hq : (u+c)/10=0) (he : u%10+(u+c)%10=F) :
    (u=3 ∧ F=6 ∧ c=0) ∨ (u=7 ∧ F=15 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase20_zero_nine_next_upper (q r z c u : Nat)
    (hz : z≤18) (hc : c≤1)
    (hr : r=0 ∨ (q=12 ∧ r=9 ∧ (z+c)/10=1))
    (he : (z+(r+q/10)/10)%10+(r+(z+c)/10)%10=u) :
    u≤10 := by
  have low : (z+(r+q/10)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with zero | ⟨twelve,nine,one⟩
  · rw [zero] at he low
    rcases bits with bit | bit <;> simp [bit] at he <;> omega
  · rw [twelve,nine,one] at he
    simp at he
    omega

private theorem phase20_five_fourteen_next_lower (r z c L u : Nat)
    (hr : r=5 ∨ r=14) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=u) :
    4≤u := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_three_twelve_five_fourteen_seventh (q r z c : Nat)
    (hq : q=3 ∨ q=12) (hr : r=5 ∨ r=14)
    (hz : z≤18) (hc : c≤1)
    (he : (z+(r+q/10)/10)%10+(r+(z+c)/10)%10=7) :
    z=2 ∨ z=11 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase21_one_low_zero_sixth (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=6 ∨ F=15)
    (hq : (u+c)/10=0) (he : (u+1)%10+(u+c)%10=F) :
    u=2 ∨ u=7 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase20_eighteen_next_lower (z c u : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : (z+1)%10+(18+(z+c)/10)%10=u) : 8≤u := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem caps_A3_low_prior_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (D V : Nat)
    (choice : (D=7 ∧ V=3 ∧ highCarry (b+21) (rows.getD (b+21) []) 5=1) ∨
      (D=16 ∧ V=8 ∧ highCarry (b+21) (rows.getD (b+21) []) 5=0))
    (h21 : (rows.getD (b+21) []).take 5=[9,5,13,6,V])
    (h22 : (rows.getD (b+22) []).take 5=[18,11,6,13,D])
    (h23 : (rows.getD (b+23) []).take 6=[16,11,8,10,11,13]) :
    D=16 ∧ V=8 ∧
    (rows.getD (b+20) []).take 4=[12,15,9,3] ∧
    ((rows.getD (b+20) []).getD 4 0=3 ∨ (rows.getD (b+20) []).getD 4 0=12) ∧
    ((rows.getD (b+20) []).getD 5 0=5 ∨ (rows.getD (b+20) []).getD 5 0=14) ∧
    ((rows.getD (b+20) []).getD 6 0=2 ∨ (rows.getD (b+20) []).getD 6 0=11) ∧
    (rows.getD (b+21) []).take 6=[9,5,13,6,8,7] ∧
    highCarry (b+21) (rows.getD (b+21) []) 6=1 ∧
    (rows.getD (b+22) []).take 6=[18,11,6,13,16,15] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (D=7 ∧ V=3 ∧ c 21 5=1) ∨ (D=16 ∧ V=8 ∧ c 21 5=0) at choice
  change (Q 21).take 5=[9,5,13,6,V] at h21
  change (Q 22).take 5=[18,11,6,13,D] at h22
  change (Q 23).take 6=[16,11,8,10,11,13] at h23
  change D=16 ∧ V=8 ∧ (Q 20).take 4=[12,15,9,3] ∧
    (a 20 4=3 ∨ a 20 4=12) ∧ (a 20 5=5 ∨ a 20 5=14) ∧
    (a 20 6=2 ∨ a 20 6=11) ∧ (Q 21).take 6=[9,5,13,6,8,7] ∧
    c 21 6=1 ∧ (Q 22).take 6=[18,11,6,13,16,15]
  have hD : D=7 ∨ D=16 := by rcases choice with lo | hi <;> omega
  have lowV : V/10=0 := by rcases choice with lo | hi <;> omega
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have original := Terminal20To22Profile.caps_phase20_to22_profile width rows hc b hb
  have second20 : a 20 1=15 := original.1
  have third20 : a 20 2=9 := original.2.1
  have high20three : c 20 3=0 := original.2.2.1
  have head := caps_head_bulk_except45 width rows hc (b+20) (by omega) (by omega)
  have headValue : (leftRow (b+20)).getD (cut (b+20)%20) 0=12 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head20 : a 20 0=12 := head.trans headValue
  have p20three : (Q 20).take 3=[12,15,9] := by
    have hh := three_prefix (Q 20) (by have := hlen 20 (by decide); omega)
    change (Q 20).take 3=[a 20 0,a 20 1,a 20 2] at hh
    simpa only [head20,second20,third20] using hh
  have p20four : (Q 20).take 4=[12,15,9,a 20 3] := by
    rw [take_succ_getD (Q 20) 3
      (by have := hlen 20 (by decide); omega),p20three] <;> rfl
  have p21three : (Q 21).take 3=[9,5,13] := by
    simpa only [List.take_take] using congrArg (List.take 3) h21
  have p21four : (Q 21).take 4=[9,5,13,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) h21
  have p21six : (Q 21).take 6=[9,5,13,6,V,a 21 5] := by
    rw [take_succ_getD (Q 21) 5
      (by have := hlen 21 (by decide); omega),h21] <;> rfl
  have p22six : (Q 22).take 6=[18,11,6,13,D,a 22 5] := by
    rw [take_succ_getD (Q 22) 5
      (by have := hlen 22 (by decide); omega),h22] <;> rfl

  have e20four := caps_window_partial_edge width rows hc b hb
    20 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 4) ((Q 21).take 3) (c 20 4)=true at e20four
  rw [p20four,p21three] at e20four
  have g20four := partial_bounds _ _ _ _ e20four
  have out20four := moving_output 20 _ _ _ (by decide) e20four
  have eq20four := congrArg (fun P : List Nat => P.getD 2 0) out20four
  change (a 20 3+1)%10+(9+(a 20 3+c 20 4)/10)%10=13 at eq20four
  have step20three := high_carry_step (b+20) (Q 20) 3
    (by have := hlen 20 (by decide); omega)
  change c 20 3=(a 20 3+c 20 4)/10 at step20three
  have domain20four := phase20_third_zero_profiles (a 20 3) (c 20 4) 13
    (g20four.1 _ (by simp)) g20four.2 (Or.inl rfl)
    (step20three.symm.trans high20three) eq20four
  have fourth20 : a 20 3=3 := by rcases domain20four with lo | hi <;> omega
  rw [fourth20] at p20four
  have p20five : (Q 20).take 5=[12,15,9,3,a 20 4] := by
    rw [take_succ_getD (Q 20) 4
      (by have := hlen 20 (by decide); omega),p20four] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,3,a 20 4,a 20 5] := by
    rw [take_succ_getD (Q 20) 5
      (by have := hlen 20 (by decide); omega),p20five] <;> rfl
  have p20seven : (Q 20).take 7=[12,15,9,3,a 20 4,a 20 5,a 20 6] := by
    rw [take_succ_getD (Q 20) 6
      (by have := hlen 20 (by decide); omega),p20six] <;> rfl

  have e20five := caps_window_partial_edge width rows hc b hb
    20 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 5) ((Q 21).take 4) (c 20 5)=true at e20five
  rw [p20five,p21four] at e20five
  have g20five := partial_bounds _ _ _ _ e20five
  have out20five := moving_output 20 _ _ _ (by decide) e20five
  have eq20five := congrArg (fun P : List Nat => P.getD 3 0) out20five
  change (a 20 4)%10+(3+(a 20 4+c 20 5)/10)%10=6 at eq20five
  have fifth20 := phase20_three_six_fifth (a 20 4) (c 20 5)
    (g20five.1 _ (by simp)) g20five.2 eq20five

  have e20six := caps_window_partial_edge width rows hc b hb
    20 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 6) ((Q 21).take 5) (c 20 6)=true at e20six
  rw [p20six,h21] at e20six
  have g20six := partial_bounds _ _ _ _ e20six
  have out20six := moving_output 20 _ _ _ (by decide) e20six
  have eq20six := congrArg (fun P : List Nat => P.getD 4 0) out20six
  change (a 20 5+(a 20 4)/10)%10+
    (a 20 4+(a 20 5+c 20 6)/10)%10=V at eq20six

  have e20seven := caps_window_partial_edge width rows hc b hb
    20 (by decide) 7 (by decide) hw7
  change partialEdgeB 20 ((Q 20).take 7) ((Q 21).take 6) (c 20 7)=true at e20seven
  rw [p20seven,p21six] at e20seven
  have g20seven := partial_bounds _ _ _ _ e20seven
  have out20seven := moving_output 20 _ _ _ (by decide) e20seven
  have eq20seven := congrArg (fun P : List Nat => P.getD 5 0) out20seven
  change (a 20 6+(a 20 5+(a 20 4)/10)/10)%10+
    (a 20 5+(a 20 6+c 20 7)/10)%10=a 21 5 at eq20seven
  have step20six := high_carry_step (b+20) (Q 20) 6
    (by have := hlen 20 (by decide); omega)
  change c 20 6=(a 20 6+c 20 7)/10 at step20six

  have e22six := caps_window_partial_edge width rows hc b hb
    22 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 6) ((Q 23).take 6) (c 22 6)=true at e22six
  rw [p22six,h23] at e22six
  have g22six := partial_bounds _ _ _ _ e22six
  have out22six := stationary_output 22 _ _ _ (by decide) e22six
  have eq22six := congrArg (fun P : List Nat => P.getD 5 0) out22six
  change (a 22 5+(D+1)/10)%10+(D+(a 22 5+c 22 6)/10)%10=13 at eq22six
  have sixth22 := phase22_eleven_thirteen_sixth 6 13 D (a 22 5) (c 22 6)
    (Or.inl rfl) (Or.inr rfl) hD
    (g22six.1 _ (by simp)) g22six.2 eq22six

  have e21six := caps_window_partial_edge width rows hc b hb
    21 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 6) ((Q 22).take 6) (c 21 6)=true at e21six
  rw [p21six,p22six] at e21six
  have g21six := partial_bounds _ _ _ _ e21six
  have out21six := stationary_output 21 _ _ _ (by decide) e21six
  have eq21six := congrArg (fun P : List Nat => P.getD 5 0) out21six
  change (a 21 5+V/10)%10+(a 21 5+c 21 6)%10=a 22 5 at eq21six
  simp only [lowV,Nat.add_zero] at eq21six
  have step21five := high_carry_step (b+21) (Q 21) 5
    (by have := hlen 21 (by decide); omega)
  change c 21 5=(a 21 5+c 21 6)/10 at step21five

  rcases choice with ⟨rfl,rfl,one⟩ | ⟨rfl,rfl,zero⟩
  · have rprofile := phase20_three_twelve_to_three (a 20 4) (a 20 5) (c 20 6)
      fifth20 (g20six.1 _ (by simp)) g20six.2 eq20six
    have actualprofile :
        a 20 5=0 ∨ (a 20 4=12 ∧ a 20 5=9 ∧ (a 20 6+c 20 7)/10=1) := by
      rcases rprofile with z | wrapped
      · exact Or.inl z
      · exact Or.inr ⟨wrapped.1,wrapped.2.1,step20six.symm.trans wrapped.2.2⟩
    have upper := phase20_zero_nine_next_upper (a 20 4) (a 20 5)
      (a 20 6) (c 20 7) (a 21 5)
      (g20seven.1 _ (by simp)) g20seven.2 actualprofile eq20seven
    have lower := phase21_zero_low_high_sixth (a 21 5) (c 21 6) (a 22 5)
      (g21six.1 _ (by simp)) g21six.2 sixth22
      (step21five.symm.trans one) eq21six
    omega
  · have sixth20 := phase20_three_twelve_to_eight (a 20 4) (a 20 5) (c 20 6)
      fifth20 (g20six.1 _ (by simp)) g20six.2 eq20six
    have lower := phase20_five_fourteen_next_lower (a 20 5) (a 20 6) (c 20 7)
      ((a 20 5+(a 20 4)/10)/10) (a 21 5)
      sixth20 (g20seven.1 _ (by simp)) g20seven.2 eq20seven
    have source21 := phase21_zero_low_zero_sixth (a 21 5) (c 21 6) (a 22 5)
      (g21six.1 _ (by simp)) g21six.2 sixth22
      (step21five.symm.trans zero) eq21six
    have selected : a 21 5=7 ∧ a 22 5=15 ∧ c 21 6=1 := by
      rcases source21 with low | high
      · omega
      · exact high
    rw [selected.1] at eq20seven p21six
    have seventh20 := phase20_three_twelve_five_fourteen_seventh
      (a 20 4) (a 20 5) (a 20 6) (c 20 7)
      fifth20 sixth20 (g20seven.1 _ (by simp)) g20seven.2 eq20seven
    rw [selected.2.1] at p22six
    exact ⟨rfl,rfl,p20four,fifth20,sixth20,seventh20,p21six,selected.2.2,p22six⟩


private theorem caps_A3_third_prior_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (h21 : (rows.getD (b+21) []).take 5=[9,5,17,11,13])
    (high21 : highCarry (b+21) (rows.getD (b+21) []) 5=0)
    (h22 : (rows.getD (b+22) []).take 5=[18,11,15,4,7])
    (h23 : (rows.getD (b+23) []).take 6=[16,11,8,10,11,13]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 21).take 5=[9,5,17,11,13] at h21
  change c 21 5=0 at high21
  change (Q 22).take 5=[18,11,15,4,7] at h22
  change (Q 23).take 6=[16,11,8,10,11,13] at h23
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have earlier := Terminal21SeventeenElevenThirteenEarlier.caps_phase21_seventeen_eleven_earlier_six
    width rows hc b hb 13 (Or.inr rfl) h21
  have p20six : (Q 20).take 6=[12,15,9,7,13,18] := by
    rcases earlier.2 with first | second | third
    · have bad : (13:Nat)=12 := first.1
      omega
    · have bad : (13:Nat)=12 := second.1
      omega
    · exact third.2.1
  have p20seven : (Q 20).take 7=[12,15,9,7,13,18,a 20 6] := by
    rw [take_succ_getD (Q 20) 6
      (by have := hlen 20 (by decide); omega),p20six] <;> rfl
  have p21six : (Q 21).take 6=[9,5,17,11,13,a 21 5] := by
    rw [take_succ_getD (Q 21) 5
      (by have := hlen 21 (by decide); omega),h21] <;> rfl
  have p22six : (Q 22).take 6=[18,11,15,4,7,a 22 5] := by
    rw [take_succ_getD (Q 22) 5
      (by have := hlen 22 (by decide); omega),h22] <;> rfl
  have e22six := caps_window_partial_edge width rows hc b hb
    22 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 6) ((Q 23).take 6) (c 22 6)=true at e22six
  rw [p22six,h23] at e22six
  have g22six := partial_bounds _ _ _ _ e22six
  have out22six := stationary_output 22 _ _ _ (by decide) e22six
  have eq22six := congrArg (fun P : List Nat => P.getD 5 0) out22six
  change (a 22 5)%10+(7+(a 22 5+c 22 6)/10)%10=13 at eq22six
  have sixth22 := phase22_eleven_thirteen_sixth 15 4 7 (a 22 5) (c 22 6)
    (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    (g22six.1 _ (by simp)) g22six.2 eq22six
  have e21six := caps_window_partial_edge width rows hc b hb
    21 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 6) ((Q 22).take 6) (c 21 6)=true at e21six
  rw [p21six,p22six] at e21six
  have g21six := partial_bounds _ _ _ _ e21six
  have out21six := stationary_output 21 _ _ _ (by decide) e21six
  have eq21six := congrArg (fun P : List Nat => P.getD 5 0) out21six
  change (a 21 5+1)%10+(a 21 5+c 21 6)%10=a 22 5 at eq21six
  have step21five := high_carry_step (b+21) (Q 21) 5
    (by have := hlen 21 (by decide); omega)
  change c 21 5=(a 21 5+c 21 6)/10 at step21five
  have small := phase21_one_low_zero_sixth (a 21 5) (c 21 6) (a 22 5)
    (g21six.1 _ (by simp)) g21six.2 sixth22
    (step21five.symm.trans high21) eq21six
  have e20seven := caps_window_partial_edge width rows hc b hb
    20 (by decide) 7 (by decide) hw7
  change partialEdgeB 20 ((Q 20).take 7) ((Q 21).take 6) (c 20 7)=true at e20seven
  rw [p20seven,p21six] at e20seven
  have g20seven := partial_bounds _ _ _ _ e20seven
  have out20seven := moving_output 20 _ _ _ (by decide) e20seven
  have eq20seven := congrArg (fun P : List Nat => P.getD 5 0) out20seven
  change (a 20 6+1)%10+(18+(a 20 6+c 20 7)/10)%10=a 21 5 at eq20seven
  have large := phase20_eighteen_next_lower (a 20 6) (c 20 7) (a 21 5)
    (g20seven.1 _ (by simp)) g20seven.2 eq20seven
  rcases small with two | seven <;> omega


theorem caps_phase31_ten_nine_thirteen_A_third_backward_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    8≤width ∧
    (rows.getD (b+21) []).take 6=[9,5,13,6,8,7] ∧
    highCarry (b+21) (rows.getD (b+21) []) 5=0 ∧
    highCarry (b+21) (rows.getD (b+21) []) 6=1 ∧
    (rows.getD (b+22) []).take 6=[18,11,6,13,16,15] ∧
    (rows.getD (b+20) []).take 4=[12,15,9,3] ∧
    ((rows.getD (b+20) []).getD 4 0=3 ∨ (rows.getD (b+20) []).getD 4 0=12) ∧
    ((rows.getD (b+20) []).getD 5 0=5 ∨ (rows.getD (b+20) []).getD 5 0=14) ∧
    ((rows.getD (b+20) []).getD 6 0=2 ∨ (rows.getD (b+20) []).getD 6 0=11) := by
  have history :=
    Terminal31TenNineThirteenAThirdSeventhHistory.caps_phase31_ten_nine_thirteen_A_third_seventh_history
      width rows hc b hb h31 h27 h25
  have hw7 : 7≤width := history.1
  have seventh23 :
      (rows.getD (b+23) []).getD 6 0=5 ∨
      (rows.getD (b+23) []).getD 6 0=6 ∨
      (rows.getD (b+23) []).getD 6 0=8 ∨
      (rows.getD (b+23) []).getD 6 0=9 := by
    have profiles := history.2.2.2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles
    rcases profiles with one | two | three | four | five | six <;> omega
  have hw8 : 8≤width := by
    by_cases enough : 8≤width
    · exact enough
    · have we : width=7 := by omega
      have tail := caps_scalar_tail width rows hc (b+23) (by omega)
      rw [we] at tail
      change (rows.getD (b+23) []).getD 6 0=scalar (b+23) at tail
      have scalars : scalar (b+23)=4 ∨ scalar (b+23)=16 ∨ scalar (b+23)=10 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      omega
  have p23five : (rows.getD (b+23) []).take 5=[16,11,8,10,11] := by
    simpa only [List.take_take] using congrArg (List.take 5) history.2.1
  have prior := Terminal23EightTenElevenPriorFive.caps_phase23_eight_ten_eleven_prior_five
    width rows hc b hb p23five
  rcases prior with first | second | third
  · have wrong := caps_A3_low_prior_history width rows hc b hb hw7 7 3
      (Or.inl ⟨rfl,rfl,first.2.2⟩) first.2.1 first.1 history.2.1
    have bad : (7:Nat)=16 := wrong.1
    omega
  · have selected := caps_A3_low_prior_history width rows hc b hb hw7 16 8
      (Or.inr ⟨rfl,rfl,second.2.2⟩) second.2.1 second.1 history.2.1
    rcases selected with ⟨_,_,p20,q20,r20,z20,p21,high216,p22⟩
    exact ⟨hw8,p21,second.2.2,high216,p22,p20,q20,r20,z20⟩
  · exact False.elim (caps_A3_third_prior_impossible width rows hc b hb hw7
      third.2.1 third.2.2 third.1 history.2.1)

end W20ScalarT240.Terminal31AThirdBackwardHistory
