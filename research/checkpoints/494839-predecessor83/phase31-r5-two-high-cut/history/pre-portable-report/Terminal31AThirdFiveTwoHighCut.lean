import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31AThirdFiveEighthRefinement
import P196.W20ScalarT240.Terminal31AThirdRemaining
import P196.W20ScalarT240.Terminal31TenNineThirteenAForwardSixth
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlier
import P196.W20ScalarT240.Terminal31Phase36FifteenProfile

/-!
Original A3 R5 and actual36 fifth15 exclude actual27 seventh2 with its
actual inward carry H27(7)=1. All rows and carries are the original caps
rows. Source26 seventh0 bounds target27 eighth without selecting H26(6)
or H26(7). Both ninth-coefficient crossings are retained in the next
actual27--33 chain. Six complete structural copies are from d6fb494b.
Source-only: native elaboration, replay and endpoint audits remain pending.
-/
namespace W20ScalarT240.Terminal31AThirdFiveTwoHighCut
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

private theorem phase27_two_high_initial (d F e G f D : Nat)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (e28 : (5+1)%10+(10+(5+d)/10)%10=F)
    (e29 : F%10+(F+e)%10=G)
    (e30 : G%10+(9+(G+f)/10)%10=D) :
    F=6 ∧ G=12+e ∧ D=2+e := by
  have q28 : (5+d)/10=0 := by omega
  rw [q28] at e28
  have six : F=6 := by omega
  have small : 6+e<10 := by omega
  rw [six,Nat.mod_eq_of_lt small] at e29
  have twelve : G=12+e := by omega
  have q30 : (G+f)/10=1 := by omega
  have rem : G%10=G-10 := by omega
  rw [q30,rem] at e30
  exact ⟨six,twelve,by omega⟩

private theorem phase26_zero_next_upper (X c C : Nat)
    (hX : X≤18) (hc : c≤1)
    (he : X%10+(0+(X+c)/10)%10=C) : C≤10 := by
  have carry : (X+c)/10≤1 := by omega
  have small : (X+c)/10<10 := by omega
  have rem : X%10<10 := Nat.mod_lt _ (by decide)
  rw [Nat.zero_add,Nat.mod_eq_of_lt small] at he
  omega

private theorem phase27_high_next_domain (C c B : Nat)
    (hC : C≤10) (hc : c≤1) (high : (C+c)/10=1)
    (he : C%10+(C+c)%10=B) : B=9 ∨ B=0 ∨ B=1 := by
  have domain : C=9 ∨ C=10 := by omega
  rcases domain with rfl | rfl
  · have one : c=1 := by omega
    simp only [one] at he
    exact Or.inl (by omega)
  · have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

private theorem phase28_five_next_domain (B d A e : Nat)
    (hB : B=9 ∨ B=0 ∨ B=1) (hd : d≤1) (he : e≤1)
    (edge : B%10+(5+(B+d)/10)%10=A)
    (high : (A+e)/10=1) : A=14 ∨ A=15 := by
  have upper : B≤9 := by rcases hB with h | h | h <;> omega
  have carry : (B+d)/10≤1 := by omega
  have low : B<10 := by omega
  have highsmall : 5+(B+d)/10<10 := by omega
  rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt highsmall] at edge
  rcases hB with h | h | h <;> omega

private theorem phase29_fourteen_fifteen_next (A c S : Nat)
    (hA : A=14 ∨ A=15) (hc : c≤1)
    (he : A%10+(A+c)%10=S) :
    S=8 ∨ S=9 ∨ S=10 ∨ S=11 := by
  rcases hA with rfl | rfl <;> omega

private theorem phase30_thirteen_high_next (S c V e : Nat)
    (hS : S=8 ∨ S=9 ∨ S=10 ∨ S=11)
    (hc : c≤1) (he : e≤1)
    (edge : (S+1)%10+(13+(S+c)/10)%10=V)
    (high : (V+e)/10=1) : V=12 := by
  have upper : S≤11 := by rcases hS with h | h | h | h <;> omega
  have carry : (S+c)/10≤1 := by omega
  have rem : (13+(S+c)/10)%10=3+(S+c)/10 := by omega
  rw [rem] at edge
  rcases hS with rfl | rfl | rfl | rfl <;> omega

private theorem phase31_twelve_next_domain (c U : Nat)
    (hc : c≤1) (he : 12%10+(12+c)%10=U) : U=4 ∨ U=5 := by
  omega

private theorem phase32_eight_next_lower (U c T : Nat)
    (hU : U=4 ∨ U=5) (hc : c≤1)
    (he : U%10+(8+(U+c)/10)%10=T) : 12≤T := by
  rcases hU with rfl | rfl <;> omega

theorem caps_phase31_ten_nine_thirteen_A_third_five_two_high_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11])
    (hR : (rows.getD (b+23) []).getD 6 0=5)
    (h365 : (rows.getD (b+36) []).getD 4 0=15)
    (htwo : (rows.getD (b+27) []).getD 6 0=2)
    (hhigh : highCarry (b+27) (rows.getD (b+27) []) 7=1) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s j : Nat) := highCarry (b+s) (Q s) j
  change a 23 6=5 at hR
  change a 27 6=2 at htwo
  change c 27 7=1 at hhigh
  have refined :=
    Terminal31AThirdFiveEighthRefinement.caps_phase31_ten_nine_thirteen_A_third_five_eighth_refinement
      width rows hc b hb h31 h27 h25 hR
  have hw10 : 10≤width := refined.1
  have zero26 : a 26 6=0 := by
    have histories := refined.2.2
    change (a 21 7,c 21 8,a 22 7,a 23 7,c 23 8,a 24 7,a 25 6,c 25 7,a 26 6,a 27 6) ∈
      [(11,1,3,13,0,6,9,1,0,2),
       (11,1,3,13,1,7,10,0,1,3),
       (11,1,3,13,1,7,10,1,2,4),
       (12,0,4,14,0,8,11,1,4,6),
       (13,1,7,17,1,15,9,1,0,2),
       (14,0,8,18,1,17,11,0,3,5),
       (14,0,8,18,1,17,11,1,4,6)] at histories
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at histories
    rcases histories with first | second | third | fourth | fifth | sixth | seventh <;> omega
  have remaining :=
    Terminal31AThirdRemaining.caps_phase31_ten_nine_thirteen_A_third_two_profiles
      width rows hc b hb h31 h27 h25
  have selected : a 25 5=10 ∧ c 25 6=1 ∧ a 26 5=2 := by
    have profiles := remaining.2.2.2
    change (a 23 6,c 23 7,a 24 6,c 24 6,a 25 5,c 25 6,a 26 5) ∈
      [(5,1,12,1,10,1,2),(6,0,13,1,11,1,4)] at profiles
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles
    rcases profiles with five | six <;> omega
  rcases selected with ⟨six25,high256,six26⟩
  have forward :=
    Terminal31TenNineThirteenAForwardSixth.caps_phase31_ten_nine_thirteen_A_forward_sixth
      width rows hc b hb h31 h27
  have later : a 27 5=5 ∧ c 27 6=0 ∧ a 28 5=10 ∧ a 29 4=4 := by
    rcases forward.2 with first | second | third
    · have domain : a 26 5=0 ∨ a 26 5=9 := by
        rcases first.1 with zero | nine
        · exact Or.inl zero
        · exact Or.inr nine.2.1
      omega
    · exact second.2
    · have domain : a 26 5=4 ∨ a 26 5=13 := third.1
      omega
  have earlier :=
    Terminal31TenNineThirteenEarlier.caps_phase31_ten_nine_thirteen_earlier_history
      width rows hc b hb h31
  have future :=
    Terminal31Phase36FifteenProfile.caps_phase31_ten_nine_thirteen_phase36_fifteen_profile
      width rows hc b hb h31 h365
  have hlen (s : Nat) (hs : s≤36) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  change (Q 25).take 5=[8,12,10,5,11] at h25
  change (Q 27).take 5=[14,13,6,4,6] at h27
  change (Q 31).take 5=[8,10,10,9,13] at h31
  have p25six : (Q 25).take 6=[8,12,10,5,11,10] := by
    rw [take_succ_getD (Q 25) 5 (by have := hlen 25 (by decide); omega),h25]
    change [8,12,10,5,11]++[a 25 5]=[8,12,10,5,11,10]
    rw [six25]
  have e25six := caps_window_partial_edge width rows hc b hb
    25 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 6) ((Q 26).take 6) (c 25 6)=true at e25six
  rw [p25six,high256] at e25six
  have out25six := stationary_output 25 _ _ _ (by decide) e25six
  change [17,5,1,12,3,2]=(Q 26).take 6 at out25six
  have p26six : (Q 26).take 6=[17,5,1,12,3,2] := out25six.symm
  have p27six : (Q 27).take 6=[14,13,6,4,6,a 27 5] := by
    rw [take_succ_getD (Q 27) 5 (by have := hlen 27 (by decide); omega),h27] <;> rfl
  rw [later.1] at p27six
  have p27seven : (Q 27).take 7=[14,13,6,4,6,5,a 27 6] := by
    rw [take_succ_getD (Q 27) 6 (by have := hlen 27 (by decide); omega),p27six] <;> rfl
  rw [htwo] at p27seven
  have e27six := caps_window_partial_edge width rows hc b hb
    27 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 6) ((Q 28).take 6) (c 27 6)=true at e27six
  rw [p27six,later.2.1] at e27six
  have out27six := stationary_output 27 _ _ _ (by decide) e27six
  change [9,7,13,8,12,10]=(Q 28).take 6 at out27six
  have p28six : (Q 28).take 6=[9,7,13,8,12,10] := out27six.symm
  have e27seven := caps_window_partial_edge width rows hc b hb
    27 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 7) ((Q 28).take 7) (c 27 7)=true at e27seven
  rw [p27seven,hhigh] at e27seven
  have out27seven := stationary_output 27 _ _ _ (by decide) e27seven
  change [9,7,13,8,12,10,5]=(Q 28).take 7 at out27seven
  have p28seven : (Q 28).take 7=[9,7,13,8,12,10,5] := out27seven.symm
  have p29four : (Q 29).take 4=[17,11,12,11] := by
    rcases earlier.2.2.1 with four | nine
    · have hprefix := congrArg (List.take 4) four
      simpa [List.take_take] using hprefix
    · have hprefix := congrArg (List.take 4) nine
      simpa [List.take_take] using hprefix
  have p29five : (Q 29).take 5=[17,11,12,11,a 29 4] := by
    rw [take_succ_getD (Q 29) 4 (by have := hlen 29 (by decide); omega),p29four] <;> rfl
  rw [later.2.2.2] at p29five
  have p29six : (Q 29).take 6=[17,11,12,11,4,a 29 5] := by
    rw [take_succ_getD (Q 29) 5 (by have := hlen 29 (by decide); omega),p29five] <;> rfl
  have p30five : (Q 30).take 5=[15,4,6,3,9] := earlier.1
  have p30six : (Q 30).take 6=[15,4,6,3,9,a 30 5] := by
    rw [take_succ_getD (Q 30) 5 (by have := hlen 30 (by decide); omega),p30five] <;> rfl
  have p31six : (Q 31).take 6=[8,10,10,9,13,a 31 5] := by
    rw [take_succ_getD (Q 31) 5 (by have := hlen 31 (by decide); omega),h31] <;> rfl
  have e28seven := caps_window_partial_edge width rows hc b hb
    28 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 28 ((Q 28).take 7) ((Q 29).take 6) (c 28 7)=true at e28seven
  rw [p28seven,p29six] at e28seven
  have g28seven := partial_bounds _ _ _ _ e28seven
  have out28seven := moving_output 28 _ _ _ (by decide) e28seven
  have eq28seven := congrArg (fun P : List Nat => P.getD 5 0) out28seven
  change (5+1)%10+(10+(5+c 28 7)/10)%10=a 29 5 at eq28seven
  have e29six := caps_window_partial_edge width rows hc b hb
    29 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 29 ((Q 29).take 6) ((Q 30).take 6) (c 29 6)=true at e29six
  rw [p29six,p30six] at e29six
  have g29six := partial_bounds _ _ _ _ e29six
  have out29six := stationary_output 29 _ _ _ (by decide) e29six
  have eq29six := congrArg (fun P : List Nat => P.getD 5 0) out29six
  change (a 29 5)%10+(a 29 5+c 29 6)%10=a 30 5 at eq29six
  have e30six := caps_window_partial_edge width rows hc b hb
    30 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 30 ((Q 30).take 6) ((Q 31).take 6) (c 30 6)=true at e30six
  rw [p30six,p31six] at e30six
  have g30six := partial_bounds _ _ _ _ e30six
  have out30six := stationary_output 30 _ _ _ (by decide) e30six
  have eq30six := congrArg (fun P : List Nat => P.getD 5 0) out30six
  change (a 30 5)%10+(9+(a 30 5+c 30 6)/10)%10=a 31 5 at eq30six
  have initial := phase27_two_high_initial (c 28 7) (a 29 5) (c 29 6)
    (a 30 5) (c 30 6) (a 31 5) g28seven.2 g29six.2 g30six.2
    eq28seven eq29six eq30six
  have middle : c 29 6=1 ∧ a 30 5=13 ∧ a 31 5=3 ∧
      c 31 6=1 ∧ a 32 5=8 ∧ a 33 4=15 ∧ c 33 5=0 := by
    have profiles := future.2.2.2.2
    change (a 31 5,c 31 6,a 32 5,a 33 4,c 33 5,a 34 4,a 35 4,c 35 5) ∈
      [(1,0,3,10,1,1,7,0),(3,1,8,15,0,10,7,0),
       (5,1,12,10,1,1,7,0),(8,0,17,15,0,10,7,0)] at profiles
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles
    rcases profiles with first | second | third | fourth <;> omega
  rcases middle with ⟨high296,six30,six31,high316,six32,five33,zero335⟩
  rw [initial.1] at p29six
  rw [six30] at p30six
  rw [six31] at p31six
  have p26seven : (Q 26).take 7=[17,5,1,12,3,2,a 26 6] := by
    rw [take_succ_getD (Q 26) 6 (by have := hlen 26 (by decide); omega),p26six] <;> rfl
  rw [zero26] at p26seven
  have p26eight : (Q 26).take 8=[17,5,1,12,3,2,0,a 26 7] := by
    rw [take_succ_getD (Q 26) 7 (by have := hlen 26 (by decide); omega),p26seven] <;> rfl
  have p27eight : (Q 27).take 8=[14,13,6,4,6,5,2,a 27 7] := by
    rw [take_succ_getD (Q 27) 7 (by have := hlen 27 (by decide); omega),p27seven] <;> rfl
  have p28eight : (Q 28).take 8=[9,7,13,8,12,10,5,a 28 7] := by
    rw [take_succ_getD (Q 28) 7 (by have := hlen 28 (by decide); omega),p28seven] <;> rfl
  have p29seven : (Q 29).take 7=[17,11,12,11,4,6,a 29 6] := by
    rw [take_succ_getD (Q 29) 6 (by have := hlen 29 (by decide); omega),p29six] <;> rfl
  have p30seven : (Q 30).take 7=[15,4,6,3,9,13,a 30 6] := by
    rw [take_succ_getD (Q 30) 6 (by have := hlen 30 (by decide); omega),p30six] <;> rfl
  have p31seven : (Q 31).take 7=[8,10,10,9,13,3,a 31 6] := by
    rw [take_succ_getD (Q 31) 6 (by have := hlen 31 (by decide); omega),p31six] <;> rfl
  have p32five : (Q 32).take 5=[18,1,2,0,7] := future.1
  have p32six : (Q 32).take 6=[18,1,2,0,7,a 32 5] := by
    rw [take_succ_getD (Q 32) 5 (by have := hlen 32 (by decide); omega),p32five] <;> rfl
  rw [six32] at p32six
  have p32seven : (Q 32).take 7=[18,1,2,0,7,8,a 32 6] := by
    rw [take_succ_getD (Q 32) 6 (by have := hlen 32 (by decide); omega),p32six] <;> rfl
  have p33four : (Q 33).take 4=[10,3,2,7] := future.2.1
  have p33five : (Q 33).take 5=[10,3,2,7,a 33 4] := by
    rw [take_succ_getD (Q 33) 4 (by have := hlen 33 (by decide); omega),p33four] <;> rfl
  rw [five33] at p33five
  have p33six : (Q 33).take 6=[10,3,2,7,15,a 33 5] := by
    rw [take_succ_getD (Q 33) 5 (by have := hlen 33 (by decide); omega),p33five] <;> rfl

  have e26eight := caps_window_partial_edge width rows hc b hb
    26 (by decide) 8 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 8) ((Q 27).take 8) (c 26 8)=true at e26eight
  rw [p26eight,p27eight] at e26eight
  have g26eight := partial_bounds _ _ _ _ e26eight
  have out26eight := stationary_output 26 _ _ _ (by decide) e26eight
  have eq26eight := congrArg (fun P : List Nat => P.getD 7 0) out26eight
  change (a 26 7)%10+(0+(a 26 7+c 26 8)/10)%10=a 27 7 at eq26eight
  have upper27 : a 27 7≤10 := phase26_zero_next_upper _ _ _
    (g26eight.1 _ (by simp)) g26eight.2 eq26eight
  have e27eight := caps_window_partial_edge width rows hc b hb
    27 (by decide) 8 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 8) ((Q 28).take 8) (c 27 8)=true at e27eight
  rw [p27eight,p28eight] at e27eight
  have g27eight := partial_bounds _ _ _ _ e27eight
  have out27eight := stationary_output 27 _ _ _ (by decide) e27eight
  have eq27eight := congrArg (fun P : List Nat => P.getD 7 0) out27eight
  change (a 27 7)%10+(a 27 7+c 27 8)%10=a 28 7 at eq27eight
  have step277 := high_carry_step (b+27) (Q 27) 7
    (by have := hlen 27 (by decide); omega)
  change c 27 7=(a 27 7+c 27 8)/10 at step277
  have domain28 := phase27_high_next_domain (a 27 7) (c 27 8) (a 28 7)
    upper27 g27eight.2 (step277.symm.trans hhigh) eq27eight
  have e28eight := caps_window_partial_edge width rows hc b hb
    28 (by decide) 8 (by decide) (by omega)
  change partialEdgeB 28 ((Q 28).take 8) ((Q 29).take 7) (c 28 8)=true at e28eight
  rw [p28eight,p29seven] at e28eight
  have g28eight := partial_bounds _ _ _ _ e28eight
  have out28eight := moving_output 28 _ _ _ (by decide) e28eight
  have eq28eight := congrArg (fun P : List Nat => P.getD 6 0) out28eight
  change (a 28 7)%10+(5+(a 28 7+c 28 8)/10)%10=a 29 6 at eq28eight
  have e29seven := caps_window_partial_edge width rows hc b hb
    29 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 29 ((Q 29).take 7) ((Q 30).take 7) (c 29 7)=true at e29seven
  rw [p29seven,p30seven] at e29seven
  have g29seven := partial_bounds _ _ _ _ e29seven
  have out29seven := stationary_output 29 _ _ _ (by decide) e29seven
  have eq29seven := congrArg (fun P : List Nat => P.getD 6 0) out29seven
  change (a 29 6)%10+(a 29 6+c 29 7)%10=a 30 6 at eq29seven
  have step296 := high_carry_step (b+29) (Q 29) 6
    (by have := hlen 29 (by decide); omega)
  change c 29 6=(a 29 6+c 29 7)/10 at step296
  have domain29 := phase28_five_next_domain (a 28 7) (c 28 8) (a 29 6) (c 29 7)
    domain28 g28eight.2 g29seven.2 eq28eight (step296.symm.trans high296)
  have domain30 := phase29_fourteen_fifteen_next (a 29 6) (c 29 7) (a 30 6)
    domain29 g29seven.2 eq29seven
  have e30seven := caps_window_partial_edge width rows hc b hb
    30 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 30 ((Q 30).take 7) ((Q 31).take 7) (c 30 7)=true at e30seven
  rw [p30seven,p31seven] at e30seven
  have g30seven := partial_bounds _ _ _ _ e30seven
  have out30seven := stationary_output 30 _ _ _ (by decide) e30seven
  have eq30seven := congrArg (fun P : List Nat => P.getD 6 0) out30seven
  change (a 30 6+1)%10+(13+(a 30 6+c 30 7)/10)%10=a 31 6 at eq30seven
  have e31seven := caps_window_partial_edge width rows hc b hb
    31 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 31 ((Q 31).take 7) ((Q 32).take 7) (c 31 7)=true at e31seven
  rw [p31seven,p32seven] at e31seven
  have g31seven := partial_bounds _ _ _ _ e31seven
  have out31seven := stationary_output 31 _ _ _ (by decide) e31seven
  have eq31seven := congrArg (fun P : List Nat => P.getD 6 0) out31seven
  change (a 31 6)%10+(a 31 6+c 31 7)%10=a 32 6 at eq31seven
  have step316 := high_carry_step (b+31) (Q 31) 6
    (by have := hlen 31 (by decide); omega)
  change c 31 6=(a 31 6+c 31 7)/10 at step316
  have twelve31 := phase30_thirteen_high_next (a 30 6) (c 30 7) (a 31 6) (c 31 7)
    domain30 g30seven.2 g31seven.2 eq30seven (step316.symm.trans high316)
  have domain32 := phase31_twelve_next_domain (c 31 7) (a 32 6) g31seven.2
    (by simpa only [twelve31] using eq31seven)
  have e32seven := caps_window_partial_edge width rows hc b hb
    32 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 32 ((Q 32).take 7) ((Q 33).take 6) (c 32 7)=true at e32seven
  rw [p32seven,p33six] at e32seven
  have g32seven := partial_bounds _ _ _ _ e32seven
  have out32seven := moving_output 32 _ _ _ (by decide) e32seven
  have eq32seven := congrArg (fun P : List Nat => P.getD 5 0) out32seven
  change (a 32 6)%10+(8+(a 32 6+c 32 7)/10)%10=a 33 5 at eq32seven
  have lower33 := phase32_eight_next_lower (a 32 6) (c 32 7) (a 33 5)
    domain32 g32seven.2 eq32seven
  have step335 := high_carry_step (b+33) (Q 33) 5
    (by have := hlen 33 (by decide); omega)
  change c 33 5=(a 33 5+c 33 6)/10 at step335
  rw [zero335] at step335
  omega

end W20ScalarT240.Terminal31AThirdFiveTwoHighCut

