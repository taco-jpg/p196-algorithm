import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal20To22Profile

/-! Three paired original21/22 histories before actual23[16,11,8,10,11].
Original20 bounds exclude source21 fourth1, fourth16, 和 the large fifth17
alternative under fourth11. All actual row/carry witnesses remain unchanged.
Fifteen complete private helpers are copied byte-exact from reviewed ec07;
the source22 domain helper is copied byte-exact from reviewed f267.
Only the two final scalar pair/join lemmas 和 the target-specific original-row
adapter are new. No A-branch, extra width, or free-carry premise is added.
Source only; compilation, endpoint audit 和 canonical replay pending. -/
namespace W20ScalarT240.Terminal23EightTenElevenPriorFive
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem repair_index (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤31) :
    b+s<239 ∧ b+s<240 ∧ (b+s)%80≠45 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_length_six (Q : List Nat) (width : Nat)
    (hlen : Q.length=width) (hw6 : 6≤width) : 6≤Q.length := by
  simpa only [hlen] using hw6

private theorem repair_bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem repair_one_prior (q r z u k l p : Nat)
    (ht : (q=6 ∧ z=13 ∧ k=0) ∨ (q=15 ∧ z=17 ∧ k=1))
    (hf : (k=0 ∧ r=4 ∧ u=1 ∧ l=1) ∨
      (k=0 ∧ r=13 ∧ u=6 ∧ l=0) ∨
      (k=1 ∧ r=4 ∧ u=11 ∧ l=1) ∨
      (k=1 ∧ r=13 ∧ u=16 ∧ l=0))
    (hm : (z=13 ∧ p=3) ∨ (z=17 ∧ p=7)) (hu : u=1) : p=3 := by
  rcases ht with low | high <;>
    rcases hf with one | two | three | four <;>
    rcases hm with three | seven <;> omega

private theorem repair_fourth_histories (q r z u k l p : Nat)
    (ht : (q=6 ∧ z=13 ∧ k=0) ∨ (q=15 ∧ z=17 ∧ k=1))
    (hf : (k=0 ∧ r=4 ∧ u=1 ∧ l=1) ∨
      (k=0 ∧ r=13 ∧ u=6 ∧ l=0) ∨
      (k=1 ∧ r=4 ∧ u=11 ∧ l=1) ∨
      (k=1 ∧ r=13 ∧ u=16 ∧ l=0))
    (hm : (z=13 ∧ p=3) ∨ (z=17 ∧ p=7)) (hu : u≠1) :
    (q=6 ∧ r=13 ∧ z=13 ∧ u=6 ∧ k=0 ∧ l=0 ∧ p=3) ∨
      (q=15 ∧ r=4 ∧ z=17 ∧ u=11 ∧ k=1 ∧ l=1 ∧ p=7) ∨
      (q=15 ∧ r=13 ∧ z=17 ∧ u=16 ∧ k=1 ∧ l=0 ∧ p=7) := by
  rcases ht with low | high <;>
    rcases hf with one | two | three | four <;>
    rcases hm with three | seven <;> omega

private theorem repair_large_prior (q r z u k l p : Nat)
    (hh : (q=6 ∧ r=13 ∧ z=13 ∧ u=6 ∧ k=0 ∧ l=0 ∧ p=3) ∨
      (q=15 ∧ r=4 ∧ z=17 ∧ u=11 ∧ k=1 ∧ l=1 ∧ p=7) ∨
      (q=15 ∧ r=13 ∧ z=17 ∧ u=16 ∧ k=1 ∧ l=0 ∧ p=7)) (hu : u=11 ∨ u=16) : p=7 := by
  rcases hh with low | middle | high <;> rcases hu with eleven | sixteen <;> omega

private theorem repair_fifth_sixteen_upper (u s v k : Nat)
    (hh : (u=6 ∧ s=7 ∧ v=3 ∧ k=1) ∨
      (u=6 ∧ s=16 ∧ v=8 ∧ k=0) ∨
      (u=11 ∧ s=7 ∧ v=13 ∧ k=0) ∨
      (u=11 ∧ s=16 ∧ v=17 ∧ k=1) ∨
      (u=16 ∧ s=7 ∧ v=3 ∧ k=0) ∨
      (u=16 ∧ s=16 ∧ v=7 ∧ k=1)) (hu : u=16) : v≤7 := by
  rcases hh with one | two | three | four | five | six <;> omega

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

private theorem phase21_six_fifteen_third (z c T : Nat)
    (hz : z≤18) (hc : c≤1) (hT : T=6 ∨ T=15)
    (hq : (z+c)/10=1) (he : z%10+(z+c)%10=T) :
    (T=6 ∧ z=13 ∧ c=0) ∨ (T=15 ∧ z=17 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hT with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_fourth_pairs (u c R k : Nat)
    (hu : u≤18) (hc : c≤1) (hR : R=4 ∨ R=13)
    (hk : k=0 ∨ k=1) (hq : (u+c)/10=k)
    (he : (u+1)%10+(u+c)%10=R) :
    (k=0 ∧ R=4 ∧ u=1 ∧ c=1) ∨
    (k=0 ∧ R=13 ∧ u=6 ∧ c=0) ∨
    (k=1 ∧ R=4 ∧ u=11 ∧ c=1) ∨
    (k=1 ∧ R=13 ∧ u=16 ∧ c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hR with rfl | rfl <;> rcases hk with rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

private theorem phase20_third_zero_profiles (p c Z : Nat)
    (hp : p≤18) (hc : c≤1) (hZ : Z=13 ∨ Z=17)
    (hq : (p+c)/10=0)
    (he : (p+1)%10+(9+(p+c)/10)%10=Z) :
    (Z=13 ∧ p=3) ∨ (Z=17 ∧ p=7) := by
  rw [hq] at he
  simp at he
  rcases hZ with thirteen | seventeen <;> omega

private theorem phase20_three_fourth_lower (q c U : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : q%10+(3+(q+c)/10)%10=U) : 3≤U := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_seven_sixteen_fifth (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : q%10+(7+(q+c)/10)%10=16) :
    (q=9 ∧ c=0) ∨ q=18 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_seven_eleven_fifth (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : q%10+(7+(q+c)/10)%10=11) :
    q=4 ∨ q=13 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_four_thirteen_next_upper (q r c V : Nat)
    (hq : q=4 ∨ q=13) (hc : c≤1)
    (he : (r+q/10)%10+(q+c)%10=V) : V≤14 := by
  have low : (r+q/10)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : c=0 ∨ c=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp at he low <;>
    omega

private theorem phase22_eight_ten_eleven_domains (q r s c : Nat)
    (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 22 [18,11,q,r,s] [16,11,8,10,11] c=true) :
    (q=6 ∨ q=15) ∧ (r=4 ∨ r=13) ∧ (s=7 ∨ s=16) := by
  have out := stationary_output 22 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (q+1)%10+(11+(q+(r+(s+c)/10)/10)/10)%10=8 at e3
  change (r+(q+1)/10)%10+(q+(r+(s+c)/10)/10)%10=10 at e4
  change (s+(r+(q+1)/10)/10)%10+(r+(s+c)/10)%10=11 at e5
  have inner : (s+c)/10≤1 := by omega
  have middle : (r+(s+c)/10)/10≤1 := by omega
  have outer : (q+(r+(s+c)/10)/10)/10=0 ∨
      (q+(r+(s+c)/10)/10)/10=1 := by omega
  have qd : q=6 ∨ q=15 := by
    rcases outer with bit | bit <;> simp [bit] at e3 <;> omega
  have mbits : (r+(s+c)/10)/10=0 ∨
      (r+(s+c)/10)/10=1 := by omega
  have rd : r=4 ∨ r=13 := by
    rcases qd with rfl | rfl <;> rcases mbits with bit | bit <;>
      simp [bit] at e4 <;> omega
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  have sd : s=7 ∨ s=16 := by
    rcases qd with rfl | rfl <;> rcases rd with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit] at e5 <;> omega
  exact ⟨qd,rd,sd⟩

private theorem phase21_seven_sixteen_fifth_pairs (u v c S k : Nat)
    (hv : v≤18) (hc : c≤1) (hS : S=7 ∨ S=16)
    (hu : (u=6 ∧ k=0) ∨ (u=11 ∧ k=1) ∨ (u=16 ∧ k=0))
    (hq : (v+c)/10=k)
    (he : (v+(u+1)/10)%10+(v+c)%10=S) :
    (u=6 ∧ S=7 ∧ v=3 ∧ c=1) ∨
    (u=6 ∧ S=16 ∧ v=8 ∧ c=0) ∨
    (u=11 ∧ S=7 ∧ v=13 ∧ c=0) ∨
    (u=11 ∧ S=16 ∧ v=17 ∧ c=1) ∨
    (u=16 ∧ S=7 ∧ v=3 ∧ c=0) ∨
    (u=16 ∧ S=16 ∧ v=7 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hS with rfl | rfl <;> rcases bits with rfl | rfl <;>
    simp at he <;> omega

private theorem phase20_sixteen_next_lower (q r c V : Nat)
    (hq : (q=9 ∧ c=0) ∨ q=18) (hc : c≤1)
    (he : (r+q/10)%10+(q+c)%10=V) : 8≤V := by
  rcases hq with ⟨rfl,rfl⟩ | rfl
  · simp at he
    omega
  · have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl <;> simp at he <;> omega

private theorem phase21_seven_sixteen_join (q r s z u v k : Nat)
    (hfour : (q=6 ∧ r=13 ∧ z=13 ∧ u=6) ∨
      (q=15 ∧ r=4 ∧ z=17 ∧ u=11) ∨
      (q=15 ∧ r=13 ∧ z=17 ∧ u=16))
    (hfive : (u=6 ∧ s=7 ∧ v=3 ∧ k=1) ∨
      (u=6 ∧ s=16 ∧ v=8 ∧ k=0) ∨
      (u=11 ∧ s=7 ∧ v=13 ∧ k=0) ∨
      (u=11 ∧ s=16 ∧ v=17 ∧ k=1) ∨
      (u=16 ∧ s=7 ∧ v=3 ∧ k=0) ∨
      (u=16 ∧ s=16 ∧ v=7 ∧ k=1))
    (hnot : u≠16) (hupper : u≠11 ∨ v≤14) :
    (q=6 ∧ r=13 ∧ s=7 ∧ z=13 ∧ u=6 ∧ v=3 ∧ k=1) ∨
    (q=6 ∧ r=13 ∧ s=16 ∧ z=13 ∧ u=6 ∧ v=8 ∧ k=0) ∨
    (q=15 ∧ r=4 ∧ s=7 ∧ z=17 ∧ u=11 ∧ v=13 ∧ k=0) := by
  rcases hfour with low | middle | high <;>
    rcases hfive with one | two | three | four | five | six <;>
    rcases hupper with different | bound <;> omega

theorem caps_phase23_eight_ten_eleven_prior_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h23 : (rows.getD (b+23) []).take 5=[16,11,8,10,11]) :
    ((rows.getD (b+22) []).take 5=[18,11,6,13,7] ∧
      (rows.getD (b+21) []).take 5=[9,5,13,6,3] ∧
      highCarry (b+21) (rows.getD (b+21) []) 5=1) ∨
    ((rows.getD (b+22) []).take 5=[18,11,6,13,16] ∧
      (rows.getD (b+21) []).take 5=[9,5,13,6,8] ∧
      highCarry (b+21) (rows.getD (b+21) []) 5=0) ∨
    ((rows.getD (b+22) []).take 5=[18,11,15,4,7] ∧
      (rows.getD (b+21) []).take 5=[9,5,17,11,13] ∧
      highCarry (b+21) (rows.getD (b+21) []) 5=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 23).take 5=[16,11,8,10,11] at h23
  change ((Q 22).take 5=[18,11,6,13,7] ∧
      (Q 21).take 5=[9,5,13,6,3] ∧ c 21 5=1) ∨
    ((Q 22).take 5=[18,11,6,13,16] ∧
      (Q 21).take 5=[9,5,13,6,8] ∧ c 21 5=0) ∨
    ((Q 22).take 5=[18,11,15,4,7] ∧
      (Q 21).take 5=[9,5,17,11,13] ∧ c 21 5=0)
  have hw6 := caps_width_six width rows hc
  have original := Terminal20To22Profile.caps_phase20_to22_profile
    width rows hc b hb
  have second20 : a 20 1=15 := original.1
  have third20 : a 20 2=9 := original.2.1
  have high20three : c 20 3=0 := original.2.2.1
  have second21 : a 21 1=5 := original.2.2.2.1
  have high21two : c 21 2=1 := original.2.2.2.2.1
  have second22 : a 22 1=11 := original.2.2.2.2.2
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_index b s hb (Nat.le_trans hs (by decide))).2.1).source_length
  have hhead (s : Nat) (hs0 : 20≤s) (hs1 : s≤22) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s)
      (repair_index b s hb (Nat.le_trans hs1 (by decide))).2.1
      (repair_index b s hb (Nat.le_trans hs1 (by decide))).2.2
  have heads :
      (leftRow (b+20)).getD (cut (b+20)%20) 0=12 ∧
      (leftRow (b+21)).getD (cut (b+21)%20) 0=9 ∧
      (leftRow (b+22)).getD (cut (b+22)%20) 0=18 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head20 := (hhead 20 (by decide) (by decide)).trans heads.1
  have head21 := (hhead 21 (by decide) (by decide)).trans heads.2.1
  have head22 := (hhead 22 (by decide) (by decide)).trans heads.2.2
  have p20three : (Q 20).take 3=[12,15,9] := by
    have hh := three_prefix (Q 20)
      (Nat.le_trans (by decide : 3≤6)
        (repair_length_six (Q 20) width (hlen 20 (by decide)) hw6))
    change (Q 20).take 3=[a 20 0,a 20 1,a 20 2] at hh
    simpa only [head20,second20,third20] using hh
  have p20four : (Q 20).take 4=[12,15,9,a 20 3] := by
    rw [take_succ_getD (Q 20) 3
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 20) width (hlen 20 (by decide)) hw6)),p20three] <;> rfl
  have p20five : (Q 20).take 5=[12,15,9,a 20 3,a 20 4] := by
    rw [take_succ_getD (Q 20) 4
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 20) width (hlen 20 (by decide)) hw6)),p20four] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,a 20 3,a 20 4,a 20 5] := by
    rw [take_succ_getD (Q 20) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 20) width (hlen 20 (by decide)) hw6)),p20five] <;> rfl
  have p21three : (Q 21).take 3=[9,5,a 21 2] := by
    have hh := three_prefix (Q 21)
      (Nat.le_trans (by decide : 3≤6)
        (repair_length_six (Q 21) width (hlen 21 (by decide)) hw6))
    change (Q 21).take 3=[a 21 0,a 21 1,a 21 2] at hh
    simpa only [head21,second21] using hh
  have p21four : (Q 21).take 4=[9,5,a 21 2,a 21 3] := by
    rw [take_succ_getD (Q 21) 3
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 21) width (hlen 21 (by decide)) hw6)),p21three] <;> rfl
  have p21five : (Q 21).take 5=[9,5,a 21 2,a 21 3,a 21 4] := by
    rw [take_succ_getD (Q 21) 4
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 21) width (hlen 21 (by decide)) hw6)),p21four] <;> rfl
  have p22three : (Q 22).take 3=[18,11,a 22 2] := by
    have hh := three_prefix (Q 22)
      (Nat.le_trans (by decide : 3≤6)
        (repair_length_six (Q 22) width (hlen 22 (by decide)) hw6))
    change (Q 22).take 3=[a 22 0,a 22 1,a 22 2] at hh
    simpa only [head22,second22] using hh
  have p22four : (Q 22).take 4=[18,11,a 22 2,a 22 3] := by
    rw [take_succ_getD (Q 22) 3
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 22) width (hlen 22 (by decide)) hw6)),p22three] <;> rfl
  have p22five : (Q 22).take 5=[18,11,a 22 2,a 22 3,a 22 4] := by
    rw [take_succ_getD (Q 22) 4
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 22) width (hlen 22 (by decide)) hw6)),p22four] <;> rfl
  have e22five := caps_window_partial_edge width rows hc b hb
    22 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw6)
  change partialEdgeB 22 ((Q 22).take 5) ((Q 23).take 5) (c 22 5)=true at e22five
  rw [p22five,h23] at e22five
  have g22five := partial_bounds _ _ _ _ e22five
  have domains := phase22_eight_ten_eleven_domains
    (a 22 2) (a 22 3) (a 22 4) (c 22 5)
    (g22five.1 _ (by simp)) (g22five.1 _ (by simp))
    (g22five.1 _ (by simp)) g22five.2 e22five

  have e21three := caps_window_partial_edge width rows hc b hb
    21 (by decide) 3 (by decide) (Nat.le_trans (by decide : 3≤6) hw6)
  change partialEdgeB 21 ((Q 21).take 3) ((Q 22).take 3) (c 21 3)=true at e21three
  rw [p21three,p22three] at e21three
  have g21three := partial_bounds _ _ _ _ e21three
  have out21three := stationary_output 21 _ _ _ (by decide) e21three
  have third21eq := congrArg (fun P : List Nat => P.getD 2 0) out21three
  change (a 21 2)%10+(a 21 2+c 21 3)%10=a 22 2 at third21eq
  have step21two := high_carry_step (b+21) (Q 21) 2
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 21) width (hlen 21 (by decide)) hw6))
  change c 21 2=(a 21 2+c 21 3)/10 at step21two
  have third21quot : (a 21 2+c 21 3)/10=1 :=
    step21two.symm.trans high21two
  have thirdpairs := phase21_six_fifteen_third
    (a 21 2) (c 21 3) (a 22 2)
    (g21three.1 _ (by simp)) g21three.2 domains.1 third21quot third21eq
  have third21domain : a 21 2=13 ∨ a 21 2=17 := by
    rcases thirdpairs with six | fifteen
    · exact Or.inl six.2.1
    · exact Or.inr fifteen.2.1
  have third21div : (a 21 2)/10=1 := by
    rcases third21domain with thirteen | seventeen
    · rw [thirteen]
    · rw [seventeen]

  have e21four := caps_window_partial_edge width rows hc b hb
    21 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤6) hw6)
  change partialEdgeB 21 ((Q 21).take 4) ((Q 22).take 4) (c 21 4)=true at e21four
  rw [p21four,p22four] at e21four
  have g21four := partial_bounds _ _ _ _ e21four
  have out21four := stationary_output 21 _ _ _ (by decide) e21four
  have fourth21eq := congrArg (fun P : List Nat => P.getD 3 0) out21four
  change (a 21 3+(a 21 2)/10)%10+(a 21 3+c 21 4)%10=a 22 3 at fourth21eq
  rw [third21div] at fourth21eq
  have step21three := high_carry_step (b+21) (Q 21) 3
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 21) width (hlen 21 (by decide)) hw6))
  change c 21 3=(a 21 3+c 21 4)/10 at step21three
  have thirdbit : c 21 3=0 ∨ c 21 3=1 :=
    repair_bit (c 21 3) g21three.2
  have fourthpairs := phase21_fourth_pairs
    (a 21 3) (c 21 4) (a 22 3) (c 21 3)
    (g21four.1 _ (by simp)) g21four.2 domains.2.1 thirdbit
    step21three.symm fourth21eq

  have e20four := caps_window_partial_edge width rows hc b hb
    20 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤6) hw6)
  change partialEdgeB 20 ((Q 20).take 4) ((Q 21).take 3) (c 20 4)=true at e20four
  rw [p20four,p21three] at e20four
  have g20four := partial_bounds _ _ _ _ e20four
  have out20four := moving_output 20 _ _ _ (by decide) e20four
  have third20eq := congrArg (fun P : List Nat => P.getD 2 0) out20four
  change (a 20 3+1)%10+(9+(a 20 3+c 20 4)/10)%10=a 21 2 at third20eq
  have step20three := high_carry_step (b+20) (Q 20) 3
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 20) width (hlen 20 (by decide)) hw6))
  change c 20 3=(a 20 3+c 20 4)/10 at step20three
  have fourth20quot : (a 20 3+c 20 4)/10=0 :=
    step20three.symm.trans high20three
  have movingthirds := phase20_third_zero_profiles
    (a 20 3) (c 20 4) (a 21 2)
    (g20four.1 _ (by simp)) g20four.2 third21domain
    fourth20quot third20eq
  have fourth20low : (a 20 3+1)/10=0 := by
    rcases movingthirds with three | seven
    · rw [three.2]
    · rw [seven.2]

  have e20five := caps_window_partial_edge width rows hc b hb
    20 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw6)
  change partialEdgeB 20 ((Q 20).take 5) ((Q 21).take 4) (c 20 5)=true at e20five
  rw [p20five,p21four] at e20five
  have g20five := partial_bounds _ _ _ _ e20five
  have out20five := moving_output 20 _ _ _ (by decide) e20five
  have fourth20eq := congrArg (fun P : List Nat => P.getD 3 0) out20five
  change (a 20 4+(a 20 3+1)/10)%10+
    (a 20 3+(a 20 4+c 20 5)/10)%10=a 21 3 at fourth20eq
  simp only [fourth20low,Nat.add_zero] at fourth20eq
  have not_one : a 21 3≠1 := by
    intro one
    have pthree : a 20 3=3 := repair_one_prior
      (a 22 2) (a 22 3) (a 21 2) (a 21 3) (c 21 3) (c 21 4) (a 20 3)
      thirdpairs fourthpairs movingthirds one
    have eq := fourth20eq
    rw [pthree] at eq
    have lower := phase20_three_fourth_lower
      (a 20 4) (c 20 5) (a 21 3)
      (g20five.1 _ (by simp)) g20five.2 eq
    exact (by decide : ¬3≤1) (by simpa only [one] using lower)
  have fourthhistories :
      (a 22 2=6 ∧ a 22 3=13 ∧ a 21 2=13 ∧ a 21 3=6 ∧
        c 21 3=0 ∧ c 21 4=0 ∧ a 20 3=3) ∨
      (a 22 2=15 ∧ a 22 3=4 ∧ a 21 2=17 ∧ a 21 3=11 ∧
        c 21 3=1 ∧ c 21 4=1 ∧ a 20 3=7) ∨
      (a 22 2=15 ∧ a 22 3=13 ∧ a 21 2=17 ∧ a 21 3=16 ∧
        c 21 3=1 ∧ c 21 4=0 ∧ a 20 3=7) := by
    exact repair_fourth_histories
      (a 22 2) (a 22 3) (a 21 2) (a 21 3) (c 21 3) (c 21 4) (a 20 3)
      thirdpairs fourthpairs movingthirds not_one

  have e21five := caps_window_partial_edge width rows hc b hb
    21 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw6)
  change partialEdgeB 21 ((Q 21).take 5) ((Q 22).take 5) (c 21 5)=true at e21five
  rw [p21five,p22five] at e21five
  have g21five := partial_bounds _ _ _ _ e21five
  have out21five := stationary_output 21 _ _ _ (by decide) e21five
  have fifth21eq := congrArg (fun P : List Nat => P.getD 4 0) out21five
  change (a 21 4+(a 21 3+(a 21 2)/10)/10)%10+
    (a 21 4+c 21 5)%10=a 22 4 at fifth21eq
  rw [third21div] at fifth21eq
  have step21four := high_carry_step (b+21) (Q 21) 4
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 21) width (hlen 21 (by decide)) hw6))
  change c 21 4=(a 21 4+c 21 5)/10 at step21four
  have udomains :
      (a 21 3=6 ∧ c 21 4=0) ∨
      (a 21 3=11 ∧ c 21 4=1) ∨
      (a 21 3=16 ∧ c 21 4=0) := by
    rcases fourthhistories with low | middle | high
    · exact Or.inl ⟨low.2.2.2.1,low.2.2.2.2.2.1⟩
    · exact Or.inr (Or.inl ⟨middle.2.2.2.1,middle.2.2.2.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨high.2.2.2.1,high.2.2.2.2.2.1⟩)
  have fifthpairs := phase21_seven_sixteen_fifth_pairs
    (a 21 3) (a 21 4) (c 21 5) (a 22 4) (c 21 4)
    (g21five.1 _ (by simp)) g21five.2 domains.2.2 udomains
    step21four.symm fifth21eq

  have e20six := caps_window_partial_edge width rows hc b hb
    20 (by decide) 6 (by decide) hw6
  change partialEdgeB 20 ((Q 20).take 6) ((Q 21).take 5) (c 20 6)=true at e20six
  rw [p20six,p21five] at e20six
  have g20six := partial_bounds _ _ _ _ e20six
  have out20six := moving_output 20 _ _ _ (by decide) e20six
  have fifth20eq := congrArg (fun P : List Nat => P.getD 4 0) out20six
  change (a 20 5+(a 20 4+(a 20 3+1)/10)/10)%10+
    (a 20 4+(a 20 5+c 20 6)/10)%10=a 21 4 at fifth20eq
  simp only [fourth20low,Nat.add_zero] at fifth20eq
  have step20five := high_carry_step (b+20) (Q 20) 5
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 20) width (hlen 20 (by decide)) hw6))
  change c 20 5=(a 20 5+c 20 6)/10 at step20five
  rw [← step20five] at fifth20eq

  have not_sixteen : a 21 3≠16 := by
    intro sixteen
    have pseven : a 20 3=7 := repair_large_prior
      (a 22 2) (a 22 3) (a 21 2) (a 21 3) (c 21 3) (c 21 4) (a 20 3)
      fourthhistories (Or.inr sixteen)
    have eq := fourth20eq
    rw [pseven,sixteen] at eq
    have qchoices := phase20_seven_sixteen_fifth (a 20 4) (c 20 5)
      (g20five.1 _ (by simp)) g20five.2 eq
    have lower := phase20_sixteen_next_lower
      (a 20 4) (a 20 5) (c 20 5) (a 21 4)
      qchoices g20five.2 fifth20eq
    have upper : a 21 4≤7 := repair_fifth_sixteen_upper
      (a 21 3) (a 22 4) (a 21 4) (c 21 5) fifthpairs sixteen
    exact (by decide : ¬8≤7) (Nat.le_trans lower upper)

  have middle_upper : a 21 3≠11 ∨ a 21 4≤14 := by
    by_cases eleven : a 21 3=11
    · have pseven : a 20 3=7 := repair_large_prior
        (a 22 2) (a 22 3) (a 21 2) (a 21 3) (c 21 3) (c 21 4) (a 20 3)
        fourthhistories (Or.inl eleven)
      have eq := fourth20eq
      rw [pseven,eleven] at eq
      have qchoices := phase20_seven_eleven_fifth (a 20 4) (c 20 5)
        (g20five.1 _ (by simp)) g20five.2 eq
      exact Or.inr (phase20_four_thirteen_next_upper
        (a 20 4) (a 20 5) (c 20 5) (a 21 4)
        qchoices g20five.2 fifth20eq)
    · exact Or.inl eleven

  have hfour : (a 22 2=6 ∧ a 22 3=13 ∧ a 21 2=13 ∧ a 21 3=6) ∨
      (a 22 2=15 ∧ a 22 3=4 ∧ a 21 2=17 ∧ a 21 3=11) ∨
      (a 22 2=15 ∧ a 22 3=13 ∧ a 21 2=17 ∧ a 21 3=16) := by
    rcases fourthhistories with low | middle | high
    · exact Or.inl ⟨low.1,low.2.1,low.2.2.1,low.2.2.2.1⟩
    · exact Or.inr (Or.inl ⟨middle.1,middle.2.1,middle.2.2.1,middle.2.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨high.1,high.2.1,high.2.2.1,high.2.2.2.1⟩)
  have survivors := phase21_seven_sixteen_join
    (a 22 2) (a 22 3) (a 22 4) (a 21 2) (a 21 3) (a 21 4) (c 21 5)
    hfour fifthpairs not_sixteen middle_upper
  rcases survivors with low | middle | high
  · rcases low with ⟨hq,hr,hs,hz,hu,hv,hcarry⟩
    refine Or.inl ⟨?_,?_,hcarry⟩
    · simpa only [hq,hr,hs] using p22five
    · simpa only [hz,hu,hv] using p21five
  · rcases middle with ⟨hq,hr,hs,hz,hu,hv,hcarry⟩
    refine Or.inr (Or.inl ⟨?_,?_,hcarry⟩)
    · simpa only [hq,hr,hs] using p22five
    · simpa only [hz,hu,hv] using p21five
  · rcases high with ⟨hq,hr,hs,hz,hu,hv,hcarry⟩
    refine Or.inr (Or.inr ⟨?_,?_,hcarry⟩)
    · simpa only [hq,hr,hs] using p22five
    · simpa only [hz,hu,hv] using p21five

#print axioms caps_phase23_eight_ten_eleven_prior_five
end W20ScalarT240.Terminal23EightTenElevenPriorFive
