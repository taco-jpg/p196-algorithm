import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.Terminal24SecondThree
import P196.W20ScalarT240.Terminal20To22Profile

/-!
Original25[8,12,10,5] fixes the SAME23/24 five-prefixes.
Its fifth11 refinement fixes the SAME24 sixth7 and SAME23 sixth13.
The alternative SAME23 sixth17/high-carry1 creates a stationary dual-nine
witness at the original22 depth6. Every22 third/fourth combination remains.
Fourteen complete helper copies are from ff4a2552; caps_edge is from11e038ba.
Seven new scalar lemmas and the actual adapters use only accepted imports.
No phase31 premise, chosen inlet or additional width assumption is added.
Complete source only; compilation and canonical replay pending.
-/
namespace W20ScalarT240.Terminal25TenFiveEarlier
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

private theorem repair_index_next (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤30) :
    (b+s+1)%240=b+(s+1) := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_sixteen_upper_false (v : Nat)
    (hv : v=16) (hupper : v≤14) : False := by
  omega

private theorem repair_small_lower_false (v : Nat)
    (hv : v=1 ∨ v=6) (hlower : 8≤v) : False := by
  omega

private theorem repair_seven_quotient_zero (c : Nat)
    (hc : c≤1) : (7+c)/10=0 := by
  omega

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

private theorem phase23_third_nine_inverse (q c : Nat)
    (hq : q≤18) (hc : c≤1) (hzero : (q+c)/10=0)
    (he : (q+1)%10+(q+c)%10=9) :
    c=0 ∧ (q=4 ∨ q=9) := by
  have total : q+c<10 := by omega
  by_cases h9 : q=9
  · exact ⟨by omega,Or.inr h9⟩
  · have small : q+1<10 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    exact ⟨by omega,Or.inl (by omega)⟩

private theorem phase23_third_eighteen_inverse (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (hzero : (z+c)/10=0)
    (he : (z+1)%10+(z+c)%10=18) :
    z=8 ∧ c=1 := by
  have hsmall : z+c<10 := by omega
  by_cases hz9 : z=9
  · have hc0 : c=0 := by omega
    simp [hz9,hc0] at he
  · have hz1 : z+1<10 := by omega
    rw [Nat.mod_eq_of_lt hz1,Nat.mod_eq_of_lt hsmall] at he
    exact ⟨by omega,by omega⟩

private theorem phase23_small_fourth_one_zero (z w c : Nat)
    (hz : z=4 ∨ z=9) (hw : w≤18) (hc : c≤1)
    (hzero : (w+c)/10=0)
    (he : (w+(z+1)/10)%10+(w+c)%10=1) : w=0 := by
  have total : w+c<10 := by omega
  rcases hz with rfl | rfl
  · have small : w<10 := by omega
    change w%10+(w+c)%10=1 at he
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    omega
  · change (w+1)%10+(w+c)%10=1 at he
    by_cases h9 : w=9
    · have hc0 : c=0 := by omega
      simp [h9,hc0] at he
    · have small : w+1<10 := by omega
      rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
      omega

private theorem phase22_four_nine_fourth_positive (q r c Z W : Nat)
    (hq : q≤18) (hr : r≤18) (hc : c≤1) (hZ : Z=4 ∨ Z=9)
    (e3 : (q+1)%10+(11+(q+(r+c)/10)/10)%10=Z)
    (e4 : (r+(q+1)/10)%10+(q+(r+c)/10)%10=W) : 0<W := by
  have inner : (r+c)/10≤1 := by omega
  have outer : (q+(r+c)/10)/10=0 ∨
      (q+(r+c)/10)/10=1 := by omega
  have qd : q=2 ∨ q=11 ∨ q=7 ∨ q=16 := by
    rcases hZ with h4 | h9 <;> rcases outer with bit | bit <;>
      simp [bit] at e3 <;> omega
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases qd with rfl | rfl | rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at e4 <;> omega

private theorem phase23_eight_small_fourth_cases (w c W : Nat)
    (hw : w≤18) (hc : c≤1) (hone : (w+c)/10=1)
    (hW : W=1 ∨ W=10)
    (he : w%10+(w+c)%10=W) :
    (W=1 ∧ w=10 ∧ c=1) ∨ (W=10 ∧ w=15 ∧ c=0) := by
  by_cases h9 : w=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hW with h1 | h10 <;> omega
  · have large : 10≤w := by omega
    have rw0 : w%10=w-10 := by omega
    have rw1 : (w+c)%10=w+c-10 := by omega
    rw [rw0,rw1] at he
    rcases hW with h1 | h10
    · exact Or.inl ⟨h1,by omega,by omega⟩
    · exact Or.inr ⟨h10,by omega,by omega⟩

private theorem phase22_eight_ten_fifth_upper (q r s c V : Nat)
    (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (e3 : (q+1)%10+(11+(q+(r+(s+c)/10)/10)/10)%10=8)
    (e4 : (r+(q+1)/10)%10+(q+(r+(s+c)/10)/10)%10=10)
    (e5 : (s+(r+(q+1)/10)/10)%10+(r+(s+c)/10)%10=V) : V≤14 := by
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
  have rembound : (s+(r+(q+1)/10)/10)%10≤9 := by omega
  rcases rd with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at e5 <;> omega

private theorem phase22_eight_fifteen_fifth_lower (q r s c V : Nat)
    (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (e3 : (q+1)%10+(11+(q+(r+(s+c)/10)/10)/10)%10=8)
    (e4 : (r+(q+1)/10)%10+(q+(r+(s+c)/10)/10)%10=15)
    (e5 : (s+(r+(q+1)/10)/10)%10+(r+(s+c)/10)%10=V) : 8≤V := by
  have inner : (s+c)/10≤1 := by omega
  have middle : (r+(s+c)/10)/10≤1 := by omega
  have outer : (q+(r+(s+c)/10)/10)/10=0 ∨
      (q+(r+(s+c)/10)/10)/10=1 := by omega
  have qd : q=6 ∨ q=15 := by
    rcases outer with bit | bit <;> simp [bit] at e3 <;> omega
  have mbits : (r+(s+c)/10)/10=0 ∨
      (r+(s+c)/10)/10=1 := by omega
  have rd : (r=9 ∧ (s+c)/10=0) ∨ r=18 := by
    rcases qd with rfl | rfl <;> rcases mbits with bit | bit <;>
      simp [bit] at e4 <;> omega
  rcases rd with nine | eighteen
  · rw [nine.1,nine.2] at e5
    omega
  · have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [eighteen,bit] at e5 <;> omega

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase24_ten_five_domain (z w v c : Nat)
    (hz : z=9 ∨ z=18) (hw : w≤18) (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 24 [14,3,z,w,v] [8,12,10,5] c=true) :
    (w=1 ∨ w=10) ∧ (v=4 ∨ v=13) ∧ (z=9 → w=1) := by
  have out := moving_output 24 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (w+z/10)%10+(z+(w+(v+c)/10)/10)%10=10 at e3
  change (v+(w+z/10)/10)%10+(w+(v+c)/10)%10=5 at e4
  have inner : (v+c)/10≤1 := by omega
  have mbits : (w+(v+c)/10)/10=0 ∨
      (w+(v+c)/10)/10=1 := by omega
  have wd : w=1 ∨ w=10 := by
    rcases hz with rfl | rfl <;>
      rcases mbits with bit | bit <;> simp [bit] at e3 <;> omega
  have small : z=9 → w=1 := by
    intro h9
    rcases mbits with bit | bit <;> simp [h9,bit] at e3 <;> omega
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  refine ⟨wd,?_,small⟩
  rcases hz with rfl | rfl <;> rcases wd with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at e4 <;> omega

private theorem phase23_ten_fifth_four_thirteen (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hone : (v+c)/10=1)
    (hV : V=4 ∨ V=13)
    (he : (v+1)%10+(v+c)%10=V) :
    (v=11 ∧ c=1 ∧ V=4) ∨ (v=16 ∧ c=0 ∧ V=13) := by
  by_cases h9 : v=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h2 | h11 <;> omega
  · have large : 10≤v := by omega
    have rv0 : (v+1)%10=v-9 := by omega
    have rv1 : (v+c)%10=v+c-10 := by omega
    rw [rv0,rv1] at he
    rcases hV with h2 | h11
    · exact Or.inl ⟨by omega,by omega,h2⟩
    · exact Or.inr ⟨by omega,by omega,h11⟩

private theorem phase23_fifteen_four_thirteen_small (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hzero : (v+c)/10=0)
    (hV : V=4 ∨ V=13)
    (he : (v+1)%10+(v+c)%10=V) : v=1 ∨ v=6 := by
  have total : v+c<10 := by omega
  by_cases h9 : v=9
  · have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    rcases hV with h2 | h11 <;> omega
  · have small : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    rcases hV with h2 | h11
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem phase24_four_sixth_domain (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : x%10+(4+(x+c)/10)%10=11) : x=7 ∨ x=16 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase23_eleven_sixth_profiles (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hone : (v+c)/10=1)
    (hV : V=7 ∨ V=16)
    (he : (v+1)%10+(v+c)%10=V) :
    (v=13 ∧ c=0 ∧ V=7) ∨ (v=17 ∧ c=1 ∧ V=16) := by
  by_cases h9 : v=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with seven | sixteen <;> omega
  · have large : 10≤v := by omega
    have rv0 : (v+1)%10=v-9 := by omega
    have rv1 : (v+c)%10=v+c-10 := by omega
    rw [rv0,rv1] at he
    rcases hV with seven | sixteen
    · exact Or.inl ⟨by omega,by omega,seven⟩
    · exact Or.inr ⟨by omega,by omega,sixteen⟩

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

private theorem phase22_eleven_seventeen_witness (q r s f c : Nat)
    (hq : q=6 ∨ q=15) (hr : r=4 ∨ r=13)
    (hs : s=7 ∨ s=16) (hf : f≤18) (hc : c≤1)
    (he : (f+(s+(r+(q+1)/10)/10)/10)%10+
      (s+(f+c)/10)%10=17) : s=7 ∧ f=9 ∧ c=1 := by
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
      simp [bit] at he <;> omega


private theorem caps_phase23_eight_ten_eleven_seventeen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h23 : (rows.getD (b+23) []).take 6=[16,11,8,10,11,17])
    (hone : highCarry (b+23) (rows.getD (b+23) []) 6=1) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 23).take 6=[16,11,8,10,11,17] at h23
  change c 23 6=1 at hone
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_index b s hb (Nat.le_trans hs (by decide))).2.1).source_length
  have original := Terminal20To22Profile.caps_phase20_to22_profile
    width rows hc b hb
  have second22 : a 22 1=11 := original.2.2.2.2.2
  have head := caps_head_bulk_except45 width rows hc (b+22)
    (repair_index b 22 hb (by decide)).2.1
    (repair_index b 22 hb (by decide)).2.2
  have headValue : (leftRow (b+22)).getD (cut (b+22)%20) 0=18 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head22 : a 22 0=18 := head.trans headValue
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
  have p22six : (Q 22).take 6=[18,11,a 22 2,a 22 3,a 22 4,a 22 5] := by
    rw [take_succ_getD (Q 22) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 22) width (hlen 22 (by decide)) hw6)),p22five] <;> rfl
  have p23five : (Q 23).take 5=[16,11,8,10,11] := by
    simpa only [List.take_take] using congrArg (List.take 5) h23
  have e22five := caps_window_partial_edge width rows hc b hb
    22 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw6)
  change partialEdgeB 22 ((Q 22).take 5) ((Q 23).take 5) (c 22 5)=true at e22five
  rw [p22five,p23five] at e22five
  have g22five := partial_bounds _ _ _ _ e22five
  have domains := phase22_eight_ten_eleven_domains
    (a 22 2) (a 22 3) (a 22 4) (c 22 5)
    (g22five.1 _ (by simp)) (g22five.1 _ (by simp))
    (g22five.1 _ (by simp)) g22five.2 e22five
  have e22six := caps_window_partial_edge width rows hc b hb
    22 (by decide) 6 (by decide) hw6
  change partialEdgeB 22 ((Q 22).take 6) ((Q 23).take 6) (c 22 6)=true at e22six
  rw [p22six,h23] at e22six
  have g22six := partial_bounds _ _ _ _ e22six
  have out := stationary_output 22 _ _ _ (by decide) e22six
  have last := congrArg (fun P : List Nat => P.getD 5 0) out
  change (a 22 5+(a 22 4+(a 22 3+(a 22 2+1)/10)/10)/10)%10+
    (a 22 4+(a 22 5+c 22 6)/10)%10=17 at last
  have witness := phase22_eleven_seventeen_witness
    (a 22 2) (a 22 3) (a 22 4) (a 22 5) (c 22 6)
    domains.1 domains.2.1 domains.2.2
    (g22six.1 _ (by simp)) g22six.2 last
  have ports : leftLow (b+22) (cut (b+22))=1 ∧
      clock (b+22)=1 ∧ advance (b+22)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have full : edgeB width (b+22) (Q 22) (Q 23)=true := by
    have hh := caps_edge width rows hc (b+22)
      (repair_index b 22 hb (by decide)).2.1
    have hn : (b+22+1)%240=b+23 :=
      repair_index_next b 22 hb (by decide)
    simpa only [hn] using hh
  have source_nine : (Q 22).getD (6-1) 0=9 := by
    change a 22 5=9
    exact witness.2.1
  have source_low : lowCarry (b+22) (Q 22) 6=0 := by
    change (norm ((Q 22).take 6) (leftLow (b+22) (cut (b+22)))).2=0
    rw [p22six,ports.1,witness.1,witness.2.1]
    rcases domains.1 with q | q <;> rcases domains.2.1 with r | r <;>
      rw [q,r] <;> rfl
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+22) (b+23) (Q 22) (Q 23) 6 full
    ports.2.1 ports.2.2 (by decide) hw6 source_nine source_low
    witness.2.2 hone


/-- Original25[8,12,10,5] fixes the SAME23/24 five-prefixes. -/
theorem caps_phase25_ten_five_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,10,5]) :
    (rows.getD (b+24) []).take 5=[14,3,18,1,4] ∧
    (rows.getD (b+23) []).take 5=[16,11,8,10,11] ∧
    highCarry (b+23) (rows.getD (b+23) []) 5=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 4=[8,12,10,5] at h25
  change (Q 24).take 5=[14,3,18,1,4] ∧
    (Q 23).take 5=[16,11,8,10,11] ∧ c 23 5=1
  have profile := Terminal24SecondThree.caps_phase23_and24_profile width rows hc b hb
  have second23 : a 23 1=11 := profile.1
  have second24 : a 24 1=3 := profile.2.2.1
  have carry232 : c 23 2=0 := profile.2.1
  have zd : a 24 2=9 ∨ a 24 2=18 := by
    rcases profile.2.2.2 with nine | eighteen
    · exact Or.inl nine.1
    · exact Or.inr eighteen
  have previous := Terminal20To22Profile.caps_phase20_to22_profile width rows hc b hb
  have second22 : a 22 1=11 := previous.2.2.2.2.2
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_index b s hb (Nat.le_trans hs (by decide))).2.1).source_length
  have append (s : Nat) (hs : s≤25) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (Nat.lt_of_lt_of_le (Nat.lt_trans hk (by decide : 5<6))
      (repair_length_six (Q s) width (hlen s hs) hw6))
  have hhead (s : Nat) (hs0 : 22≤s) (hs1 : s≤24) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s)
      (repair_index b s hb (Nat.le_trans hs1 (by decide))).2.1
      (repair_index b s hb (Nat.le_trans hs1 (by decide))).2.2
  have ports :
      (leftRow (b+22)).getD (cut (b+22)%20) 0=18 ∧
      (leftRow (b+23)).getD (cut (b+23)%20) 0=16 ∧
      (leftRow (b+24)).getD (cut (b+24)%20) 0=14 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head22 := (hhead 22 (by decide) (by decide)).trans ports.1
  have head23 := (hhead 23 (by decide) (by decide)).trans ports.2.1
  have head24 := (hhead 24 (by decide) (by decide)).trans ports.2.2
  have p22three : (Q 22).take 3=[18,11,a 22 2] := by
    have hh := three_prefix (Q 22)
      (Nat.le_trans (by decide : 3≤6)
        (repair_length_six (Q 22) width (hlen 22 (by decide)) hw6))
    change (Q 22).take 3=[a 22 0,a 22 1,a 22 2] at hh
    simpa only [head22,second22] using hh
  have p22four : (Q 22).take 4=[18,11,a 22 2,a 22 3] := by
    rw [append 22 (by decide) 3 (by decide),p22three] <;> rfl
  have p22five : (Q 22).take 5=[18,11,a 22 2,a 22 3,a 22 4] := by
    rw [append 22 (by decide) 4 (by decide),p22four] <;> rfl
  have p23three : (Q 23).take 3=[16,11,a 23 2] := by
    have hh := three_prefix (Q 23)
      (Nat.le_trans (by decide : 3≤6)
        (repair_length_six (Q 23) width (hlen 23 (by decide)) hw6))
    change (Q 23).take 3=[a 23 0,a 23 1,a 23 2] at hh
    simpa only [head23,second23] using hh
  have p23four : (Q 23).take 4=[16,11,a 23 2,a 23 3] := by
    rw [append 23 (by decide) 3 (by decide),p23three] <;> rfl
  have p23five : (Q 23).take 5=[16,11,a 23 2,a 23 3,a 23 4] := by
    rw [append 23 (by decide) 4 (by decide),p23four] <;> rfl
  have p24three : (Q 24).take 3=[14,3,a 24 2] := by
    have hh := three_prefix (Q 24)
      (Nat.le_trans (by decide : 3≤6)
        (repair_length_six (Q 24) width (hlen 24 (by decide)) hw6))
    change (Q 24).take 3=[a 24 0,a 24 1,a 24 2] at hh
    simpa only [head24,second24] using hh
  have p24four : (Q 24).take 4=[14,3,a 24 2,a 24 3] := by
    rw [append 24 (by decide) 3 (by decide),p24three] <;> rfl
  have p24five : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    rw [append 24 (by decide) 4 (by decide),p24four] <;> rfl
  have e24five := caps_window_partial_edge width rows hc b hb
    24 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw6)
  change partialEdgeB 24 ((Q 24).take 5) ((Q 25).take 4) (c 24 5)=true at e24five
  rw [p24five,h25] at e24five
  have g24five := partial_bounds _ _ _ _ e24five
  have domain := phase24_ten_five_domain _ _ _ _ zd
    (g24five.1 _ (by simp)) (g24five.1 _ (by simp)) g24five.2 e24five
  have e23three := caps_window_partial_edge width rows hc b hb
    23 (by decide) 3 (by decide) (Nat.le_trans (by decide : 3≤6) hw6)
  change partialEdgeB 23 ((Q 23).take 3) ((Q 24).take 3) (c 23 3)=true at e23three
  rw [p23three,p24three] at e23three
  have g23three := partial_bounds _ _ _ _ e23three
  have o23three := stationary_output 23 _ _ _ (by decide) e23three
  have last23three := congrArg (fun P : List Nat => P.getD 2 0) o23three
  change (a 23 2+1)%10+(a 23 2+c 23 3)%10=a 24 2 at last23three
  have step232 := high_carry_step (b+23) (Q 23) 2
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 23) width (hlen 23 (by decide)) hw6))
  change c 23 2=(a 23 2+c 23 3)/10 at step232
  have zero3 : (a 23 2+c 23 3)/10=0 := step232.symm.trans carry232
  have e23four := caps_window_partial_edge width rows hc b hb
    23 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤6) hw6)
  change partialEdgeB 23 ((Q 23).take 4) ((Q 24).take 4) (c 23 4)=true at e23four
  rw [p23four,p24four] at e23four
  have g23four := partial_bounds _ _ _ _ e23four
  have o23four := stationary_output 23 _ _ _ (by decide) e23four
  have last23four := congrArg (fun P : List Nat => P.getD 3 0) o23four
  change (a 23 3+(a 23 2+1)/10)%10+(a 23 3+c 23 4)%10=a 24 3 at last23four
  have step233 := high_carry_step (b+23) (Q 23) 3
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 23) width (hlen 23 (by decide)) hw6))
  change c 23 3=(a 23 3+c 23 4)/10 at step233
  have eighteen24 : a 24 2=18 := by
    rcases zd with nine | eighteen
    · have first := phase23_third_nine_inverse _ _
        (g23three.1 _ (by simp)) g23three.2 zero3
        (by simpa only [nine] using last23three)
      have fourth24 : a 24 3=1 := domain.2.2 nine
      have zero4 : (a 23 3+c 23 4)/10=0 := step233.symm.trans first.1
      have fourth23 : a 23 3=0 := phase23_small_fourth_one_zero _ _ _ first.2
        (g23four.1 _ (by simp)) g23four.2 zero4
        (by simpa only [fourth24] using last23four)
      have e22four := caps_window_partial_edge width rows hc b hb
        22 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤6) hw6)
      change partialEdgeB 22 ((Q 22).take 4) ((Q 23).take 4) (c 22 4)=true at e22four
      rw [p22four,p23four] at e22four
      have g22four := partial_bounds _ _ _ _ e22four
      have o22four := stationary_output 22 _ _ _ (by decide) e22four
      have e3 := congrArg (fun P : List Nat => P.getD 2 0) o22four
      have e4 := congrArg (fun P : List Nat => P.getD 3 0) o22four
      change (a 22 2+1)%10+
        (11+(a 22 2+(a 22 3+c 22 4)/10)/10)%10=a 23 2 at e3
      change (a 22 3+(a 22 2+1)/10)%10+
        (a 22 2+(a 22 3+c 22 4)/10)%10=a 23 3 at e4
      have positive := phase22_four_nine_fourth_positive _ _ _ _ _
        (g22four.1 _ (by simp)) (g22four.1 _ (by simp)) g22four.2 first.2 e3 e4
      exact False.elim ((Nat.ne_of_gt positive) fourth23)
    · exact eighteen
  have third23 := phase23_third_eighteen_inverse _ _
    (g23three.1 _ (by simp)) g23three.2 zero3
    (by simpa only [eighteen24] using last23three)
  have one4 : (a 23 3+c 23 4)/10=1 := step233.symm.trans third23.2
  have fourth23 := phase23_eight_small_fourth_cases _ _ _
    (g23four.1 _ (by simp)) g23four.2 one4 domain.1
    (by simpa only [third23.1,Nat.add_zero] using last23four)
  have e23five := caps_window_partial_edge width rows hc b hb
    23 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw6)
  change partialEdgeB 23 ((Q 23).take 5) ((Q 24).take 5) (c 23 5)=true at e23five
  rw [p23five,p24five] at e23five
  have g23five := partial_bounds _ _ _ _ e23five
  have o23five := stationary_output 23 _ _ _ (by decide) e23five
  have last23five := congrArg (fun P : List Nat => P.getD 4 0) o23five
  change (a 23 4+(a 23 3+(a 23 2+1)/10)/10)%10+
    (a 23 4+c 23 5)%10=a 24 4 at last23five
  have step234 := high_carry_step (b+23) (Q 23) 4
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 23) width (hlen 23 (by decide)) hw6))
  change c 23 4=(a 23 4+c 23 5)/10 at step234
  have e22five := caps_window_partial_edge width rows hc b hb
    22 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤6) hw6)
  change partialEdgeB 22 ((Q 22).take 5) ((Q 23).take 5) (c 22 5)=true at e22five
  rw [p22five,p23five] at e22five
  have g22five := partial_bounds _ _ _ _ e22five
  have o22five := stationary_output 22 _ _ _ (by decide) e22five
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) o22five
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) o22five
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) o22five
  change (a 22 2+1)%10+
    (11+(a 22 2+(a 22 3+(a 22 4+c 22 5)/10)/10)/10)%10=a 23 2 at e3
  change (a 22 3+(a 22 2+1)/10)%10+
    (a 22 2+(a 22 3+(a 22 4+c 22 5)/10)/10)%10=a 23 3 at e4
  change (a 22 4+(a 22 3+(a 22 2+1)/10)/10)%10+
    (a 22 3+(a 22 4+c 22 5)/10)%10=a 23 4 at e5
  rcases fourth23 with ten | fifteen
  · have one5 : (a 23 4+c 23 5)/10=1 := step234.symm.trans ten.2.2
    have fifth23 := phase23_ten_fifth_four_thirteen _ _ _
      (g23five.1 _ (by simp)) g23five.2 one5 domain.2.1
      (by simpa only [third23.1,ten.2.1] using last23five)
    have upper := phase22_eight_ten_fifth_upper _ _ _ _ _
      (g22five.1 _ (by simp)) (g22five.1 _ (by simp)) (g22five.1 _ (by simp))
      g22five.2 (by simpa only [third23.1] using e3)
      (by simpa only [ten.2.1] using e4) e5
    rcases fifth23 with good | bad
    · refine ⟨?_,?_,good.2.1⟩
      · simpa only [eighteen24,ten.1,good.2.2] using p24five
      · simpa only [third23.1,ten.2.1,good.1] using p23five
    · exact False.elim (repair_sixteen_upper_false (a 23 4) bad.1 upper)
  · have zero5 : (a 23 4+c 23 5)/10=0 := step234.symm.trans fifteen.2.2
    have fifth23 := phase23_fifteen_four_thirteen_small _ _ _
      (g23five.1 _ (by simp)) g23five.2 zero5 domain.2.1
      (by simpa only [third23.1,fifteen.2.1] using last23five)
    have lower := phase22_eight_fifteen_fifth_lower _ _ _ _ _
      (g22five.1 _ (by simp)) (g22five.1 _ (by simp)) (g22five.1 _ (by simp))
      g22five.2 (by simpa only [third23.1] using e3)
      (by simpa only [fifteen.2.1] using e4) e5
    exact False.elim (repair_small_lower_false (a 23 4) fifth23 lower)

/-- Original25[8,12,10,5,11] has unique SAME23/24 six-prefixes. -/
theorem caps_phase25_ten_five_eleven_earlier_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    (rows.getD (b+24) []).take 6=[14,3,18,1,4,7] ∧
    (rows.getD (b+23) []).take 6=[16,11,8,10,11,13] ∧
    highCarry (b+23) (rows.getD (b+23) []) 5=1 ∧
    highCarry (b+23) (rows.getD (b+23) []) 6=0 ∧
    highCarry (b+24) (rows.getD (b+24) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 5=[8,12,10,5,11] at h25
  change (Q 24).take 6=[14,3,18,1,4,7] ∧
    (Q 23).take 6=[16,11,8,10,11,13] ∧
    c 23 5=1 ∧ c 23 6=0 ∧ c 24 5=0
  have h25four : (Q 25).take 4=[8,12,10,5] := by
    simpa only [List.take_take] using congrArg (List.take 4) h25
  have earlier := caps_phase25_ten_five_earlier_history width rows hc b hb h25four
  have p24five : (Q 24).take 5=[14,3,18,1,4] := earlier.1
  have p23five : (Q 23).take 5=[16,11,8,10,11] := earlier.2.1
  have one235 : c 23 5=1 := earlier.2.2
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_index b s hb (Nat.le_trans hs (by decide))).2.1).source_length
  have p24six : (Q 24).take 6=[14,3,18,1,4,a 24 5] := by
    rw [take_succ_getD (Q 24) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 24) width (hlen 24 (by decide)) hw6)),p24five] <;> rfl
  have p23six : (Q 23).take 6=[16,11,8,10,11,a 23 5] := by
    rw [take_succ_getD (Q 23) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 23) width (hlen 23 (by decide)) hw6)),p23five] <;> rfl
  have e24 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 6 (by decide) hw6
  change partialEdgeB 24 ((Q 24).take 6) ((Q 25).take 5) (c 24 6)=true at e24
  rw [p24six,h25] at e24
  have g24 := partial_bounds _ _ _ _ e24
  have out24 := moving_output 24 _ _ _ (by decide) e24
  have last24 := congrArg (fun P : List Nat => P.getD 4 0) out24
  change (a 24 5)%10+(4+(a 24 5+c 24 6)/10)%10=11 at last24
  have sixth24 := phase24_four_sixth_domain _ _
    (g24.1 _ (by simp)) g24.2 last24
  have e23 := caps_window_partial_edge width rows hc b hb
    23 (by decide) 6 (by decide) hw6
  change partialEdgeB 23 ((Q 23).take 6) ((Q 24).take 6) (c 23 6)=true at e23
  rw [p23six,p24six] at e23
  have g23 := partial_bounds _ _ _ _ e23
  have out23 := stationary_output 23 _ _ _ (by decide) e23
  have last23 := congrArg (fun P : List Nat => P.getD 5 0) out23
  change (a 23 5+1)%10+(a 23 5+c 23 6)%10=a 24 5 at last23
  have step23 := high_carry_step (b+23) (Q 23) 5
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 23) width (hlen 23 (by decide)) hw6))
  change c 23 5=(a 23 5+c 23 6)/10 at step23
  have one : (a 23 5+c 23 6)/10=1 := step23.symm.trans one235
  have profiles := phase23_eleven_sixth_profiles _ _ _
    (g23.1 _ (by simp)) g23.2 one sixth24 last23
  rcases profiles with low | high
  · have step24 := high_carry_step (b+24) (Q 24) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 24) width (hlen 24 (by decide)) hw6))
    change c 24 5=(a 24 5+c 24 6)/10 at step24
    have bound : c 24 6≤1 := g24.2
    have zero24 : c 24 5=0 := by
      rw [low.2.2] at step24
      exact step24.trans (repair_seven_quotient_zero (c 24 6) bound)
    refine ⟨?_,?_,one235,low.2.1,zero24⟩
    · simpa only [low.2.2] using p24six
    · simpa only [low.1] using p23six
  · have bad23 : (Q 23).take 6=[16,11,8,10,11,17] := by
      simpa only [high.1] using p23six
    exact False.elim
      (caps_phase23_eight_ten_eleven_seventeen_excluded
        width rows hc b hb bad23 high.2.1)

#print axioms caps_phase25_ten_five_earlier_history
#print axioms caps_phase25_ten_five_eleven_earlier_six
end W20ScalarT240.Terminal25TenFiveEarlier
