import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal20To22Profile
import P196.W20ScalarT240.Terminal25TenFiveEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenAEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenAForwardSixth

/-!
Six paired seventh-coordinate histories for the original A-third prefix.
The source22 lower bound, original23 zero high carry, moving24 output
and original25 sixth inverse use the SAME actual rows.
The source24 seventh9/high0 crossing is retained explicitly.
Eight complete helpers are copied from reviewed7f699; getD_from_take_five
is copied from reviewed01ba. No width or carry premise is added publicly.
Source only; compilation, endpoint audit and canonical replay pending.
-/
namespace W20ScalarT240.Terminal31TenNineThirteenAThirdSeventhHistory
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

private theorem getD_from_take_five (Q P : List Nat)
    (h : Q.take 5=P) (j : Nat) (hj : j<5) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem phase22_eleven_thirteen_sixth (q r s f c : Nat)
    (hq : q=6 ∨ q=15) (hr : r=4 ∨ r=13)
    (hs : s=7 ∨ s=16) (hf : f≤18) (hc : c≤1)
    (he : (f+(s+(r+(q+1)/10)/10)/10)%10+
      (s+(f+c)/10)%10=13) : f=6 ∨ f=15 := by
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase22_six_fifteen_next_lower (f x c l V : Nat)
    (hf : f=6 ∨ f=15) (hx : x≤18) (hc : c≤1)
    (he : (x+l)%10+(f+(x+c)/10)%10=V) : 5≤V := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hf with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase25_A3_sixth_profiles (u c V : Nat)
    (hu : u≤18) (hc : c≤1) (hq : (u+c)/10=1)
    (hV : V=0 ∨ V=2 ∨ V=4 ∨ V=11 ∨ V=13)
    (he : (u+1)%10+(u+c)%10=V) :
    (u=9 ∧ c=1 ∧ V=0) ∨ (u=10 ∧ c=1 ∧ V=2) ∨
    (u=11 ∧ c=1 ∧ V=4) ∨ (u=15 ∧ c=0 ∧ V=11) ∨
    (u=16 ∧ c=0 ∧ V=13) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hV with rfl | rfl | rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

private theorem phase24_A3_seventh_profiles (v c w j u k z h : Nat)
    (hv0 : 5≤v) (hv : v≤18) (hc : c≤1)
    (hw : w≤18) (hj : j≤1)
    (hzero : (v+c)/10=0) (hstep : h=(w+j)/10)
    (e23 : (v+1)%10+(v+c)%10=w)
    (e24 : w%10+(7+(w+j)/10)%10=u)
    (h25 : (u=9 ∧ k=1 ∧ z=0) ∨ (u=10 ∧ k=1 ∧ z=2) ∨
      (u=11 ∧ k=1 ∧ z=4) ∨ (u=15 ∧ k=0 ∧ z=11) ∨
      (u=16 ∧ k=0 ∧ z=13)) :
    (v,c,w,h,u,k,z) ∈
      [(5,0,11,1,9,1,0),(5,1,12,1,10,1,2),
       (6,0,13,1,11,1,4),(8,0,17,1,15,0,11),
       (8,1,18,1,16,0,13),(9,0,9,0,16,0,13)] ∧
      (w=9 → j=0) := by
  have small : v+c<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e23
  have cbits : c=0 ∨ c=1 := by omega
  have jbits : j=0 ∨ j=1 := by omega
  have bits : (w+j)/10=0 ∨ (w+j)/10=1 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases h25 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases cbits with rfl | rfl <;> rcases jbits with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at e24 <;> omega

private theorem caps_phase23_A3_seventh_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hw7 : 7≤width)
    (h23 : (rows.getD (b+23) []).take 6=[16,11,8,10,11,13]) :
    5≤(rows.getD (b+23) []).getD 6 0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 23).take 6=[16,11,8,10,11,13] at h23
  change 5≤a 23 6
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have original := Terminal20To22Profile.caps_phase20_to22_profile
    width rows hc b hb
  have second22 : a 22 1=11 := original.2.2.2.2.2
  have head := caps_head_bulk_except45 width rows hc (b+22)
    (by omega) (by omega)
  have headValue : (leftRow (b+22)).getD (cut (b+22)%20) 0=18 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head22 : a 22 0=18 := head.trans headValue
  have p22three : (Q 22).take 3=[18,11,a 22 2] := by
    have hh := three_prefix (Q 22) (by have := hlen 22 (by decide); omega)
    change (Q 22).take 3=[a 22 0,a 22 1,a 22 2] at hh
    simpa only [head22,second22] using hh
  have p22four : (Q 22).take 4=[18,11,a 22 2,a 22 3] := by
    rw [take_succ_getD (Q 22) 3
      (by have := hlen 22 (by decide); omega),p22three] <;> rfl
  have p22five : (Q 22).take 5=[18,11,a 22 2,a 22 3,a 22 4] := by
    rw [take_succ_getD (Q 22) 4
      (by have := hlen 22 (by decide); omega),p22four] <;> rfl
  have p22six : (Q 22).take 6=[18,11,a 22 2,a 22 3,a 22 4,a 22 5] := by
    rw [take_succ_getD (Q 22) 5
      (by have := hlen 22 (by decide); omega),p22five] <;> rfl
  have p22seven : (Q 22).take 7=[18,11,a 22 2,a 22 3,a 22 4,a 22 5,a 22 6] := by
    rw [take_succ_getD (Q 22) 6
      (by have := hlen 22 (by decide); omega),p22six] <;> rfl
  have p23seven : (Q 23).take 7=[16,11,8,10,11,13,a 23 6] := by
    rw [take_succ_getD (Q 23) 6
      (by have := hlen 23 (by decide); omega),h23] <;> rfl
  have p23five : (Q 23).take 5=[16,11,8,10,11] := by
    simpa only [List.take_take] using congrArg (List.take 5) h23
  have e22five := caps_window_partial_edge width rows hc b hb
    22 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 5) ((Q 23).take 5) (c 22 5)=true at e22five
  rw [p22five,p23five] at e22five
  have g22five := partial_bounds _ _ _ _ e22five
  have domains := phase22_eight_ten_eleven_domains
    (a 22 2) (a 22 3) (a 22 4) (c 22 5)
    (g22five.1 _ (by simp)) (g22five.1 _ (by simp))
    (g22five.1 _ (by simp)) g22five.2 e22five
  have e22six := caps_window_partial_edge width rows hc b hb
    22 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 6) ((Q 23).take 6) (c 22 6)=true at e22six
  rw [p22six,h23] at e22six
  have g22six := partial_bounds _ _ _ _ e22six
  have out22six := stationary_output 22 _ _ _ (by decide) e22six
  have last22six := congrArg (fun P : List Nat => P.getD 5 0) out22six
  change (a 22 5+(a 22 4+(a 22 3+(a 22 2+1)/10)/10)/10)%10+
    (a 22 4+(a 22 5+c 22 6)/10)%10=13 at last22six
  have sixth22 := phase22_eleven_thirteen_sixth
    (a 22 2) (a 22 3) (a 22 4) (a 22 5) (c 22 6)
    domains.1 domains.2.1 domains.2.2
    (g22six.1 _ (by simp)) g22six.2 last22six
  have e22seven := caps_window_partial_edge width rows hc b hb
    22 (by decide) 7 (by decide) hw7
  change partialEdgeB 22 ((Q 22).take 7) ((Q 23).take 7) (c 22 7)=true at e22seven
  rw [p22seven,p23seven] at e22seven
  have g22seven := partial_bounds _ _ _ _ e22seven
  have out22seven := stationary_output 22 _ _ _ (by decide) e22seven
  have last22seven := congrArg (fun P : List Nat => P.getD 6 0) out22seven
  change (a 22 6+(a 22 5+(a 22 4+(a 22 3+(a 22 2+1)/10)/10)/10)/10)%10+
    (a 22 5+(a 22 6+c 22 7)/10)%10=a 23 6 at last22seven
  exact phase22_six_fifteen_next_lower
    (a 22 5) (a 22 6) (c 22 7)
    ((a 22 5+(a 22 4+(a 22 3+(a 22 2+1)/10)/10)/10)/10)
    (a 23 6) sixth22 (g22seven.1 _ (by simp)) g22seven.2 last22seven


/-- Original A-third has six paired source23/24 seventh histories.
The source24 seventh9/high0 crossing remains as the final case. -/
theorem caps_phase31_ten_nine_thirteen_A_third_seventh_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    7≤width ∧
    (rows.getD (b+23) []).take 6=[16,11,8,10,11,13] ∧
    (rows.getD (b+24) []).take 6=[14,3,18,1,4,7] ∧
    (((rows.getD (b+23) []).getD 6 0,
      highCarry (b+23) (rows.getD (b+23) []) 7,
      (rows.getD (b+24) []).getD 6 0,
      highCarry (b+24) (rows.getD (b+24) []) 6,
      (rows.getD (b+25) []).getD 5 0,
      highCarry (b+25) (rows.getD (b+25) []) 6,
      (rows.getD (b+26) []).getD 5 0) ∈
      [(5,0,11,1,9,1,0),(5,1,12,1,10,1,2),
       (6,0,13,1,11,1,4),(8,0,17,1,15,0,11),
       (8,1,18,1,16,0,13),(9,0,9,0,16,0,13)]) ∧
    ((rows.getD (b+24) []).getD 6 0=9 →
      highCarry (b+24) (rows.getD (b+24) []) 7=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 5=[8,12,10,5,11] at h25
  change 7≤width ∧ (Q 23).take 6=[16,11,8,10,11,13] ∧
    (Q 24).take 6=[14,3,18,1,4,7] ∧
    (a 23 6,c 23 7,a 24 6,c 24 6,a 25 5,c 25 6,a 26 5) ∈
      [(5,0,11,1,9,1,0),(5,1,12,1,10,1,2),
       (6,0,13,1,11,1,4),(8,0,17,1,15,0,11),
       (8,1,18,1,16,0,13),(9,0,9,0,16,0,13)] ∧
    (a 24 6=9 → c 24 7=0)
  have forward := Terminal31TenNineThirteenAForwardSixth.caps_phase31_ten_nine_thirteen_A_forward_sixth
    width rows hc b hb h31 h27
  have width7 : 7≤width := forward.1
  have selected : (Q 26).take 5=[17,5,1,12,3] ∧ c 25 5=1 := by
    have history := Terminal31TenNineThirteenAEarlier.caps_phase31_ten_nine_thirteen_A_earlier_five
      width rows hc b hb h31 h27
    simp only [List.mem_cons,List.not_mem_nil,or_false] at history
    rcases history with first | second | third | fourth
    · have p : (Q 25).take 5=[8,12,10,1,1] :=
        congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) first
      have bad := congrArg (fun P : List Nat => P.getD 3 0) (h25.symm.trans p)
      change (5 : Nat)=1 at bad
      omega
    · have p : (Q 25).take 5=[8,12,10,1,6] :=
        congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) second
      have bad := congrArg (fun P : List Nat => P.getD 3 0) (h25.symm.trans p)
      change (5 : Nat)=1 at bad
      omega
    · exact ⟨congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat =>
          R.2.2.2.2.1) third,
        congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat =>
          R.2.2.2.1) third⟩
    · have p : (Q 25).take 5=[8,12,14,11,5] :=
        congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) fourth
      have bad := congrArg (fun P : List Nat => P.getD 2 0) (h25.symm.trans p)
      change (10 : Nat)=14 at bad
      omega
  have fifth26 : a 26 4=3 :=
    getD_from_take_five (Q 26) _ selected.1 4 (by decide)
  have domain26 : a 26 5=0 ∨ a 26 5=2 ∨ a 26 5=4 ∨
      a 26 5=11 ∨ a 26 5=13 := by
    rcases forward.2 with first | second | third
    · rcases first.1 with zero | wrapped
      · change a 26 5=0 at zero
        omega
      · have wrong : a 26 4=12 := wrapped.1
        omega
    · have paired : a 26 5=2 ∨ a 26 5=11 := second.1
      omega
    · have paired : a 26 5=4 ∨ a 26 5=13 := third.1
      omega
  have earlier := Terminal25TenFiveEarlier.caps_phase25_ten_five_eleven_earlier_six
    width rows hc b hb h25
  have p24six : (Q 24).take 6=[14,3,18,1,4,7] := earlier.1
  have p23six : (Q 23).take 6=[16,11,8,10,11,13] := earlier.2.1
  have zero236 : c 23 6=0 := earlier.2.2.2.1
  have lower23 : 5≤a 23 6 := caps_phase23_A3_seventh_lower
    width rows hc b hb width7 p23six
  have hlen (s : Nat) (hs : s≤26) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p23seven : (Q 23).take 7=[16,11,8,10,11,13,a 23 6] := by
    rw [take_succ_getD (Q 23) 6
      (by have := hlen 23 (by decide); omega),p23six] <;> rfl
  have p24seven : (Q 24).take 7=[14,3,18,1,4,7,a 24 6] := by
    rw [take_succ_getD (Q 24) 6
      (by have := hlen 24 (by decide); omega),p24six] <;> rfl
  have p25six : (Q 25).take 6=[8,12,10,5,11,a 25 5] := by
    rw [take_succ_getD (Q 25) 5
      (by have := hlen 25 (by decide); omega),h25] <;> rfl
  have p26six : (Q 26).take 6=[17,5,1,12,3,a 26 5] := by
    rw [take_succ_getD (Q 26) 5
      (by have := hlen 26 (by decide); omega),selected.1] <;> rfl
  have e25six := caps_window_partial_edge width rows hc b hb
    25 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 6) ((Q 26).take 6) (c 25 6)=true at e25six
  rw [p25six,p26six] at e25six
  have g25six := partial_bounds _ _ _ _ e25six
  have out25six := stationary_output 25 _ _ _ (by decide) e25six
  have last25six := congrArg (fun P : List Nat => P.getD 5 0) out25six
  change (a 25 5+1)%10+(a 25 5+c 25 6)%10=a 26 5 at last25six
  have step25five := high_carry_step (b+25) (Q 25) 5
    (by have := hlen 25 (by decide); omega)
  change c 25 5=(a 25 5+c 25 6)/10 at step25five
  have quotient25 : (a 25 5+c 25 6)/10=1 := step25five.symm.trans selected.2
  have sixth25 := phase25_A3_sixth_profiles
    (a 25 5) (c 25 6) (a 26 5)
    (g25six.1 _ (by simp)) g25six.2 quotient25 domain26 last25six
  have e23seven := caps_window_partial_edge width rows hc b hb
    23 (by decide) 7 (by decide) width7
  change partialEdgeB 23 ((Q 23).take 7) ((Q 24).take 7) (c 23 7)=true at e23seven
  rw [p23seven,p24seven] at e23seven
  have g23seven := partial_bounds _ _ _ _ e23seven
  have out23seven := stationary_output 23 _ _ _ (by decide) e23seven
  have last23seven := congrArg (fun P : List Nat => P.getD 6 0) out23seven
  change (a 23 6+1)%10+(a 23 6+c 23 7)%10=a 24 6 at last23seven
  have step23six := high_carry_step (b+23) (Q 23) 6
    (by have := hlen 23 (by decide); omega)
  change c 23 6=(a 23 6+c 23 7)/10 at step23six
  have quotient23 : (a 23 6+c 23 7)/10=0 := step23six.symm.trans zero236
  have e24seven := caps_window_partial_edge width rows hc b hb
    24 (by decide) 7 (by decide) width7
  change partialEdgeB 24 ((Q 24).take 7) ((Q 25).take 6) (c 24 7)=true at e24seven
  rw [p24seven,p25six] at e24seven
  have g24seven := partial_bounds _ _ _ _ e24seven
  have out24seven := moving_output 24 _ _ _ (by decide) e24seven
  have last24seven := congrArg (fun P : List Nat => P.getD 5 0) out24seven
  change (a 24 6)%10+(7+(a 24 6+c 24 7)/10)%10=a 25 5 at last24seven
  have step24six := high_carry_step (b+24) (Q 24) 6
    (by have := hlen 24 (by decide); omega)
  change c 24 6=(a 24 6+c 24 7)/10 at step24six
  have profiles := phase24_A3_seventh_profiles
    (a 23 6) (c 23 7) (a 24 6) (c 24 7)
    (a 25 5) (c 25 6) (a 26 5) (c 24 6)
    lower23 (g23seven.1 _ (by simp)) g23seven.2
    (g24seven.1 _ (by simp)) g24seven.2 quotient23 step24six
    last23seven last24seven sixth25
  exact ⟨width7,p23six,p24six,profiles.1,profiles.2⟩

#print axioms caps_phase31_ten_nine_thirteen_A_third_seventh_history
end W20ScalarT240.Terminal31TenNineThirteenAThirdSeventhHistory
