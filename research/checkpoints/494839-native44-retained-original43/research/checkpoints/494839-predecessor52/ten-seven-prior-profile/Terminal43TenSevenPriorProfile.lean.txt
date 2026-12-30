import P196.W20ScalarT240.Terminal43TenSevenFirstCut
import P196.W20ScalarT240.Terminal40ZeroSevenHistory
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-! Refine the two remaining ten-seven histories through their same original
36/37/38 predecessors. The third-nine/fifth-three branch uses the accepted moving
nine-tail dual at depth7, with the actual target37 depth6 carry.
Fourteen private projection/inverse helpers are copied unchanged from the
source-reviewed TenSevenFirstCut8cea; caps_edge_at is the existing local capsB
projection used in accepted Terminal49OneBack. No new prefix census is used.
SOURCE ONLY: compilation, official replay and endpoint audit remain pending. -/
namespace W20ScalarT240.Terminal43TenSevenPriorProfile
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  rw [take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  rw [take_succ_getD Q 5 (by omega),five_prefix Q (by omega)] <;> rfl

private theorem seven_prefix (Q : List Nat) (hQ : 7≤Q.length) :
    Q.take 7=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,
      Q.getD 4 0,Q.getD 5 0,Q.getD 6 0] := by
  rw [take_succ_getD Q 6 (by omega),six_prefix Q (by omega)] <;> rfl

private theorem phase38_fourth (r c x : Nat)
    (hr : r≤18) (hc : c≤1) (hx : x=1 ∨ x=5)
    (he : partialEdgeB 38 [6,3,9,r] [10,9,13,x] c=true) :
    r=x+10 := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 9+(3+(9+(r+c)/10)/10)%10=13 at h2
  change r%10+(9+(r+c)/10)%10=x at h3
  have hbit : (r+c)/10≤1 := by omega
  have hnear : (r+c)/10=1 := by omega
  rw [hnear] at h3
  rcases hx with hx1 | hx5 <;> omega

private theorem phase37_first_three (a b c : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤1)
    (he : partialEdgeB 37 [12,a,b] [6,3,9] c=true) :
    a=11 ∧ (b=4 ∨ b=9) ∧ c=0 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 3+(12+(a+(b+c)/10)/10)%10=6 at e0
  change (a+1)%10+(a+(b+c)/10)%10=3 at e1
  change (b+(a+1)/10)%10+(b+c)%10=9 at e2
  have hj : (b+c)/10≤1 := by omega
  have hh : (a+(b+c)/10)/10≤1 := by omega
  have hhead : (a+(b+c)/10)/10=1 := by
    have bits : (a+(b+c)/10)/10=0 ∨ (a+(b+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have pair : a=11 ∧ (b+c)/10=0 := by
    have bits : (b+c)/10=0 ∨ (b+c)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at hhead e1
      exact ⟨by omega,bit⟩
    · rw [bit] at hhead e1
      omega
  rw [pair.1] at e2
  change (b+1)%10+(b+c)%10=9 at e2
  have small : b+c<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e2
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at e2
    exact ⟨pair.1,by omega,bit⟩
  · rw [bit] at e2
    omega

private theorem phase36_first_two (a b c : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,b] [12,11] c=true) :
    (a=8 ∨ a=17) ∧ (b=3 ∨ b=12) := by
  have out := moving_output 36 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (a+1)%10+(13+(a+(b+c)/10)/10)%10=12 at e0
  change (b+(a+1)/10)%10+(a+(b+c)/10)%10=11 at e1
  have hj : (b+c)/10≤1 := by omega
  have hh : (a+(b+c)/10)/10≤1 := by omega
  have hjnonnegative : 0≤(b+c)/10 := Nat.zero_le _
  have hhbits : (a+(b+c)/10)/10=0 ∨ (a+(b+c)/10)/10=1 := by omega
  have hac : a=8 ∨ a=17 := by
    rcases hhbits with bit | bit
    · rw [bit] at e0
      change (a+1)%10+3=12 at e0
      have small : a<10 := by omega
      exact Or.inl (by omega)
    · rw [bit] at e0
      change (a+1)%10+4=12 at e0
      exact Or.inr (by omega)
  refine ⟨hac,?_⟩
  have bits : (b+c)/10=0 ∨ (b+c)/10=1 := by omega
  rcases hac with ha8 | ha17
  · rw [ha8] at e1
    change b%10+(8+(b+c)/10)%10=11 at e1
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  · rw [ha17] at e1
    change (b+1)%10+(17+(b+c)/10)%10=11 at e1
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase36_third_choices (a b d c B : Nat)
    (ha : a≤18) (hb : b=3 ∨ b=12) (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,b,d] [12,11,B] c=true) :
    (B=4 → d=1 ∨ d=10) ∧ (B=9 → d=6 ∨ d=15) := by
  have e := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (d+(b+(a+1)/10)/10)%10+(b+(d+c)/10)%10=B at e
  have hl : (a+1)/10≤1 := by omega
  have hk : (d+c)/10≤1 := by omega
  have bits : (d+c)/10=0 ∨ (d+c)/10=1 := by omega
  rcases hb with hb3 | hb12
  · rw [hb3] at e
    have hlow : (3+(a+1)/10)/10=0 := by omega
    rw [hlow] at e
    constructor <;> intro hB <;>
      rcases bits with bit | bit <;> simp [bit,hB] at e <;> omega
  · rw [hb12] at e
    have hlow : (12+(a+1)/10)/10=1 := by omega
    rw [hlow] at e
    constructor <;> intro hB <;>
      rcases bits with bit | bit <;> simp [bit,hB] at e <;> omega

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

private theorem phase38_fifth_seven_sixteen (s c : Nat)
    (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,15,s] [10,9,13,5,13] c=true) :
    s=7 ∨ s=16 := by
  have e := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change (s+1)%10+(15+(s+c)/10)%10=13 at e
  have hk : (s+c)/10≤1 := by omega
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at e
    change (s+1)%10+5=13 at e
    exact Or.inl (by omega)
  · rw [bit] at e
    change (s+1)%10+6=13 at e
    exact Or.inr (by omega)

private theorem phase38_sixth_cases (s u c v : Nat)
    (hs : s=7 ∨ s=16) (hu : u≤18) (hc : c≤1) (hv : v=12 ∨ v=17)
    (he : partialEdgeB 38 [6,3,9,15,s,u] [10,9,13,5,13,v] c=true) :
    (v=12 ∧ (u=5 ∨ u=14)) ∨ (v=17 ∧ s=7 ∧ u=9 ∧ c=1) := by
  have e := congrArg (fun P : List Nat => P.getD 5 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change (u+(s+1)/10)%10+(s+(u+c)/10)%10=v at e
  have hk : (u+c)/10≤1 := by omega
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases hv with hv12 | hv17
  · refine Or.inl ⟨hv12,?_⟩
    rcases hs with hs7 | hs16
    · rw [hs7,hv12] at e
      change u%10+(7+(u+c)/10)%10=12 at e
      rcases bits with bit | bit <;> simp [bit] at e <;> omega
    · rw [hs16,hv12] at e
      change (u+1)%10+(16+(u+c)/10)%10=12 at e
      rcases bits with bit | bit <;> simp [bit] at e <;> omega
  · refine Or.inr ⟨hv17,?_⟩
    rcases hs with hs7 | hs16
    · rw [hs7,hv17] at e
      change u%10+(7+(u+c)/10)%10=17 at e
      rcases bits with bit | bit
      · simp [bit] at e
        have hmod : u%10<10 := Nat.mod_lt _ (by decide)
        omega
      · simp [bit] at e
        exact ⟨hs7,by omega,by omega⟩
    · rw [hs16,hv17] at e
      change (u+1)%10+(16+(u+c)/10)%10=17 at e
      have hmod : (u+1)%10<10 := Nat.mod_lt _ (by decide)
      rcases bits with bit | bit <;> simp [bit] at e <;> omega

private theorem phase37_fourth_seven (b x c : Nat)
    (hb : b=4 ∨ b=9) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 37 [12,11,b,x] [6,3,9,15] c=true) :
    x=7 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (b+1)%10+(b+(x+c)/10)%10=9 at e2
  change (x+(b+1)/10)%10+(x+c)%10=15 at e3
  have hk : (x+c)/10≤1 := by omega
  have hz : (x+c)/10=0 := by
    have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
    rcases hb with hb4 | hb9
    · rw [hb4] at e2
      rcases bits with bit | bit
      · exact bit
      · simp [bit] at e2
    · rw [hb9] at e2
      rcases bits with bit | bit
      · exact bit
      · simp [bit] at e2
  have small : x+c<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e3
  rcases hb with hb4 | hb9
  · rw [hb4] at e3
    change x%10+(x+c)=15 at e3
    rw [Nat.mod_eq_of_lt (show x<10 by omega)] at e3
    omega
  · rw [hb9] at e3
    change (x+1)%10+(x+c)=15 at e3
    omega

private theorem phase37_fifth_seven_sixteen (b y c s : Nat)
    (hb : b=4 ∨ b=9) (hy : y≤18) (hc : c≤1) (hs : s=7 ∨ s=16)
    (he : partialEdgeB 37 [12,11,b,7,y] [6,3,9,15,s] c=true) :
    (b=4 ∧ s=7 ∧ y=13) ∨ (b=4 ∧ s=16 ∧ y=18) ∨
    (b=9 ∧ s=7 ∧ y=3) ∨ (b=9 ∧ s=16 ∧ y=8) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (7+(b+1)/10)%10+(7+(y+c)/10)%10=15 at e3
  change (y+(7+(b+1)/10)/10)%10+(y+c)%10=s at e4
  have hblow : (b+1)/10≤1 := by omega
  have hlow : (7+(b+1)/10)/10=0 := by omega
  rw [hlow] at e4
  change y%10+(y+c)%10=s at e4
  have hk : (y+c)/10≤1 := by omega
  have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have cbits : c=0 ∨ c=1 := by omega
  rcases hb with hb4 | hb9
  · rw [hb4] at e3
    have ho : (y+c)/10=1 := by
      rcases bits with bit | bit
      · simp [bit] at e3
      · exact bit
    rcases hs with hs7 | hs16
    · refine Or.inl ⟨hb4,hs7,?_⟩
      rcases cbits with rfl | rfl <;> rw [hs7] at e4 <;> omega
    · refine Or.inr (Or.inl ⟨hb4,hs16,?_⟩)
      rcases cbits with rfl | rfl <;> rw [hs16] at e4 <;> omega
  · rw [hb9] at e3
    have hz : (y+c)/10=0 := by
      rcases bits with bit | bit
      · exact bit
      · simp [bit] at e3
    rcases hs with hs7 | hs16
    · refine Or.inr (Or.inr (Or.inl ⟨hb9,hs7,?_⟩))
      rcases cbits with rfl | rfl <;> rw [hs7] at e4 <;> omega
    · refine Or.inr (Or.inr (Or.inr ⟨hb9,hs16,?_⟩))
      rcases cbits with rfl | rfl <;> rw [hs16] at e4 <;> omega

private theorem phase37_thirteen_sixth (z c u : Nat)
    (hz : z≤18) (hc : c≤1) (hu : u=5 ∨ u=14 ∨ u=9)
    (he : partialEdgeB 37 [12,11,4,7,13,z] [6,3,9,15,7,u] c=true) :
    (u=5 ∧ z=12 ∧ c=0) ∨ (u=14 ∧ z=16 ∧ c=1) ∨
    (u=9 ∧ z=14 ∧ c=0) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 3+(13+(z+c)/10)%10=7 at e4
  change (z+1)%10+(z+c)%10=u at e5
  have hk : (z+c)/10≤1 := by omega
  have hone : (z+c)/10=1 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e4
    · exact bit
  have hmod : (z+c)%10=z+c-10 := by omega
  rw [hmod] at e5
  have hzlarge : 10≤z := by
    by_contra hh
    have hz9 : z=9 := by omega
    have hc1 : c=1 := by omega
    rw [hz9,hc1] at e5
    rcases hu with hu5 | hu14 | hu9 <;> omega
  have hlow : (z+1)%10=z+1-10 := by omega
  rw [hlow] at e5
  rcases hu with hu5 | hu14 | hu9
  · exact Or.inl ⟨hu5,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨hu14,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨hu9,by omega,by omega⟩)

private theorem phase37_three_sixth (z c u : Nat)
    (hz : z≤18) (hc : c≤1) (hu : u=5 ∨ u=14 ∨ u=9)
    (he : partialEdgeB 37 [12,11,9,7,3,z] [6,3,9,15,7,u] c=true) :
    (u=5 ∧ z=12 ∧ c=1) ∨ (u=14 ∧ z=17 ∧ c=0) ∨
    (u=9 ∧ z=9 ∧ c=1) ∨ (u=9 ∧ z=14 ∧ c=1) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 3+(3+(z+c)/10)%10=7 at e4
  change z%10+(z+c)%10=u at e5
  have hk : (z+c)/10≤1 := by omega
  have hone : (z+c)/10=1 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e4
    · exact bit
  by_cases hz9 : z=9
  · have hc1 : c=1 := by omega
    rw [hz9,hc1] at e5
    exact Or.inr (Or.inr (Or.inl ⟨by omega,hz9,hc1⟩))
  · have hzlarge : 10≤z := by omega
    have hmod : (z+c)%10=z+c-10 := by omega
    have hlow : z%10=z-10 := by omega
    rw [hmod,hlow] at e5
    rcases hu with hu5 | hu14 | hu9
    · exact Or.inl ⟨hu5,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨hu14,by omega,by omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hu9,by omega,by omega⟩))

private theorem phase37_eight_sixth (z c u : Nat)
    (hz : z≤18) (hc : c≤1) (hu : u=5 ∨ u=14)
    (he : partialEdgeB 37 [12,11,9,7,8,z] [6,3,9,15,16,u] c=true) :
    (u=5 ∧ z=2 ∧ c=1) ∨ (u=14 ∧ z=7 ∧ c=0) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 8+(8+(z+c)/10)%10=16 at e4
  change z%10+(z+c)%10=u at e5
  have hk : (z+c)/10≤1 := by omega
  have hzero : (z+c)/10=0 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e4
  have small : z+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt small] at e5
  rcases hu with hu5 | hu14
  · exact Or.inl ⟨hu5,by omega,by omega⟩
  · exact Or.inr ⟨hu14,by omega,by omega⟩

private theorem phase36_fifth_for_seven (a b d e c B : Nat)
    (ha : a≤18) (hb : b≤18) (heval : e≤18) (hc : c≤1)
    (hd : (B=4 ∧ (d=1 ∨ d=10)) ∨ (B=9 ∧ (d=6 ∨ d=15)))
    (he : partialEdgeB 36 [13,a,b,d,e] [12,11,B,7] c=true) :
    (B=4 ∧ (e=6 ∨ e=15)) ∨ (B=9 ∧ (e=1 ∨ e=10)) := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (e+(d+(b+(a+1)/10)/10)/10)%10+(d+(e+c)/10)%10=7 at h
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have hk : (e+c)/10≤1 := by omega
  have bits : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  rcases hd with ⟨hB,hd⟩ | ⟨hB,hd⟩
  · refine Or.inl ⟨hB,?_⟩
    rcases hd with hd1 | hd10
    · rw [hd1] at h
      have hlo : (1+(b+(a+1)/10)/10)/10=0 := by omega
      rw [hlo] at h
      rcases bits with bit | bit <;> simp [bit] at h <;> omega
    · rw [hd10] at h
      have hlo : (10+(b+(a+1)/10)/10)/10=1 := by omega
      rw [hlo] at h
      rcases bits with bit | bit <;> simp [bit] at h <;> omega
  · refine Or.inr ⟨hB,?_⟩
    rcases hd with hd6 | hd15
    · rw [hd6] at h
      have hlo : (6+(b+(a+1)/10)/10)/10=0 := by omega
      rw [hlo] at h
      rcases bits with bit | bit <;> simp [bit] at h <;> omega
    · rw [hd15] at h
      have hlo : (15+(b+(a+1)/10)/10)/10=1 := by omega
      rw [hlo] at h
      rcases bits with bit | bit <;> simp [bit] at h <;> omega

private theorem phase36_four_fifth_upper (a b d e f c y : Nat)
    (hf : f≤18) (hc : c≤1) (hevals : e=6 ∨ e=15)
    (he : partialEdgeB 36 [13,a,b,d,e,f] [12,11,4,7,y] c=true) :
    y≤16 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (f+(e+(d+(b+(a+1)/10)/10)/10)/10)%10+
    (e+(f+c)/10)%10=y at h
  have hk : (f+c)/10≤1 := by omega
  have hlo : (f+(e+(d+(b+(a+1)/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hevals with heval | heval <;> rw [heval] at h hlo
  · rcases bits with bit | bit <;> simp [bit] at h <;> omega
  · rcases bits with bit | bit <;> simp [bit] at h <;> omega

private theorem phase36_nine_three_sixth (a b d e f g c z : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18)
    (hf : f≤18) (hg : g≤18) (hc : c≤1) (hevals : e=1 ∨ e=10)
    (he : partialEdgeB 36 [13,a,b,d,e,f,g] [12,11,9,7,3,z] c=true) :
    z≤12 ∧ (z=12 → f=2 ∧ g=9 ∧ c=1) := by
  have out := moving_output 36 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (f+(e+(d+(b+(a+1)/10)/10)/10)/10)%10+
    (e+(f+(g+c)/10)/10)%10=3 at e4
  change (g+(f+(e+(d+(b+(a+1)/10)/10)/10)/10)/10)%10+
    (f+(g+c)/10)%10=z at e5
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have hl3 : (d+(b+(a+1)/10)/10)/10≤1 := by omega
  have heval : e≤10 := by omega
  have hl4 : (e+(d+(b+(a+1)/10)/10)/10)/10≤1 := by omega
  have hk : (g+c)/10≤1 := by omega
  have hj : (f+(g+c)/10)/10≤1 := by omega
  have kbits : (g+c)/10=0 ∨ (g+c)/10=1 := by omega
  have jbits : (f+(g+c)/10)/10=0 ∨ (f+(g+c)/10)/10=1 := by omega
  have hfs : f=2 ∨ f=11 := by
    rcases hevals with he1 | he10
    · rw [he1] at e4
      have hlo : (1+(d+(b+(a+1)/10)/10)/10)/10=0 := by omega
      rw [hlo] at e4
      change f%10+(1+(f+(g+c)/10)/10)%10=3 at e4
      rcases jbits with bit | bit <;> simp [bit] at e4 <;> omega
    · rw [he10] at e4
      have hlo : (10+(d+(b+(a+1)/10)/10)/10)/10=1 := by omega
      rw [hlo] at e4
      change (f+1)%10+(10+(f+(g+c)/10)/10)%10=3 at e4
      rcases jbits with bit | bit <;> simp [bit] at e4 <;> omega
  rcases hfs with hf2 | hf11
  · rw [hf2] at e5
    have hlo : (2+(e+(d+(b+(a+1)/10)/10)/10)/10)/10=0 := by omega
    rw [hlo] at e5
    change g%10+(2+(g+c)/10)%10=z at e5
    have gm : g%10<10 := Nat.mod_lt _ (by decide)
    rcases kbits with bit | bit
    · simp [bit] at e5
      exact ⟨by omega,by intro hh; omega⟩
    · simp [bit] at e5
      refine ⟨by omega,?_⟩
      intro hh
      exact ⟨hf2,by omega,by omega⟩
  · rw [hf11] at e5
    have hlo : (11+(e+(d+(b+(a+1)/10)/10)/10)/10)/10=1 := by omega
    rw [hlo] at e5
    change (g+1)%10+(11+(g+c)/10)%10=z at e5
    have gm : (g+1)%10<10 := Nat.mod_lt _ (by decide)
    rcases kbits with bit | bit <;> simp [bit] at e5 <;>
      exact ⟨by omega,by intro hh; omega⟩

private theorem phase36_nine_eight_sixth_lower (a b d e f g c z : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18)
    (hf : f≤18) (hg : g≤18) (hc : c≤1) (hevals : e=1 ∨ e=10)
    (he : partialEdgeB 36 [13,a,b,d,e,f,g] [12,11,9,7,8,z] c=true) :
    6≤z := by
  have out := moving_output 36 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (f+(e+(d+(b+(a+1)/10)/10)/10)/10)%10+
    (e+(f+(g+c)/10)/10)%10=8 at e4
  change (g+(f+(e+(d+(b+(a+1)/10)/10)/10)/10)/10)%10+
    (f+(g+c)/10)%10=z at e5
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have hl3 : (d+(b+(a+1)/10)/10)/10≤1 := by omega
  have heval : e≤10 := by omega
  have hl4 : (e+(d+(b+(a+1)/10)/10)/10)/10≤1 := by omega
  have hk : (g+c)/10≤1 := by omega
  have hj : (f+(g+c)/10)/10≤1 := by omega
  have kbits : (g+c)/10=0 ∨ (g+c)/10=1 := by omega
  have jbits : (f+(g+c)/10)/10=0 ∨ (f+(g+c)/10)/10=1 := by omega
  have hfs : f=7 ∨ f=16 := by
    rcases hevals with he1 | he10
    · rw [he1] at e4
      have hlo : (1+(d+(b+(a+1)/10)/10)/10)/10=0 := by omega
      rw [hlo] at e4
      change f%10+(1+(f+(g+c)/10)/10)%10=8 at e4
      rcases jbits with bit | bit <;> simp [bit] at e4 <;> omega
    · rw [he10] at e4
      have hlo : (10+(d+(b+(a+1)/10)/10)/10)/10=1 := by omega
      rw [hlo] at e4
      change (f+1)%10+(10+(f+(g+c)/10)/10)%10=8 at e4
      rcases jbits with bit | bit <;> simp [bit] at e4 <;> omega
  rcases hfs with hf7 | hf16
  · rw [hf7] at e5
    have hlo : (7+(e+(d+(b+(a+1)/10)/10)/10)/10)/10=0 := by omega
    rw [hlo] at e5
    change g%10+(7+(g+c)/10)%10=z at e5
    rcases kbits with bit | bit <;> simp [bit] at e5 <;> omega
  · rw [hf16] at e5
    have hlo : (16+(e+(d+(b+(a+1)/10)/10)/10)/10)/10=1 := by omega
    rw [hlo] at e5
    change (g+1)%10+(16+(g+c)/10)%10=z at e5
    rcases kbits with bit | bit <;> simp [bit] at e5 <;> omega

/-- Five necessary earlier profiles. The actual37 sixth-nine wrap is retained
in the final alternative; no realization of any alternative is asserted. -/
def PriorProfile (rows : List (List Nat)) (b v : Nat) : Prop :=
  (v=12 ∧ (rows.getD (b+38) []).take 6=[6,3,9,15,7,5] ∧
    (rows.getD (b+37) []).take 6=[12,11,4,7,13,12] ∧
    highCarry (b+37) (rows.getD (b+37) []) 6=0) ∨
  (v=12 ∧ (rows.getD (b+38) []).take 6=[6,3,9,15,7,14] ∧
    (rows.getD (b+37) []).take 6=[12,11,4,7,13,16] ∧
    highCarry (b+37) (rows.getD (b+37) []) 6=1) ∨
  (v=12 ∧ (rows.getD (b+38) []).take 6=[6,3,9,15,16,14] ∧
    (rows.getD (b+37) []).take 6=[12,11,9,7,8,7] ∧
    highCarry (b+37) (rows.getD (b+37) []) 6=0) ∨
  (v=17 ∧ (rows.getD (b+38) []).take 6=[6,3,9,15,7,9] ∧
    highCarry (b+38) (rows.getD (b+38) []) 6=1 ∧
    (rows.getD (b+37) []).take 6=[12,11,4,7,13,14] ∧
    highCarry (b+37) (rows.getD (b+37) []) 6=0) ∨
  (v=17 ∧ (rows.getD (b+38) []).take 6=[6,3,9,15,7,9] ∧
    highCarry (b+38) (rows.getD (b+38) []) 6=1 ∧
    (rows.getD (b+37) []).take 6=[12,11,9,7,3,9] ∧
    highCarry (b+37) (rows.getD (b+37) []) 6=1)

/-- Original39 twelve/seventeen histories retain only these same37/38
profiles. Every carry belongs to its original full row. -/
theorem caps_phase39_five_thirteen_prior_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (v : Nat) (hv : v=12 ∨ v=17)
    (h40 : (rows.getD (b+40) []).take 3=[2,0,7])
    (h39 : (rows.getD (b+39) []).take 6=[10,9,13,5,13,v]) :
    PriorProfile rows b v := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 39).take 6=[10,9,13,5,13,v] at h39
  have hw6 := caps_width_six width rows hc
  have hw7 : 7≤width := by
    by_contra hh
    have hw : width=6 := by omega
    have tail := caps_scalar_tail width rows hc (b+39) (by omega)
    rw [hw] at tail
    change a 39 5=scalar (b+39) at tail
    have observed := congrArg (fun P : List Nat => P.getD 5 0) h39
    have observed_v : a 39 5=v := by
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (show 5<6 by decide)] using observed
    have scalars : scalar (b+39)=10 ∨ scalar (b+39)=4 ∨ scalar (b+39)=16 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    omega
  have hlen (s : Nat) (hs : s≤39) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p2 (s : Nat) (hs : s≤39) :
      (Q s).take 2=[a s 0,a s 1] :=
    two_prefix (Q s) (by have := hlen s hs; omega)
  have p3 (s : Nat) (hs : s≤39) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have p4 (s : Nat) (hs : s≤39) :
      (Q s).take 4=[a s 0,a s 1,a s 2,a s 3] :=
    four_prefix (Q s) (by have := hlen s hs; omega)
  have p5 (s : Nat) (hs : s≤39) :
      (Q s).take 5=[a s 0,a s 1,a s 2,a s 3,a s 4] :=
    five_prefix (Q s) (by have := hlen s hs; omega)
  have p6 (s : Nat) (hs : s≤39) :
      (Q s).take 6=[a s 0,a s 1,a s 2,a s 3,a s 4,a s 5] :=
    six_prefix (Q s) (by have := hlen s hs; omega)
  have p7 (s : Nat) (hs : s≤39) :
      (Q s).take 7=[a s 0,a s 1,a s 2,a s 3,a s 4,a s 5,a s 6] :=
    seven_prefix (Q s) (by have := hlen s hs; omega)
  have edge (s : Nat) (hs : s≤38) (k : Nat) (hk0 : 0<k) (hk7 : k≤7) :
      partialEdgeB s ((Q s).take k) ((Q (s+1)).take (k-advance s)) (c s k)=true :=
    caps_window_partial_edge width rows hc b hb s (by omega) k hk0 (by omega)
  have inlet (s : Nat) (hs : s≤38) (k : Nat) (hk0 : 0<k) (hk7 : k≤7) :
      c s k≤1 := (partial_bounds s _ _ _ (edge s hs k hk0 hk7)).2
  have val (s : Nat) (hs : s≤38) (i : Nat) (hi : i<7) : a s i≤18 := by
    have ee := edge s hs 7 (by decide) (by decide)
    rw [p7 s (by omega)] at ee
    have gg := (partial_bounds s _ _ _ ee).1
    have hindex : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hindex with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact gg _ (by simp)
  obtain ⟨_,_,p38three,_⟩ :=
    Terminal40ZeroSevenHistory.caps_phase40_zero_seven_history width rows hc b hb h40
  change (Q 38).take 3=[6,3,9] at p38three
  have p38four : (Q 38).take 4=[6,3,9,a 38 3] := by
    rw [take_succ_getD (Q 38) 3 (by have := hlen 38 (by decide); omega),p38three] <;> rfl
  have p39four : (Q 39).take 4=[10,9,13,5] := by
    have hh := congrArg (fun P : List Nat => P.take 4) h39
    simpa only [List.take_take] using hh
  have e38four := edge 38 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 38 ((Q 38).take 4) ((Q 39).take 4) (c 38 4)=true at e38four
  rw [p38four,p39four] at e38four
  have hr := phase38_fourth (a 38 3) (c 38 4) 5
    (val 38 (by decide) 3 (by decide))
    (inlet 38 (by decide) 4 (by decide) (by decide)) (by omega) e38four
  have h38four : a 38 3=15 := by omega
  rw [h38four] at p38four
  have p38five : (Q 38).take 5=[6,3,9,15,a 38 4] := by
    rw [take_succ_getD (Q 38) 4 (by have := hlen 38 (by decide); omega),p38four] <;> rfl
  have p38six : (Q 38).take 6=[6,3,9,15,a 38 4,a 38 5] := by
    rw [take_succ_getD (Q 38) 5 (by have := hlen 38 (by decide); omega),p38five] <;> rfl
  have e38six := edge 38 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 38 ((Q 38).take 6) ((Q 39).take 6) (c 38 6)=true at e38six
  rw [p38six,h39] at e38six
  have p39five : (Q 39).take 5=[10,9,13,5,13] := by
    have hh := congrArg (fun P : List Nat => P.take 5) h39
    simpa only [List.take_take] using hh
  have e38five := edge 38 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 38 ((Q 38).take 5) ((Q 39).take 5) (c 38 5)=true at e38five
  rw [p38five,p39five] at e38five
  have h38s := phase38_fifth_seven_sixteen (a 38 4) (c 38 5)
    (val 38 (by decide) 4 (by decide))
    (inlet 38 (by decide) 5 (by decide) (by decide)) e38five
  have h38cases := phase38_sixth_cases (a 38 4) (a 38 5) (c 38 6) v h38s
    (val 38 (by decide) 5 (by decide))
    (inlet 38 (by decide) 6 (by decide) (by decide)) hv e38six
  have h38u : a 38 5=5 ∨ a 38 5=14 ∨ a 38 5=9 := by
    rcases h38cases with ⟨_,hu⟩ | ⟨_,_,hu,_⟩ <;> omega
  have hhead (s : Nat) (hs0 : 36≤s) (hs1 : s≤37) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+36)).getD (cut (b+36)%20) 0=13 ∧
      (leftRow (b+37)).getD (cut (b+37)%20) 0=12 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have h36 := (hhead 36 (by decide) (by decide)).trans ports.1
  have h37 := (hhead 37 (by decide) (by decide)).trans ports.2
  have p37three : (Q 37).take 3=[12,a 37 1,a 37 2] := by
    simpa only [h37] using p3 37 (by decide)
  have e37three := edge 37 (by decide) 3 (by decide) (by decide)
  change partialEdgeB 37 ((Q 37).take 3) ((Q 38).take 3) (c 37 3)=true at e37three
  rw [p37three,p38three] at e37three
  obtain ⟨h371,h372,_⟩ := phase37_first_three (a 37 1) (a 37 2) (c 37 3)
    (val 37 (by decide) 1 (by decide)) (val 37 (by decide) 2 (by decide))
    (inlet 37 (by decide) 3 (by decide) (by decide)) e37three
  rw [h371] at p37three
  have p37two : (Q 37).take 2=[12,11] := by
    simpa only [h37,h371] using p2 37 (by decide)
  have p37four : (Q 37).take 4=[12,11,a 37 2,a 37 3] := by
    simpa only [h37,h371] using p4 37 (by decide)
  have e37four := edge 37 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 37 ((Q 37).take 4) ((Q 38).take 4) (c 37 4)=true at e37four
  rw [p37four,p38four] at e37four
  have h373 := phase37_fourth_seven (a 37 2) (a 37 3) (c 37 4) h372
    (val 37 (by decide) 3 (by decide))
    (inlet 37 (by decide) 4 (by decide) (by decide)) e37four
  rw [h373] at p37four
  have p37five : (Q 37).take 5=[12,11,a 37 2,7,a 37 4] := by
    simpa only [h37,h371,h373] using p5 37 (by decide)
  have p37six : (Q 37).take 6=[12,11,a 37 2,7,a 37 4,a 37 5] := by
    simpa only [h37,h371,h373] using p6 37 (by decide)
  have e37five := edge 37 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 37 ((Q 37).take 5) ((Q 38).take 5) (c 37 5)=true at e37five
  rw [p37five,p38five] at e37five
  have hcases37 := phase37_fifth_seven_sixteen (a 37 2) (a 37 4) (c 37 5) (a 38 4)
    h372 (val 37 (by decide) 4 (by decide))
    (inlet 37 (by decide) 5 (by decide) (by decide)) h38s e37five
  have p36three : (Q 36).take 3=[13,a 36 1,a 36 2] := by
    simpa only [h36] using p3 36 (by decide)
  have p36four : (Q 36).take 4=[13,a 36 1,a 36 2,a 36 3] := by
    simpa only [h36] using p4 36 (by decide)
  have p36five : (Q 36).take 5=[13,a 36 1,a 36 2,a 36 3,a 36 4] := by
    simpa only [h36] using p5 36 (by decide)
  have p36six : (Q 36).take 6=[13,a 36 1,a 36 2,a 36 3,a 36 4,a 36 5] := by
    simpa only [h36] using p6 36 (by decide)
  have p36seven : (Q 36).take 7=[13,a 36 1,a 36 2,a 36 3,a 36 4,a 36 5,a 36 6] := by
    simpa only [h36] using p7 36 (by decide)
  have e36three := edge 36 (by decide) 3 (by decide) (by decide)
  change partialEdgeB 36 ((Q 36).take 3) ((Q 37).take 2) (c 36 3)=true at e36three
  rw [p36three,p37two] at e36three
  obtain ⟨_,h362⟩ := phase36_first_two (a 36 1) (a 36 2) (c 36 3)
    (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
    (inlet 36 (by decide) 3 (by decide) (by decide)) e36three
  have e36four := edge 36 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 36 ((Q 36).take 4) ((Q 37).take 3) (c 36 4)=true at e36four
  rw [p36four,p37three] at e36four
  have h363 := phase36_third_choices (a 36 1) (a 36 2) (a 36 3) (c 36 4) (a 37 2)
    (val 36 (by decide) 1 (by decide)) h362 (val 36 (by decide) 3 (by decide))
    (inlet 36 (by decide) 4 (by decide) (by decide)) e36four
  have e36five := edge 36 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 36 ((Q 36).take 5) ((Q 37).take 4) (c 36 5)=true at e36five
  rw [p36five,p37four] at e36five
  have e36six := edge 36 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 36 ((Q 36).take 6) ((Q 37).take 5) (c 36 6)=true at e36six
  rw [p36six,p37five] at e36six
  have e36seven := edge 36 (by decide) 7 (by decide) (by decide)
  change partialEdgeB 36 ((Q 36).take 7) ((Q 37).take 6) (c 36 7)=true at e36seven
  rw [p36seven,p37six] at e36seven
  have hevals36 :
      (a 37 2=4 ∧ (a 36 4=6 ∨ a 36 4=15)) ∨
      (a 37 2=9 ∧ (a 36 4=1 ∨ a 36 4=10)) := by
    apply phase36_fifth_for_seven (a 36 1) (a 36 2) (a 36 3) (a 36 4)
      (c 36 5) (a 37 2)
      (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
      (val 36 (by decide) 4 (by decide))
      (inlet 36 (by decide) 5 (by decide) (by decide)) ?_ e36five
    rcases h372 with h4 | h9
    · exact Or.inl ⟨h4,h363.1 h4⟩
    · exact Or.inr ⟨h9,h363.2 h9⟩
  have bound4 (h4 : a 37 2=4) : a 37 4≤16 := by
    have choices : a 36 4=6 ∨ a 36 4=15 := by
      rcases hevals36 with ⟨_,hh⟩ | ⟨h9,_⟩
      · exact hh
      · omega
    have ee := e36six
    rw [h4] at ee
    exact phase36_four_fifth_upper
      (a 36 1) (a 36 2) (a 36 3) (a 36 4) (a 36 5) (c 36 6) (a 37 4)
      (val 36 (by decide) 5 (by decide))
      (inlet 36 (by decide) 6 (by decide) (by decide)) choices ee
  have choices9 (h9 : a 37 2=9) : a 36 4=1 ∨ a 36 4=10 := by
    rcases hevals36 with ⟨h4,_⟩ | ⟨_,hh⟩
    · omega
    · exact hh
  have bound3 (h9 : a 37 2=9) (h3 : a 37 4=3) :
      a 37 5≤12 ∧ (a 37 5=12 → a 36 5=2 ∧ a 36 6=9 ∧ c 36 7=1) := by
    have ee := e36seven
    rw [h9,h3] at ee
    exact phase36_nine_three_sixth
      (a 36 1) (a 36 2) (a 36 3) (a 36 4) (a 36 5) (a 36 6)
      (c 36 7) (a 37 5)
      (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
      (val 36 (by decide) 3 (by decide)) (val 36 (by decide) 5 (by decide))
      (val 36 (by decide) 6 (by decide))
      (inlet 36 (by decide) 7 (by decide) (by decide)) (choices9 h9) ee
  have lower8 (h9 : a 37 2=9) (h8 : a 37 4=8) : 6≤a 37 5 := by
    have ee := e36seven
    rw [h9,h8] at ee
    exact phase36_nine_eight_sixth_lower
      (a 36 1) (a 36 2) (a 36 3) (a 36 4) (a 36 5) (a 36 6)
      (c 36 7) (a 37 5)
      (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
      (val 36 (by decide) 3 (by decide)) (val 36 (by decide) 5 (by decide))
      (val 36 (by decide) 6 (by decide))
      (inlet 36 (by decide) 7 (by decide) (by decide)) (choices9 h9) ee
  have cut12 (h9 : a 37 2=9) (h3 : a 37 4=3)
      (hz12 : a 37 5=12) (h37carry : c 37 6=1) : False := by
    obtain ⟨hf2,hg9,h367⟩ := (bound3 h9 h3).2 hz12
    have full_edge : edgeB width (b+36) (Q 36) (Q 37)=true := by
      have hh := caps_edge_at width rows hc (b+36) (by omega)
      have hn : (b+36+1)%240=b+37 := Nat.mod_eq_of_lt (by omega)
      simpa only [hn] using hh
    have clock1 : clock (b+36)=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have moving1 : advance (b+36)=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have left0 : leftLow (b+36) (cut (b+36))=0 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have low0 : lowCarry (b+36) (Q 36) 7=0 := by
      unfold lowCarry
      rw [p36seven,left0,hf2,hg9]
      change (9+(2+(a 36 4+(a 36 3+(a 36 2+(a 36 1+1)/10)/10)/10)/10)/10)/10=0
      have ha := val 36 (by decide) 1 (by decide)
      have hb' := val 36 (by decide) 2 (by decide)
      have hd := val 36 (by decide) 3 (by decide)
      have he' := val 36 (by decide) 4 (by decide)
      have l1 : (a 36 1+1)/10≤1 := by omega
      have l2 : (a 36 2+(a 36 1+1)/10)/10≤1 := by omega
      have l3 : (a 36 3+(a 36 2+(a 36 1+1)/10)/10)/10≤1 := by omega
      have l4 : (a 36 4+(a 36 3+(a 36 2+(a 36 1+1)/10)/10)/10)/10≤1 := by omega
      have l5 : (2+(a 36 4+(a 36 3+(a 36 2+(a 36 1+1)/10)/10)/10)/10)/10=0 := by omega
      rw [l5] <;> decide
    exact MovingNineTail.moving_nine_tail_dual_impossible width (b+36) (b+37)
      (Q 36) (Q 37) 7 full_edge clock1 moving1 (by decide) hw7
      hg9 low0 h367 h37carry
  have e37six := edge 37 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 37 ((Q 37).take 6) ((Q 38).take 6) (c 37 6)=true at e37six
  rw [p37six,p38six] at e37six
  unfold PriorProfile
  change
    (v=12 ∧ (Q 38).take 6=[6,3,9,15,7,5] ∧
      (Q 37).take 6=[12,11,4,7,13,12] ∧ c 37 6=0) ∨
    (v=12 ∧ (Q 38).take 6=[6,3,9,15,7,14] ∧
      (Q 37).take 6=[12,11,4,7,13,16] ∧ c 37 6=1) ∨
    (v=12 ∧ (Q 38).take 6=[6,3,9,15,16,14] ∧
      (Q 37).take 6=[12,11,9,7,8,7] ∧ c 37 6=0) ∨
    (v=17 ∧ (Q 38).take 6=[6,3,9,15,7,9] ∧ c 38 6=1 ∧
      (Q 37).take 6=[12,11,4,7,13,14] ∧ c 37 6=0) ∨
    (v=17 ∧ (Q 38).take 6=[6,3,9,15,7,9] ∧ c 38 6=1 ∧
      (Q 37).take 6=[12,11,9,7,3,9] ∧ c 37 6=1)
  rcases hcases37 with ⟨hb4,hs7,hy13⟩ | ⟨hb4,_,hy18⟩ |
      ⟨hb9,hs7,hy3⟩ | ⟨hb9,hs16,hy8⟩
  · have ee := e37six
    rw [hb4,hy13,hs7] at ee
    have pair := phase37_thirteen_sixth (a 37 5) (c 37 6) (a 38 5)
      (val 37 (by decide) 5 (by decide))
      (inlet 37 (by decide) 6 (by decide) (by decide)) h38u ee
    rcases pair with ⟨hu5,hz12,hc0⟩ | ⟨hu14,hz16,hc1⟩ | ⟨hu9,hz14,hc0⟩
    · have hv12 : v=12 := by
        rcases h38cases with ⟨hh,_⟩ | ⟨_,_,hh,_⟩ <;> omega
      refine Or.inl ⟨hv12,?_,?_,hc0⟩
      · simpa only [hs7,hu5] using p38six
      · simpa only [hb4,hy13,hz12] using p37six
    · have hv12 : v=12 := by
        rcases h38cases with ⟨hh,_⟩ | ⟨_,_,hh,_⟩ <;> omega
      refine Or.inr (Or.inl ⟨hv12,?_,?_,hc1⟩)
      · simpa only [hs7,hu14] using p38six
      · simpa only [hb4,hy13,hz16] using p37six
    · have C : v=17 ∧ c 38 6=1 := by
        rcases h38cases with ⟨_,hh⟩ | ⟨hv17,_,_,hh⟩
        · omega
        · exact ⟨hv17,hh⟩
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨C.1,?_,C.2,?_,hc0⟩)))
      · simpa only [hs7,hu9] using p38six
      · simpa only [hb4,hy13,hz14] using p37six
  · have upper := bound4 hb4
    omega
  · have ee := e37six
    rw [hb9,hy3,hs7] at ee
    have pair := phase37_three_sixth (a 37 5) (c 37 6) (a 38 5)
      (val 37 (by decide) 5 (by decide))
      (inlet 37 (by decide) 6 (by decide) (by decide)) h38u ee
    rcases pair with ⟨_,hz12,hc1⟩ | ⟨_,hz17,_⟩ |
        ⟨hu9,hz9,hc1⟩ | ⟨_,hz14,_⟩
    · exact False.elim (cut12 hb9 hy3 hz12 hc1)
    · have upper := (bound3 hb9 hy3).1
      omega
    · have C : v=17 ∧ c 38 6=1 := by
        rcases h38cases with ⟨_,hh⟩ | ⟨hv17,_,_,hh⟩
        · omega
        · exact ⟨hv17,hh⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨C.1,?_,C.2,?_,hc1⟩)))
      · simpa only [hs7,hu9] using p38six
      · simpa only [hb9,hy3,hz9] using p37six
    · have upper := (bound3 hb9 hy3).1
      omega
  · have B : v=12 ∧ (a 38 5=5 ∨ a 38 5=14) := by
      rcases h38cases with hh | ⟨_,hs7,_,_⟩
      · exact hh
      · omega
    have ee := e37six
    rw [hb9,hy8,hs16] at ee
    have pair := phase37_eight_sixth (a 37 5) (c 37 6) (a 38 5)
      (val 37 (by decide) 5 (by decide))
      (inlet 37 (by decide) 6 (by decide) (by decide)) B.2 ee
    rcases pair with ⟨_,hz2,_⟩ | ⟨hu14,hz7,hc0⟩
    · have lower := lower8 hb9 hy8
      omega
    · refine Or.inr (Or.inr (Or.inl ⟨B.1,?_,?_,hc0⟩))
      · simpa only [hs16,hu14] using p38six
      · simpa only [hb9,hy8,hz7] using p37six

/-- The original ten-seven43 family supplies the two39 inputs above through
its already source-reviewed two-profile theorem. No earlier inlet is assumed. -/
theorem caps_phase43_ten_seven_prior_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,10,7,3,10]) :
    ∃ v, (v=12 ∨ v=17) ∧
      (rows.getD (b+39) []).take 6=[10,9,13,5,13,v] ∧
      PriorProfile rows b v := by
  have history := Terminal43TenSevenFirstCut.caps_phase43_ten_seven_two_profile
    width rows hc b hb h43
  rcases history with ⟨h40,h39,_⟩ | ⟨h40,h39,_⟩
  · have h40three : (rows.getD (b+40) []).take 3=[2,0,7] := by
      have hh := congrArg (fun P : List Nat => P.take 3) h40
      simpa only [List.take_take] using hh
    exact ⟨12,Or.inl rfl,h39,
      caps_phase39_five_thirteen_prior_profile width rows hc b hb
        12 (Or.inl rfl) h40three h39⟩
  · have h40three : (rows.getD (b+40) []).take 3=[2,0,7] := by
      have hh := congrArg (fun P : List Nat => P.take 3) h40
      simpa only [List.take_take] using hh
    exact ⟨17,Or.inr rfl,h39,
      caps_phase39_five_thirteen_prior_profile width rows hc b hb
        17 (Or.inr rfl) h40three h39⟩

#print axioms caps_phase39_five_thirteen_prior_profile
#print axioms caps_phase43_ten_seven_prior_profile
end W20ScalarT240.Terminal43TenSevenPriorProfile
