import P196.W20ScalarT240.Terminal43TenSevenCorrelated
import P196.W20ScalarT240.Terminal40ZeroSevenHistory
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Exclude the first of the three original ten-seven40/39 histories.
All36/37/38 observations use the same actual full rows and their own suffix
carries. Private list/edge projections are credited to TenSevenEarlier98a55.
The fourth38 inverse is credited to FirstC5Earlierd66b8.
SOURCE ONLY: compilation, official replay and endpoint audit remain pending. -/
namespace W20ScalarT240.Terminal43TenSevenFirstCut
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

private theorem phase38_one_eight_seven (s u c : Nat)
    (hs : s≤18) (hu : u≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,11,s,u] [10,9,13,1,8,7] c=true) :
    (s=6 ∨ s=15) ∧ (u=1 ∨ u=10) := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (s+1)%10+(11+(s+(u+c)/10)/10)%10=8 at e4
  change (u+(s+1)/10)%10+(s+(u+c)/10)%10=7 at e5
  have hk : (u+c)/10≤1 := by omega
  have hknonnegative : 0≤(u+c)/10 := Nat.zero_le _
  have hj : (s+(u+c)/10)/10≤1 := by omega
  have hschoices : s=6 ∨ s=15 := by
    have bits : (s+(u+c)/10)/10=0 ∨ (s+(u+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at e4
      change (s+1)%10+1=8 at e4
      exact Or.inl (by omega)
    · rw [bit] at e4
      change (s+1)%10+2=8 at e4
      exact Or.inr (by omega)
  refine ⟨hschoices,?_⟩
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases hschoices with hs6 | hs15
  · rw [hs6] at e5
    change u%10+(6+(u+c)/10)%10=7 at e5
    rcases bits with bit | bit <;> simp [bit] at e5 <;> omega
  · rw [hs15] at e5
    change (u+1)%10+(15+(u+c)/10)%10=7 at e5
    rcases bits with bit | bit <;> simp [bit] at e5 <;> omega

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

private theorem phase37_fourth (b x c : Nat)
    (hb : b=4 ∨ b=9) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 37 [12,11,b,x] [6,3,9,11] c=true) :
    x=5 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (b+1)%10+(b+(x+c)/10)%10=9 at e2
  change (x+(b+1)/10)%10+(x+c)%10=11 at e3
  have hk : (x+c)/10≤1 := by omega
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hb with hb4 | hb9
  · rw [hb4] at e2 e3
    have hz : (x+c)/10=0 := by
      rcases bits with bit | bit
      · exact bit
      · simp [bit] at e2
    change x%10+(x+c)%10=11 at e3
    have small : x+c<10 := by omega
    rw [Nat.mod_eq_of_lt (show x<10 by omega),Nat.mod_eq_of_lt small] at e3
    omega
  · rw [hb9] at e2 e3
    have hz : (x+c)/10=0 := by
      rcases bits with bit | bit
      · exact bit
      · simp [bit] at e2
    change (x+1)%10+(x+c)%10=11 at e3
    have small : x+c<10 := by omega
    rw [Nat.mod_eq_of_lt small] at e3
    omega

private theorem phase37_fifth_cases (b y c s : Nat)
    (hb : b=4 ∨ b=9) (hy : y≤18) (hc : c≤1) (hs : s=6 ∨ s=15)
    (he : partialEdgeB 37 [12,11,b,5,y] [6,3,9,11,s] c=true) :
    (b=4 ∧ s=6 ∧ y=13) ∨ (b=4 ∧ s=15 ∧ y=17) ∨
    (b=9 ∧ s=6 ∧ y=3) ∨ (b=9 ∧ s=15 ∧ y=7) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (5+(b+1)/10)%10+(5+(y+c)/10)%10=11 at e3
  change (y+(5+(b+1)/10)/10)%10+(y+c)%10=s at e4
  have hbsmall : b≤9 := by omega
  have hbcarry : (b+1)/10≤1 := by omega
  have hlow : (5+(b+1)/10)/10=0 := by omega
  rw [hlow] at e4
  change y%10+(y+c)%10=s at e4
  have hj : (y+c)/10≤1 := by omega
  have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have cbits : c=0 ∨ c=1 := by omega
  rcases hb with hb4 | hb9
  · rw [hb4] at e3
    have ho : (y+c)/10=1 := by
      rcases bits with bit | bit
      · simp [bit] at e3
      · exact bit
    rcases hs with hs6 | hs15
    · refine Or.inl ⟨hb4,hs6,?_⟩
      rcases cbits with rfl | rfl <;> rw [hs6] at e4 <;> omega
    · refine Or.inr (Or.inl ⟨hb4,hs15,?_⟩)
      rcases cbits with rfl | rfl <;> rw [hs15] at e4 <;> omega
  · rw [hb9] at e3
    have hz : (y+c)/10=0 := by
      rcases bits with bit | bit
      · exact bit
      · simp [bit] at e3
    rcases hs with hs6 | hs15
    · refine Or.inr (Or.inr (Or.inl ⟨hb9,hs6,?_⟩))
      rcases cbits with rfl | rfl <;> rw [hs6] at e4 <;> omega
    · refine Or.inr (Or.inr (Or.inr ⟨hb9,hs15,?_⟩))
      rcases cbits with rfl | rfl <;> rw [hs15] at e4 <;> omega

private theorem phase37_thirteen_sixth_upper (z c u : Nat)
    (hz : z≤18) (hc : c≤1) (hu : u=1 ∨ u=10)
    (he : partialEdgeB 37 [12,11,4,5,13,z] [6,3,9,11,6,u] c=true) :
    z≤4 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 3+(13+(z+c)/10)%10=6 at e4
  change (z+1)%10+(z+c)%10=u at e5
  have hk : (z+c)/10≤1 := by omega
  have hzbit : (z+c)/10=0 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e4
  have small : z+c<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e5
  rcases hu with hu1 | hu10 <;> omega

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

private theorem phase36_four_fifth_choices (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d=1 ∨ d=10)
    (heval : e≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,b,d,e] [12,11,4,5] c=true) :
    e=4 ∨ e=13 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (e+(d+(b+(a+1)/10)/10)/10)%10+(d+(e+c)/10)%10=5 at h
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have hk : (e+c)/10≤1 := by omega
  have bits : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  rcases hd with hd1 | hd10
  · rw [hd1] at h
    have hlo : (1+(b+(a+1)/10)/10)/10=0 := by omega
    rw [hlo] at h
    rcases bits with bit | bit <;> simp [bit] at h <;> omega
  · rw [hd10] at h
    have hlo : (10+(b+(a+1)/10)/10)/10=1 := by omega
    rw [hlo] at h
    rcases bits with bit | bit <;> simp [bit] at h <;> omega

private theorem phase36_nine_fifth_choices (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d=6 ∨ d=15)
    (heval : e≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,b,d,e] [12,11,9,5] c=true) :
    d=15 ∧ e=9 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (e+(d+(b+(a+1)/10)/10)/10)%10+(d+(e+c)/10)%10=5 at h
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have hk : (e+c)/10≤1 := by omega
  have bits : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  rcases hd with hd6 | hd15
  · rw [hd6] at h
    have hlo : (6+(b+(a+1)/10)/10)/10=0 := by omega
    rw [hlo] at h
    rw [Nat.mod_eq_of_lt (show 6+(e+c)/10<10 by omega)] at h
    omega
  · refine ⟨hd15,?_⟩
    rw [hd15] at h
    have hlo : (15+(b+(a+1)/10)/10)/10=1 := by omega
    rw [hlo] at h
    rcases bits with bit | bit <;> simp [bit] at h <;> omega

private theorem phase36_nine_fifth_lower (a b f c y : Nat)
    (ha : a≤18) (hb : b≤18) (hf : f≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,b,15,9,f] [12,11,9,5,y] c=true) :
    9≤y := by
  have out := moving_output 36 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (9+(15+(b+(a+1)/10)/10)/10)%10+
    (15+(9+(f+c)/10)/10)%10=5 at e3
  change (f+(9+(15+(b+(a+1)/10)/10)/10)/10)%10+
    (9+(f+c)/10)%10=y at e4
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have hl3 : (15+(b+(a+1)/10)/10)/10=1 := by omega
  rw [hl3] at e3 e4
  change (15+(9+(f+c)/10)/10)%10=5 at e3
  change (f+1)%10+(9+(f+c)/10)%10=y at e4
  have hk : (f+c)/10≤1 := by omega
  have hz : (f+c)/10=0 := by
    have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e3
  rw [hz] at e4
  change (f+1)%10+9=y at e4
  omega

private theorem phase36_four_fifth_upper (a b d e f c y : Nat)
    (hf : f≤18) (hc : c≤1) (hevals : e=4 ∨ e=13)
    (he : partialEdgeB 36 [13,a,b,d,e,f] [12,11,4,5,y] c=true) :
    y≤14 := by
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

private theorem phase36_four_thirteen_sixth_lower (a b d e f g c z : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hf : f≤18) (hg : g≤18)
    (hc : c≤1) (hevals : e=4 ∨ e=13)
    (he : partialEdgeB 36 [13,a,b,d,e,f,g] [12,11,4,5,13,z] c=true) :
    8≤z := by
  have out := moving_output 36 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (f+(e+(d+(b+(a+1)/10)/10)/10)/10)%10+
    (e+(f+(g+c)/10)/10)%10=13 at e4
  change (g+(f+(e+(d+(b+(a+1)/10)/10)/10)/10)/10)%10+
    (f+(g+c)/10)%10=z at e5
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have hl3 : (d+(b+(a+1)/10)/10)/10≤1 := by omega
  have hk : (g+c)/10≤1 := by omega
  have hknonnegative : 0≤(g+c)/10 := Nat.zero_le _
  have hj : (f+(g+c)/10)/10≤1 := by omega
  have kbits : (g+c)/10=0 ∨ (g+c)/10=1 := by omega
  have jbits : (f+(g+c)/10)/10=0 ∨ (f+(g+c)/10)/10=1 := by omega
  have choices : (f=9 ∧ (g+c)/10=0) ∨ f=18 := by
    rcases hevals with he4 | he13
    · rw [he4] at e4
      have hlo : (4+(d+(b+(a+1)/10)/10)/10)/10=0 := by omega
      rw [hlo] at e4
      change f%10+(4+(f+(g+c)/10)/10)%10=13 at e4
      rcases jbits with bit | bit
      · rw [bit] at e4
        change f%10+4=13 at e4
        have small : f<10 := by omega
        rw [Nat.mod_eq_of_lt small] at e4
        exact Or.inl ⟨by omega,by omega⟩
      · rw [bit] at e4
        change f%10+5=13 at e4
        exact Or.inr (by omega)
    · rw [he13] at e4
      have hlo : (13+(d+(b+(a+1)/10)/10)/10)/10=1 := by omega
      rw [hlo] at e4
      change (f+1)%10+(13+(f+(g+c)/10)/10)%10=13 at e4
      rcases jbits with bit | bit
      · rw [bit] at e4
        change (f+1)%10+3=13 at e4
        have hh : (f+1)%10<10 := Nat.mod_lt _ (by decide)
        omega
      · rw [bit] at e4
        change (f+1)%10+4=13 at e4
        exact Or.inr (by omega)
  rcases choices with ⟨hf9,hk0⟩ | hf18
  · rw [hf9,hk0] at e5
    have hlo : 0≤(g+(9+(e+(d+(b+(a+1)/10)/10)/10)/10)/10)%10 := Nat.zero_le _
    omega
  · rw [hf18] at e5
    rcases kbits with bit | bit <;> simp [bit] at e5 <;> omega

/-- The same actual40 header and actual39 one-eight-seven prefix already
conflict with their original36/37/38 predecessors. -/
theorem caps_phase39_one_eight_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h40 : (rows.getD (b+40) []).take 3=[2,0,7]) :
    (rows.getD (b+39) []).take 6≠[10,9,13,1,8,7] := by
  intro h39
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 39).take 6=[10,9,13,1,8,7] at h39
  have hw6 := caps_width_six width rows hc
  have hw7 : 7≤width := by
    by_contra hh
    have hw : width=6 := by omega
    have tail := caps_scalar_tail width rows hc (b+39) (by omega)
    rw [hw] at tail
    change a 39 5=scalar (b+39) at tail
    have observed := congrArg (fun P : List Nat => P.getD 5 0) h39
    have hseven : a 39 5=7 := by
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
  have p39four : (Q 39).take 4=[10,9,13,1] := by
    have hh := congrArg (fun P : List Nat => P.take 4) h39
    simpa only [List.take_take] using hh
  have e38four := edge 38 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 38 ((Q 38).take 4) ((Q 39).take 4) (c 38 4)=true at e38four
  rw [p38four,p39four] at e38four
  have hr := phase38_fourth (a 38 3) (c 38 4) 1
    (val 38 (by decide) 3 (by decide))
    (inlet 38 (by decide) 4 (by decide) (by decide)) (by omega) e38four
  have h38four : a 38 3=11 := by omega
  rw [h38four] at p38four
  have p38five : (Q 38).take 5=[6,3,9,11,a 38 4] := by
    rw [take_succ_getD (Q 38) 4 (by have := hlen 38 (by decide); omega),p38four] <;> rfl
  have p38six : (Q 38).take 6=[6,3,9,11,a 38 4,a 38 5] := by
    rw [take_succ_getD (Q 38) 5 (by have := hlen 38 (by decide); omega),p38five] <;> rfl
  have e38six := edge 38 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 38 ((Q 38).take 6) ((Q 39).take 6) (c 38 6)=true at e38six
  rw [p38six,h39] at e38six
  obtain ⟨h38s,h38u⟩ := phase38_one_eight_seven (a 38 4) (a 38 5) (c 38 6)
    (val 38 (by decide) 4 (by decide)) (val 38 (by decide) 5 (by decide))
    (inlet 38 (by decide) 6 (by decide) (by decide)) e38six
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
  have h373 := phase37_fourth (a 37 2) (a 37 3) (c 37 4) h372
    (val 37 (by decide) 3 (by decide))
    (inlet 37 (by decide) 4 (by decide) (by decide)) e37four
  rw [h373] at p37four
  have p37five : (Q 37).take 5=[12,11,a 37 2,5,a 37 4] := by
    simpa only [h37,h371,h373] using p5 37 (by decide)
  have p37six : (Q 37).take 6=[12,11,a 37 2,5,a 37 4,a 37 5] := by
    simpa only [h37,h371,h373] using p6 37 (by decide)
  have e37five := edge 37 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 37 ((Q 37).take 5) ((Q 38).take 5) (c 37 5)=true at e37five
  rw [p37five,p38five] at e37five
  have hcases37 := phase37_fifth_cases (a 37 2) (a 37 4) (c 37 5) (a 38 4)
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
  have lower9 (h9 : a 37 2=9) : 9≤a 37 4 := by
    have ee5 := e36five
    rw [h9] at ee5
    obtain ⟨hd15,he9⟩ := phase36_nine_fifth_choices
      (a 36 1) (a 36 2) (a 36 3) (a 36 4) (c 36 5)
      (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
      (h363.2 h9) (val 36 (by decide) 4 (by decide))
      (inlet 36 (by decide) 5 (by decide) (by decide)) ee5
    have ee6 := e36six
    rw [h9,hd15,he9] at ee6
    exact phase36_nine_fifth_lower (a 36 1) (a 36 2) (a 36 5) (c 36 6) (a 37 4)
      (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
      (val 36 (by decide) 5 (by decide))
      (inlet 36 (by decide) 6 (by decide) (by decide)) ee6
  have bound4 (h4 : a 37 2=4) :
      (a 36 4=4 ∨ a 36 4=13) ∧ a 37 4≤14 := by
    have ee5 := e36five
    rw [h4] at ee5
    have hevals := phase36_four_fifth_choices
      (a 36 1) (a 36 2) (a 36 3) (a 36 4) (c 36 5)
      (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
      (h363.1 h4) (val 36 (by decide) 4 (by decide))
      (inlet 36 (by decide) 5 (by decide) (by decide)) ee5
    have ee6 := e36six
    rw [h4] at ee6
    exact ⟨hevals,phase36_four_fifth_upper
      (a 36 1) (a 36 2) (a 36 3) (a 36 4) (a 36 5) (c 36 6) (a 37 4)
      (val 36 (by decide) 5 (by decide))
      (inlet 36 (by decide) 6 (by decide) (by decide)) hevals ee6⟩
  have lower13 (h4 : a 37 2=4) (h13 : a 37 4=13) : 8≤a 37 5 := by
    have e36seven := edge 36 (by decide) 7 (by decide) (by decide)
    change partialEdgeB 36 ((Q 36).take 7) ((Q 37).take 6) (c 36 7)=true at e36seven
    rw [p36seven,p37six,h4,h13] at e36seven
    exact phase36_four_thirteen_sixth_lower
      (a 36 1) (a 36 2) (a 36 3) (a 36 4) (a 36 5) (a 36 6) (c 36 7) (a 37 5)
      (val 36 (by decide) 1 (by decide)) (val 36 (by decide) 2 (by decide))
      (val 36 (by decide) 3 (by decide)) (val 36 (by decide) 5 (by decide))
      (val 36 (by decide) 6 (by decide))
      (inlet 36 (by decide) 7 (by decide) (by decide)) (bound4 h4).1 e36seven
  rcases hcases37 with ⟨hb4,hs6,hy13⟩ | ⟨hb4,_,hy17⟩ |
      ⟨hb9,_,hy3⟩ | ⟨hb9,_,hy7⟩
  · have e37six := edge 37 (by decide) 6 (by decide) (by decide)
    change partialEdgeB 37 ((Q 37).take 6) ((Q 38).take 6) (c 37 6)=true at e37six
    rw [p37six,p38six,hb4,hy13,hs6] at e37six
    have upper := phase37_thirteen_sixth_upper (a 37 5) (c 37 6) (a 38 5)
      (val 37 (by decide) 5 (by decide))
      (inlet 37 (by decide) 6 (by decide) (by decide)) h38u e37six
    have lower := lower13 hb4 hy13
    omega
  · have upper := (bound4 hb4).2
    omega
  · have lower := lower9 hb9
    omega
  · have lower := lower9 hb9
    omega

/-- The live ten-seven history now retains only the two coupled12/7 branches.
The earlier first alternative is removed by the same original36/37/38 rows. -/
theorem caps_phase43_ten_seven_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,10,7,3,10]) :
    ((rows.getD (b+40) []).take 6=[2,0,7,12,7,6] ∧
      (rows.getD (b+39) []).take 6=[10,9,13,5,13,12] ∧
      highCarry (b+39) (rows.getD (b+39) []) 6=1) ∨
    ((rows.getD (b+40) []).take 6=[2,0,7,12,7,15] ∧
      (rows.getD (b+39) []).take 6=[10,9,13,5,13,17] ∧
      highCarry (b+39) (rows.getD (b+39) []) 6=0) := by
  have history := Terminal43TenSevenCorrelated.caps_phase43_ten_seven_earlier_six_profile
    width rows hc b hb h43
  rcases history with ⟨h40,h39,_⟩ | hB | hC
  · exfalso
    have h40three : (rows.getD (b+40) []).take 3=[2,0,7] := by
      have hh := congrArg (fun P : List Nat => P.take 3) h40
      simpa only [List.take_take] using hh
    exact caps_phase39_one_eight_seven_excluded width rows hc b hb h40three h39
  · exact Or.inl hB
  · exact Or.inr hC

#print axioms caps_phase39_one_eight_seven_excluded
#print axioms caps_phase43_ten_seven_two_profile
end W20ScalarT240.Terminal43TenSevenFirstCut
