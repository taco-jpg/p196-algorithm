import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Terminal34TwelveThirdBound

/-! The residual original36 prefix[13,8,12,14,10] has one necessary
SAME33/34/35 backward history. Every suffix inlet is the actual carry
of its original row and depth. The two excluded wrap branches use the
accepted moving dual-nine endpoint on actual32/33 at source depth6.
Eight structural helpers are exact credited82d074 copies, caps_edge_at
is copied from3baab936, and three short inverses fromd0bcc9ab.
Terminal34TwelveThirdBound is source-reviewed but canonical-pending.
SOURCE ONLY: compilation, official replay and endpoint audit pending. -/
namespace W20ScalarT240.Terminal36EightTwelveFourteenTenEarlier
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

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

private theorem phase35_eight_twelve_inverse (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,a,z] [13,8,12] c=true) :
    a=4 ∧ z=6 ∧ c=0 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(6+(a+(z+c)/10)/10)%10=13 at e0
  change a%10+(a+(z+c)/10)%10=8 at e1
  change (z+a/10)%10+(z+c)%10=12 at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  have asmall : a<10 := by omega
  rw [Nat.mod_eq_of_lt asmall,Nat.mod_eq_of_lt small] at e1
  have pair : a=4 ∧ (z+c)/10=0 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact ⟨by omega,bit⟩
    · omega
  rw [pair.1] at e2
  change z%10+(z+c)%10=12 at e2
  have zsmall : z+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt zsmall] at e2
  exact ⟨pair.1,by omega,by omega⟩

private theorem phase35_eight_twelve_fourteen_inverse (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,4,6,v] [13,8,12,14] c=true) :
    v=7 ∧ c=0 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 6+(6+(v+c)/10)%10=12 at e2
  change v%10+(v+c)%10=14 at e3
  have hk : (v+c)/10≤1 := by omega
  have carry : (v+c)/10=0 := by
    have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have small : v+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show v<10 by omega),Nat.mod_eq_of_lt small] at e3
  exact ⟨by omega,by omega⟩

private theorem phase34_four_six_seven_domains (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 34 [1,p,q,r] [6,4,6,7] c=true) :
    (p=3 ∨ p=12) ∧ (q=3 ∨ q=12) ∧ (r=4 ∨ r=13) := by
  have out := stationary_output 34 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change p%10+(1+(p+(q+(r+c)/10)/10)/10)%10=4 at e1
  change (q+p/10)%10+(p+(q+(r+c)/10)/10)%10=6 at e2
  change (r+(q+p/10)/10)%10+(q+(r+c)/10)%10=7 at e3
  have hk : (r+c)/10≤1 := by omega
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have hm : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have pchoices : p=3 ∨ p=12 := by
    have bits : (p+(q+(r+c)/10)/10)/10=0 ∨
      (p+(q+(r+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  have qchoices : q=3 ∨ q=12 := by
    have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
    rcases pchoices with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
  have hpdiv : p/10≤1 := by omega
  have rchoices : r=4 ∨ r=13 := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases qchoices with h3 | h12
    · have low : (q+p/10)/10=0 := by omega
      rw [low,h3] at e3
      rcases bits with bit | bit <;> simp [bit] at e3 <;> omega
    · have low : (q+p/10)/10=1 := by omega
      rw [low,h12] at e3
      rcases bits with bit | bit <;> simp [bit] at e3 <;> omega
  exact ⟨pchoices,qchoices,rchoices⟩

private theorem phase35_seven_ten_inverse (w c : Nat)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,4,6,7,w] [13,8,12,14,10] c=true) :
    w=5 ∧ c=0 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 7+(7+(w+c)/10)%10=14 at e3
  change w%10+(w+c)%10=10 at e4
  have hk : (w+c)/10≤1 := by omega
  have carry : (w+c)/10=0 := by
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e3
  have small : w+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show w<10 by omega),Nat.mod_eq_of_lt small] at e4
  exact ⟨by omega,by omega⟩

private theorem phase34_fifth_one_or_ten (p q r s c : Nat)
    (hp : p≤18) (hq : q≤18) (hs : s≤18) (hc : c≤1)
    (hr : r=4 ∨ r=13)
    (he : partialEdgeB 34 [1,p,q,r,s] [6,4,6,7,5] c=true) :
    s=1 ∨ s=10 := by
  have e4 := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 34 _ _ _ (by decide) he)
  change (s+(r+(q+p/10)/10)/10)%10+(r+(s+c)/10)%10=5 at e4
  have hpbit : p/10≤1 := by omega
  have hqbit : (q+p/10)/10≤1 := by omega
  have hk : (s+c)/10≤1 := by omega
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases hr with hr4 | hr13
  · have low : (r+(q+p/10)/10)/10=0 := by omega
    rw [low,hr4] at e4
    rcases bits with bit | bit <;> simp [bit] at e4 <;> omega
  · have low : (r+(q+p/10)/10)/10=1 := by omega
    rw [low,hr13] at e4
    rcases bits with bit | bit <;> simp [bit] at e4 <;> omega

private theorem phase33_first_three (a z c P Q : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (hP : P=3 ∨ P=12) (hQ : Q=3 ∨ Q=12)
    (hcorr : P=12 → Q=3)
    (he : partialEdgeB 33 [10,a,z] [1,P,Q] c=true) :
    (P=3 ∧ Q=3 ∧ a=1 ∧ z=1 ∧ c=1) ∨
    (P=3 ∧ Q=12 ∧ a=1 ∧ z=6 ∧ c=0) ∨
    (P=12 ∧ Q=3 ∧ a=5 ∧ z=11 ∧ c=1) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e0 := congrArg (fun X : List Nat => X.getD 0 0) out
  have e1 := congrArg (fun X : List Nat => X.getD 1 0) out
  have e2 := congrArg (fun X : List Nat => X.getD 2 0) out
  change 1+(10+(a+(z+c)/10)/10)%10=1 at e0
  change (a+1)%10+(a+(z+c)/10)%10=P at e1
  change (z+(a+1)/10)%10+(z+c)%10=Q at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e1
  have ane9 : a≠9 := by
    intro h9
    simp [h9] at e1
    omega
  have aplus : a+1<10 := by omega
  rw [Nat.mod_eq_of_lt aplus] at e1
  have pair : (P=3 ∧ a=1 ∧ (z+c)/10=0) ∨
      (P=12 ∧ a=5 ∧ (z+c)/10=1) := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases hP with h3 | h12 <;> rcases bits with bit | bit <;> omega
  rcases pair with ⟨hP3,ha1,hk0⟩ | ⟨hP12,ha5,hk1⟩
  · rw [ha1] at e2
    change z%10+(z+c)%10=Q at e2
    have zsmall : z+c<10 := by omega
    rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt zsmall] at e2
    rcases hQ with hQ3 | hQ12
    · exact Or.inl ⟨hP3,hQ3,ha1,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨hP3,hQ12,ha1,by omega,by omega⟩)
  · have hQ3 := hcorr hP12
    rw [ha5,hQ3] at e2
    change z%10+(z+c)%10=3 at e2
    have zlarge : 10≤z := by
      apply Classical.byContradiction
      intro hn
      have hz9 : z=9 := by omega
      have hc1 : c=1 := by omega
      simp [hz9,hc1] at e2
    have zm : z%10=z-10 := by omega
    have zcm : (z+c)%10=z+c-10 := by omega
    rw [zm,zcm] at e2
    exact Or.inr (Or.inr ⟨hP12,hQ3,ha5,by omega,by omega⟩)

private theorem phase33_one_one_fourth (v c R : Nat)
    (hv : v≤18) (hc : c≤1) (hR : R=4 ∨ R=13)
    (he : partialEdgeB 33 [10,1,1,v] [1,3,3,R] c=true) :
    v=12 ∨ v=16 := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e2 := congrArg (fun X : List Nat => X.getD 2 0) out
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  change 1+(1+(v+c)/10)%10=3 at e2
  change v%10+(v+c)%10=R at e3
  have hk : (v+c)/10≤1 := by omega
  have carry : (v+c)/10=1 := by
    have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  have large : 10≤v := by
    apply Classical.byContradiction
    intro hn
    have hv9 : v=9 := by omega
    have hc1 : c=1 := by omega
    simp [hv9,hc1] at e3
    omega
  have vm : v%10=v-10 := by omega
  have vcm : (v+c)%10=v+c-10 := by omega
  rw [vm,vcm] at e3
  omega

private theorem phase33_one_six_fourth (v c R : Nat)
    (hv : v≤18) (hc : c≤1) (hR : R=4 ∨ R=13)
    (he : partialEdgeB 33 [10,1,6,v] [1,3,12,R] c=true) :
    (R=4 ∧ v=2 ∧ c=0) ∨ (R=13 ∧ v=6 ∧ c=1) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e2 := congrArg (fun X : List Nat => X.getD 2 0) out
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  change 6+(6+(v+c)/10)%10=12 at e2
  change v%10+(v+c)%10=R at e3
  have hk : (v+c)/10≤1 := by omega
  have carry : (v+c)/10=0 := by
    have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have small : v+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show v<10 by omega),Nat.mod_eq_of_lt small] at e3
  omega

private theorem phase33_five_eleven_fourth (v c R : Nat)
    (hv : v≤18) (hc : c≤1) (hR : R=4 ∨ R=13)
    (he : partialEdgeB 33 [10,5,11,v] [1,12,3,R] c=true) :
    (R=4 ∧ v=11 ∧ c=1) ∨ (R=13 ∧ v=16 ∧ c=0) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e2 := congrArg (fun X : List Nat => X.getD 2 0) out
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  change 1+(11+(v+c)/10)%10=3 at e2
  change (v+1)%10+(v+c)%10=R at e3
  have hk : (v+c)/10≤1 := by omega
  have carry : (v+c)/10=1 := by
    have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  have large : 10≤v := by
    apply Classical.byContradiction
    intro hn
    have hv9 : v=9 := by omega
    have hc1 : c=1 := by omega
    simp [hv9,hc1] at e3
    omega
  have vm : (v+1)%10=v-9 := by omega
  have vcm : (v+c)%10=v+c-10 := by omega
  rw [vm,vcm] at e3
  omega

private theorem phase33_one_six_six_fifth (w c S : Nat)
    (hw : w≤18) (hc : c≤1) (hS : S=1 ∨ S=10)
    (he : partialEdgeB 33 [10,1,6,6,w] [1,3,12,13,S] c=true) :
    (S=1 ∧ w=10 ∧ c=1) ∨ (S=10 ∧ w=15 ∧ c=0) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  have e4 := congrArg (fun X : List Nat => X.getD 4 0) out
  change 6+(6+(w+c)/10)%10=13 at e3
  change w%10+(w+c)%10=S at e4
  have hk : (w+c)/10≤1 := by omega
  have carry : (w+c)/10=1 := by
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e3
    · exact bit
  have large : 10≤w := by
    apply Classical.byContradiction
    intro hn
    have hw9 : w=9 := by omega
    have hc1 : c=1 := by omega
    simp [hw9,hc1] at e4
    omega
  have wm : w%10=w-10 := by omega
  have wcm : (w+c)%10=w+c-10 := by omega
  rw [wm,wcm] at e4
  omega

private theorem phase33_five_eleven_sixteen_fifth (w c S : Nat)
    (hw : w≤18) (hc : c≤1) (hS : S=1 ∨ S=10)
    (he : partialEdgeB 33 [10,5,11,16,w] [1,12,3,13,S] c=true) :
    w=0 ∨ w=4 := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  have e4 := congrArg (fun X : List Nat => X.getD 4 0) out
  change 7+(16+(w+c)/10)%10=13 at e3
  change (w+1)%10+(w+c)%10=S at e4
  have hk : (w+c)/10≤1 := by omega
  have carry : (w+c)/10=0 := by
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e3
  have small : w+c<10 := by omega
  have wne9 : w≠9 := by
    intro hw9
    have hc0 : c=0 := by omega
    simp [hw9,hc0] at e4
    omega
  have plus : w+1<10 := by omega
  rw [Nat.mod_eq_of_lt plus,Nat.mod_eq_of_lt small] at e4
  omega

private theorem phase33_five_eleven_eleven_fifth (w c S : Nat)
    (hw : w≤18) (hc : c≤1) (hS : S=1 ∨ S=10)
    (he : partialEdgeB 33 [10,5,11,11,w] [1,12,3,4,S] c=true) :
    (S=1 ∧ w=10 ∧ c=0) ∨ (S=10 ∧ w=14 ∧ c=1) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  have e4 := congrArg (fun X : List Nat => X.getD 4 0) out
  change 2+(11+(w+c)/10)%10=4 at e3
  change (w+1)%10+(w+c)%10=S at e4
  have hk : (w+c)/10≤1 := by omega
  have carry : (w+c)/10=1 := by
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e3
    · exact bit
  have large : 10≤w := by
    apply Classical.byContradiction
    intro hn
    have hw9 : w=9 := by omega
    have hc1 : c=1 := by omega
    simp [hw9,hc1] at e4
    omega
  have wm : (w+1)%10=w-9 := by omega
  have wcm : (w+c)%10=w+c-10 := by omega
  rw [wm,wcm] at e4
  omega

private theorem phase32_six_coordinates (p q r s g c A Z V W : Nat)
    (he : partialEdgeB 32 [18,p,q,r,s,g] [10,A,Z,V,W] c=true) :
    (p+1)%10+(18+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)/10)%10=10 ∧
    (q+(p+1)/10)%10+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)%10=A ∧
    (r+(q+(p+1)/10)/10)%10+(q+(r+(s+(g+c)/10)/10)/10)%10=Z ∧
    (s+(r+(q+(p+1)/10)/10)/10)%10+(r+(s+(g+c)/10)/10)%10=V ∧
    (g+(s+(r+(q+(p+1)/10)/10)/10)/10)%10+(s+(g+c)/10)%10=W := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e0 := congrArg (fun X : List Nat => X.getD 0 0) out
  have e1 := congrArg (fun X : List Nat => X.getD 1 0) out
  have e2 := congrArg (fun X : List Nat => X.getD 2 0) out
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  have e4 := congrArg (fun X : List Nat => X.getD 4 0) out
  change (p+1)%10+(18+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)/10)%10=10 at e0
  change (q+(p+1)/10)%10+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)%10=A at e1
  change (r+(q+(p+1)/10)/10)%10+(q+(r+(s+(g+c)/10)/10)/10)%10=Z at e2
  change (s+(r+(q+(p+1)/10)/10)/10)%10+(r+(s+(g+c)/10)/10)%10=V at e3
  change (g+(s+(r+(q+(p+1)/10)/10)/10)/10)%10+(s+(g+c)/10)%10=W at e4
  exact ⟨e0,e1,e2,e3,e4⟩

private theorem phase32_head_ten (p q k : Nat)
    (hp : p≤18) (hq : q≤18) (hk : k≤1)
    (e0 : (p+1)%10+(18+(p+(q+k)/10)/10)%10=10) :
    p=1 ∨ p=10 := by
  have hj : (q+k)/10≤1 := by omega
  have hm : (p+(q+k)/10)/10≤1 := by omega
  have bits : (p+(q+k)/10)/10=0 ∨ (p+(q+k)/10)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e0 <;> omega

private theorem phase32_one_first_three (p q r c T : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hT : T=1 ∨ T=6)
    (e0 : (p+1)%10+(18+(p+(q+(r+c)/10)/10)/10)%10=10)
    (e1 : (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=1)
    (e2 : (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=T) :
    (p=1 ∨ p=10) ∧ (q=0 ∨ (p=10 ∧ q=9)) ∧
    ((T=1 ∧ (r=1 ∨ r=10)) ∨ (T=6 ∧ (r=6 ∨ r=15))) := by
  have hk : (r+c)/10≤1 := by omega
  have pchoices := phase32_head_ten p q ((r+c)/10) hp hq hk e0
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have qchoices : q=0 ∨ (p=10 ∧ q=9) := by
    have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
    rcases pchoices with hp1 | hp10
    · rw [hp1] at e1
      rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
    · rw [hp10] at e1
      rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  have rchoices : (T=1 ∧ (r=1 ∨ r=10)) ∨ (T=6 ∧ (r=6 ∨ r=15)) := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases qchoices with hq0 | ⟨hp10,hq9⟩
    · have hpbit : (p+1)/10≤1 := by omega
      have low : (q+(p+1)/10)/10=0 := by omega
      rw [low,hq0] at e2
      rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
    · rw [hp10,hq9] at e2
      rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
  exact ⟨pchoices,qchoices,rchoices⟩

private theorem phase32_five_eleven_first_three (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (e0 : (p+1)%10+(18+(p+(q+(r+c)/10)/10)/10)%10=10)
    (e1 : (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=5)
    (e2 : (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=11) :
    (p=1 ∨ p=10) ∧ (q=4 ∨ q=13) ∧ (r=7 ∨ r=16) := by
  have hk : (r+c)/10≤1 := by omega
  have pchoices := phase32_head_ten p q ((r+c)/10) hp hq hk e0
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have qchoices : q=4 ∨ q=13 := by
    have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
    rcases pchoices with hp1 | hp10
    · rw [hp1] at e1
      rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
    · rw [hp10] at e1
      rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  have hpbit : (p+1)/10≤1 := by omega
  have rchoices : r=7 ∨ r=16 := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases qchoices with hq4 | hq13
    · have low : (q+(p+1)/10)/10=0 := by omega
      rw [low,hq4] at e2
      rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
    · have low : (q+(p+1)/10)/10=1 := by omega
      rw [low,hq13] at e2
      rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
  exact ⟨pchoices,qchoices,rchoices⟩

private theorem small_decimal_carry (x k : Nat)
    (hx : x≤18) (hk : k≤1) : (x+k)/10≤1 := by
  omega

private theorem bit_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  omega

private theorem sum_upper (x y t m n : Nat)
    (he : x+y=t) (hx : x≤m) (hy : y≤n) : t≤m+n := by
  omega

private theorem sum_lower (x y t n : Nat)
    (he : x+y=t) (hy : n≤y) : n≤t := by
  omega

private theorem decimal_tail_maximum (g c W : Nat)
    (hg : g≤18) (hc : c≤1)
    (he : g%10+(g+c)/10=W) :
    W≤10 ∧ (W=10 → g=9 ∧ c=1) := by
  have hk := small_decimal_carry g c hg hc
  have digit : g%10<10 := Nat.mod_lt _ (by decide)
  have bits := bit_cases ((g+c)/10) hk
  rcases bits with h0 | h1
  · rw [h0] at he
    constructor
    · omega
    · intro h10
      omega
  · rw [h1] at he
    constructor
    · omega
    · intro h10
      have hg9 : g=9 := by omega
      have carry : (9+c)/10=1 := by simpa only [hg9] using h1
      exact ⟨hg9,by omega⟩

private theorem one_third_fourth_scalar (r k x T V : Nat)
    (hk : k≤1) (hx : x<10)
    (hr : (T=1 ∧ (r=1 ∨ r=10)) ∨ (T=6 ∧ (r=6 ∨ r=15)))
    (he : x+(r+k)%10=V) :
    (T=1 → V≤11) ∧ (T=6 → 5≤V) := by
  have bits := bit_cases k hk
  constructor
  · intro h1
    have choices : r=1 ∨ r=10 := by omega
    have high : (r+k)%10≤2 := by
      rcases choices with rfl | rfl <;>
        rcases bits with rfl | rfl <;> decide
    exact sum_upper x ((r+k)%10) V 9 2 he (by omega) high
  · intro h6
    have choices : r=6 ∨ r=15 := by omega
    have high : 5≤(r+k)%10 := by
      rcases choices with rfl | rfl <;>
        rcases bits with rfl | rfl <;> decide
    exact sum_lower x ((r+k)%10) V 5 he high

private theorem six_tail_domains (r s k l : Nat)
    (hr : r=6 ∨ r=15) (hs : s≤18) (hk : k≤1) (hl : l≤1)
    (he : (s+(r+l)/10)%10+(r+(s+k)/10)%10=6) :
    s=0 ∨ (s=9 ∧ k=1 ∧ r=15) := by
  have carry := small_decimal_carry s k hs hk
  have bits := bit_cases ((s+k)/10) carry
  rcases hr with hr6 | hr15
  · have low : (r+l)/10=0 := by omega
    rw [low,hr6] at he
    rcases bits with bit | bit <;> simp [bit] at he <;> omega
  · have low : (r+l)/10=1 := by omega
    rw [low,hr15] at he
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem sixteen_tail_domains (r s k l : Nat)
    (hr : r=7 ∨ r=16) (hs : s≤18) (hk : k≤1) (hl : l≤1)
    (he : (s+(r+l)/10)%10+(r+(s+k)/10)%10=16) :
    (s=9 ∧ k=0) ∨ s=18 := by
  have carry := small_decimal_carry s k hs hk
  have bits := bit_cases ((s+k)/10) carry
  rcases hr with hr7 | hr16
  · have low : (r+l)/10=0 := by omega
    rw [low,hr7] at he
    rcases bits with bit | bit <;> simp [bit] at he <;> omega
  · have low : (r+l)/10=1 := by omega
    rw [low,hr16] at he
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem eleven_tail_domains (r s k l : Nat)
    (hr : r=7 ∨ r=16) (hs : s≤18) (hk : k≤1) (hl : l≤1)
    (he : (s+(r+l)/10)%10+(r+(s+k)/10)%10=11) :
    s=4 ∨ s=13 := by
  have carry := small_decimal_carry s k hs hk
  have bits := bit_cases ((s+k)/10) carry
  rcases hr with hr7 | hr16
  · have low : (r+l)/10=0 := by omega
    rw [low,hr7] at he
    rcases bits with bit | bit <;> simp [bit] at he <;> omega
  · have low : (r+l)/10=1 := by omega
    rw [low,hr16] at he
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem fifteen_carry_one (l : Nat) (hl : l≤1) :
    (15+l)/10=1 := by
  omega

private theorem decimal_tail_fourteen (g c : Nat)
    (hg : g≤18) (hc : c≤1)
    (he : g%10+(4+(g+c)/10)=14) : g=9 ∧ c=1 := by
  have shifted : g%10+(g+c)/10=10 := by omega
  exact (decimal_tail_maximum g c 10 hg hc shifted).2 rfl

private theorem phase32_one_third_fourth_bounds (p q r s g c T V W : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18)
    (hs : s≤18) (hg : g≤18) (hc : c≤1) (hT : T=1 ∨ T=6)
    (he : partialEdgeB 32 [18,p,q,r,s,g] [10,1,T,V,W] c=true) :
    (T=1 → V≤11) ∧ (T=6 → 5≤V) := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := phase32_six_coordinates p q r s g c 1 T V W he
  have hk := small_decimal_carry g c hg hc
  have hm := small_decimal_carry s ((g+c)/10) hs hk
  have domain := phase32_one_first_three p q r ((s+(g+c)/10)/10) T
    hp hq hr hm hT e0 e1 e2
  exact one_third_fourth_scalar r ((s+(g+c)/10)/10)
    ((s+(r+(q+(p+1)/10)/10)/10)%10) T V hm
    (Nat.mod_lt _ (by decide)) domain.2.2 e3

private theorem phase32_one_six_six_fifth (p q r s g c W : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18)
    (hs : s≤18) (hg : g≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r,s,g] [10,1,6,6,W] c=true) :
    W≤10 ∧ (W=10 → s=0 ∧ g=9 ∧ c=1) := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := phase32_six_coordinates p q r s g c 1 6 6 W he
  have hk := small_decimal_carry g c hg hc
  have hm := small_decimal_carry s ((g+c)/10) hs hk
  have domain := phase32_one_first_three p q r ((s+(g+c)/10)/10) 6
    hp hq hr hm (Or.inr rfl) e0 e1 e2
  have rchoices : r=6 ∨ r=15 := by
    rcases domain.2.2 with h | h
    · exact False.elim ((by decide : (6 : Nat)≠1) h.1)
    · exact h.2
  have hpbit := small_decimal_carry p 1 hp (by decide)
  have hqbit := small_decimal_carry q ((p+1)/10) hq hpbit
  have hrbit := small_decimal_carry r ((q+(p+1)/10)/10) hr hqbit
  have schoices := six_tail_domains r s ((g+c)/10)
    ((q+(p+1)/10)/10) rchoices hs hk hqbit e3
  rcases schoices with hs0 | ⟨hs9,hk1,hr15⟩
  · have reset : ((r+(q+(p+1)/10)/10)/10)/10=0 :=
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hrbit (by decide))
    rw [hs0] at e4
    simp only [Nat.zero_add,Nat.add_zero,reset] at e4
    have carrysmall : (g+c)/10<10 := Nat.lt_of_le_of_lt hk (by decide)
    rw [Nat.mod_eq_of_lt carrysmall] at e4
    have bound := decimal_tail_maximum g c W hg hc e4
    exact ⟨bound.1,fun h10 => ⟨hs0,(bound.2 h10).1,(bound.2 h10).2⟩⟩
  · have lowr := fifteen_carry_one ((q+(p+1)/10)/10) hqbit
    rw [hr15,lowr,hs9,hk1] at e4
    change (g+1)%10=W at e4
    have below : W<10 := by
      rw [← e4]
      exact Nat.mod_lt _ (by decide)
    constructor
    · exact Nat.le_of_lt below
    · intro h10
      exact False.elim ((Nat.ne_of_lt below) h10)

private theorem phase32_five_eleven_sixteen_fifth (p q r s g c W : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18)
    (hs : s≤18) (hg : g≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r,s,g] [10,5,11,16,W] c=true) :
    8≤W := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := phase32_six_coordinates p q r s g c 5 11 16 W he
  have hk := small_decimal_carry g c hg hc
  have hm := small_decimal_carry s ((g+c)/10) hs hk
  have domain := phase32_five_eleven_first_three p q r ((s+(g+c)/10)/10)
    hp hq hr hm e0 e1 e2
  have hpbit := small_decimal_carry p 1 hp (by decide)
  have hqbit := small_decimal_carry q ((p+1)/10) hq hpbit
  have schoices := sixteen_tail_domains r s ((g+c)/10)
    ((q+(p+1)/10)/10) domain.2.2 hs hk hqbit e3
  have high : 8≤(s+(g+c)/10)%10 := by
    rcases schoices with ⟨hs9,hk0⟩ | hs18
    · simp [hs9,hk0]
    · have bits := bit_cases ((g+c)/10) hk
      rcases bits with bit | bit <;> simp [hs18,bit]
  exact sum_lower ((g+(s+(r+(q+(p+1)/10)/10)/10)/10)%10)
    ((s+(g+c)/10)%10) W 8 e4 high

private theorem phase32_five_eleven_eleven_fourteen (p q r s g c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18)
    (hs : s≤18) (hg : g≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r,s,g] [10,5,11,11,14] c=true) :
    s=4 ∧ g=9 ∧ c=1 := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := phase32_six_coordinates p q r s g c 5 11 11 14 he
  have hk := small_decimal_carry g c hg hc
  have hm := small_decimal_carry s ((g+c)/10) hs hk
  have domain := phase32_five_eleven_first_three p q r ((s+(g+c)/10)/10)
    hp hq hr hm e0 e1 e2
  have hpbit := small_decimal_carry p 1 hp (by decide)
  have hqbit := small_decimal_carry q ((p+1)/10) hq hpbit
  have hrbit := small_decimal_carry r ((q+(p+1)/10)/10) hr hqbit
  have schoices := eleven_tail_domains r s ((g+c)/10)
    ((q+(p+1)/10)/10) domain.2.2 hs hk hqbit e3
  have hs4 : s=4 := by
    rcases schoices with hs4 | hs13
    · exact hs4
    · have high : (s+(g+c)/10)%10≤4 := by
        have bits := bit_cases ((g+c)/10) hk
        rcases bits with bit | bit <;> simp [hs13,bit]
      have low : (g+(s+(r+(q+(p+1)/10)/10)/10)/10)%10≤9 :=
        Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have impossible := sum_upper
        ((g+(s+(r+(q+(p+1)/10)/10)/10)/10)%10)
        ((s+(g+c)/10)%10) 14 9 4 e4 low high
      exact False.elim ((by decide : ¬ (14 : Nat)≤9+4) impossible)
  have reset : (4+(r+(q+(p+1)/10)/10)/10)/10=0 :=
    Nat.div_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrbit 4) (by decide))
  have highsmall : 4+(g+c)/10<10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hk 4) (by decide)
  rw [hs4,reset,Nat.mod_eq_of_lt highsmall] at e4
  simp only [Nat.add_zero] at e4
  have pair := decimal_tail_fourteen g c hg hc e4
  exact ⟨hs4,pair.1,pair.2⟩

private theorem low_six_nine_zero (p q r s : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤8) :
    (norm [18,p,q,r,s,9] 0).2=0 := by
  have h1 : (p+1)/10≤1 := by omega
  have h2 : (q+(p+1)/10)/10≤1 := by omega
  have h3 : (r+(q+(p+1)/10)/10)/10≤1 := by omega
  have reset : (s+(r+(q+(p+1)/10)/10)/10)/10=0 := by omega
  change (9+(s+(r+(q+(p+1)/10)/10)/10)/10)/10=0
  rw [reset] <;> rfl

/-- The residual original36 prefix fixes one SAME33/34/35 history.
All high carries in the conclusion belong to their displayed original rows. -/
theorem caps_phase36_eight_twelve_fourteen_ten_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 5=[13,8,12,14,10]) :
    (rows.getD (b+35) []).take 5=[6,4,6,7,5] ∧
    highCarry (b+35) (rows.getD (b+35) []) 5=0 ∧
    (rows.getD (b+34) []).take 5=[1,12,3,4,1] ∧
    (rows.getD (b+33) []).take 5=[10,5,11,11,10] ∧
    highCarry (b+33) (rows.getD (b+33) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 35).take 5=[6,4,6,7,5] ∧ c 35 5=0 ∧
    (Q 34).take 5=[1,12,3,4,1] ∧ (Q 33).take 5=[10,5,11,11,10] ∧ c 33 5=0
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤36) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 32≤s) (hs1 : s≤35) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have heads :
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 ∧
      (leftRow (b+34)).getD (cut (b+34)%20) 0=1 ∧
      (leftRow (b+35)).getD (cut (b+35)%20) 0=6 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have movingports : leftLow (b+32) (cut (b+32))=0 ∧
      clock (b+32)=1 ∧ advance (b+32)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head32 := (hhead 32 (by decide) (by decide)).trans heads.1
  have head33 := (hhead 33 (by decide) (by decide)).trans heads.2.1
  have head34 := (hhead 34 (by decide) (by decide)).trans heads.2.2.1
  have head35 := (hhead 35 (by decide) (by decide)).trans heads.2.2.2
  change (Q 36).take 5=[13,8,12,14,10] at h36
  have h36three : (Q 36).take 3=[13,8,12] := by
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 3) h36
  have h36four : (Q 36).take 4=[13,8,12,14] := by
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 4) h36
  have p35three : (Q 35).take 3=[6,a 35 1,a 35 2] := by
    have hh := three_prefix (Q 35) (by have := hlen 35 (by decide); omega)
    change (Q 35).take 3=[a 35 0,a 35 1,a 35 2] at hh
    simpa only [head35] using hh
  have e35three := caps_window_partial_edge width rows hc b hb
    35 (by decide) 3 (by decide) hw3
  change partialEdgeB 35 ((Q 35).take 3) ((Q 36).take 3)
    (c 35 3)=true at e35three
  rw [p35three,h36three] at e35three
  have g35three := partial_bounds 35 _ _ _ e35three
  obtain ⟨ha4,hz6,h35actual3⟩ := phase35_eight_twelve_inverse
    (a 35 1) (a 35 2) (c 35 3)
    (g35three.1 _ (by simp)) (g35three.1 _ (by simp))
    g35three.2 e35three
  have p35four : (Q 35).take 4=[6,4,6,a 35 3] := by
    have hh := four_prefix (Q 35) (by have := hlen 35 (by decide); omega)
    change (Q 35).take 4=[a 35 0,a 35 1,a 35 2,a 35 3] at hh
    simpa only [head35,ha4,hz6] using hh
  have e35four := caps_window_partial_edge width rows hc b hb
    35 (by decide) 4 (by decide) hw4
  change partialEdgeB 35 ((Q 35).take 4) ((Q 36).take 4)
    (c 35 4)=true at e35four
  rw [p35four,h36four] at e35four
  have g35four := partial_bounds 35 _ _ _ e35four
  obtain ⟨hv7,h35actual4⟩ := phase35_eight_twelve_fourteen_inverse
    (a 35 3) (c 35 4) (g35four.1 _ (by simp)) g35four.2 e35four
  have exact35four : (Q 35).take 4=[6,4,6,7] := by
    simpa only [hv7] using p35four
  have p35five : (Q 35).take 5=[6,4,6,7,a 35 4] := by
    rw [take_succ_getD (Q 35) 4 (by have := hlen 35 (by decide); omega),
      exact35four] <;> rfl
  have e35five := caps_window_partial_edge width rows hc b hb
    35 (by decide) 5 (by decide) hw5
  change partialEdgeB 35 ((Q 35).take 5) ((Q 36).take 5)
    (c 35 5)=true at e35five
  rw [p35five,h36] at e35five
  have g35five := partial_bounds 35 _ _ _ e35five
  obtain ⟨hf5,h35actual5⟩ := phase35_seven_ten_inverse
    (a 35 4) (c 35 5) (g35five.1 _ (by simp)) g35five.2 e35five
  have exact35five : (Q 35).take 5=[6,4,6,7,5] := by
    simpa only [hf5] using p35five
  have p34four : (Q 34).take 4=[1,a 34 1,a 34 2,a 34 3] := by
    have hh := four_prefix (Q 34) (by have := hlen 34 (by decide); omega)
    change (Q 34).take 4=[a 34 0,a 34 1,a 34 2,a 34 3] at hh
    simpa only [head34] using hh
  have e34four := caps_window_partial_edge width rows hc b hb
    34 (by decide) 4 (by decide) hw4
  change partialEdgeB 34 ((Q 34).take 4) ((Q 35).take 4)
    (c 34 4)=true at e34four
  rw [p34four,exact35four] at e34four
  have g34four := partial_bounds 34 _ _ _ e34four
  obtain ⟨pchoices,qchoices,rchoices⟩ := phase34_four_six_seven_domains
    (a 34 1) (a 34 2) (a 34 3) (c 34 4)
    (g34four.1 _ (by simp)) (g34four.1 _ (by simp))
    (g34four.1 _ (by simp)) g34four.2 e34four
  have p34five : (Q 34).take 5=[1,a 34 1,a 34 2,a 34 3,a 34 4] := by
    rw [take_succ_getD (Q 34) 4 (by have := hlen 34 (by decide); omega),
      p34four] <;> rfl
  have e34five := caps_window_partial_edge width rows hc b hb
    34 (by decide) 5 (by decide) hw5
  change partialEdgeB 34 ((Q 34).take 5) ((Q 35).take 5)
    (c 34 5)=true at e34five
  rw [p34five,exact35five] at e34five
  have g34five := partial_bounds 34 _ _ _ e34five
  have schoices := phase34_fifth_one_or_ten
    (a 34 1) (a 34 2) (a 34 3) (a 34 4) (c 34 5)
    (g34five.1 _ (by simp)) (g34five.1 _ (by simp))
    (g34five.1 _ (by simp)) g34five.2 rchoices e34five
  have hcorr : a 34 1=12 → a 34 2=3 := by
    intro h12
    have upper := Terminal34TwelveThirdBound.caps_phase34_second_twelve_third_le_nine
      width rows hc b hb h12
    change a 34 2≤9 at upper
    omega
  have p34three : (Q 34).take 3=[1,a 34 1,a 34 2] := by
    have hh := three_prefix (Q 34) (by have := hlen 34 (by decide); omega)
    change (Q 34).take 3=[a 34 0,a 34 1,a 34 2] at hh
    simpa only [head34] using hh
  have p33three : (Q 33).take 3=[10,a 33 1,a 33 2] := by
    have hh := three_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 3=[a 33 0,a 33 1,a 33 2] at hh
    simpa only [head33] using hh
  have p33four : (Q 33).take 4=[10,a 33 1,a 33 2,a 33 3] := by
    have hh := four_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 4=[a 33 0,a 33 1,a 33 2,a 33 3] at hh
    simpa only [head33] using hh
  have p33five : (Q 33).take 5=[10,a 33 1,a 33 2,a 33 3,a 33 4] := by
    have hh := five_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 5=[a 33 0,a 33 1,a 33 2,a 33 3,a 33 4] at hh
    simpa only [head33] using hh
  have e33three := caps_window_partial_edge width rows hc b hb
    33 (by decide) 3 (by decide) hw3
  change partialEdgeB 33 ((Q 33).take 3) ((Q 34).take 3) (c 33 3)=true at e33three
  rw [p33three,p34three] at e33three
  have g33three := partial_bounds 33 _ _ _ e33three
  have e33four := caps_window_partial_edge width rows hc b hb
    33 (by decide) 4 (by decide) hw4
  change partialEdgeB 33 ((Q 33).take 4) ((Q 34).take 4) (c 33 4)=true at e33four
  rw [p33four,p34four] at e33four
  have g33four := partial_bounds 33 _ _ _ e33four
  have e33five := caps_window_partial_edge width rows hc b hb
    33 (by decide) 5 (by decide) hw5
  change partialEdgeB 33 ((Q 33).take 5) ((Q 34).take 5) (c 33 5)=true at e33five
  rw [p33five,p34five] at e33five
  have g33five := partial_bounds 33 _ _ _ e33five
  have p32six : (Q 32).take 6=[18,a 32 1,a 32 2,a 32 3,a 32 4,a 32 5] := by
    have hh := six_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 6=[a 32 0,a 32 1,a 32 2,a 32 3,a 32 4,a 32 5] at hh
    simpa only [head32] using hh
  have e32six := caps_window_partial_edge width rows hc b hb
    32 (by decide) 6 (by decide) hw6
  change partialEdgeB 32 ((Q 32).take 6) ((Q 33).take 5) (c 32 6)=true at e32six
  rw [p32six,p33five] at e32six
  have g32six := partial_bounds 32 _ _ _ e32six
  have hp32 : a 32 1≤18 := g32six.1 _ (by simp)
  have hq32 : a 32 2≤18 := g32six.1 _ (by simp)
  have hr32 : a 32 3≤18 := g32six.1 _ (by simp)
  have hs32 : a 32 4≤18 := g32six.1 _ (by simp)
  have hg32 : a 32 5≤18 := g32six.1 _ (by simp)
  have dual (hs : a 32 4≤8) (hg9 : a 32 5=9)
      (hsource : c 32 6=1) (htarget : c 33 5=1) : False := by
    have lowzero : lowCarry (b+32) (Q 32) 6=0 := by
      change (norm ((Q 32).take 6) (leftLow (b+32) (cut (b+32)))).2=0
      rw [p32six,movingports.1,hg9]
      exact low_six_nine_zero (a 32 1) (a 32 2) (a 32 3) (a 32 4)
        hp32 hq32 hr32 hs
    have actualEdge := caps_edge_at width rows hc (b+32) (by omega)
    have next : (b+32+1)%240=b+33 := by omega
    rw [next] at actualEdge
    exact MovingNineTail.moving_nine_tail_dual_impossible
      width (b+32) (b+33) (Q 32) (Q 33) 6 actualEdge
      movingports.2.1 movingports.2.2 (by decide) hw6 hg9 lowzero hsource htarget
  have first := phase33_first_three
    (a 33 1) (a 33 2) (c 33 3) (a 34 1) (a 34 2)
    (g33three.1 _ (by simp)) (g33three.1 _ (by simp)) g33three.2
    pchoices qchoices hcorr e33three
  rcases first with ⟨hP3,hQ3,ha1,hz1,h333⟩ |
      ⟨hP3,hQ12,ha1,hz6,h333⟩ | ⟨hP12,hQ3,ha5,hz11,h333⟩
  · have branch33four := e33four
    rw [hP3,hQ3,ha1,hz1] at branch33four
    have fourths := phase33_one_one_fourth (a 33 3) (c 33 4) (a 34 3)
      (g33four.1 _ (by simp)) g33four.2 rchoices branch33four
    have branch32 := e32six
    rw [ha1,hz1] at branch32
    have bounds := phase32_one_third_fourth_bounds
      (a 32 1) (a 32 2) (a 32 3) (a 32 4) (a 32 5) (c 32 6)
      1 (a 33 3) (a 33 4) hp32 hq32 hr32 hs32 hg32 g32six.2 (by omega) branch32
    have upper := bounds.1 rfl
    exfalso
    omega
  · have branch33four := e33four
    rw [hP3,hQ12,ha1,hz6] at branch33four
    have fourths := phase33_one_six_fourth (a 33 3) (c 33 4) (a 34 3)
      (g33four.1 _ (by simp)) g33four.2 rchoices branch33four
    have branch32 := e32six
    rw [ha1,hz6] at branch32
    have bounds := phase32_one_third_fourth_bounds
      (a 32 1) (a 32 2) (a 32 3) (a 32 4) (a 32 5) (c 32 6)
      6 (a 33 3) (a 33 4) hp32 hq32 hr32 hs32 hg32 g32six.2 (by omega) branch32
    have lower := bounds.2 rfl
    rcases fourths with ⟨hR4,hv2,h334⟩ | ⟨hR13,hv6,h334⟩
    · exfalso
      omega
    · have branch33five := e33five
      rw [hP3,hQ12,hR13,ha1,hz6,hv6] at branch33five
      have fifths := phase33_one_six_six_fifth (a 33 4) (c 33 5) (a 34 4)
        (g33five.1 _ (by simp)) g33five.2 schoices branch33five
      have branch32five := branch32
      rw [hv6] at branch32five
      have bound := phase32_one_six_six_fifth
        (a 32 1) (a 32 2) (a 32 3) (a 32 4) (a 32 5) (c 32 6) (a 33 4)
        hp32 hq32 hr32 hs32 hg32 g32six.2 branch32five
      rcases fifths with ⟨hS1,hw10,h335⟩ | ⟨hS10,hw15,h335⟩
      · have forced := bound.2 hw10
        exfalso
        exact dual (by omega) forced.2.1 forced.2.2 h335
      · exfalso
        omega
  · have branch33four := e33four
    rw [hP12,hQ3,ha5,hz11] at branch33four
    have fourths := phase33_five_eleven_fourth (a 33 3) (c 33 4) (a 34 3)
      (g33four.1 _ (by simp)) g33four.2 rchoices branch33four
    have branch32 := e32six
    rw [ha5,hz11] at branch32
    rcases fourths with ⟨hR4,hv11,h334⟩ | ⟨hR13,hv16,h334⟩
    · have branch33five := e33five
      rw [hP12,hQ3,hR4,ha5,hz11,hv11] at branch33five
      have fifths := phase33_five_eleven_eleven_fifth (a 33 4) (c 33 5) (a 34 4)
        (g33five.1 _ (by simp)) g33five.2 schoices branch33five
      rcases fifths with ⟨hS1,hw10,h335⟩ | ⟨hS10,hw14,h335⟩
      · have final34 : (Q 34).take 5=[1,12,3,4,1] := by
          simpa only [hP12,hQ3,hR4,hS1] using p34five
        have final33 : (Q 33).take 5=[10,5,11,11,10] := by
          simpa only [ha5,hz11,hv11,hw10] using p33five
        exact ⟨exact35five,h35actual5,final34,final33,h335⟩
      · have branch32five := branch32
        rw [hv11,hw14] at branch32five
        have forced := phase32_five_eleven_eleven_fourteen
          (a 32 1) (a 32 2) (a 32 3) (a 32 4) (a 32 5) (c 32 6)
          hp32 hq32 hr32 hs32 hg32 g32six.2 branch32five
        exfalso
        exact dual (by omega) forced.2.1 forced.2.2 h335
    · have branch33five := e33five
      rw [hP12,hQ3,hR13,ha5,hz11,hv16] at branch33five
      have fifths := phase33_five_eleven_sixteen_fifth (a 33 4) (c 33 5) (a 34 4)
        (g33five.1 _ (by simp)) g33five.2 schoices branch33five
      have branch32five := branch32
      rw [hv16] at branch32five
      have lower := phase32_five_eleven_sixteen_fifth
        (a 32 1) (a 32 2) (a 32 3) (a 32 4) (a 32 5) (c 32 6) (a 33 4)
        hp32 hq32 hr32 hs32 hg32 g32six.2 branch32five
      exfalso
      omega

#print axioms caps_phase36_eight_twelve_fourteen_ten_earlier_history
end W20ScalarT240.Terminal36EightTwelveFourteenTenEarlier
