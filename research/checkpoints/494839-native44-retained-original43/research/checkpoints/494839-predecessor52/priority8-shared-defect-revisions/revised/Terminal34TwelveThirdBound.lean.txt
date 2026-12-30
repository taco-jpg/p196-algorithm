import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Original34 second12 has third at most9.
The SAME stationary33 source has second5 and actual depth2 high carry1.
The SAME moving32 edge bounds source33 third by14; its stationary output
then gives the bound, including the coefficient9 wrap.
Six structural helpers are copied unchanged from source-reviewed3baab.
Only accepted foundation modules are imported.
SOURCE ONLY: compilation, official replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal34TwelveThirdBound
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

private theorem phase33_second_twelve_inverse (a z c u : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 33 [10,a,z] [1,12,u] c=true) :
    a=5 ∧ (z+c)/10=1 := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 1+(10+(a+(z+c)/10)/10)%10=1 at e0
  change (a+1)%10+(a+(z+c)/10)%10=12 at e1
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  have asmall : a<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e1
  have anine : a≠9 := by
    intro h
    simp [h] at e1
    omega
  have aplus : a+1<10 := by omega
  rw [Nat.mod_eq_of_lt aplus] at e1
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bits with bit | bit
  · omega
  · exact ⟨by omega,bit⟩

private theorem phase32_five_third_bound (p q r c z : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r] [10,5,z] c=true) :
    z≤14 := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (p+1)%10+(18+(p+(q+(r+c)/10)/10)/10)%10=10 at e0
  change (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=5 at e1
  change (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=z at e2
  have hk : (r+c)/10≤1 := by omega
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have hm : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have pchoices : p=1 ∨ p=10 := by
    have bits : (p+(q+(r+c)/10)/10)/10=0 ∨
      (p+(q+(r+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e0 <;> omega
  have qchoices : q=4 ∨ q=13 := by
    have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
    rcases pchoices with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  have high : (q+(r+c)/10)%10≤5 := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases qchoices with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit]
  have low : (r+(q+(p+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem phase33_twelve_third_bound (z c u : Nat)
    (hz : z≤14) (hc : c≤1) (hin : (z+c)/10=1)
    (he : partialEdgeB 33 [10,5,z] [1,12,u] c=true) :
    u≤9 := by
  have e := congrArg (fun P : List Nat => P.getD 2 0)
    (stationary_output 33 _ _ _ (by decide) he)
  change z%10+(z+c)%10=u at e
  by_cases hz9 : z=9
  · have hc1 : c=1 := by omega
    simp [hz9,hc1] at e
    omega
  · have zlarge : 10≤z := by omega
    have zm : z%10=z-10 := by omega
    have zcm : (z+c)%10=z+c-10 := by omega
    rw [zm,zcm] at e
    omega

/-- Under original caps, actual34 second12 forces its actual third at most9.
No earlier-row or D/C-family premise is added. -/
theorem caps_phase34_second_twelve_third_le_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h34 : (rows.getD (b+34) []).getD 1 0=12) :
    (rows.getD (b+34) []).getD 2 0≤9 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 34 1=12 at h34
  change a 34 2≤9
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤34) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 32≤s) (hs1 : s≤34) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 ∧
      (leftRow (b+34)).getD (cut (b+34)%20) 0=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.1
  have head33 := (hhead 33 (by decide) (by decide)).trans ports.2.1
  have head34 := (hhead 34 (by decide) (by decide)).trans ports.2.2
  have p34 : (Q 34).take 3=[1,12,a 34 2] := by
    have hh := three_prefix (Q 34) (by have := hlen 34 (by decide); omega)
    change (Q 34).take 3=[a 34 0,a 34 1,a 34 2] at hh
    simpa only [head34,h34] using hh
  have p33raw : (Q 33).take 3=[10,a 33 1,a 33 2] := by
    have hh := three_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 3=[a 33 0,a 33 1,a 33 2] at hh
    simpa only [head33] using hh
  have e33 := caps_window_partial_edge width rows hc b hb
    33 (by decide) 3 (by decide) hw3
  change partialEdgeB 33 ((Q 33).take 3) ((Q 34).take 3) (c 33 3)=true at e33
  rw [p33raw,p34] at e33
  have g33 := partial_bounds 33 _ _ _ e33
  obtain ⟨ha5,hcin⟩ := phase33_second_twelve_inverse
    (a 33 1) (a 33 2) (c 33 3) (a 34 2)
    (g33.1 _ (by simp)) (g33.1 _ (by simp)) g33.2 e33
  have p33 : (Q 33).take 3=[10,5,a 33 2] := by
    simpa only [ha5] using p33raw
  have p32 : (Q 32).take 4=[18,a 32 1,a 32 2,a 32 3] := by
    have hh := four_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 4=[a 32 0,a 32 1,a 32 2,a 32 3] at hh
    simpa only [head32] using hh
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 4 (by decide) hw4
  change partialEdgeB 32 ((Q 32).take 4) ((Q 33).take 3) (c 32 4)=true at e32
  rw [p32,p33] at e32
  have g32 := partial_bounds 32 _ _ _ e32
  have zbound := phase32_five_third_bound
    (a 32 1) (a 32 2) (a 32 3) (c 32 4) (a 33 2)
    (g32.1 _ (by simp)) (g32.1 _ (by simp)) (g32.1 _ (by simp)) g32.2 e32
  have exact33 : partialEdgeB 33 [10,5,a 33 2] [1,12,a 34 2] (c 33 3)=true := by
    simpa only [ha5] using e33
  exact phase33_twelve_third_bound (a 33 2) (c 33 3) (a 34 2)
    zbound g33.2 hcin exact33

#print axioms caps_phase34_second_twelve_third_le_nine
end W20ScalarT240.Terminal34TwelveThirdBound
