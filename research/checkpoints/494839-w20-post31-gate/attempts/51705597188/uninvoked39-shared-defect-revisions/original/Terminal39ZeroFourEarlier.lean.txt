import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Necessary actual38/37 predecessors of actual39 [10,9,11,11].
Structural list/edge helpers are exact credited copies from
Terminal43TenSevenFirstCut 8cea072e and its earlier credited sources.
SOURCE ONLY: compilation, canonical replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal39ZeroFourEarlier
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

private theorem phase38_four_domains (a b r c : Nat)
    (ha : a≤18) (hb : b≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,a,b,r] [10,9,11,11] c=true) :
    (a=3 ∨ a=12) ∧ (b=8 ∨ b=17) ∧ (r=3 ∨ r=12) := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change a%10+(6+(a+(b+(r+c)/10)/10)/10)%10=9 at e1
  change (b+a/10)%10+(a+(b+(r+c)/10)/10)%10=11 at e2
  change (r+(b+a/10)/10)%10+(b+(r+c)/10)%10=11 at e3
  have hj : (r+c)/10≤1 := by omega
  have hk : (b+(r+c)/10)/10≤1 := by omega
  have hh : (a+(b+(r+c)/10)/10)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 6+(a+(b+(r+c)/10)/10)/10<10 by omega)] at e1
  have ac : a=3 ∨ a=12 := by
    have bits : (a+(b+(r+c)/10)/10)/10=0 ∨
        (a+(b+(r+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at e1 <;> omega
  have bc : b=8 ∨ b=17 := by
    have bits : (b+(r+c)/10)/10=0 ∨ (b+(r+c)/10)/10=1 := by omega
    rcases ac with rfl | rfl <;> rcases bits with bit | bit <;>
      simp [bit] at e2 <;> omega
  refine ⟨ac,bc,?_⟩
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at e3 <;> omega

private theorem phase37_three_profiles (u v c A B : Nat)
    (hu : u≤18) (hv : v≤18) (hc : c≤1)
    (hA : A=3 ∨ A=12) (hB : B=8 ∨ B=17)
    (he : partialEdgeB 37 [12,u,v] [6,A,B] c=true) :
    (A=3 ∧ B=8 ∧ u=11 ∧ v=3 ∧ c=1) ∨
    (A=3 ∧ B=17 ∧ u=11 ∧ v=8 ∧ c=0) ∨
    (A=12 ∧ B=8 ∧ u=15 ∧ v=13 ∧ c=1) ∨
    (A=12 ∧ B=17 ∧ u=15 ∧ v=18 ∧ c=0) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 3+(12+(u+(v+c)/10)/10)%10=6 at e0
  change (u+1)%10+(u+(v+c)/10)%10=A at e1
  change (v+(u+1)/10)%10+(v+c)%10=B at e2
  have hj : (v+c)/10≤1 := by omega
  have hh : (u+(v+c)/10)/10≤1 := by omega
  have hhead : (u+(v+c)/10)/10=1 := by
    have bits : (u+(v+c)/10)/10=0 ∨ (u+(v+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have pair : (A=3 ∧ u=11 ∧ (v+c)/10=0) ∨
      (A=12 ∧ u=15 ∧ (v+c)/10=1) := by
    have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases hA with hA3 | hA12 <;> rcases bits with bit | bit <;>
      rw [bit] at hhead e1 <;> omega
  rcases pair with ⟨hA3,hu11,hq0⟩ | ⟨hA12,hu15,hq1⟩
  · rw [hu11] at e2
    change (v+1)%10+(v+c)%10=B at e2
    rcases hB with hB8 | hB17
    · exact Or.inl ⟨hA3,hB8,hu11,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨hA3,hB17,hu11,by omega,by omega⟩)
  · rw [hu15] at e2
    change (v+1)%10+(v+c)%10=B at e2
    rcases hB with hB8 | hB17
    · exact Or.inr (Or.inr (Or.inl ⟨hA12,hB8,hu15,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hA12,hB17,hu15,by omega,by omega⟩))

private theorem phase37_three_fourth (x c R : Nat)
    (hx : x≤18) (hc : c≤1) (hR : R=3 ∨ R=12)
    (he : partialEdgeB 37 [12,11,3,x] [6,3,8,R] c=true) :
    11≤x := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 4+(3+(x+c)/10)%10=8 at e2
  change x%10+(x+c)%10=R at e3
  have hq : (x+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 3+(x+c)/10<10 by omega)] at e2
  have hq1 : (x+c)/10=1 := by omega
  rcases hR with hR3 | hR12 <;> omega

private theorem phase37_eight_fourth (x c R : Nat)
    (hx : x≤18) (hc : c≤1) (hR : R=3 ∨ R=12)
    (he : partialEdgeB 37 [12,11,8,x] [6,3,17,R] c=true) :
    (R=3 ∧ x=1 ∧ c=1) ∨ (R=12 ∧ x=6 ∧ c=0) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 9+(8+(x+c)/10)%10=17 at e2
  change x%10+(x+c)%10=R at e3
  have hq : (x+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 8+(x+c)/10<10 by omega)] at e2
  have hq0 : (x+c)/10=0 := by omega
  have hs : x+c<10 := by omega
  have hxsmall : x<10 := by omega
  rw [Nat.mod_eq_of_lt hxsmall,Nat.mod_eq_of_lt hs] at e3
  rcases hR with hR3 | hR12
  · exact Or.inl ⟨hR3,by omega,by omega⟩
  · exact Or.inr ⟨hR12,by omega,by omega⟩

private theorem phase37_thirteen_fourth (x c R : Nat)
    (hx : x≤18) (hc : c≤1) (hR : R=3 ∨ R=12)
    (he : partialEdgeB 37 [12,15,13,x] [6,12,8,R] c=true) :
    (R=3 ∧ x=11 ∧ c=0) ∨ (R=12 ∧ x=15 ∧ c=1) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 4+(13+(x+c)/10)%10=8 at e2
  change (x+1)%10+(x+c)%10=R at e3
  have hq : (x+c)/10≤1 := by omega
  have hq1 : (x+c)/10=1 := by
    have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  rcases hR with hR3 | hR12
  · exact Or.inl ⟨hR3,by omega,by omega⟩
  · exact Or.inr ⟨hR12,by omega,by omega⟩

private theorem phase36_four_restrictions (a b d e c U V X : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (heval : e≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,b,d,e] [12,U,V,X] c=true) :
    (U=11 → (V=3 → X≤10) ∧ (V=8 → 4≤X)) ∧
      (U=15 → V≤17) := by
  have out := moving_output 36 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (a+1)%10+(13+(a+(b+(d+(e+c)/10)/10)/10)/10)%10=12 at e0
  change (b+(a+1)/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10=U at e1
  change (d+(b+(a+1)/10)/10)%10+(b+(d+(e+c)/10)/10)%10=V at e2
  change (e+(d+(b+(a+1)/10)/10)/10)%10+(d+(e+c)/10)%10=X at e3
  have hj : (e+c)/10≤1 := by omega
  have hk : (d+(e+c)/10)/10≤1 := by omega
  have hm : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have hh : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  have hl1 : (a+1)/10≤1 := by omega
  have hl2 : (b+(a+1)/10)/10≤1 := by omega
  have ac : a=8 ∨ a=17 := by
    have bits : (a+(b+(d+(e+c)/10)/10)/10)/10=0 ∨
        (a+(b+(d+(e+c)/10)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e0 <;> omega
  constructor
  · intro hU
    have bc : b=3 ∨ b=12 := by
      have bits : (b+(d+(e+c)/10)/10)/10=0 ∨
          (b+(d+(e+c)/10)/10)/10=1 := by omega
      rcases ac with rfl | rfl <;> rcases bits with bit | bit <;>
        simp [bit,hU] at e1 <;> omega
    have dcases :
        (V=3 → d=0 ∨ (d=9 ∧ (e+c)/10=1)) ∧
        (V=8 → d=5 ∨ d=14) := by
      have bits : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
      rcases bc with hb3 | hb12
      · rw [hb3] at e2
        have low : (3+(a+1)/10)/10=0 := by omega
        rw [low] at e2
        constructor <;> intro hV <;> rcases bits with bit | bit <;>
          simp [bit,hV] at e2 <;> omega
      · rw [hb12] at e2
        have low : (12+(a+1)/10)/10=1 := by omega
        rw [low] at e2
        constructor <;> intro hV <;> rcases bits with bit | bit <;>
          simp [bit,hV] at e2 <;> omega
    constructor
    · intro hV
      rcases dcases.1 hV with hd0 | ⟨hd9,hq1⟩
      · rw [hd0] at e3
        have low : (0+(b+(a+1)/10)/10)/10=0 := by omega
        rw [low] at e3
        change e%10+((e+c)/10)%10=X at e3
        rw [Nat.mod_eq_of_lt (show (e+c)/10<10 by omega)] at e3
        have hm0 : e%10<10 := Nat.mod_lt _ (by decide)
        omega
      · rw [hd9,hq1] at e3
        change (e+(9+(b+(a+1)/10)/10)/10)%10=X at e3
        have hm0 : (e+(9+(b+(a+1)/10)/10)/10)%10<10 :=
          Nat.mod_lt _ (by decide)
        omega
    · intro hV
      have ds := dcases.2 hV
      have bits : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
      rcases ds with rfl | rfl <;> rcases bits with bit | bit <;>
        simp [bit] at e3 <;> omega
  · intro hU
    have bc : b=7 ∨ b=16 := by
      have bits : (b+(d+(e+c)/10)/10)/10=0 ∨
          (b+(d+(e+c)/10)/10)/10=1 := by omega
      rcases ac with rfl | rfl <;> rcases bits with bit | bit <;>
        simp [bit,hU] at e1 <;> omega
    rcases bc with hb7 | hb16
    · rw [hb7] at e2
      have low : (7+(a+1)/10)/10=0 := by omega
      rw [low] at e2
      have high : (7+(d+(e+c)/10)/10)%10≤8 := by omega
      have lm : d%10<10 := Nat.mod_lt _ (by decide)
      omega
    · rw [hb16] at e2
      have low : (16+(a+1)/10)/10=1 := by omega
      rw [low] at e2
      have high : (16+(d+(e+c)/10)/10)%10≤7 := by omega
      have lm : (d+1)%10<10 := Nat.mod_lt _ (by decide)
      omega

/-- Three necessary paired original38/37 profiles for actual39 [10,9,11,11]. -/
theorem caps_phase39_eleven_eleven_earlier
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h39 : (rows.getD (b+39) []).take 4=[10,9,11,11]) :
    ((rows.getD (b+38) []).take 4=[6,3,17,12] ∧
       (rows.getD (b+37) []).take 4=[12,11,8,6] ∧
       highCarry (b+37) (rows.getD (b+37) []) 4=0) ∨
    ((rows.getD (b+38) []).take 4=[6,12,8,3] ∧
       (rows.getD (b+37) []).take 4=[12,15,13,11] ∧
       highCarry (b+37) (rows.getD (b+37) []) 4=0) ∨
    ((rows.getD (b+38) []).take 4=[6,12,8,12] ∧
       (rows.getD (b+37) []).take 4=[12,15,13,15] ∧
       highCarry (b+37) (rows.getD (b+37) []) 4=1) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let C (j k : Nat) := highCarry (b+j) (Q j) k
  let a := (Q 38).getD 1 0
  let z := (Q 38).getD 2 0
  let r := (Q 38).getD 3 0
  let u := (Q 37).getD 1 0
  let v := (Q 37).getD 2 0
  let x := (Q 37).getD 3 0
  let A := (Q 36).getD 1 0
  let B := (Q 36).getD 2 0
  let D := (Q 36).getD 3 0
  let E := (Q 36).getD 4 0
  change (Q 39).take 4=[10,9,11,11] at h39
  have hw6 := caps_width_six width rows hc
  have len36 : (Q 36).length=width :=
    (caps_head_data width rows hc (b+36) (by omega)).source_length
  have head36 := caps_head_eq_bulk_outside_exceptions width rows hc (b+36)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk36 : (leftRow (b+36)).getD (cut (b+36)%20) 0=13 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head36
  rw [bulk36] at head36
  change (Q 36).getD 0 0=13 at head36
  have len37 : (Q 37).length=width :=
    (caps_head_data width rows hc (b+37) (by omega)).source_length
  have head37 := caps_head_eq_bulk_outside_exceptions width rows hc (b+37)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk37 : (leftRow (b+37)).getD (cut (b+37)%20) 0=12 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head37
  rw [bulk37] at head37
  change (Q 37).getD 0 0=12 at head37
  have len38 : (Q 38).length=width :=
    (caps_head_data width rows hc (b+38) (by omega)).source_length
  have head38 := caps_head_eq_bulk_outside_exceptions width rows hc (b+38)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk38 : (leftRow (b+38)).getD (cut (b+38)%20) 0=6 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head38
  rw [bulk38] at head38
  change (Q 38).getD 0 0=6 at head38
  have p38four : (Q 38).take 4=[6,a,z,r] := by
    have h := four_prefix (Q 38) (by omega)
    change (Q 38).take 4=[(Q 38).getD 0 0,a,z,r] at h
    rw [head38] at h
    exact h
  have p37four : (Q 37).take 4=[12,u,v,x] := by
    have h := four_prefix (Q 37) (by omega)
    change (Q 37).take 4=[(Q 37).getD 0 0,u,v,x] at h
    rw [head37] at h
    exact h
  have p36five : (Q 36).take 5=[13,A,B,D,E] := by
    have h := five_prefix (Q 36) (by omega)
    change (Q 36).take 5=[(Q 36).getD 0 0,A,B,D,E] at h
    rw [head36] at h
    exact h
  have edge38 := caps_window_partial_edge width rows hc b hb
    38 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 38 ((Q 38).take 4) ((Q 39).take 4) (C 38 4)=true at edge38
  rw [p38four,h39] at edge38
  have g38 := partial_bounds 38 _ _ _ edge38
  obtain ⟨ha,hz,hr⟩ := phase38_four_domains a z r (C 38 4)
    (g38.1 _ (by simp)) (g38.1 _ (by simp)) (g38.1 _ (by simp)) g38.2 edge38
  have p38three : (Q 38).take 3=[6,a,z] := by
    have h := congrArg (fun P : List Nat => P.take 3) p38four
    simpa only [List.take_take] using h
  have p37three : (Q 37).take 3=[12,u,v] := by
    have h := congrArg (fun P : List Nat => P.take 3) p37four
    simpa only [List.take_take] using h
  have edge37three := caps_window_partial_edge width rows hc b hb
    37 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 37 ((Q 37).take 3) ((Q 38).take 3) (C 37 3)=true at edge37three
  rw [p37three,p38three] at edge37three
  have g37three := partial_bounds 37 _ _ _ edge37three
  have triples := phase37_three_profiles u v (C 37 3) a z
    (g37three.1 _ (by simp)) (g37three.1 _ (by simp))
    g37three.2 ha hz edge37three
  have edge37four := caps_window_partial_edge width rows hc b hb
    37 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 37 ((Q 37).take 4) ((Q 38).take 4) (C 37 4)=true at edge37four
  rw [p37four,p38four] at edge37four
  have g37four := partial_bounds 37 _ _ _ edge37four
  have hx : x≤18 := g37four.1 _ (by simp)
  have edge36 := caps_window_partial_edge width rows hc b hb
    36 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 36 ((Q 36).take 5) ((Q 37).take 4) (C 36 5)=true at edge36
  rw [p36five,p37four] at edge36
  have g36 := partial_bounds 36 _ _ _ edge36
  have moving := phase36_four_restrictions A B D E (C 36 5) u v x
    (g36.1 _ (by simp)) (g36.1 _ (by simp))
    (g36.1 _ (by simp)) (g36.1 _ (by simp)) g36.2 edge36
  rcases triples with ⟨ha3,hz8,hu11,hv3,_⟩ | ⟨ha3,hz17,hu11,hv8,_⟩ |
      ⟨ha12,hz8,hu15,hv13,_⟩ | ⟨ha12,hz17,hu15,hv18,_⟩
  · rw [ha3,hz8,hu11,hv3] at edge37four
    have lo := phase37_three_fourth x (C 37 4) r hx g37four.2 hr edge37four
    have hi := (moving.1 hu11).1 hv3
    omega
  · rw [ha3,hz17,hu11,hv8] at edge37four
    have alternatives := phase37_eight_fourth x (C 37 4) r hx g37four.2 hr edge37four
    have lower := (moving.1 hu11).2 hv8
    rcases alternatives with ⟨hr3,hx1,hcarry⟩ | ⟨hr12,hx6,hcarry⟩
    · omega
    · refine Or.inl ⟨?_,?_,hcarry⟩
      · simpa only [ha3,hz17,hr12] using p38four
      · simpa only [hu11,hv8,hx6] using p37four
  · rw [ha12,hz8,hu15,hv13] at edge37four
    have alternatives := phase37_thirteen_fourth x (C 37 4) r hx g37four.2 hr edge37four
    rcases alternatives with ⟨hr3,hx11,hcarry⟩ | ⟨hr12,hx15,hcarry⟩
    · refine Or.inr (Or.inl ⟨?_,?_,hcarry⟩)
      · simpa only [ha12,hz8,hr3] using p38four
      · simpa only [hu15,hv13,hx11] using p37four
    · refine Or.inr (Or.inr ⟨?_,?_,hcarry⟩)
      · simpa only [ha12,hz8,hr12] using p38four
      · simpa only [hu15,hv13,hx15] using p37four
  · have upper := moving.2 hu15
    omega

#print axioms caps_phase39_eleven_eleven_earlier
end W20ScalarT240.Terminal39ZeroFourEarlier
