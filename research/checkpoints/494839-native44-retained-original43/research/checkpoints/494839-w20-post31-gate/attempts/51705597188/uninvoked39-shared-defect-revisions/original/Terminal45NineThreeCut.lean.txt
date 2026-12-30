import P196.W20ScalarT240.Terminal43TwelvePrefixBounds
import P196.W20ScalarT240.Terminal43FourteenFifteenCut
import P196.W20ScalarT240.Head45EarlierSeconds
import P196.W20ScalarT240.Terminal45DHeadNine
import P196.W20ScalarT240.Terminal48D14Earlier

/-!
Original45 third3/fourth4-or8 obstruction and its actual D5/D14 consumers.
Both adjacent partial edges retain the original same rows and actual inlets.
The earlier interval and fifth domain are reused through their public APIs.
List and physical adapters are credited copies of D14Earlier.
SOURCE ONLY: canonical compilation, replay and axiom audit pending.
No new finite census or independently chosen carry is used.
-/
namespace W20ScalarT240.Terminal45NineThreeCut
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
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  rw [take_succ_getD Q 2 (by omega),take_succ_getD Q 1 (by omega),
    take_succ_getD Q 0 (by omega)] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem phase44_three_sources (z x y c T : Nat)
    (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (hT : T=4 ∨ T=8)
    (he : partialEdgeB 44 [3,6,z,x,y] [9,7,3,T] c=true) :
    (z=1 ∨ z=10) ∧ (x=2 ∨ x=11) ∧
      (y=2 ∨ y=6 ∨ y=11 ∨ y=15) := by
  have hout := moving_output 44 [3,6,z,x,y] [9,7,3,T] c (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) hout
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  change z%10+(6+(z+(x+(y+c)/10)/10)/10)%10=7 at e1
  change (x+z/10)%10+(z+(x+(y+c)/10)/10)%10=3 at e2
  change (y+(x+z/10)/10)%10+(x+(y+c)/10)%10=T at e3
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  have hz' : z=1 ∨ z=10 := by
    rcases b2 with h | h <;> rw [h] at e1 <;> omega
  have hx' : x=2 ∨ x=11 := by
    rcases hz' with rfl | rfl <;> rcases b3 with h | h <;>
      simp [h] at e2 <;> omega
  have hy' : y=2 ∨ y=6 ∨ y=11 ∨ y=15 := by
    rcases hx' with rfl | rfl
    · have hl : (2+z/10)/10=0 := by omega
      have hh : (2+(y+c)/10)%10=2+(y+c)/10 := by omega
      rw [hl,hh] at e3
      rcases hT with rfl | rfl <;> omega
    · have hl : (11+z/10)/10=1 := by omega
      have hh : (11+(y+c)/10)%10=1+(y+c)/10 := by omega
      rw [hl,hh] at e3
      rcases hT with rfl | rfl <;> omega
  exact ⟨hz',hx',hy'⟩

private theorem phase43_coordinates (a x y c z v w : Nat)
    (he : partialEdgeB 43 [11,12,a,x,y] [3,6,z,v,w] c=true) :
    3+(12+(a+(x+(y+c)/10)/10)/10)%10=6 ∧
    (a+1)%10+(a+(x+(y+c)/10)/10)%10=z ∧
    (x+(a+1)/10)%10+(x+(y+c)/10)%10=v ∧
    (y+(x+(a+1)/10)/10)%10+(y+c)%10=w := by
  have hout := stationary_output 43 [11,12,a,x,y] [3,6,z,v,w] c (by decide) he
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg (fun P : List Nat => P.getD 1 0) hout
  · exact congrArg (fun P : List Nat => P.getD 2 0) hout
  · exact congrArg (fun P : List Nat => P.getD 3 0) hout
  · exact congrArg (fun P : List Nat => P.getD 4 0) hout

private theorem third_pairs (a k z : Nat)
    (ha : a≤18) (hk : k≤1) (hz : z=1 ∨ z=10)
    (hnear : (a+k)/10=1)
    (he : (a+1)%10+(a+k)%10=z) :
    (a=10 ∧ k=0) ∨ (a=14 ∧ k=1) := by
  have bits : k=0 ∨ k=1 := by omega
  rcases hz with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem fourth_pairs (x k v : Nat)
    (hx : x≤18) (hk : k≤1) (hv : v=2 ∨ v=11)
    (he : (x+1)%10+(x+k)%10=v) :
    ((x+k)/10=0 → x=0 ∨ x=5) ∧
      ((x+k)/10=1 → x=10 ∨ x=15) := by
  have bits : k=0 ∨ k=1 := by omega
  constructor <;> intro hn <;>
    rcases hv with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase43_four_cases (a x y c z v w : Nat)
    (ha : a≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (hz : z=1 ∨ z=10) (hv : v=2 ∨ v=11)
    (he : partialEdgeB 43 [11,12,a,x,y] [3,6,z,v,w] c=true) :
    (a=10 ∧ (x=0 ∨ x=5)) ∨ (a=14 ∧ (x=10 ∨ x=15)) := by
  obtain ⟨e1,e2,e3,_⟩ := phase43_coordinates a x y c z v w he
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (a+(x+(y+c)/10)/10)/10≤1 := by omega
  have hnear : (a+(x+(y+c)/10)/10)/10=1 := by omega
  have pairs := third_pairs a ((x+(y+c)/10)/10) z ha h3 hz hnear e2
  rcases pairs with ⟨rfl,h0⟩ | ⟨rfl,h1⟩
  · change (x+1)%10+(x+(y+c)/10)%10=v at e3
    exact Or.inl ⟨rfl,(fourth_pairs x ((y+c)/10) v hx h4 hv e3).1 h0⟩
  · change (x+1)%10+(x+(y+c)/10)%10=v at e3
    exact Or.inr ⟨rfl,(fourth_pairs x ((y+c)/10) v hx h4 hv e3).2 h1⟩

private theorem phase43_fifth_middle (y c z v w : Nat)
    (hy : y=13 ∨ y=14) (hc : c≤1)
    (he : partialEdgeB 43 [11,12,14,10,y] [3,6,z,v,w] c=true) :
    7≤w ∧ w≤10 := by
  have e := (phase43_coordinates 14 10 y c z v w he).2.2.2
  change (y+1)%10+(y+c)%10=w at e
  rcases hy with rfl | rfl <;> constructor <;> omega

private theorem actual_three_four_eight_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (T : Nat) (hT : T=4 ∨ T=8)
    (h45 : (rows.getD (b+45) []).take 4=[9,7,3,T]) : False := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let z43 := (Q 43).getD 2 0
  let x43 := (Q 43).getD 3 0
  let y43 := (Q 43).getD 4 0
  let z44 := (Q 44).getD 2 0
  let x44 := (Q 44).getD 3 0
  let y44 := (Q 44).getD 4 0
  change (Q 45).take 4=[9,7,3,T] at h45
  have hw5 := caps_width_five width rows hc
  have hlen (j : Nat) (hj : j≤45) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have hhead45 : (Q 45).getD 0 0=9 := by
    have hh := congrArg (fun P : List Nat => P.getD 0 0) h45
    simpa only [getD_take_lt (Q 45) 4 0 (by decide)] using hh
  obtain ⟨ha43,ha44,_⟩ :=
    Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds
      width rows hc b hb hhead45
  change (Q 43).getD 1 0=12 at ha43
  change (Q 44).getD 1 0=6 at ha44
  have heads : (Q 43).getD 0 0=11 ∧ (Q 44).getD 0 0=3 := by
    have h43 := caps_head_bulk_except45 width rows hc (b+43) (by omega) (by omega)
    have h44 := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
    have ports : (leftRow (b+43)).getD (cut (b+43)%20) 0=11 ∧
        (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h43.trans ports.1,h44.trans ports.2⟩
  have p43three : (Q 43).take 3=[11,12,z43] := by
    rw [three_prefix (Q 43) (by have := hlen 43 (by decide); omega),heads.1,ha43]
  have p43four : (Q 43).take 4=[11,12,z43,x43] := by
    rw [take_succ_getD (Q 43) 3 (by have := hlen 43 (by decide); omega),
      p43three] <;> rfl
  have p43five : (Q 43).take 5=[11,12,z43,x43,y43] := by
    rw [take_succ_getD (Q 43) 4 (by have := hlen 43 (by decide); omega),
      p43four] <;> rfl
  have p44five : (Q 44).take 5=[3,6,z44,x44,y44] := by
    rw [five_prefix (Q 44) (by have := hlen 44 (by decide); omega),heads.2,ha44]
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) hw5
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true at e44
  rw [p44five,h45] at e44
  have g44 := partial_bounds 44 _ _ _ e44
  obtain ⟨hz44,hx44,hy44⟩ := phase44_three_sources z44 x44 y44 (c 44 5) T
    (g44.1 _ (by simp)) (g44.1 _ (by simp)) (g44.1 _ (by simp))
    g44.2 hT e44
  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true at e43
  rw [p43five,p44five] at e43
  have g43 := partial_bounds 43 _ _ _ e43
  have choices := phase43_four_cases z43 x43 y43 (c 43 5) z44 x44 y44
    (g43.1 _ (by simp)) (g43.1 _ (by simp)) (g43.1 _ (by simp))
    g43.2 hz44 hx44 e43
  rcases choices with ⟨hz10,hx⟩ | ⟨hz14,hx⟩
  · have hprefix : (rows.getD (b+43) []).take 3=[11,12,10] := by
      change (Q 43).take 3=[11,12,10]
      rw [p43three,hz10]
    have bounds := Terminal43TwelvePrefixBounds.caps_phase43_twelve_ten_fourth_bounds
      width rows hc b hb hprefix
    change 1≤x43 ∧ x43≤4 at bounds
    rcases hx with hx0 | hx5 <;> omega
  · rcases hx with hx10 | hx15
    · have hprefix : (rows.getD (b+43) []).take 4=[11,12,14,10] := by
        change (Q 43).take 4=[11,12,14,10]
        rw [p43four,hz14,hx10]
      have domain := Terminal43TwelvePrefixBounds.caps_phase43_fourteen_ten_fifth_domain
        width rows hc b hb hprefix
      change y43=13 ∨ y43=14 at domain
      rw [hz14,hx10] at e43
      have middle := phase43_fifth_middle y43 (c 43 5) z44 x44 y44
        domain g43.2 e43
      rcases hy44 with h2 | h6 | h11 | h15 <;> omega
    · have hprefix : (rows.getD (b+43) []).take 4=[11,12,14,15] := by
        change (Q 43).take 4=[11,12,14,15]
        rw [p43four,hz14,hx15]
      exact Terminal43FourteenFifteenCut.caps_phase43_fourteen_fifteen_excluded
        width rows hc b hb hprefix

/-- Original caps exclude both third3/fourth4-or8 prefixes at phase45.
The three laps are separate actual rows; no D-family premise is used. -/
theorem caps_head45_nine_three_four_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+45) []).take 4≠[9,7,3,4] ∧
      (rows.getD (b+45) []).take 4≠[9,7,3,8] := by
  constructor
  · intro h
    exact actual_three_four_eight_impossible width rows hc b hb 4 (Or.inl rfl) h
  · intro h
    exact actual_three_four_eight_impossible width rows hc b hb 8 (Or.inr rfl) h

/-- The original D5 prefix forces actual head45=4. -/
theorem caps_phase48_d_five_head_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,10,5]) :
    (rows.getD (b+45) []).getD 0 0=4 := by
  have domain := caps_head_domain width rows hc (b+45) (by omega)
  have phase : headDomain (b+45)=[4,9] := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  rw [phase] at domain
  have choices : (rows.getD (b+45) []).getD 0 0=4 ∨
      (rows.getD (b+45) []).getD 0 0=9 := by
    simpa only [headDigit,List.mem_cons,List.mem_singleton] using domain
  rcases choices with h4 | h9
  · exact h4
  · exfalso
    have cuts := caps_head45_nine_three_four_eight_excluded width rows hc b hb
    have profile := Terminal45DHeadNine.caps_phase48_d_five_head_nine_profile
      width rows hc b hb h48 h9
    rcases profile with ⟨hA,_⟩ | ⟨hB,_⟩
    · exact cuts.1 hA
    · exact cuts.2 hB

/-- Under original D14 and actual head45=9, the shared45 five-prefix
and its actual depth-five suffix carry are uniquely necessary.
This does not assert that the remaining prefix extends to a cap model. -/
theorem caps_phase48_d_fourteen_head_nine_unique
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,10,14])
    (hhead45 : (rows.getD (b+45) []).getD 0 0=9) :
    (rows.getD (b+45) []).take 5=[9,7,7,14,8] ∧
      highCarry (b+45) (rows.getD (b+45) []) 5=0 := by
  have cuts := caps_head45_nine_three_four_eight_excluded width rows hc b hb
  have profile := Terminal48D14Earlier.caps_phase48_d_fourteen_head_nine_profile
    width rows hc b hb h48 hhead45
  rcases profile with ⟨hA,_⟩ | ⟨hB,_⟩ | ⟨hC,_⟩ | hD
  · exfalso
    apply cuts.1
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 4) hA
  · exfalso
    apply cuts.1
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 4) hB
  · exfalso
    apply cuts.2
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 4) hC
  · exact hD

#print axioms caps_head45_nine_three_four_eight_excluded
#print axioms caps_phase48_d_five_head_four
#print axioms caps_phase48_d_fourteen_head_nine_unique
end W20ScalarT240.Terminal45NineThreeCut
