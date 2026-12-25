import P196.W20ScalarT240.Terminal43TwelveHistory
import P196.W20ScalarT240.Terminal43BTenCut
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-!
Two original43 bounds from shared earlier rows and actual moving40 nine tails.
The common second12 inverse and B-ten history are reused, not reproved.
List/physical adapters are credited copies of Head4/TenSix. The fifth-coordinate
helpers and the second actual adapter through output42 are credited copies of
Terminal43BTenCut. New work excludes the residual actual boundary cases.
SOURCE ONLY: canonical compilation, replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal43TwelvePrefixBounds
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

private theorem phase42_ten_third (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,8,z] [11,12,10] c=true) :
    z=2 ∨ z=11 := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change z%10+(8+(z+c)/10)%10=10 at h
  have hbit : (z+c)/10≤1 := by omega
  omega

private theorem phase41_third_choices (u c z : Nat)
    (hu : u≤18) (hc : c≤1) (hz : z=2 ∨ z=11)
    (he : partialEdgeB 41 [2,4,u] [4,8,z] c=true) :
    (u=1 ∧ c=0 ∧ z=2) ∨ (u=5 ∧ c=1 ∧ z=11) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 4+(4+(u+c)/10)%10=8 at h1
  change u%10+(u+c)%10=z at h2
  have hbit : (u+c)/10≤1 := by omega
  have hsmall : u+c<10 := by omega
  rcases hz with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase40_third_lower (p c u : Nat)
    (hp : p≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,4,p] [2,4,u] c=true) :
    4≤u ∧ (u=5 → p=1 ∨ p=10) := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 40 _ _ _ (by decide) he)
  change p%10+(4+(p+c)/10)%10=u at h
  have hbit : (p+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 4+(p+c)/10<10 by omega)] at h
  refine ⟨by omega,?_⟩
  intro hu
  omega

private theorem phase40_fourth_upper (p q c u d : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=1 ∨ p=10)
    (he : partialEdgeB 40 [2,0,4,p,q] [2,4,u,d] c=true) :
    d≤11 ∧ (d=11 → p=1 ∧ q=9 ∧ c=1) := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=d at h
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · change q%10+(1+(q+c)/10)%10=d at h
    rw [Nat.mod_eq_of_lt (show 1+(q+c)/10<10 by omega)] at h
    refine ⟨by omega,?_⟩
    intro hd
    exact ⟨rfl,by omega,by omega⟩
  · change (q+1)%10+(10+(q+c)/10)%10=d at h
    have hlo : (q+1)%10<10 := Nat.mod_lt _ (by decide)
    have hhi : (10+(q+c)/10)%10≤1 := by omega
    refine ⟨by omega,?_⟩
    intro hd
    omega

private theorem phase41_fourth_choices (d c x : Nat)
    (hd : d≤11) (hc : c≤1)
    (he : partialEdgeB 41 [2,4,5,d] [4,8,11,x] c=true) :
    (x=0 ∨ x=1 ∨ x=2 ∨ x=9) ∨ (d=11 ∧ c=1 ∧ x=3) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 5+(5+(d+c)/10)%10=11 at h2
  change d%10+(d+c)%10=x at h3
  have hbit : (d+c)/10≤1 := by omega
  have hnear : (d+c)/10=1 := by omega
  by_cases hbad : d=11 ∧ c=1
  · exact Or.inr ⟨hbad.1,hbad.2,by omega⟩
  · apply Or.inl
    omega

private theorem phase42_fourth_bounds (x c T : Nat)
    (hc : c≤1) (hx : x=0 ∨ x=1 ∨ x=2 ∨ x=9)
    (he : partialEdgeB 42 [4,8,11,x] [11,12,10,T] c=true) :
    1≤T ∧ T≤4 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change (x+1)%10+(11+(x+c)/10)%10=T at h
  rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> omega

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

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem caps_fourth_bounds_of_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 3=[11,12,10])
    (h40 : (rows.getD (b+40) []).take 3=[2,0,4])
    (ha41 : (rows.getD (b+41) []).getD 1 0=4)
    (ha42 : (rows.getD (b+42) []).getD 1 0=8) :
    1≤(rows.getD (b+43) []).getD 3 0 ∧
      (rows.getD (b+43) []).getD 3 0≤4 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  let p := (Q 40).getD 3 0
  let q := (Q 40).getD 4 0
  let u := (Q 41).getD 2 0
  let d := (Q 41).getD 3 0
  let z := (Q 42).getD 2 0
  let x := (Q 42).getD 3 0
  let T := (Q 43).getD 3 0
  change (Q 43).take 3=[11,12,10] at h43
  change (Q 40).take 3=[2,0,4] at h40
  change (Q 41).getD 1 0=4 at ha41
  change (Q 42).getD 1 0=8 at ha42
  change 1≤T ∧ T≤4
  have hw5 := caps_width_five width rows hc
  have hlen (s : Nat) (hs : s≤43) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have heads : (Q 41).getD 0 0=2 ∧ (Q 42).getD 0 0=4 := by
    have h41 := caps_head_bulk_except45 width rows hc (b+41) (by omega) (by omega)
    have h42 := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
    have ports : (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
        (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h41.trans ports.1,h42.trans ports.2⟩
  have p41three : (Q 41).take 3=[2,4,u] := by
    rw [three_prefix (Q 41) (by have := hlen 41 (by decide); omega),heads.1,ha41]
  have p42three : (Q 42).take 3=[4,8,z] := by
    rw [three_prefix (Q 42) (by have := hlen 42 (by decide); omega),heads.2,ha42]
  have p40four : (Q 40).take 4=[2,0,4,p] := by
    rw [take_succ_getD (Q 40) 3 (by have := hlen 40 (by decide); omega),h40] <;> rfl
  have p40five : (Q 40).take 5=[2,0,4,p,q] := by
    rw [take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),p40four] <;> rfl
  have p41four : (Q 41).take 4=[2,4,u,d] := by
    rw [take_succ_getD (Q 41) 3 (by have := hlen 41 (by decide); omega),p41three] <;> rfl
  have p42four : (Q 42).take 4=[4,8,z,x] := by
    rw [take_succ_getD (Q 42) 3 (by have := hlen 42 (by decide); omega),p42three] <;> rfl
  have p43four : (Q 43).take 4=[11,12,10,T] := by
    rw [take_succ_getD (Q 43) 3 (by have := hlen 43 (by decide); omega),h43] <;> rfl
  have e42three := caps_window_partial_edge width rows hc b hb
    42 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 42 ((Q 42).take 3) ((Q 43).take 3) (c 42 3)=true at e42three
  rw [p42three,h43] at e42three
  have g42three := partial_bounds 42 _ _ _ e42three
  have hz := phase42_ten_third z (c 42 3)
    (g42three.1 _ (by simp)) g42three.2 e42three
  have e41three := caps_window_partial_edge width rows hc b hb
    41 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 41 ((Q 41).take 3) ((Q 42).take 3) (c 41 3)=true at e41three
  rw [p41three,p42three] at e41three
  have g41three := partial_bounds 41 _ _ _ e41three
  have choices := phase41_third_choices u (c 41 3) z
    (g41three.1 _ (by simp)) g41three.2 hz e41three
  have e40four := caps_window_partial_edge width rows hc b hb
    40 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 40 ((Q 40).take 4) ((Q 41).take 3) (c 40 4)=true at e40four
  rw [p40four,p41three] at e40four
  have g40four := partial_bounds 40 _ _ _ e40four
  have lower := phase40_third_lower p (c 40 4) u
    (g40four.1 _ (by simp)) g40four.2 e40four
  have selected : u=5 ∧ c 41 3=1 ∧ z=11 := by
    rcases choices with ⟨hu,_,_⟩ | hgood
    · have := lower.1
      omega
    · exact hgood
  obtain ⟨hu5,hc413,hz11⟩ := selected
  have hp := lower.2 hu5
  have e40five := caps_window_partial_edge width rows hc b hb
    40 (by decide) 5 (by decide) hw5
  change partialEdgeB 40 ((Q 40).take 5) ((Q 41).take 4) (c 40 5)=true at e40five
  rw [p40five,p41four,hu5] at e40five
  have g40five := partial_bounds 40 _ _ _ e40five
  have upper := phase40_fourth_upper p q (c 40 5) 5 d
    (g40five.1 _ (by simp)) g40five.2 hp e40five
  have e41four := caps_window_partial_edge width rows hc b hb
    41 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 41 ((Q 41).take 4) ((Q 42).take 4) (c 41 4)=true at e41four
  rw [p41four,p42four,hu5,hz11] at e41four
  have g41four := partial_bounds 41 _ _ _ e41four
  have last := phase41_fourth_choices d (c 41 4) x upper.1 g41four.2 e41four
  rcases last with hsmall | ⟨hd11,hc414,hx3⟩
  · have e42four := caps_window_partial_edge width rows hc b hb
      42 (by decide) 4 (by decide) (by omega)
    change partialEdgeB 42 ((Q 42).take 4) ((Q 43).take 4) (c 42 4)=true at e42four
    rw [p42four,p43four,hz11] at e42four
    have g42four := partial_bounds 42 _ _ _ e42four
    exact phase42_fourth_bounds x (c 42 4) T g42four.2 hsmall e42four
  · exfalso
    obtain ⟨hp1,hq9,hc405⟩ := upper.2 hd11
    have exact40 : (Q 40).take 5=[2,0,4,1,9] := by
      rw [p40five,hp1,hq9]
    have low : lowCarry (b+40) (Q 40) 5=0 := by
      unfold lowCarry
      rw [exact40]
      have bound := leftLow_le_one (b+40) (cut (b+40))
      have bits : leftLow (b+40) (cut (b+40))=0 ∨
          leftLow (b+40) (cut (b+40))=1 := by omega
      rcases bits with h | h <;> rw [h] <;> rfl
    have full := caps_edge_at width rows hc (b+40) (by omega)
    have next : (b+40+1)%240=b+41 := by
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    rw [next] at full
    change edgeB width (b+40) (Q 40) (Q 41)=true at full
    have ports : clock (b+40)=1 ∧ advance (b+40)=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact MovingNineTail.moving_nine_tail_dual_impossible
      width (b+40) (b+41) (Q 40) (Q 41) 5 full ports.1 ports.2
      (by decide) hw5 hq9 low hc405 hc414

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]


private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]


private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,
    getD_at Q j hj]
  rfl


private theorem phase42_fifth_coordinate (s c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,8,15,4,s] dst c=true) :
    dst.getD 4 0=s%10+(4+(s+c)/10)%10 := by
  have h := stationary_output 42 [4,8,15,4,s] dst c (by decide) he
  rw [←h] <;> rfl


private theorem phase41_fifth_coordinate (v c : Nat) (dst : List Nat)
    (he : partialEdgeB 41 [2,4,7,12,v] dst c=true) :
    dst.getD 4 0=(v+1)%10+(v+c)%10 := by
  have h := stationary_output 41 [2,4,7,12,v] dst c (by decide) he
  rw [←h] <;> rfl


private theorem phase40_sixth_coordinate (y v c : Nat) (dst : List Nat)
    (he : partialEdgeB 40 [2,0,4,3,y,v] dst c=true) :
    dst.getD 4 0=(v+y/10)%10+(y+(v+c)/10)%10 := by
  have h := moving_output 40 [2,0,4,3,y,v] dst c (by decide) he
  rw [←h] <;> rfl


private theorem b_history_forces_large41 (y v c : Nat) (dst : List Nat)
    (hv : v≤18) (hc : c≤1) (hy : y=9 ∨ y=18)
    (hy9 : y=9 → (v+c)/10=0)
    (he : partialEdgeB 40 [2,0,4,3,y,v] dst c=true) :
    8≤dst.getD 4 0 := by
  have h := phase40_sixth_coordinate y v c dst he
  have hb : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hy with hy9' | hy18
  · have hz := hy9 hy9'
    rw [hy9',hz] at h
    change dst.getD 4 0=v%10+9 at h
    omega
  · rw [hy18] at h
    rcases hb with hh | hh <;> simp [hh] at h <;> omega


private theorem fifth_domain_or_exception (v cv s cs w : Nat)
    (hv : 8≤v) (hcv : cv≤1) (hcs : cs≤1)
    (hnear : (v+cv)/10=0)
    (e41 : s=(v+1)%10+(v+cv)%10)
    (e42 : w=s%10+(4+(s+cs)/10)%10) :
    (w=13 ∨ w=14) ∨ (v=8 ∧ cv=0) := by
  have cases : (v=8 ∧ cv=0) ∨ (v=8 ∧ cv=1) ∨ (v=9 ∧ cv=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · have hs : s=18 := by omega
    subst s
    exact Or.inl (Or.inl (by omega))
  · have hs : s=9 := by omega
    subst s
    exact Or.inl (by omega)

private theorem fifth_eight_source (y v c : Nat) (dst : List Nat)
    (hv : v≤18) (hc : c≤1) (hy : y=9 ∨ y=18)
    (hy9 : y=9 → (v+c)/10=0)
    (he : partialEdgeB 40 [2,0,4,3,y,v] dst c=true)
    (hout : dst.getD 4 0=8) :
    y=18 ∧ v=9 ∧ c=0 := by
  have e := phase40_sixth_coordinate y v c dst he
  rw [hout] at e
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hy with h9 | h18
  · have hz := hy9 h9
    rw [h9,hz] at e
    change 8=v%10+9 at e
    omega
  · rw [h18] at e
    change 8=(v+1)%10+(18+(v+c)/10)%10 at e
    rcases bits with h0 | h1
    · rw [h0] at e
      exact ⟨h18,by omega,by omega⟩
    · rw [h1] at e
      omega

/-- The original43 third10 branch has fourth between1 and4. The sole
larger candidate would give opposite actual source carries on a moving40
nine, together with the matching actual target carry. -/
theorem caps_phase43_twelve_ten_fourth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 3=[11,12,10]) :
    1≤(rows.getD (b+43) []).getD 3 0 ∧
      (rows.getD (b+43) []).getD 3 0≤4 := by
  have hsecond : (rows.getD (b+43) []).getD 1 0=12 := by
    have hp := congrArg (fun P : List Nat => P.getD 1 0) h43
    simpa only [getD_take_lt (rows.getD (b+43) []) 3 1 (by decide)] using hp
  obtain ⟨h40,ha41,_,ha42⟩ :=
    Terminal43TwelveHistory.caps_phase43_second_twelve_history
      width rows hc b hb hsecond
  exact caps_fourth_bounds_of_earlier_history
    width rows hc b hb h43 h40 ha41 ha42

/-- Compatibility projection of the stronger original43 fourth bound. -/
theorem caps_phase43_twelve_ten_fourth_le_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 3=[11,12,10]) :
    (rows.getD (b+43) []).getD 3 0≤4 := by
  exact (caps_phase43_twelve_ten_fourth_bounds width rows hc b hb h43).2

/-- The original43 prefix[11,12,14,10] has fifth13 or14.
The possible fifth12 would force an actual moving40 zero-case nine tail.
No B14, D-family or independently chosen inward carry is assumed. -/
theorem caps_phase43_fourteen_ten_fifth_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 4=[11,12,14,10]) :
    (rows.getD (b+43) []).getD 4 0=13 ∨
      (rows.getD (b+43) []).getD 4 0=14 := by
  have hw6 := caps_width_six width rows hc
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let y := (Q 40).getD 4 0
  let v40 := (Q 40).getD 5 0
  let v := (Q 41).getD 4 0
  let s := (Q 42).getD 4 0
  let w := (Q 43).getD 4 0
  change w=13 ∨ w=14
  obtain ⟨p42,p41,hc41,p40,hy,hy9⟩ :=
    Terminal43BTenCut.caps_phase43_fourteen_ten_history width rows hc b hb h43
  change (Q 42).take 4=[4,8,15,4] at p42
  change (Q 41).take 4=[2,4,7,12] at p41
  change c 41 4=0 at hc41
  change (Q 40).take 4=[2,0,4,3] at p40
  change y=9 ∨ y=18 at hy
  change y=9 → c 40 5=0 at hy9
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have p40five : (Q 40).take 5=[2,0,4,3,y] := by
    rw [take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),
      p40] <;> rfl
  have p40six : (Q 40).take 6=[2,0,4,3,y,v40] := by
    rw [take_succ_getD (Q 40) 5 (by have := hlen 40 (by decide); omega),
      p40five] <;> rfl
  have e40 := caps_window_partial_edge width rows hc b hb
    40 (by decide) 6 (by decide) hw6
  change partialEdgeB 40 ((Q 40).take 6) ((Q 41).take 5) (c 40 6)=true at e40
  rw [p40six] at e40
  have g40 := partial_bounds 40 _ _ _ e40
  have step40 := high_carry_step (b+40) (Q 40) 5
    (by have := hlen 40 (by decide); omega)
  change c 40 5=(v40+c 40 6)/10 at step40
  have hz40 : y=9 → (v40+c 40 6)/10=0 := by
    intro h
    exact step40.symm.trans (hy9 h)
  have large := b_history_forces_large41 y v40 (c 40 6)
    ((Q 41).take 5) (g40.1 _ (by simp)) g40.2 hy hz40 e40
  have large41 : 8≤v := by
    simpa only [getD_take_lt (Q 41) 5 4 (by decide)] using large
  have p41five : (Q 41).take 5=[2,4,7,12,v] := by
    rw [take_succ_getD (Q 41) 4 (by have := hlen 41 (by decide); omega),
      p41] <;> rfl
  have p42five : (Q 42).take 5=[4,8,15,4,s] := by
    rw [take_succ_getD (Q 42) 4 (by have := hlen 42 (by decide); omega),
      p42] <;> rfl
  have e41 := caps_window_partial_edge width rows hc b hb
    41 (by decide) 5 (by decide) hw5
  change partialEdgeB 41 ((Q 41).take 5) ((Q 42).take 5) (c 41 5)=true at e41
  rw [p41five] at e41
  have g41 := partial_bounds 41 _ _ _ e41
  have output41 : s=(v+1)%10+(v+c 41 5)%10 := by
    have h := phase41_fifth_coordinate v (c 41 5) ((Q 42).take 5) e41
    simpa only [getD_take_lt (Q 42) 5 4 (by decide)] using h
  have step41 := high_carry_step (b+41) (Q 41) 4
    (by have := hlen 41 (by decide); omega)
  change c 41 4=(v+c 41 5)/10 at step41
  rw [hc41] at step41
  have e42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true at e42
  rw [p42five] at e42
  have g42 := partial_bounds 42 _ _ _ e42
  have output42 : w=s%10+(4+(s+c 42 5)/10)%10 := by
    have h := phase42_fifth_coordinate s (c 42 5) ((Q 43).take 5) e42
    simpa only [getD_take_lt (Q 43) 5 4 (by decide)] using h
  have final := fifth_domain_or_exception v (c 41 5) s (c 42 5) w
    large41 g41.2 g42.2 step41.symm output41 output42
  rcases final with hgood | ⟨hv8,hc415⟩
  · exact hgood
  · exfalso
    have out8 : ((Q 41).take 5).getD 4 0=8 := by
      simpa only [getD_take_lt (Q 41) 5 4 (by decide)] using hv8
    obtain ⟨hy18,hv409,hc406⟩ := fifth_eight_source
      y v40 (c 40 6) ((Q 41).take 5)
      (g40.1 _ (by simp)) g40.2 hy hz40 e40 out8
    have exact40 : (Q 40).take 6=[2,0,4,3,18,9] := by
      rw [p40six,hy18,hv409]
    have low : lowCarry (b+40) (Q 40) 6=1 := by
      unfold lowCarry
      rw [exact40]
      have bound := leftLow_le_one (b+40) (cut (b+40))
      have bits : leftLow (b+40) (cut (b+40))=0 ∨
          leftLow (b+40) (cut (b+40))=1 := by omega
      rcases bits with h | h <;> rw [h] <;> rfl
    have full := caps_edge_at width rows hc (b+40) (by omega)
    have next : (b+40+1)%240=b+41 := by
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    rw [next] at full
    change edgeB width (b+40) (Q 40) (Q 41)=true at full
    have ports : clock (b+40)=1 ∧ advance (b+40)=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact MovingNineTail.moving_nine_tail_impossible
      width (b+40) (b+41) (Q 40) (Q 41) 6 full ports.1 ports.2
      (by decide) hw6 hv409 low hc406 hc415

#print axioms caps_phase43_twelve_ten_fourth_bounds
#print axioms caps_phase43_twelve_ten_fourth_le_four
#print axioms caps_phase43_fourteen_ten_fifth_domain
end W20ScalarT240.Terminal43TwelvePrefixBounds
