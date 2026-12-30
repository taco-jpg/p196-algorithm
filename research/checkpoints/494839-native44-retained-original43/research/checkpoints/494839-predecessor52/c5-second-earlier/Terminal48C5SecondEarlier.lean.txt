import P196.W20ScalarT240.Terminal48C5Earlier
import P196.W20ScalarT240.Terminal43TenSixHistory

/-!
Second C5 profile continued through the SAME40/41/42 rows.
Actual source prefixes and suffix carries are shared across every edge.
No transition census or complete C5 exclusion is asserted.
SOURCE ONLY: canonical compilation, replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal48C5SecondEarlier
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

private theorem phase42_shapes (z x y v c : Nat)
    (hz : z≤18) (hx : x≤18) (hy : y≤18) (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,15,z,x,y,v] [11,10,6,8,15,8] c=true) :
    (z=0 ∨ z=9) ∧ (x=8 ∨ x=17) ∧
      (y=7 ∨ y=16) ∧ (v=1 ∨ v=10) := by
  have out := stationary_output 42 _ _ _ (by decide) he
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) out
  have e3 := congrArg (fun Q : List Nat => Q.getD 3 0) out
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) out
  have e5 := congrArg (fun Q : List Nat => Q.getD 5 0) out
  change (z+1)%10+(15+(z+(x+(y+(v+c)/10)/10)/10)/10)%10=6 at e2
  change (x+(z+1)/10)%10+(z+(x+(y+(v+c)/10)/10)/10)%10=8 at e3
  change (y+(x+(z+1)/10)/10)%10+(x+(y+(v+c)/10)/10)%10=15 at e4
  change (v+(y+(x+(z+1)/10)/10)/10)%10+(y+(v+c)/10)%10=8 at e5
  have h5 : (v+c)/10≤1 := by omega
  have h4 : (y+(v+c)/10)/10≤1 := by omega
  have h3 : (x+(y+(v+c)/10)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+(v+c)/10)/10)/10)/10≤1 := by omega
  have b5 : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  have b4 : (y+(v+c)/10)/10=0 ∨ (y+(v+c)/10)/10=1 := by omega
  have b3 : (x+(y+(v+c)/10)/10)/10=0 ∨
      (x+(y+(v+c)/10)/10)/10=1 := by omega
  have b2 : (z+(x+(y+(v+c)/10)/10)/10)/10=0 ∨
      (z+(x+(y+(v+c)/10)/10)/10)/10=1 := by omega
  have hz' : z=0 ∨ z=9 := by
    rcases b2 with h | h <;> rw [h] at e2 <;> omega
  have hx' : x=8 ∨ x=17 := by
    rcases hz' with rfl | rfl <;> rcases b3 with h | h <;>
      simp [h] at e3 <;> omega
  have hy' : y=7 ∨ y=16 := by
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases b4 with h | h <;> simp [h] at e4 <;> omega
  have hv' : v=1 ∨ v=10 := by
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases hy' with rfl | rfl <;> rcases b5 with h | h <;>
      simp [h] at e5 <;> omega
  exact ⟨hz',hx',hy',hv'⟩

private theorem phase41_first_four (z x c Z X : Nat)
    (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (hZ : Z=0 ∨ Z=9) (hX : X=8 ∨ X=17)
    (he : partialEdgeB 41 [2,7,z,x] [4,15,Z,X] c=true) :
    (Z=0 ∧ z=10 ∧
      ((X=8 ∧ x=3 ∧ c=1) ∨ (X=17 ∧ x=8 ∧ c=0))) ∨
    (Z=9 ∧ z=9 ∧
      ((X=8 ∧ x=14 ∧ c=0) ∨ (X=17 ∧ x=18 ∧ c=1))) ∨
    (Z=9 ∧ z=14 ∧
      ((X=8 ∧ x=13 ∧ c=1) ∨ (X=17 ∧ x=18 ∧ c=0))) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) out
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) out
  have e3 := congrArg (fun Q : List Nat => Q.getD 3 0) out
  change 7+(7+(z+(x+c)/10)/10)%10=15 at e1
  change z%10+(z+(x+c)/10)%10=Z at e2
  change (x+z/10)%10+(x+c)%10=X at e3
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have b3 : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have hone : (z+(x+c)/10)/10=1 := by omega
  rcases hZ with rfl | rfl
  · have hz10 : z=10 := by
      rcases b3 with h | h <;> rw [h] at e2 hone <;> omega
    subst z
    have hzero : (x+c)/10=0 := by omega
    refine Or.inl ⟨rfl,rfl,?_⟩
    rcases hX with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega⟩
    · exact Or.inr ⟨rfl,by omega,by omega⟩
  · have hz' : z=9 ∨ z=14 := by
      rcases b3 with h | h <;> rw [h] at e2 hone <;> omega
    rcases hz' with rfl | rfl
    · have hcarry : (x+c)/10=1 := by omega
      refine Or.inr (Or.inl ⟨rfl,rfl,?_⟩)
      rcases hX with rfl | rfl
      · exact Or.inl ⟨rfl,by omega,by omega⟩
      · exact Or.inr ⟨rfl,by omega,by omega⟩
    · have hcarry : (x+c)/10=1 := by omega
      refine Or.inr (Or.inr ⟨rfl,rfl,?_⟩)
      rcases hX with rfl | rfl
      · exact Or.inl ⟨rfl,by omega,by omega⟩
      · exact Or.inr ⟨rfl,by omega,by omega⟩

private theorem coordinates40 (x y v w c : Nat) (dst : List Nat)
    (he : partialEdgeB 40 [2,0,7,x,y,v,w] dst c=true) :
    dst.getD 2 0=x%10+(7+(x+(y+(v+(w+c)/10)/10)/10)/10)%10 ∧
    dst.getD 3 0=(y+x/10)%10+(x+(y+(v+(w+c)/10)/10)/10)%10 ∧
    dst.getD 4 0=(v+(y+x/10)/10)%10+(y+(v+(w+c)/10)/10)%10 ∧
    dst.getD 5 0=(w+(v+(y+x/10)/10)/10)%10+(v+(w+c)/10)%10 := by
  have out := moving_output 40 _ _ _ (by decide) he
  rw [←out]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase40_first_bounds (x y v w c Z X Y V : Nat)
    (hx : x≤18) (hy : y≤18) (hv : v≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,7,x,y,v,w] [2,7,Z,X,Y,V] c=true) :
    (Z=9 → X≤12) ∧ (Z=14 → X≤17) := by
  obtain ⟨e2,e3,_,_⟩ := coordinates40 x y v w c _ he
  change Z=x%10+(7+(x+(y+(v+(w+c)/10)/10)/10)/10)%10 at e2
  change X=(y+x/10)%10+(x+(y+(v+(w+c)/10)/10)/10)%10 at e3
  have h6 : (w+c)/10≤1 := by omega
  have h5 : (v+(w+c)/10)/10≤1 := by omega
  have h4 : (y+(v+(w+c)/10)/10)/10≤1 := by omega
  have h3 : (x+(y+(v+(w+c)/10)/10)/10)/10≤1 := by omega
  have b3 : (x+(y+(v+(w+c)/10)/10)/10)/10=0 ∨
      (x+(y+(v+(w+c)/10)/10)/10)/10=1 := by omega
  have hlo : (y+x/10)%10<10 := Nat.mod_lt _ (by decide)
  constructor
  · intro hZ
    have hx' : x=2 ∨ x=11 := by
      rcases b3 with h | h <;> rw [hZ,h] at e2 <;> omega
    rcases hx' with rfl | rfl <;> omega
  · intro hZ
    have hx' : x=7 ∨ x=16 := by
      rcases b3 with h | h <;> rw [hZ,h] at e2 <;> omega
    rcases hx' with rfl | rfl <;> omega

private theorem phase40_ten_three_bound (x y v w c Y V : Nat)
    (hx : x≤18) (hy : y≤18) (hv : v≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,7,x,y,v,w] [2,7,10,3,Y,V] c=true) :
    Y≤10 := by
  obtain ⟨e2,e3,e4,_⟩ := coordinates40 x y v w c _ he
  change 10=x%10+(7+(x+(y+(v+(w+c)/10)/10)/10)/10)%10 at e2
  change 3=(y+x/10)%10+(x+(y+(v+(w+c)/10)/10)/10)%10 at e3
  change Y=(v+(y+x/10)/10)%10+(y+(v+(w+c)/10)/10)%10 at e4
  have h6 : (w+c)/10≤1 := by omega
  have h5 : (v+(w+c)/10)/10≤1 := by omega
  have h4 : (y+(v+(w+c)/10)/10)/10≤1 := by omega
  have h3 : (x+(y+(v+(w+c)/10)/10)/10)/10≤1 := by omega
  have b5 : (v+(w+c)/10)/10=0 ∨ (v+(w+c)/10)/10=1 := by omega
  have b4 : (y+(v+(w+c)/10)/10)/10=0 ∨
      (y+(v+(w+c)/10)/10)/10=1 := by omega
  have b3 : (x+(y+(v+(w+c)/10)/10)/10)/10=0 ∨
      (x+(y+(v+(w+c)/10)/10)/10)/10=1 := by omega
  have hx' : x=3 ∨ x=12 := by
    rcases b3 with h | h <;> rw [h] at e2 <;> omega
  have hy' : y=0 ∨ (y=9 ∧ (v+(w+c)/10)/10=1) := by
    rcases hx' with rfl | rfl <;>
      rcases b4 with h4' | h4' <;> rcases b5 with h5' | h5' <;>
      simp [h4',h5'] at e3 ⊢ <;> omega
  have hlo : (v+(y+x/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhi : (y+(v+(w+c)/10)/10)%10≤1 := by
    rcases hy' with rfl | ⟨rfl,h⟩
    · omega
    · rw [h] <;> decide
  omega

private theorem phase40_fourteen_thirteen_bounds (x y v w c Y V : Nat)
    (hx : x≤18) (hy : y≤18) (hv : v≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,7,x,y,v,w] [2,7,14,13,Y,V] c=true) :
    Y≤16 ∧ (Y=13 → 6≤V) := by
  obtain ⟨e2,e3,e4,e5⟩ := coordinates40 x y v w c _ he
  change 14=x%10+(7+(x+(y+(v+(w+c)/10)/10)/10)/10)%10 at e2
  change 13=(y+x/10)%10+(x+(y+(v+(w+c)/10)/10)/10)%10 at e3
  change Y=(v+(y+x/10)/10)%10+(y+(v+(w+c)/10)/10)%10 at e4
  change V=(w+(v+(y+x/10)/10)/10)%10+(v+(w+c)/10)%10 at e5
  have h6 : (w+c)/10≤1 := by omega
  have h5 : (v+(w+c)/10)/10≤1 := by omega
  have h4 : (y+(v+(w+c)/10)/10)/10≤1 := by omega
  have h3 : (x+(y+(v+(w+c)/10)/10)/10)/10≤1 := by omega
  have b5 : (v+(w+c)/10)/10=0 ∨ (v+(w+c)/10)/10=1 := by omega
  have b4 : (y+(v+(w+c)/10)/10)/10=0 ∨
      (y+(v+(w+c)/10)/10)/10=1 := by omega
  have b3 : (x+(y+(v+(w+c)/10)/10)/10)/10=0 ∨
      (x+(y+(v+(w+c)/10)/10)/10)/10=1 := by omega
  have hx' : x=7 ∨ x=16 := by
    rcases b3 with h | h <;> rw [h] at e2 <;> omega
  have hy' : y=6 ∨ y=15 := by
    rcases hx' with rfl | rfl <;> rcases b4 with h | h <;>
      simp [h] at e3 <;> omega
  have hlo : (v+(y+x/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhi : (y+(v+(w+c)/10)/10)%10≤7 := by
    rcases hy' with rfl | rfl <;> omega
  refine ⟨by omega,?_⟩
  intro hY
  rw [hY] at e4
  have hv' : v=7 ∨ v=16 := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      rcases b5 with h | h <;> simp [h] at e4 <;> omega
  have hhigh : 6≤(v+(w+c)/10)%10 := by
    rcases hv' with rfl | rfl <;> omega
  omega

private theorem phase40_ten_eight_bounds (x y v w c Y V : Nat)
    (hx : x≤18) (hy : y≤18) (hv : v≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,7,x,y,v,w] [2,7,10,8,Y,V] c=true) :
    (x=3 ∨ x=12) ∧ (y=5 ∨ y=14) ∧ 4≤Y ∧
      (Y=8 → (v=3 ∨ v=12) ∧ 2≤V ∧ (V=5 → w=2 ∨ w=11)) := by
  obtain ⟨e2,e3,e4,e5⟩ := coordinates40 x y v w c _ he
  change 10=x%10+(7+(x+(y+(v+(w+c)/10)/10)/10)/10)%10 at e2
  change 8=(y+x/10)%10+(x+(y+(v+(w+c)/10)/10)/10)%10 at e3
  change Y=(v+(y+x/10)/10)%10+(y+(v+(w+c)/10)/10)%10 at e4
  change V=(w+(v+(y+x/10)/10)/10)%10+(v+(w+c)/10)%10 at e5
  have h6 : (w+c)/10≤1 := by omega
  have h5 : (v+(w+c)/10)/10≤1 := by omega
  have h4 : (y+(v+(w+c)/10)/10)/10≤1 := by omega
  have h3 : (x+(y+(v+(w+c)/10)/10)/10)/10≤1 := by omega
  have b6 : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have b5 : (v+(w+c)/10)/10=0 ∨ (v+(w+c)/10)/10=1 := by omega
  have b4 : (y+(v+(w+c)/10)/10)/10=0 ∨
      (y+(v+(w+c)/10)/10)/10=1 := by omega
  have b3 : (x+(y+(v+(w+c)/10)/10)/10)/10=0 ∨
      (x+(y+(v+(w+c)/10)/10)/10)/10=1 := by omega
  have hx' : x=3 ∨ x=12 := by
    rcases b3 with h | h <;> rw [h] at e2 <;> omega
  have hy' : y=5 ∨ y=14 := by
    rcases hx' with rfl | rfl <;> rcases b4 with h | h <;>
      simp [h] at e3 <;> omega
  have hhighY : 4≤(y+(v+(w+c)/10)/10)%10 := by
    rcases hy' with rfl | rfl <;> omega
  refine ⟨hx',hy',by omega,?_⟩
  intro hY
  rw [hY] at e4
  have hv' : v=3 ∨ v=12 := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      rcases b5 with h | h <;> simp [h] at e4 <;> omega
  have hhighV : 2≤(v+(w+c)/10)%10 := by
    rcases hv' with rfl | rfl <;> omega
  refine ⟨hv',by omega,?_⟩
  intro hV
  rw [hV] at e5
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    rcases hv' with rfl | rfl <;> rcases b6 with h | h <;>
    simp [h] at e5 <;> omega

private theorem phase41_ten_three_fifth (y c Y : Nat)
    (hy : y≤18) (hc : c≤1) (hY : Y=7 ∨ Y=16)
    (hin : (y+c)/10=1)
    (he : partialEdgeB 41 [2,7,10,3,y] [4,15,0,8,Y] c=true) :
    13≤y := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 4 0) out
  change y%10+(y+c)%10=Y at e
  rcases hY with rfl | rfl <;> omega

private theorem phase41_fourteen_thirteen_fifth (y c Y : Nat)
    (hy : y≤18) (hc : c≤1) (hY : Y=7 ∨ Y=16)
    (hin : (y+c)/10=1)
    (he : partialEdgeB 41 [2,7,14,13,y] [4,15,9,8,Y] c=true) :
    (y=13 ∧ c=0 ∧ Y=7) ∨ (y=17 ∧ c=1 ∧ Y=16) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 4 0) out
  change (y+1)%10+(y+c)%10=Y at e
  rcases hY with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase41_fourteen_thirteen_sixth (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hV : V=1 ∨ V=10)
    (hin : (v+c)/10=0)
    (he : partialEdgeB 41 [2,7,14,13,13,v] [4,15,9,8,7,V] c=true) :
    v≤4 := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 5 0) out
  change (v+1)%10+(v+c)%10=V at e
  rcases hV with rfl | rfl <;> omega

private theorem phase41_ten_eight_fifth (y c Y : Nat)
    (hy : y≤18) (hc : c≤1) (hY : Y=7 ∨ Y=16)
    (hin : (y+c)/10=0)
    (he : partialEdgeB 41 [2,7,10,8,y] [4,15,0,17,Y] c=true) :
    (y=3 ∧ c=1 ∧ Y=7) ∨ (y=8 ∧ c=0 ∧ Y=16) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 4 0) out
  change y%10+(y+c)%10=Y at e
  rcases hY with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase41_ten_eight_sixth (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hV : V=1 ∨ V=10)
    (hin : (v+c)/10=0)
    (he : partialEdgeB 41 [2,7,10,8,8,v] [4,15,0,17,16,V] c=true) :
    (v=0 ∧ c=1 ∧ V=1) ∨ (v=5 ∧ c=0 ∧ V=10) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 5 0) out
  change v%10+(v+c)%10=V at e
  rcases hV with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  rw [take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  rw [take_succ_getD Q 5 (by omega),five_prefix Q (by omega)] <;> rfl

private theorem seven_prefix (Q : List Nat) (hQ : 7≤Q.length) :
    Q.take 7=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,
      Q.getD 5 0,Q.getD 6 0] := by
  rw [take_succ_getD Q 6 (by omega),six_prefix Q (by omega)] <;> rfl

/-- The second C5-shaped original43 prefix fixes SAME41/42 six-prefixes.
The remaining original40 coefficients are necessary alternatives only. -/
theorem caps_phase43_c5_second_history
    (width : Nat) (rows : List (List Nat)) (hw7 : 7≤width)
    (hc : capsB width rows=true) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 6=[11,10,6,8,15,8]) :
    let Q (s : Nat) := rows.getD (b+s) []
    (Q 41).take 6=[2,7,10,8,8,5] ∧ highCarry (b+41) (Q 41) 6=0 ∧
    (Q 42).take 6=[4,15,0,17,16,10] ∧ (Q 40).take 3=[2,0,7] ∧
    ((Q 40).getD 3 0=3 ∨ (Q 40).getD 3 0=12) ∧
    ((Q 40).getD 4 0=5 ∨ (Q 40).getD 4 0=14) ∧
    ((Q 40).getD 5 0=3 ∨ (Q 40).getD 5 0=12) ∧
    ((Q 40).getD 6 0=2 ∨ (Q 40).getD 6 0=11) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s j : Nat) := (Q s).getD j 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 43).take 6=[11,10,6,8,15,8] at h43
  have h43three : (Q 43).take 3=[11,10,6] := by
    have hh := congrArg (fun P : List Nat => P.take 3) h43
    rw [List.take_take] at hh
    exact hh
  obtain ⟨h40three,ha41,hc41two,ha42,hz42common⟩ :=
    Terminal43TenSixHistory.caps_phase43_ten_six_history width rows hc b hb h43three
  change (Q 40).take 3=[2,0,7] at h40three
  change a 41 1=7 at ha41
  change a 42 1=15 at ha42
  have hlen (s : Nat) (hs : s≤43) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p4 (s : Nat) (hs : s≤43) :
      (Q s).take 4=[a s 0,a s 1,a s 2,a s 3] :=
    four_prefix (Q s) (by have := hlen s hs; omega)
  have p5 (s : Nat) (hs : s≤43) :
      (Q s).take 5=[a s 0,a s 1,a s 2,a s 3,a s 4] :=
    five_prefix (Q s) (by have := hlen s hs; omega)
  have p6 (s : Nat) (hs : s≤43) :
      (Q s).take 6=[a s 0,a s 1,a s 2,a s 3,a s 4,a s 5] :=
    six_prefix (Q s) (by have := hlen s hs; omega)
  have p7 (s : Nat) (hs : s≤43) :
      (Q s).take 7=[a s 0,a s 1,a s 2,a s 3,a s 4,a s 5,a s 6] :=
    seven_prefix (Q s) (by have := hlen s hs; omega)
  have edge (s : Nat) (hs : s≤42) (k : Nat) (hk0 : 0<k) (hk7 : k≤7) :
      partialEdgeB s ((Q s).take k) ((Q (s+1)).take (k-advance s)) (c s k)=true :=
    caps_window_partial_edge width rows hc b hb s (by omega) k hk0 (by omega)
  have inlet (s : Nat) (hs : s≤42) (k : Nat) (hk0 : 0<k) (hk7 : k≤7) :
      c s k≤1 := (partial_bounds s _ _ _ (edge s hs k hk0 hk7)).2
  have val (s : Nat) (hs : s≤42) (j : Nat) (hj : j<7) : a s j≤18 := by
    have ee := edge s hs 7 (by decide) (by decide)
    rw [p7 s (by omega)] at ee
    have gg := (partial_bounds s _ _ _ ee).1
    have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact gg _ (by simp)
  have step (s : Nat) (hs : s≤42) (j : Nat) (hj : j<7) :
      c s j=(a s j+c s (j+1))/10 :=
    high_carry_step (b+s) (Q s) j (by have := hlen s (by omega); omega)
  have heads : a 41 0=2 ∧ a 42 0=4 := by
    have h41 := caps_head_bulk_except45 width rows hc (b+41) (by omega) (by omega)
    have h42 := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
    have ports :
        (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
        (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h41.trans ports.1,h42.trans ports.2⟩
  have p40seven : (Q 40).take 7=[2,0,7,a 40 3,a 40 4,a 40 5,a 40 6] := by
    rw [take_succ_getD (Q 40) 6 (by have := hlen 40 (by decide); omega),
      take_succ_getD (Q 40) 5 (by have := hlen 40 (by decide); omega),
      take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),
      take_succ_getD (Q 40) 3 (by have := hlen 40 (by decide); omega),h40three] <;> rfl
  have e40 := edge 40 (by decide) 7 (by decide) (by decide)
  change partialEdgeB 40 ((Q 40).take 7) ((Q 41).take 6) (c 40 7)=true at e40
  rw [p40seven,p6 41 (by decide),heads.1,ha41] at e40
  have e42 := edge 42 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true at e42
  rw [p6 42 (by decide),heads.2,ha42,h43] at e42
  obtain ⟨hz42cases,hx42cases,hy42cases,hv42cases⟩ := phase42_shapes
    (a 42 2) (a 42 3) (a 42 4) (a 42 5) (c 42 6)
    (val 42 (by decide) 2 (by decide)) (val 42 (by decide) 3 (by decide))
    (val 42 (by decide) 4 (by decide)) (val 42 (by decide) 5 (by decide))
    (inlet 42 (by decide) 6 (by decide) (by decide)) e42
  have e41four := edge 41 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 41 ((Q 41).take 4) ((Q 42).take 4) (c 41 4)=true at e41four
  rw [p4 41 (by decide),p4 42 (by decide),heads.1,heads.2,ha41,ha42] at e41four
  have choices41 := phase41_first_four (a 41 2) (a 41 3) (c 41 4) (a 42 2) (a 42 3)
    (val 41 (by decide) 2 (by decide)) (val 41 (by decide) 3 (by decide))
    (inlet 41 (by decide) 4 (by decide) (by decide)) hz42cases hx42cases e41four
  have bounds40 := phase40_first_bounds
    (a 40 3) (a 40 4) (a 40 5) (a 40 6) (c 40 7)
    (a 41 2) (a 41 3) (a 41 4) (a 41 5)
    (val 40 (by decide) 3 (by decide)) (val 40 (by decide) 4 (by decide))
    (val 40 (by decide) 5 (by decide)) (val 40 (by decide) 6 (by decide))
    (inlet 40 (by decide) 7 (by decide) (by decide)) e40
  have three41 :
      (a 41 2=10 ∧ a 41 3=3 ∧ c 41 4=1 ∧ a 42 2=0 ∧ a 42 3=8) ∨
      (a 41 2=10 ∧ a 41 3=8 ∧ c 41 4=0 ∧ a 42 2=0 ∧ a 42 3=17) ∨
      (a 41 2=14 ∧ a 41 3=13 ∧ c 41 4=1 ∧ a 42 2=9 ∧ a 42 3=8) := by
    rcases choices41 with ⟨hZ,hz,hxs⟩ | ⟨hZ,hz,hxs⟩ | ⟨hZ,hz,hxs⟩
    · rcases hxs with ⟨hX,hx,hc4⟩ | ⟨hX,hx,hc4⟩
      · exact Or.inl ⟨hz,hx,hc4,hZ,hX⟩
      · exact Or.inr (Or.inl ⟨hz,hx,hc4,hZ,hX⟩)
    · have hh := bounds40.1 hz
      rcases hxs with ⟨hX,hx,hc4⟩ | ⟨hX,hx,hc4⟩ <;> omega
    · have hh := bounds40.2 hz
      rcases hxs with ⟨hX,hx,hc4⟩ | ⟨hX,hx,hc4⟩
      · exact Or.inr (Or.inr ⟨hz,hx,hc4,hZ,hX⟩)
      · omega
  have e41five := edge 41 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 41 ((Q 41).take 5) ((Q 42).take 5) (c 41 5)=true at e41five
  rw [p5 41 (by decide),p5 42 (by decide),heads.1,heads.2,ha41,ha42] at e41five
  have e41six := edge 41 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 41 ((Q 41).take 6) ((Q 42).take 6) (c 41 6)=true at e41six
  rw [p6 41 (by decide),p6 42 (by decide),heads.1,heads.2,ha41,ha42] at e41six
  have step4 : c 41 4=(a 41 4+c 41 5)/10 := step 41 (by decide) 4 (by decide)
  have step5 : c 41 5=(a 41 5+c 41 6)/10 := step 41 (by decide) 5 (by decide)
  have selected41 : a 41 2=10 ∧ a 41 3=8 ∧ c 41 4=0 ∧
      a 42 2=0 ∧ a 42 3=17 := by
    rcases three41 with ⟨hz,hx,hc4,hZ,hX⟩ | ⟨hz,hx,hc4,hZ,hX⟩ |
      ⟨hz,hx,hc4,hZ,hX⟩
    · have ee41 := e41five
      rw [hz,hx,hZ,hX] at ee41
      have hin := step4
      rw [hc4] at hin
      have lower := phase41_ten_three_fifth (a 41 4) (c 41 5) (a 42 4)
        (val 41 (by decide) 4 (by decide))
        (inlet 41 (by decide) 5 (by decide) (by decide)) hy42cases hin.symm ee41
      have ee40 := e40
      rw [hz,hx] at ee40
      have upper := phase40_ten_three_bound
        (a 40 3) (a 40 4) (a 40 5) (a 40 6) (c 40 7) (a 41 4) (a 41 5)
        (val 40 (by decide) 3 (by decide)) (val 40 (by decide) 4 (by decide))
        (val 40 (by decide) 5 (by decide)) (val 40 (by decide) 6 (by decide))
        (inlet 40 (by decide) 7 (by decide) (by decide)) ee40
      omega
    · exact ⟨hz,hx,hc4,hZ,hX⟩
    · have ee41 := e41five
      rw [hz,hx,hZ,hX] at ee41
      have hin := step4
      rw [hc4] at hin
      have candidates := phase41_fourteen_thirteen_fifth (a 41 4) (c 41 5) (a 42 4)
        (val 41 (by decide) 4 (by decide))
        (inlet 41 (by decide) 5 (by decide) (by decide)) hy42cases hin.symm ee41
      have ee40 := e40
      rw [hz,hx] at ee40
      have bounds := phase40_fourteen_thirteen_bounds
        (a 40 3) (a 40 4) (a 40 5) (a 40 6) (c 40 7) (a 41 4) (a 41 5)
        (val 40 (by decide) 3 (by decide)) (val 40 (by decide) 4 (by decide))
        (val 40 (by decide) 5 (by decide)) (val 40 (by decide) 6 (by decide))
        (inlet 40 (by decide) 7 (by decide) (by decide)) ee40
      have selectedY : a 41 4=13 ∧ c 41 5=0 ∧ a 42 4=7 := by
        rcases candidates with hgood | ⟨hy,hc5,hY⟩
        · exact hgood
        · omega
      obtain ⟨hy,hc5,hY⟩ := selectedY
      have lower := bounds.2 hy
      have ee6 := e41six
      rw [hz,hx,hy,hZ,hX,hY] at ee6
      have hin6 := step5
      rw [hc5] at hin6
      have upper := phase41_fourteen_thirteen_sixth (a 41 5) (c 41 6) (a 42 5)
        (val 41 (by decide) 5 (by decide))
        (inlet 41 (by decide) 6 (by decide) (by decide)) hv42cases hin6.symm ee6
      omega
  obtain ⟨hz41,hx41,hc41four,hz42,hx42⟩ := selected41
  rw [hz41,hx41] at e40
  rw [hz41,hx41,hz42,hx42] at e41five
  have hin5 := step4
  rw [hc41four] at hin5
  have choicesY := phase41_ten_eight_fifth (a 41 4) (c 41 5) (a 42 4)
    (val 41 (by decide) 4 (by decide))
    (inlet 41 (by decide) 5 (by decide) (by decide)) hy42cases hin5.symm e41five
  obtain ⟨hx40,hy40,lowerY,more40⟩ := phase40_ten_eight_bounds
    (a 40 3) (a 40 4) (a 40 5) (a 40 6) (c 40 7) (a 41 4) (a 41 5)
    (val 40 (by decide) 3 (by decide)) (val 40 (by decide) 4 (by decide))
    (val 40 (by decide) 5 (by decide)) (val 40 (by decide) 6 (by decide))
    (inlet 40 (by decide) 7 (by decide) (by decide)) e40
  have selectedY : a 41 4=8 ∧ c 41 5=0 ∧ a 42 4=16 := by
    rcases choicesY with ⟨hy,hc5,hY⟩ | hgood
    · omega
    · exact hgood
  obtain ⟨hy41,hc41five,hy42⟩ := selectedY
  obtain ⟨hv40,lowerV,last40⟩ := more40 hy41
  rw [hz41,hx41,hy41,hz42,hx42,hy42] at e41six
  have hin6 := step5
  rw [hc41five] at hin6
  have choicesV := phase41_ten_eight_sixth (a 41 5) (c 41 6) (a 42 5)
    (val 41 (by decide) 5 (by decide))
    (inlet 41 (by decide) 6 (by decide) (by decide)) hv42cases hin6.symm e41six
  have selectedV : a 41 5=5 ∧ c 41 6=0 ∧ a 42 5=10 := by
    rcases choicesV with ⟨hv,hc6,hV⟩ | hgood
    · omega
    · exact hgood
  obtain ⟨hv41,hc41six,hv42⟩ := selectedV
  refine ⟨?_,hc41six,?_,h40three,hx40,hy40,hv40,last40 hv41⟩
  · rw [p6 41 (by decide),heads.1,ha41,hz41,hx41,hy41,hv41]
  · rw [p6 42 (by decide),heads.2,ha42,hz42,hx42,hy42,hv42]

/-- Original C5 supplies the width-seven premise. No actual49 premise
or independent choice of an inward carry is introduced. -/
theorem caps_phase48_c_five_second_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,3,14,10,5])
    (h43 : (rows.getD (b+43) []).take 6=[11,10,6,8,15,8]) :
    let Q (s : Nat) := rows.getD (b+s) []
    (Q 41).take 6=[2,7,10,8,8,5] ∧ highCarry (b+41) (Q 41) 6=0 ∧
    (Q 42).take 6=[4,15,0,17,16,10] ∧ (Q 40).take 3=[2,0,7] ∧
    ((Q 40).getD 3 0=3 ∨ (Q 40).getD 3 0=12) ∧
    ((Q 40).getD 4 0=5 ∨ (Q 40).getD 4 0=14) ∧
    ((Q 40).getD 5 0=3 ∨ (Q 40).getD 5 0=12) ∧
    ((Q 40).getD 6 0=2 ∨ (Q 40).getD 6 0=11) :=
  caps_phase43_c5_second_history width rows
    (Terminal48C5Earlier.caps_phase48_c_five_width_seven width rows hc b hb h48)
    hc b hb h43

#print axioms caps_phase43_c5_second_history
#print axioms caps_phase48_c_five_second_history
end W20ScalarT240.Terminal48C5SecondEarlier
