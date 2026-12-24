import P196.Boundaries.V3Junctions.RefillCompatibility.OuterSeventeenActual
import P196.Boundaries.V3Junctions.RefillDomain.OuterEighteenActual

/-! Source-compatible LEFT-port supply at the next producer.
The three intervening equalities are complete original raw splices, with
arbitrary RIGHT suffixes. Their remaining carries are computed from the
whole finite words; no independent temporal itinerary is prescribed. -/
namespace V3RefillCompatibility.OuterProducerPort
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.PairedPrefix V3ReturnContract.PrefixProjection
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem form_of_take (K : List Nat) (x y : Nat) (h : K.take 2=[x,y]) :
    K=x::y::K.drop 2 := by
  simpa only [h,List.cons_append,List.nil_append] using (List.take_append_drop 2 K).symm

private theorem actual_pair_target (t x y : Nat) (D K R : List Nat)
    (hJ : ∀ v ∈ x::y::D, v≤18) (hl : 2≤K.length)
    (hs : mwNextJ 10 (B t) (U t) (x::y::D) (V t) (C t)=
      U (t+1)++(K++R)) :
    pairImage t x y (norm 10 D.reverse (rightCarry t)).2=K.take 2 := by
  have ht := congrArg (fun w : List Nat => w.take 22) hs
  dsimp only at ht
  rw [raw_prefix22 t x y D hJ] at ht
  have hp : (pairLeftPort t x y (norm 10 D.reverse (rightCarry t)).2).length=20 := by
    have he := actual_exit t x y D hJ
    have hc := (background_hyp t (x::y::D) hJ).eJb_le
    unfold pairLeftPort
    split
    · rename_i ht
      rw [←he,even_left_port t _ ht hc]
      exact (background_sizes (t+1)).1
    · simp [leftPort,length_mwYU,norm_length,(background_sizes t).1]
  have hu := (background_sizes (t+1)).1
  have hr : (U (t+1)++(K++R)).take 22=U (t+1)++K.take 2 := by
    have h : 22=(U (t+1)).length+2 := by omega
    rw [h,List.take_append,List.take_append_of_le_length hl]
  rw [hr] at ht
  exact (List.append_inj ht (hp.trans hu.symm)).2

private theorem source_bound (x y : Nat) (D : List Nat)
    (hx : x≤18) (hy : y≤18) (hD : ∀ v ∈ D, v≤18) :
    ∀ v ∈ x::y::D, v≤18 := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hx
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact hy
    · exact hD v hv

private theorem remainder_bound (J : List Nat) (hJ : ∀ v ∈ J, v≤18) (c : Nat)
    (hc : c≤1) : (norm 10 (J.drop 2).reverse c).2≤1 := by
  apply norm_carry_le_one 10 (by decide) _ _ _ hc
  intro v hv
  exact hJ v (List.mem_of_mem_drop (List.mem_reverse.mp hv))

private theorem source_ten_port (x y : Nat) (D K R : List Nat)
    (hclass : x=6 ∨ x=8 ∨ x=5 ∧ (y=9 ∨ 15≤y))
    (hJ : ∀ v ∈ x::y::D, v≤18) (hK : ∀ v ∈ K, v≤18) (hl : 2≤K.length)
    (hs : mwNextJ 10 (B 10) (U 10) (x::y::D) (V 10) (C 10)=
      U 11++(K++R)) :
    mweJb 10 (B 11) (U 11) K (V 11) (C 11)=
      P8UniversalPump.highCarry (phase 11) := by
  have hx := hJ x (by simp)
  have hy := hJ y (by simp)
  have hD : ∀ v ∈ D.reverse, v≤18 := by
    intro v hv; exact hJ v (by simp [List.mem_reverse.mp hv])
  have he := norm_carry_le_one 10 (by decide) D.reverse (rightCarry 10) hD (rightCarry_le 10)
  let e := (norm 10 D.reverse (rightCarry 10)).2
  let z := y%10+x+(y+e)/10
  have he1 : e≤1 := he
  have hr : (y+e)/10≤1 := by omega
  have hx0 : x≤8 := by rcases hclass with h | h | ⟨h,_⟩ <;> omega
  have hq : (x+(y+e)/10)/10=0 := by omega
  have hm : (x+(y+e)/10)%10=x+(y+e)/10 := by omega
  have hu : mwcU 10 (B 10) (U 10)=0 := by decide +kernel
  have hU : (norm 10 (U 10).reverse 0).1.headD 0=4 := by decide +kernel
  have hp := actual_pair_target 10 x y D K R hJ hl hs
  have hp' : [x+4,z]=K.take 2 := by
    simpa only [pairImage,pairExit,Nat.reduceMod,if_true,hu,Nat.add_zero,
      Nat.div_eq_of_lt (show x<10 by omega),Nat.mod_eq_of_lt (show x<10 by omega),
      e,hq,hU,hm,z,Nat.add_assoc] using hp
  have hform := form_of_take K (x+4) z hp'.symm
  have hc := remainder_bound K hK (rightCarry 11) (rightCarry_le 11)
  have hz := hK z (by rw [hform]; simp)
  have hj := actual_exit 11 (x+4) z (K.drop 2) (by simpa only [←hform] using hK)
  rw [←hform] at hj
  have hh : P8UniversalPump.highCarry (phase 11)=1 := by decide +kernel
  rw [hj,hh]
  unfold pairExit
  rcases hclass with rfl | rfl | ⟨rfl,hyc⟩
  · omega
  · omega
  · have hz10 : 10≤z := by
      rcases hyc with rfl | hy15
      · dsimp [z]; omega
      · have hydiv : (y+e)/10=1 := by omega
        have hymod : y%10=y-10 := by omega
        dsimp [z]
        rw [hydiv,hymod]
        omega
    omega

private theorem twelve_image_class (z e : Nat) (hz0 : 7≤z) (hz1 : z≤16) (he : e≤1) :
    let x := 5+(z+e)/10
    let y := (z+1)%10+(z+e)%10
    x=6 ∨ x=5 ∧ (y=9 ∨ 15≤y) := by
  dsimp only
  by_cases hq : 10≤z+e
  · left; omega
  · right
    have hz9 : z≤9 := by omega
    refine ⟨by omega,?_⟩
    by_cases hz : z=9
    · left; subst z; omega
    · right
      have h0 : (z+1)%10=z+1 := by omega
      have h1 : (z+e)%10=z+e := by omega
      rw [h0,h1]
      omega

/-- Every complete source-derived head17 branch supplies the next
producer's first odd LEFT port, after its three actual intervening raw
splices. No future RIGHT port, recurring source, or cycle is asserted. -/
theorem seventeen_supplies_producer_port (y : Nat) (D K1 K2 K3 R0 R1 R2 : List Nat)
    (hy : y≤15) (hD : ∀ v ∈ D, v≤18)
    (hK1 : ∀ v ∈ K1, v≤18) (hK2 : ∀ v ∈ K2, v≤18) (hK3 : ∀ v ∈ K3, v≤18)
    (hl1 : 2≤K1.length) (hl2 : 2≤K2.length) (hl3 : 2≤K3.length)
    (hs0 : mwNextJ 10 (B 8) (U 8) (17::y::D) (V 8) (C 8)=U 9++(K1++R0))
    (hs1 : mwNextJ 10 (B 9) (U 9) K1 (V 9) (C 9)=U 10++(K2++R1))
    (hs2 : mwNextJ 10 (B 10) (U 10) K2 (V 10) (C 10)=U 11++(K3++R2)) :
    mweJb 10 (B 11) (U 11) K3 (V 11) (C 11)=
      P8UniversalPump.highCarry (phase 11) := by
  let z := V3RefillCompatibility.OuterSeventeenStep.evenNeighbor y D
  have hshape := (V3RefillCompatibility.OuterSeventeenActual.actual_successor_port y D K1 R0 hy hD hK1 hl1 hs0).1
  have hform : K1=12::z::K1.drop 2 := form_of_take K1 12 z hshape
  have hz := V3RefillCompatibility.OuterSeventeenStep.seventeen_pair_prefix y D hy hD
  have hz0 : 7≤z := hz.2.1
  have hz1 : z≤16 := hz.2.2.1
  let e := (norm 10 (K1.drop 2).reverse (rightCarry 9)).2
  have he : e≤1 := remainder_bound K1 hK1 _ (rightCarry_le 9)
  have hp := actual_pair_target 9 12 z (K1.drop 2) K2 R1
    (by simpa only [←hform] using hK1) hl2 (by simpa only [←hform] using hs1)
  have hu : mwcU 10 (B 9) (U 9)=1 := by decide +kernel
  have hr : (z+e)/10≤1 := by omega
  have hm : (12+(z+e)/10)%10=2+(z+e)/10 := by omega
  let x := 5+(z+e)/10
  let v := (z+1)%10+(z+e)%10
  have hp' : [x,v]=K2.take 2 := by
    simpa [pairImage,pairExit,hu,e,hm,x,v,←Nat.add_assoc] using hp
  have hf2 := form_of_take K2 x v hp'.symm
  have hc : x=6 ∨ x=8 ∨ x=5 ∧ (v=9 ∨ 15≤v) := by
    rcases twelve_image_class z e hz0 hz1 he with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  exact source_ten_port x v (K2.drop 2) K3 R2 hc
    (by simpa only [←hf2] using hK2) hK3 hl3 (by simpa only [←hf2] using hs2)

/-- The complementary large-neighbor head18 branch supplies the same
actual producer port. All finite suffixes and intervening raw equations
remain explicit; no independently selected carry is used. -/
theorem eighteen_supplies_producer_port (y : Nat) (D K1 K2 K3 R0 R1 R2 : List Nat)
    (hy0 : 16≤y) (hy1 : y≤18) (hD : ∀ v ∈ D, v≤18)
    (hK1 : ∀ v ∈ K1, v≤18) (hK2 : ∀ v ∈ K2, v≤18) (hK3 : ∀ v ∈ K3, v≤18)
    (hl1 : 2≤K1.length) (hl2 : 2≤K2.length) (hl3 : 2≤K3.length)
    (hs0 : mwNextJ 10 (B 8) (U 8) (18::y::D) (V 8) (C 8)=U 9++(K1++R0))
    (hs1 : mwNextJ 10 (B 9) (U 9) K1 (V 9) (C 9)=U 10++(K2++R1))
    (hs2 : mwNextJ 10 (B 10) (U 10) K2 (V 10) (C 10)=U 11++(K3++R2)) :
    mweJb 10 (B 11) (U 11) K3 (V 11) (C 11)=
      P8UniversalPump.highCarry (phase 11) := by
  have hshape := (V3RefillDomain.OuterEighteenActual.actual_successor_port y D K1 R0 hy0 hy1 hD hK1 hl1 hs0).1
  have hform := form_of_take K1 13 y hshape
  let e := (norm 10 (K1.drop 2).reverse (rightCarry 9)).2
  have he : e≤1 := remainder_bound K1 hK1 _ (rightCarry_le 9)
  have hp := actual_pair_target 9 13 y (K1.drop 2) K2 R1
    (by simpa only [←hform] using hK1) hl2 (by simpa only [←hform] using hs1)
  have hu : mwcU 10 (B 9) (U 9)=1 := by decide +kernel
  have hr : (y+e)/10=1 := by omega
  let v := (y+1)%10+(y+e)%10
  have hp' : [8,v]=K2.take 2 := by
    simpa only [pairImage,pairExit,Nat.reduceMod,if_false,hu,e,hr,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,v] using hp
  have hf2 := form_of_take K2 8 v hp'.symm
  exact source_ten_port 8 v (K2.drop 2) K3 R2 (Or.inr (Or.inl rfl))
    (by simpa only [←hf2] using hK2) hK3 hl3 (by simpa only [←hf2] using hs2)

#print axioms seventeen_supplies_producer_port
#print axioms eighteen_supplies_producer_port
end V3RefillCompatibility.OuterProducerPort
