import P196.Boundaries.V3Junctions.ReturnContract.OuterPort
import P196.Boundaries.V3Junctions.ReturnContract.PrefixProjection

/-! The rejected head16 branch of the actual producer/refill block.
Every later inlet in the original-splice theorem is computed from its
complete bounded remainder. No returning head itinerary is postulated. -/
namespace V3ReturnContract.Continuation
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3ReturnContract.PrefixProjection V3ReturnContract.OuterPort
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def headImage (t x e : Nat) : Nat :=
  if t%2=0 then
    (x+mwcU 10 (B t) (U t))%10+
      (norm 10 (U t).reverse ((x+e)/10)).1.headD 0
  else (x+mwcU 10 (B t) (U t))%10+(x+e)%10

def headPort (t x e : Nat) : List Nat :=
  if t%2=0 then evenLeftPort t ((x+e)/10)
  else leftPort t ((x+e)/10)

def actualHeadInlet (t : Nat) (J : List Nat) : Nat :=
  (norm 10 J.tail.reverse (rightCarry t)).2

private theorem actual_head_inlet_le (t : Nat) (J : List Nat)
    (hJ : ∀ v ∈ J, v≤18) : actualHeadInlet t J≤1 := by
  apply norm_carry_le_one 10 (by decide) _ _ _ (rightCarry_le t)
  intro v hv
  exact hJ v (List.mem_of_mem_tail (List.mem_reverse.mp hv))

private theorem pair_port_length (t x y : Nat) (A : List Nat)
    (hJ : ∀ v ∈ x::y::A, v≤18) :
    (pairLeftPort t x y (norm 10 A.reverse (rightCarry t)).2).length=20 := by
  have he := actual_exit t x y A hJ
  have hb := (background_hyp t (x::y::A) hJ).eJb_le
  unfold pairLeftPort
  split
  · rename_i ht
    rw [←he,even_left_port t _ ht hb]
    exact (background_sizes (t+1)).1
  · simp [leftPort,norm_length,length_mwYU,(background_sizes t).1]

private theorem actual_head_step (t : Nat) (J K R : List Nat)
    (hJ : ∀ v ∈ J, v≤18) (hlen : 2≤J.length) (hK : K≠[])
    (hs : mwNextJ 10 (B t) (U t) J (V t) (C t)=
      U (t+1)++(K++R)) :
    headPort t (J.headD 0) (actualHeadInlet t J)=U (t+1) ∧
      headImage t (J.headD 0) (actualHeadInlet t J)=K.headD 0 := by
  cases J with
  | nil => simp at hlen
  | cons x A =>
    cases A with
    | nil => simp at hlen
    | cons y A =>
      have ht := congrArg (fun w : List Nat => w.take 22) hs
      dsimp only at ht
      rw [raw_prefix22 t x y A hJ] at ht
      have hu := (background_sizes (t+1)).1
      have hr : (U (t+1)++(K++R)).take 22=U (t+1)++(K++R).take 2 := by
        have h : 22=(U (t+1)).length+2 := by omega
        rw [h,List.take_append]
      rw [hr] at ht
      have hparts := List.append_inj ht ((pair_port_length t x y A hJ).trans hu.symm)
      constructor
      · simpa only [headPort,pairLeftPort,pairExit,actualHeadInlet,
          List.headD_cons,List.tail_cons,List.reverse_cons,norm_append,norm_cons,norm_nil]
          using hparts.1
      · have hh := congrArg (fun w : List Nat => w.headD 0) hparts.2
        cases K with
        | nil => exact False.elim (hK rfl)
        | cons z D =>
          by_cases hpar : t%2=0
          · simpa [headImage,pairImage,pairExit,actualHeadInlet,hpar,
              List.reverse_cons,norm_append,norm_cons,norm_nil] using hh
          · simpa [headImage,pairImage,pairExit,actualHeadInlet,hpar,
              List.reverse_cons,norm_append,norm_cons,norm_nil] using hh

/-- One head16 source cannot pass the phase11 LEFT port after its actual
three head updates, even allowing all binary remainder exits. -/
theorem head16_arithmetic : ∀ e₀ e₁ e₂ e₃ : Fin 2,
    let x₁ := headImage 8 16 e₀.val
    let x₂ := headImage 9 x₁ e₁.val
    let x₃ := headImage 10 x₂ e₂.val
    headPort 11 x₃ e₃.val≠U 12 := by
  decide +kernel

/-- Complete original splices are used at every edge. The extra right
suffix is arbitrary, allowing variable RIGHT trims without changing the
actual head update. All remaining words and carries stay explicit. -/
theorem head16_no_four_splices (J R : Nat→List Nat)
    (hb : ∀ i, i≤3 → ∀ v ∈ J i, v≤18)
    (hl : ∀ i, i≤4 → 2≤(J i).length)
    (hs : ∀ i, i<4 →
      mwNextJ 10 (B (8+i)) (U (8+i)) (J i) (V (8+i)) (C (8+i))=
        U (9+i)++(J (i+1)++R i))
    (hhead : (J 0).headD 0=16) : False := by
  have hn : ∀ i, i≤4 → J i≠[] := by
    intro i hi hnil
    have h := hl i hi
    simp [hnil] at h
  have h₀ := actual_head_step 8 (J 0) (J 1) (R 0)
    (hb 0 (by omega)) (hl 0 (by omega)) (hn 1 (by omega)) (hs 0 (by omega))
  have h₁ := actual_head_step 9 (J 1) (J 2) (R 1)
    (hb 1 (by omega)) (hl 1 (by omega)) (hn 2 (by omega)) (hs 1 (by omega))
  have h₂ := actual_head_step 10 (J 2) (J 3) (R 2)
    (hb 2 (by omega)) (hl 2 (by omega)) (hn 3 (by omega)) (hs 2 (by omega))
  have h₃ := actual_head_step 11 (J 3) (J 4) (R 3)
    (hb 3 (by omega)) (hl 3 (by omega)) (hn 4 (by omega)) (hs 3 (by omega))
  have hc := head16_arithmetic
    ⟨actualHeadInlet 8 (J 0),Nat.lt_succ_of_le (actual_head_inlet_le 8 _ (hb 0 (by omega)))⟩
    ⟨actualHeadInlet 9 (J 1),Nat.lt_succ_of_le (actual_head_inlet_le 9 _ (hb 1 (by omega)))⟩
    ⟨actualHeadInlet 10 (J 2),Nat.lt_succ_of_le (actual_head_inlet_le 10 _ (hb 2 (by omega)))⟩
    ⟨actualHeadInlet 11 (J 3),Nat.lt_succ_of_le (actual_head_inlet_le 11 _ (hb 3 (by omega)))⟩
  dsimp only at hc
  rw [←hhead,h₀.2,h₁.2,h₂.2] at hc
  exact hc h₃.1

/-- Continuing the actual four-edge producer/refill block for four more
complete edges forces opposition of its correlated d/f remainder exits.
This is necessary for continuation, not a proof that the relation persists. -/
theorem continuation_forces_opposition (A T : List Nat) (J R : Nat→List Nat)
    (hA : ∀ v ∈ A, v≤18) (hp : secondPort A)
    (hstart : J 0=finishPrefix A++T)
    (hb : ∀ i, i≤3 → ∀ v ∈ J i, v≤18)
    (hl : ∀ i, i≤4 → 2≤(J i).length)
    (hs : ∀ i, i<4 →
      mwNextJ 10 (B (8+i)) (U (8+i)) (J i) (V (8+i)) (C (8+i))=
        U (9+i)++(J (i+1)++R i)) :
    firstCarry A+secondCarry A=1 := by
  have hc := (block_second_port_iff A hA).mp hp
  have hh := finish_head_of_ports A hA hp
  apply Classical.byContradiction
  intro hne
  have hz : firstCarry A=0 ∧ secondCarry A=0 := by omega
  have hj : (J 0).headD 0=16 := by
    rw [hstart]
    cases hw : finishPrefix A with
    | nil => simp [hw] at hh; omega
    | cons x D =>
      simp only [hw,List.headD_cons,hz.1,hz.2] at hh
      simpa [hw] using hh
  exact head16_no_four_splices J R hb hl hs hj

#print axioms head16_arithmetic
#print axioms head16_no_four_splices
#print axioms continuation_forces_opposition
end V3ReturnContract.Continuation
