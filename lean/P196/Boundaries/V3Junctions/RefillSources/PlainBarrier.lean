import P196.Boundaries.V3Junctions.RefillSources.Plain

/-! Actual preceding-phase compatibility of the ordinary-tile producer.
Only the exact required width9 source relation is considered. -/
namespace V3RefillSources
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem local_13110 (x y e d p l : Nat)
    (hx : x≤18) (hy : y≤18) (he : e≤1) (hd : d≤1) (hp : p≤9)
    (h0 : (x+e)%10+p=13)
    (h1 : (y+(x+e)/10)%10+(x+(y+d)/10)%10=11)
    (h2 : l+(y+d)%10=0) : False := by
  have hcase : (y=0 ∧ d=0) ∨ (y=9 ∧ d=1) ∨ (y=10 ∧ d=0) := by omega
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hq : (x+e)/10≤1 := by omega
    omega
  · have hq : (x+e)/10≤1 := by omega
    have hq0 : (x+e)/10=0 := by omega
    have hx1 : x=1 := by omega
    subst x
    omega
  · have hq : (x+e)/10≤1 := by omega
    omega

private theorem no_image9 (t r b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat)
    (ht : t%2=0) (hb : ∀ v ∈ [b0,b1,b2,b3,b4,b5,b6,b7,b8], v≤18) :
    capNext t [b0,b1,b2,b3,b4,b5,b6,b7,b8]≠plainRefillPredecessor r := by
  intro hn
  have ho : ¬t%2=1 := by omega
  have hx := hb b2 (by simp)
  have hy := hb b3 (by simp)
  let e0 := capIn t [b0,b1,b2,b3,b4,b5,b6,b7,b8]
  let e := (norm 10 [b0,b1] e0).2
  let d := (norm 10 [b4,b5,b6,b7,b8].reverse (rightCarry t)).2
  let p := (b1+(b2+(b3+d)/10)/10)%10
  have he0 : e0≤1 := (actual_opposed_inlet t _ hb).2.1
  have hb01 : ∀ v ∈ [b0,b1], v≤18 := by
    intro v hv
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    all_goals exact hb _ (by simp)
  have hbTail : ∀ v ∈ [b4,b5,b6,b7,b8], v≤18 := by
    intro v hv
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals exact hb _ (by simp)
  have he : e≤1 := norm_carry_le_one 10 (by decide) [b0,b1] e0 hb01 he0
  have hd : d≤1 := norm_carry_le_one 10 (by decide) [b4,b5,b6,b7,b8].reverse
    (rightCarry t) (by intro v hv; exact hbTail v (List.mem_reverse.mp hv)) (rightCarry_le t)
  have hp : p≤9 := by
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have h0 : (b2+e)%10+p=13 := by
    simpa [capNext,ho,capEven,plainRefillPredecessor,norm_cons,e,d,p] using
      congrArg (fun L : List Nat => L.getD 2 0) hn
  have h1 : (b3+(b2+e)/10)%10+(b2+(b3+d)/10)%10=11 := by
    simpa [capNext,ho,capEven,plainRefillPredecessor,norm_cons,e,d] using
      congrArg (fun L : List Nat => L.getD 3 0) hn
  have h2 : (b4+(b3+(b2+e)/10)/10)%10+(b3+d)%10=0 := by
    simpa [capNext,ho,capEven,plainRefillPredecessor,norm_cons,e,d] using
      congrArg (fun L : List Nat => L.getD 4 0) hn
  exact local_13110 b2 b3 e d p ((b4+(b3+(b2+e)/10)/10)%10) hx hy he hd hp h0 h1 h2

/-- The classified phase5 producer for the ordinary-tile refill has no
bounded width9 even opposed-cap predecessor. No free inlet or outer-head
assumption is inserted into the three actual interior equations. -/
theorem even_cap_no_plain_refill_predecessor (t r : Nat) (R : List Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18) (hlen : R.length=9) :
    capNext t R≠plainRefillPredecessor r := by
  rcases R with _ | ⟨b0,R⟩
  · simp at hlen
  rcases R with _ | ⟨b1,R⟩
  · simp at hlen
  rcases R with _ | ⟨b2,R⟩
  · simp at hlen
  rcases R with _ | ⟨b3,R⟩
  · simp at hlen
  rcases R with _ | ⟨b4,R⟩
  · simp at hlen
  rcases R with _ | ⟨b5,R⟩
  · simp at hlen
  rcases R with _ | ⟨b6,R⟩
  · simp at hlen
  rcases R with _ | ⟨b7,R⟩
  · simp at hlen
  rcases R with _ | ⟨b8,R⟩
  · simp at hlen
  have hnil : R=[] := by apply List.eq_nil_of_length_eq_zero; simpa using hlen
  subst R
  exact no_image9 t r b0 b1 b2 b3 b4 b5 b6 b7 b8 ht hR

#print axioms even_cap_no_plain_refill_predecessor
end V3RefillSources
