import P196.V3PostRefillContinuation.NextTrim

/-! Exact transport of the partial complementary packet reached at phase 9.
All carries belong to the displayed complete finite words. The physical
LEFT-port condition remains explicit; no source return is asserted. -/
namespace V3LateRefill.LeftPacket
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def partialPrefix (K : List Nat) (c : Nat) : List Nat :=
  K ++ [10+2*c,13,16]

def nextPrefix (t : Nat) (K : List Nat) (c d : Nat) : List Nat :=
  leftOdd t K 1 ++ [1+4*c+lowCarry t K,8,13+d]

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P, z≤18) (hQ : ∀ z ∈ Q, z≤18) :
    ∀ z ∈ P++Q, z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz

private theorem dual_bound (R : List Nat) : ∀ z ∈ dual R, z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ z ∈ P, z≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d, z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

theorem partial_bounded (K : List Nat) (c : Nat)
    (hc : c≤1) (hK : ∀ z ∈ K,z≤18) :
    ∀ z ∈ partialPrefix K c,z≤18 := by
  apply append_bound _ _ hK
  intro z hz
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  omega

/-- The actual reverse scan of the displayed suffix always enters K at 1. -/
theorem partial_reverse_exit (K : List Nat) (c d : Nat)
    (hc : c≤1) (hd : d≤1) :
    (norm 10 (partialPrefix K c).reverse d).2 =
      (norm 10 K.reverse 1).2 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  all_goals
    rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
    all_goals
      simp [partialPrefix,List.reverse_append,List.reverse_cons,norm_append,
        norm_cons,norm_nil]

/-- Exact local packet law, with the actual incoming low carry of K. -/
theorem partial_odd_transport (t c d : Nat) (K : List Nat)
    (hc : c≤1) (hd : d≤1) (hK : ∀ z ∈ K,z≤18) :
    leftOdd t (partialPrefix K c) d = nextPrefix t K c d := by
  have hk := low_le t K hK
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 K (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 K.reverse 1).1.reverse)
    (l₁':=[2*c+lowCarry t K,4,7])
    (l₂':=[1+2*c,4,6+d]) (by simp [norm_length])
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  all_goals
    rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
    all_goals
      rcases (show lowCarry t K=0 ∨ lowCarry t K=1 by omega) with h | h
      all_goals
        change (norm 10 K (mwcU 10 (B t) (U t))).2=_ at h
        simpa [partialPrefix,nextPrefix,leftOdd,lowCarry,norm_append,
          norm_cons,norm_nil,List.reverse_append,List.reverse_cons,h,
          Nat.add_assoc] using hz

/-- The source packet supplies the actual exterior carry required at phase3. -/
theorem partial_low_exit (t c : Nat) (K : List Nat)
    (hc : c≤1) (hK : ∀ z ∈ K,z≤18) :
    lowCarry t (partialPrefix K c)=1 := by
  have hk := low_le t K hK
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  all_goals
    rcases (show lowCarry t K=0 ∨ lowCarry t K=1 by omega) with h | h
    all_goals
      change (norm 10 K (mwcU 10 (B t) (U t))).2=_ at h
      simp [partialPrefix,lowCarry,norm_append,norm_cons,norm_nil,h]

/-- The transported packet also resets its actual low exit to 1.
The time u can be the next phase; no freely assigned carry is introduced. -/
theorem next_low_exit (t u c d : Nat) (K : List Nat)
    (hc : c≤1) (hd : d≤1) (hK : ∀ z ∈ K,z≤18) :
    lowCarry u (nextPrefix t K c d)=1 := by
  have hk := low_le t K hK
  let A := leftOdd t K 1 ++ [1+4*c+lowCarry t K,8]
  have hA : ∀ z ∈ A,z≤18 := by
    apply append_bound _ _ (odd_bound _ _ _)
    intro z hz
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    omega
  have he := low_le u A hA
  have hs : nextPrefix t K c d=A++[13+d] := by
    simp only [nextPrefix,A,List.append_assoc,List.cons_append,List.nil_append]
  rw [hs]
  unfold lowCarry
  rw [norm_append]
  simp only [norm_cons,norm_nil]
  change (13+d+lowCarry u A)/10=1
  omega

/-- A complete physical LEFT port reduces to the remaining prefix's actual
reverse exit. The suffix alone does not discharge this condition. -/
theorem partial_left_port_iff (t c d : Nat) (K : List Nat)
    (ht : t%2=1) (hc : c≤1) (hd : d≤1) (hK : ∀ z ∈ K,z≤18) :
    (leftPort t (norm 10 (partialPrefix K c).reverse d).2=U (t+1)) ↔
      (norm 10 K.reverse 1).2=P8UniversalPump.highCarry (phase t) := by
  have hKr : ∀ z ∈ K.reverse,z≤18 := by
    intro z hz
    exact hK z (List.mem_reverse.mp hz)
  have he := norm_carry_le_one 10 (by decide) K.reverse 1 hKr (by decide)
  rw [partial_reverse_exit K c d hc hd]
  exact (odd_port_arithmetic t 0 (norm 10 K.reverse 1).2
    ht (by decide) he).1

def source (c q : Nat) (K R : List Nat) : List Nat :=
  word (partialPrefix K c++dual R) q R

def target (t c q : Nat) (K R : List Nat) : List Nat :=
  word (nextPrefix t K c 1++dual (capNext t R)) q (capNext t R)

/-- Complete original phase3 unit-trim transition from the reached partial
packet. RIGHT and LEFT conditions are actual finite-word equalities. -/
theorem complete_unit_edge (t c q : Nat) (K R : List Nat)
    (ht : t%6=3) (hc : c≤1)
    (hK : ∀ z ∈ K,z≤18) (hR : ∀ z ∈ R,z≤18)
    (hport : capPort t R=V (t+1))
    (hleft : (norm 10 K.reverse 1).2=P8UniversalPump.highCarry (phase t)) :
    mwNextJ 10 (B t) (U t) (source c q K R) (V t) (C t)=
      U (t+1)++(target t c q K R++V (t+1)) ∧
    mwedgeOK 10 (trimEdge t 1 (source c q K R) (target t c q K R))=true ∧
    lowCarry (t+1) (nextPrefix t K c 1)=1 := by
  have ho : t%2=1 := by omega
  have hP := partial_bounded K c hc hK
  have he := norm_carry_le_one 10 (by decide) R (capIn t R)
    hR (by unfold capIn;omega)
  have hz : exitLow t R=0 := by
    apply (odd_port_arithmetic t _ 0 ho he (by decide)).2.mp
    simpa only [capPort,if_pos ho,exitLow] using hport
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have hp : lowCarry t (partialPrefix K c)=1-rightCarry t := by
    rw [partial_low_exit t c K hc hK,hr]
  have hl : leftPort t (norm 10 (partialPrefix K c).reverse 1).2=U (t+1) :=
    (partial_left_port_iff t c 1 K ho hc (by decide) hK).mpr hleft
  have h := odd_raw_correlated t q (partialPrefix K c) R ho hP hR hp
  have hshape := partial_odd_transport t c 1 K hc (by decide) hK
  have hs : mwNextJ 10 (B t) (U t) (source c q K R) (V t) (C t)=
      U (t+1)++(target t c q K R++V (t+1)) := by
    simpa only [source,target,oddPrefix,hz,Nat.sub_zero,hl,hshape,hport] using h
  have hJ := V3MovingRecharge.word_bound (partialPrefix K c++dual R) R q
    (append_bound _ _ hP (dual_bound _)) hR
  have hed := (trim_edge_iff_junction t 1 _ _ hJ).mpr
    (by simpa only [source,rp_succ,rp_zero,List.append_nil] using hs)
  exact ⟨hs,hed,next_low_exit t (t+1) c 1 K hc (by decide) hK⟩

#print axioms partial_reverse_exit
#print axioms partial_odd_transport
#print axioms partial_low_exit
#print axioms next_low_exit
#print axioms partial_left_port_iff
#print axioms complete_unit_edge
end V3LateRefill.LeftPacket
