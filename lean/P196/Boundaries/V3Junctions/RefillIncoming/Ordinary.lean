import P196.Boundaries.V3Junctions.RefillIncoming.Incoming

/-! Complete original checker and ordinary decimal semantics for the
constructed incoming refill family. The later return obligation is separate;
the three-coefficient source budget is stated explicitly. -/
namespace V3RefillIncoming
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3RefillSources V3NineRefill
open V3MovingRecharge.Ordinary

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem bounded_junctions (t r q x : Nat) (P : List Nat)
    (hr : r≤3) (hP : ∀ v ∈ P, v≤18) (hx : x≤18) :
    (∀ v ∈ sourceJ t r q P x, v≤18) ∧
      (∀ v ∈ middleJ t r q P x, v≤18) := by
  have hR : ∀ v ∈ refillPredecessor r, v≤18 := by
    intro v hv
    simp only [refillPredecessor,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
  have hF : ∀ v ∈ nineRefillSource (2*r+1), v≤18 := by
    intro v hv
    simp only [nineRefillSource,nineEntrySource,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
  have hM : ∀ v ∈ middleLeft t P x, v≤18 := by
    apply Agent2Exterior.zip_digit_bound
    · intro v hv
      have h := norm_digit_lt 10 (by decide) (sourceLeft t P x)
        (mwcU 10 (B t) (U t)) v hv
      omega
    · intro v hv
      have h := norm_digit_lt 10 (by decide) (sourceLeft t P x).reverse 0 v
        (List.mem_reverse.mp hv)
      omega
  exact ⟨V3MovingRecharge.word_bound _ _ _ (source_left_bounded t x P hP hx) hR,
    V3MovingRecharge.word_bound _ _ _ hM hF⟩

/-- Both edges satisfy the unchanged original checker with their actual
source carries. The second edge uses the already proved two-tile trim. -/
theorem incoming_refill_edges (t r q x : Nat) (P : List Nat)
    (ht : t%6=5) (hr : r≤3) (hP : ∀ v ∈ P, v≤18)
    (hx0 : 15≤x) (hx1 : x≤18) :
    mwedgeOK 10 (trimEdge t 1 (sourceJ t r q P x) (middleJ t r q P x))=true ∧
      mwedgeOK 10 (trimEdge (t+1) 2 (middleJ t r q P x) (targetJ t r q P x))=true := by
  have hb := bounded_junctions t r q x P hr hP hx1
  have hs := incoming_refill_splices t r q x P ht hr hP hx0 hx1
  constructor
  · apply (trim_edge_iff_junction t 1 _ _ hb.1).2
    simpa only [rp_succ,rp_zero,List.append_nil] using hs.1
  · apply (trim_edge_iff_junction (t+1) 2 _ _ hb.2).2
    simpa only [Nat.add_assoc] using hs.2

private theorem odd_center_trim (t : Nat) (ht : t%2=1) : pC t=1 := by
  have hlen : (C t).length<6 := by
    simp only [C,List.length_map,List.length_range]
    exact Nat.mod_lt _ (by decide)
  simp only [pC,growth,ht,Nat.sub_self,Nat.add_zero,Nat.div_eq_of_lt hlen]

/-- A positive ordinary decimal source reaches the actual refill family
and then its two-tile output. Outer count stays fixed, inner count increases
by pC(t+1), and no free future inlet is assumed. -/
theorem ordinary_incoming_refill (t r q x a k : Nat) (P : List Nat)
    (ht : t%6=5) (hr : r≤3) (hP : ∀ v ∈ P, v≤18)
    (hx0 : 15≤x) (hx1 : x≤18) (ha : 2≤a) (hk : 2≤k) :
    0 < val 10 (mwtm (B t) (U t) (sourceJ t r q P x) (V t) (C t) a k) ∧
    ¬ IsPal 10 (val 10 (mwtm (B t) (U t) (sourceJ t r q P x) (V t) (C t) a k)) ∧
    ¬ IsPal 10 (val 10 (mwtm (B (t+1)) (U (t+1))
      (middleJ t r q P x) (V (t+1)) (C (t+1)) a k)) ∧
    step 10 (step 10 (val 10 (mwtm (B t) (U t)
      (sourceJ t r q P x) (V t) (C t) a k))) =
      val 10 (mwtm (B (t+2)) (U (t+2)) (targetJ t r q P x)
        (V (t+2)) (C (t+2)) a (k+pC (t+1))) ∧ k<k+pC (t+1) := by
  have he := incoming_refill_edges t r q x P ht hr hP hx0 hx1
  have h0 := mwedge_step he.1 a k ha hk
  have h1 := mwedge_step he.2 a k ha hk
  have pc := odd_center_trim t (by omega)
  have aa : a+1+1-2=a := by omega
  have kk : k+1+1-2=k := by omega
  have k2 : k+2+pC (t+1)-2=k+pC (t+1) := by omega
  simp only [trimEdge,edge,pc,aa,kk] at h0
  simp only [trimEdge,edge,aa,k2] at h1
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1
  have hp := P8UniversalPump.cap_value_positive (phase t)
  have hpos : 0 < val 10 (mwtm (B t) (U t)
      (sourceJ t r q P x) (V t) (C t) a k) := by
    unfold mwtm
    rw [val_append]
    change 0 < val 10 (B t) at hp
    omega
  refine ⟨hpos,h0.1,h1.1,?_,?_⟩
  · rw [h0.2,h1.2]
  · unfold pC
    omega

/-- The inner-tile gain uses three literal source coefficients. The target
is not identified with the incoming producer or claimed to replenish it. -/
theorem incoming_junction_budget (t r q x : Nat) (P : List Nat) :
    (targetJ t r q P x).length+3=(sourceJ t r q P x).length := by
  simp [targetJ,sourceJ,targetLeft,middleLeft,sourceLeft,word,leftEven,leftOdd,
    nineEntryTarget,refillPredecessor,norm_length,(background_sizes t).1,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

#print axioms incoming_refill_edges
#print axioms ordinary_incoming_refill
#print axioms incoming_junction_budget
end V3RefillIncoming
