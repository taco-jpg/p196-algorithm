import P196.Boundaries.V3Junctions.RefillSupply.Supply
import P196.Boundaries.V3Junctions.MovingRecharge.Ordinary
import P196.Boundaries.V3Junctions.SourceConnection.Stock

/-! The retained-two-V post-refill branch as complete original junction
equations. The extra complementary buffer is an actual source condition;
no later RIGHT recut, suffix recurrence, or persistent domain is assumed. -/
namespace V3RefillSupply.WidthTwelve
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Even V3ComplementBuffer.Boundary
open V3SourceConnection.Regroup V3MovingRecharge.Ordinary
open V3RefillCompatibility.PostRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def initial (t a n : Nat) (P : List Nat) : List Nat :=
  correlated (P++buffer t) (n+1) (returned a)

def intermediate (t a n : Nat) (P : List Nat) : List Nat :=
  correlated (middle t P) n (first a++V (t+1))

def final (t a n : Nat) (P2 : List Nat) : List Nat :=
  correlated P2 n (second a++rp (V (t+2)) 2)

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

private theorem first_bound (a : Nat) (ha : a≤7) : ∀ z ∈ first a, z≤18 := by
  have hu : u a≤1 := by dsimp [u]; omega
  have hx : x a≤18 := by dsimp [x]; omega
  have hy : y a≤18 := by dsimp [y]; omega
  have hz : z a≤18 := by dsimp [z]; omega
  intro w hw
  simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hw
  omega

private theorem first_tile_bound (t a : Nat) (ht : t%6=2) (ha : a≤7) :
    ∀ z ∈ first a++V (t+1), z≤18 := by
  apply append_bound _ _ (first_bound a ha)
  have hm : (t+1)%6=3 := by omega
  simp [V,hm,N76AssemblyMod11.innerBands]

private theorem returned_bound (a : Nat) (ha : a≤7) : ∀ z ∈ returned a, z≤18 := by
  intro z hz
  simp only [returned,List.mem_cons,List.not_mem_nil,or_false] at hz
  omega

/-- Both original splices, with zero RIGHT trim at each edge. The first
output cap retains one V; the second retains two. The actual computed
middle carry, physical odd LEFT port, and extra LEFT buffer are explicit. -/
theorem complete_pair (t a n : Nat) (P P2 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hleft : leftPort (t+1) (norm 10 (middle t P).reverse 1).2=U (t+2))
    (hframe : advance t P=P2++buffer (t+2)) :
    mwNextJ 10 (B t) (U t) (initial t a n P) (V t) (C t)=
      U (t+1)++intermediate t a n P ∧
    mwNextJ 10 (B (t+1)) (U (t+1)) (intermediate t a n P) (V (t+1)) (C (t+1))=
      U (t+2)++final t a n P2 := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have hm : (t+1)%6=3 := by omega
  have hPB := append_bound P (buffer t) hP (dual_bound (V t))
  have hR0 : ∀ z ∈ [2*a,2*a+4,9,2,9]++[10], z≤18 := by
    simpa only [returned,List.cons_append,List.nil_append] using returned_bound a ha
  have hM := V3NeutralChannel.Recharge.leftPrefix_bounded t P ((buffer t).headD 0)
  have hR1 := first_tile_bound t a ht ha
  obtain ⟨_,_,hn0,hp0⟩ := phase2_transport t a ht ha
  simp only [returned] at hn0 hp0
  have hraw0 := even_raw_correlated t n (P++buffer t) [2*a,2*a+4,9,2,9] 10
    he hPB hR0 (buffer_forces_exit t P hP)
  have hprefix := even_buffer_transport t 10 P [2*a,2*a+4,9,2,9] he hP hR0
    (by simpa only [List.cons_append,List.nil_append] using hp0)
  have h0 : mwNextJ 10 (B t) (U t) (initial t a n P) (V t) (C t)=
      U (t+1)++(correlated (middle t P++buffer (t+1)) n (first a)++V (t+1)) := by
    simpa only [initial,correlated,returned,List.cons_append,List.nil_append,hn0,hp0,hprefix,middle] using hraw0
  have hr0 : correlated (middle t P++buffer (t+1)) n (first a)++V (t+1)=
      intermediate t a n P := by
    simpa only [intermediate,rp_succ,rp_zero,List.append_nil,buffer] using
      (tile_regroup (middle t P) (first a) (V (t+1)) n 1).symm
  obtain ⟨_,_,hn1,hp1⟩ := phase3_with_tiles (t+1) a 1 hm ha
  simp only [rp_succ,rp_zero,List.append_nil,Nat.add_assoc] at hn1 hp1
  have hop : lowCarry (t+1) (middle t P)=1-rightCarry (t+1) := by
    simpa [rightCarry,hm] using hmid
  have hraw1 := odd_raw_correlated (t+1) n (middle t P) (first a++V (t+1))
    ho hM hR1 hop
  have hlo : (norm 10 (first a++V (t+1)) (capIn (t+1) (first a++V (t+1)))).2≤1 :=
    norm_carry_le_one 10 (by decide) _ _ hR1 (by unfold capIn;omega)
  have hp : rightPort (t+1) (exitLow (t+1) (first a++V (t+1)))=V (t+1+1) := by
    simpa only [capPort,ho,if_true,exitLow,Nat.add_assoc] using hp1
  have hz : exitLow (t+1) (first a++V (t+1))=0 :=
    (odd_port_arithmetic (t+1) _ 0 ho hlo (by decide)).2.mp hp
  have hprefix1 : oddPrefix (t+1) (middle t P) (first a++V (t+1))=advance t P := by
    simp only [oddPrefix,hz,Nat.sub_zero,advance]
  simp only [hz,Nat.sub_zero,hleft,hprefix1,hn1,hp1] at hraw1
  have hr1 : correlated (advance t P) n (second a++V (t+2))++V (t+2)=
      final t a n P2 := by
    rw [hframe]
    simpa only [final,rp_succ,rp_zero,List.append_nil,buffer,List.append_assoc] using
      (tile_regroup P2 (second a++V (t+2)) (V (t+2)) n 1).symm
  exact ⟨h0.trans (congrArg (fun X => U (t+1)++X) hr0),
    hraw1.trans (congrArg (fun X => U (t+2)++X) hr1)⟩

private theorem correlated_bound (P R : List Nat) (n : Nat)
    (hP : ∀ z ∈ P, z≤18) (hR : ∀ z ∈ R, z≤18) :
    ∀ z ∈ correlated P n R, z≤18 :=
  V3MovingRecharge.word_bound _ _ _ (append_bound _ _ hP (dual_bound R)) hR

/-- Both original checks accept the retained-two-V branch. No source
width or extra carry premise is inserted by the checker adapter. -/
theorem accepted_pair (t a n : Nat) (P P2 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hleft : leftPort (t+1) (norm 10 (middle t P).reverse 1).2=U (t+2))
    (hframe : advance t P=P2++buffer (t+2)) :
    mwedgeOK 10 (trimEdge t 0 (initial t a n P) (intermediate t a n P))=true ∧
    mwedgeOK 10 (trimEdge (t+1) 0 (intermediate t a n P) (final t a n P2))=true := by
  have h0 := correlated_bound (P++buffer t) (returned a) (n+1)
    (append_bound _ _ hP (dual_bound (V t))) (returned_bound a ha)
  have h1 := correlated_bound (middle t P) (first a++V (t+1)) n
    (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _) (first_tile_bound t a ht ha)
  have hs := complete_pair t a n P P2 ht ha hP hmid hleft hframe
  constructor
  · apply (trim_edge_iff_junction t 0 _ _ h0).mpr
    simpa only [rp_zero,List.append_nil] using hs.1
  · apply (trim_edge_iff_junction (t+1) 0 _ _ h1).mpr
    simpa only [rp_zero,List.append_nil,Nat.add_assoc] using hs.2

/-- Exact cap and junction growth. A further complete complementary-buffer
frame is possible precisely when the computed advance supplies two such
buffers. This is a frame condition, not a future-splice assertion. -/
theorem source_geometry (t a n : Nat) (P P2 : List Nat)
    (hframe : advance t P=P2++buffer (t+2)) :
    (first a++V (t+1)).length=9 ∧
    (second a++rp (V (t+2)) 2).length=12 ∧
    P2.length+2=P.length ∧
    (initial t a n P).length+3=(intermediate t a n P).length ∧
    (intermediate t a n P).length+3=(final t a n P2).length ∧
    (∀ Q, P2=Q++buffer (t+2) ↔ advance t P=Q++rp (buffer (t+2)) 2) := by
  have hb (s : Nat) : (buffer s).length=3 := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,(background_sizes s).2]
  have hm : (middle t P).length=P.length+1 := by
    simp [middle,V3NeutralChannel.Recharge.leftPrefix,norm_length,Nat.add_comm]
  have hl := congrArg List.length hframe
  simp only [advance_length,List.length_append,hb] at hl
  have hp : P2.length+2=P.length := by omega
  refine ⟨?_,?_,hp,?_,?_,?_⟩
  · simp [first,(background_sizes (t+1)).2]
  · simp [second,length_rp,(background_sizes (t+2)).2]
  · simp [initial,intermediate,correlated,word,dual,V3ComplementBuffer.Transport.flip,
      returned,first,hm,hb,(background_sizes (t+1)).2]
    omega
  · simp [intermediate,final,correlated,word,dual,V3ComplementBuffer.Transport.flip,
      first,second,hm,length_rp,(background_sizes (t+1)).2,(background_sizes (t+2)).2]
    omega
  · intro Q
    rw [hframe]
    simp only [rp_succ,rp_zero,List.append_nil,←List.append_assoc,List.append_left_inj]

private theorem centre_trims (t : Nat) (ht : t%6=2) : pC t=1 ∧ pC (t+1)=1 := by
  constructor
  all_goals simp only [pC,C,List.length_map,List.length_range,growth]
  all_goals omega

private theorem conserved_pair (t a n k : Nat) (ht : t%6=2) (ha : a≤7) (hk : 2≤k) :
    V3SourceConnection.Stock.reserve (t+2) (second a++rp (V (t+2)) 2) n (k-2)=
      V3SourceConnection.Stock.reserve t (returned a) (n+1) k := by
  have hc := centre_trims t ht
  have h0 := (first_cut_iff t a 0 0 (first a++V (t+1)) ht ha).mpr
    ⟨rfl,by decide,by simp [rp]⟩
  have h1 := (second_cut_iff (t+1) a 1 0 0 (second a++rp (V (t+2)) 2)
    (by omega) ha).mpr ⟨by decide,by intro h;omega,by decide,by simp [Nat.add_assoc]⟩
  have hs0 := V3SourceConnection.Stock.conserved_step t 0 0 (n+1) n k (k-1)
    (returned a) (first a++V (t+1)) (by simp [returned]) h0
    (by unfold growth;omega) (by rw [hc.1];omega)
  have hne : first a++V (t+1)≠[] := by simp [first]
  have hs1 := V3SourceConnection.Stock.conserved_step (t+1) 0 0 n n (k-1) (k-2)
    (first a++V (t+1)) (second a++rp (V (t+2)) 2) hne
    (by simpa only [rp_succ,rp_zero,List.append_nil,Nat.add_assoc] using h1)
    (by unfold growth;omega) (by rw [hc.2];omega)
  simpa only [Nat.add_assoc] using hs1.trans hs0

/-- The two genuine ordinary decimal steps cost exactly two inner tiles.
The original theorem requires outer count>=2 and initial inner count>=3;
the returned inner count meets the original >=2 guard exactly when k>=4.
This is a counter guard in this frame; reframe_final moves the two genuine
retained tiles into the inner band. Cap growth and centre growth obey the
already-proved conserved stock. -/
theorem ordinary_pair (t a n outer k : Nat) (P P2 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hleft : leftPort (t+1) (norm 10 (middle t P).reverse 1).2=U (t+2))
    (hframe : advance t P=P2++buffer (t+2)) (hout : 2≤outer) (hk : 3≤k) :
    ¬ IsPal 10 (val 10 (mwtm (B t) (U t) (initial t a n P) (V t) (C t) outer k)) ∧
    ¬ IsPal 10 (val 10 (mwtm (B (t+1)) (U (t+1)) (intermediate t a n P)
      (V (t+1)) (C (t+1)) outer (k-1))) ∧
    step 10 (step 10 (val 10 (mwtm (B t) (U t) (initial t a n P) (V t) (C t) outer k)))=
      val 10 (mwtm (B (t+2)) (U (t+2)) (final t a n P2) (V (t+2)) (C (t+2)) outer (k-2)) ∧
    V3SourceConnection.Stock.reserve (t+2) (second a++rp (V (t+2)) 2) n (k-2)=
      V3SourceConnection.Stock.reserve t (returned a) (n+1) k ∧
    (2≤k-2 ↔ 4≤k) := by
  have he := accepted_pair t a n P P2 ht ha hP hmid hleft hframe
  have h0 := mwedge_step he.1 outer k hout (by omega)
  have h1 := mwedge_step he.2 outer (k-1) hout (by omega)
  have hc := centre_trims t ht
  have ho : outer+1+1-2=outer := by omega
  have hk0 : k+0+1-2=k-1 := by omega
  have hk1 : k-1+0+1-2=k-2 := by omega
  simp only [trimEdge,edge,hc.1,hc.2,ho,hk0,hk1,Nat.add_assoc] at h0 h1
  refine ⟨h0.1,h1.1,?_,conserved_pair t a n k ht ha (by omega),by omega⟩
  rw [h0.2,h1.2]

/-- Moving the two genuine retained V tiles into the inner band is an
exact equality of complete coefficient words. Their complementary copies
restore the computed full-buffer prefix, and the inner counter rises by2.
This reframing asserts no future edge or returning cap. -/
theorem reframe_final (t a n outer k : Nat) (P P2 : List Nat)
    (hframe : advance t P=P2++buffer (t+2)) :
    mwtm (B (t+2)) (U (t+2)) (final t a n P2) (V (t+2)) (C (t+2)) outer k=
      mwtm (B (t+2)) (U (t+2))
        (correlated (advance t P++buffer (t+2)) n (second a))
        (V (t+2)) (C (t+2)) outer (k+2) := by
  have hp : P2++rp (dual (V (t+2))) 2=advance t P++buffer (t+2) := by
    simpa only [rp_succ,rp_zero,List.append_nil,buffer,List.append_assoc] using
      congrArg (fun X => X++buffer (t+2)) hframe.symm
  have hj : final t a n P2=
      correlated (advance t P++buffer (t+2)) n (second a)++rp (V (t+2)) 2 := by
    simpa only [final,hp] using tile_regroup P2 (second a) (V (t+2)) n 2
  rw [hj]
  simpa only [rp_zero,List.append_nil,List.nil_append,Nat.add_zero] using
    mwtm_trim (B (t+2)) (U (t+2))
      (correlated (advance t P++buffer (t+2)) n (second a))
      (V (t+2)) (C (t+2)) 0 0 2 0 outer k

#print axioms complete_pair
#print axioms accepted_pair
#print axioms source_geometry
#print axioms ordinary_pair
#print axioms reframe_final
end V3RefillSupply.WidthTwelve
