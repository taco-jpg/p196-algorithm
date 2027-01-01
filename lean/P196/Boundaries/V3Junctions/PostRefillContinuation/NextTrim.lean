import P196.Boundaries.V3Junctions.PostRefillContinuation.PacketForward

/-! The next even LEFT interface of the source-derived packet.
The unit-trim raw edge is complete. The failed full-buffer suffix is a
literal frame statement, not an exclusion of every possible moving cut. -/
namespace V3PostRefillContinuation.NextTrim
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def oldPrefix (P : List Nat) (c : Nat) : List Nat := P++[5+2*c,14,8]
def newPrefix (t : Nat) (P : List Nat) (c : Nat) : List Nat :=
  V3NeutralChannel.Recharge.leftPrefix t P (5+2*c)++[10+2*c,13,16]

private theorem append_bound (P Q : List Nat)
    (hP : ∀ v ∈ P, v≤18) (hQ : ∀ v ∈ Q, v≤18) :
    ∀ v ∈ P++Q, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hP v hv
  · exact hQ v hv

private theorem dual_bound (P : List Nat) : ∀ v ∈ dual P, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem low_le (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) :
    lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem prefix_bound (P : List Nat) (c : Nat)
    (hc : c≤1) (hP : ∀ v ∈ P, v≤18) : ∀ v ∈ oldPrefix P c, v≤18 := by
  apply append_bound _ _ hP
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  omega

private theorem prefix_exit (t c : Nat) (P : List Nat)
    (hc : c≤1) (hP : ∀ v ∈ P, v≤18) : lowCarry t (oldPrefix P c)=0 := by
  have he := low_le t P hP
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  all_goals
    rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
    all_goals
      change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
      simp [oldPrefix,lowCarry,norm_append,norm_cons,norm_nil,h]

private theorem right_data (t : Nat) (S : List Nat)
    (ht : t%6=2) (hS : ∀ v ∈ S, v≤18) :
    capPort t (S++[10])=V (t+1) ∧ exitLow t (S++[10])=1 := by
  have he : capIn t (S++[10])≤1 := by unfold capIn; omega
  have hc := norm_carry_le_one 10 (by decide) S _ hS he
  have hp := (even_right_port t 10 (norm 10 S (capIn t (S++[10]))).2
    (by omega) (by decide) hc).mpr (by simp [tailAllowed,ht])
  have ho : ¬t%2=1 := by omega
  constructor
  · simpa only [capPort,if_neg ho,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.reverse_reverse] using hp
  · simp only [exitLow,norm_append,norm_cons,norm_nil]
    omega

/-- The complete even output has suffix10/12,13,16. Its first coefficient
therefore cannot equal the leading13 of a complementary V3 buffer,
regardless of the complete earlier finite word. -/
theorem actual_prefix_frame (t c : Nat) (P S : List Nat)
    (ht : t%6=2) (hc : c≤1) (hP : ∀ v ∈ P, v≤18) (hS : ∀ v ∈ S, v≤18) :
    capPort t (S++[10])=V (t+1) ∧
    evenPrefix t (oldPrefix P c) S 10=newPrefix t P c ∧
    (∀ Q : List Nat, newPrefix t P c≠Q++buffer (t+1)) := by
  obtain ⟨hport,hf⟩ := right_data t S ht hS
  have he := low_le t P hP
  have hlow := prefix_exit t c P hc hP
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[5+2*c+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[4,9,8]) (l₂':=[6+2*c,4,8]) hlen
  have hshape : evenPrefix t (oldPrefix P c) S 10=newPrefix t P c := by
    unfold evenPrefix
    rw [hf,hlow]
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    all_goals
      rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
      all_goals
        change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
        simpa [oldPrefix,newPrefix,V3NeutralChannel.Recharge.leftPrefix,lowCarry,
          norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
          List.append_assoc,h,Nat.add_assoc] using hz
  refine ⟨hport,hshape,?_⟩
  intro Q hQ
  have hb : buffer (t+1)=[13,13,16] := by
    have hm : (t+1)%6=3 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,hm,N76AssemblyMod11.innerBands]
  rw [newPrefix,hb] at hQ
  have hl := congrArg List.length hQ
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  have hl' : (V3NeutralChannel.Recharge.leftPrefix t P (5+2*c)).length=Q.length := by omega
  have hh := (List.append_inj hQ hl').2
  have hhead := congrArg (fun L : List Nat => L.headD 0) hh
  simp only [List.headD_cons] at hhead
  omega

def source (t c q : Nat) (P S : List Nat) : List Nat := by
  have _time := t
  exact word (oldPrefix P c++dual (S++[10])) (q+1) (S++[10])

def target (t c q : Nat) (P S : List Nat) : List Nat :=
  word (newPrefix t P c++dual (capNext t (S++[10]))) q (capNext t (S++[10]))

/-- The allowed genuine unit-trim edge is fully accepted by the original
checker. The next outside carry is actual1. No next odd LEFT port, later
cap return, or all-time statement is supplied. -/
theorem actual_unit_edge (t c q : Nat) (P S : List Nat)
    (ht : t%6=2) (hc : c≤1) (hP : ∀ v ∈ P, v≤18) (hS : ∀ v ∈ S, v≤18) :
    mwNextJ 10 (B t) (U t) (source t c q P S) (V t) (C t)=
      U (t+1)++(target t c q P S++V (t+1)) ∧
    mwedgeOK 10 (trimEdge t 1 (source t c q P S) (target t c q P S))=true ∧
    lowCarry (t+1) (newPrefix t P c)=1 := by
  have hPB := prefix_bound P c hc hP
  have hR : ∀ v ∈ S++[10], v≤18 := append_bound _ _ hS (by simp)
  have hp : lowCarry t (oldPrefix P c)=1-rightCarry t := by
    rw [prefix_exit t c P hc hP]
    simp [rightCarry,ht]
  have h := even_raw_correlated t q (oldPrefix P c) S 10 (by omega) hPB hR hp
  obtain ⟨hport,hprefix,_⟩ := actual_prefix_frame t c P S ht hc hP hS
  rw [hport,hprefix] at h
  have hs : mwNextJ 10 (B t) (U t) (source t c q P S) (V t) (C t)=
      U (t+1)++(target t c q P S++V (t+1)) := by
    simpa only [source,target,word,List.append_assoc] using h
  have hJ : ∀ v ∈ source t c q P S, v≤18 :=
    V3MovingRecharge.word_bound _ _ _ (append_bound _ _ hPB (dual_bound _)) hR
  have he := (trim_edge_iff_junction t 1 _ _ hJ).mpr
    (by simpa only [rp_succ,rp_zero,List.append_nil] using hs)
  have hB : ∀ v ∈ V3NeutralChannel.Recharge.leftPrefix t P (5+2*c)++[10+2*c,13], v≤18 := by
    apply append_bound _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    omega
  have hlo := low_le (t+1) _ hB
  refine ⟨hs,he,?_⟩
  have hshape : newPrefix t P c=
      (V3NeutralChannel.Recharge.leftPrefix t P (5+2*c)++[10+2*c,13])++[16] := by
    simp only [newPrefix,List.append_assoc,List.cons_append,List.nil_append]
  rw [hshape]
  unfold lowCarry
  rw [norm_append]
  simp only [norm_cons,norm_nil]
  change (16+lowCarry (t+1)
    (V3NeutralChannel.Recharge.leftPrefix t P (5+2*c)++[10+2*c,13]))/10=1
  omega

#print axioms actual_prefix_frame
#print axioms actual_unit_edge
end V3PostRefillContinuation.NextTrim
