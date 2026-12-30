import P196.Boundaries.V3Junctions.PostRefillContinuation.LeftPacket
import P196.Boundaries.V3Junctions.MovingRecharge.Ordinary

/-! The reached phase-zero LEFT suffix can absorb the actual port of a
cap ending12 or13. The port need not equal V1. Its complete complement is
charged to the consumed source buffer; the next actual opposition survives.
No next odd LEFT port or later source return is asserted. -/
namespace V3PostRefillContinuation.Absorption
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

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

private theorem source_bound (S : List Nat) (w : Nat)
    (hS : ∀ v ∈ S, v≤18) (hw : w≤1) :
    ∀ v ∈ S++[12+w], v≤18 :=
  append_bound _ _ hS (by intro v hv; simp only [List.mem_singleton] at hv; omega)

private theorem cap_even_bound (t w : Nat) (S : List Nat) (ht : t%2=0) :
    ∀ v ∈ capNext t (S++[12+w]), v≤18 := by
  have ho : ¬t%2=1 := by omega
  simp only [capNext,if_neg ho,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.reverse_reverse,capEven]
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) (S++[12+w]) _ v hv
    omega
  · intro v hv
    simp only [List.mem_cons,List.mem_reverse] at hv
    rcases hv with rfl | hv
    · omega
    · have h := norm_digit_lt 10 (by decide) S.reverse _ v hv
      omega

private theorem actual_port (t w : Nat) (S : List Nat)
    (ht : t%6=0) (hw : w≤1) (hS : ∀ v ∈ S, v≤18) :
    capPort t (S++[12+w])=[4+w,2,5] ∧ exitLow t (S++[12+w])=1 := by
  have ho : ¬t%2=1 := by omega
  have he : capIn t (S++[12+w])≤1 := by unfold capIn; omega
  have hc := norm_carry_le_one 10 (by decide) S _ hS he
  have hdiv : (12+w+(norm 10 S (capIn t (S++[12+w]))).2)/10=1 := by omega
  have hmod : (12+w+1)%10=3+w := by omega
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  constructor
  · simp only [capPort,if_neg ho,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.reverse_reverse,evenRightPort,hdiv,hr,hmod]
    simp [V,ht,N76AssemblyMod11.innerBands,norm_cons,norm_nil]
    omega
  · simp only [exitLow,norm_append,norm_cons,norm_nil,hdiv]

/-- The complete source buffer becomes the complement of the actual port,
including its possible first-coefficient mismatch with V1. No V-port
acceptance premise is assumed. -/
theorem phase0_dual_port (t w : Nat) (P S : List Nat)
    (ht : t%6=0) (hw : w≤1) (hP : ∀ v ∈ P, v≤18) (hS : ∀ v ∈ S, v≤18) :
    capPort t (S++[12+w])=[4+w,2,5] ∧
    evenPrefix t (P++buffer t) S (12+w)=
      middle t P++dual (capPort t (S++[12+w])) := by
  obtain ⟨hport,hf⟩ := actual_port t w S ht hw hS
  have hc := low_le t P hP
  have hb : buffer t=[14,8,8] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have hnorm : norm 10 (buffer t) (lowCarry t P)=([4+lowCarry t P,9,8],0) := by
    rw [hb]
    have hdiv : (14+lowCarry t P)/10=1 := by omega
    have hmod : (14+lowCarry t P)%10=4+lowCarry t P := by omega
    simp [norm_cons,norm_nil,hdiv,hmod]
  have hrev : norm 10 (buffer t).reverse 0=([8,8,4],1) := by
    rw [hb]
    decide +kernel
  have hlow : lowCarry t (P++buffer t)=0 := by
    unfold lowCarry
    rw [norm_append]
    change (norm 10 (buffer t) (lowCarry t P)).2=0
    rw [hnorm]
  have hn : (18-(12+w))%10=6-w := by omega
  refine ⟨hport,?_⟩
  unfold evenPrefix
  rw [hf,hlow]
  simp only [Nat.sub_self,Nat.add_zero,List.reverse_append,norm_append,hrev,
    hnorm,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,hn]
  change List.zipWith (·+·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++
      (norm 10 (buffer t) (lowCarry t P)).1)++[6-w])
    ((norm 10 (U t).reverse (norm 10 P.reverse 1).2).1.headD 0::
      ((norm 10 P.reverse 1).1.reverse++[4,8,8]))=_
  rw [hnorm]
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 1).2).1.headD 0::
        (norm 10 P.reverse 1).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hsplit : ((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P,9,8])++[6-w]=
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P])++[9,8,6-w] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hsplit]
  change List.zipWith (·+·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P])++[9,8,6-w])
    (((norm 10 (U t).reverse (norm 10 P.reverse 1).2).1.headD 0::
      (norm 10 P.reverse 1).1.reverse)++[4,8,8])=_
  rw [List.zipWith_append hlen]
  have hm : (14+lowCarry t P)%10=4+lowCarry t P := by omega
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd]
  simp only [middle,V3NeutralChannel.Recharge.leftPrefix,hb,List.headD_cons,
    Nat.reduceDiv,hm,hport,dual,V3ComplementBuffer.Transport.flip,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.map_cons,List.map_nil,
    Nat.reduceSub]
  simp only [lowCarry] at hm ⊢
  simp only [hm]
  simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,Nat.reduceSub]
  have harith : 6-w+8=18-(4+w) := by omega
  rw [harith]

private theorem middle_terminal_eight (t : Nat) (A : List Nat)
    (ht : t%6=0) (hA : ∀ v ∈ A, v≤18) :
    lowCarry (t+1) (middle t (A++[8]))=1 := by
  have hc := low_le t A hA
  have hz : lowCarry t (A++[8])=0 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (8+lowCarry t A)/10=0
    omega
  have hb : buffer t=[14,8,8] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have hl : lastMiddle t A 8=13 := by simp [lastMiddle,hb,hz]
  have hsb : ∀ v ∈ stem t A 8, v≤18 := by
    intro v hv
    apply V3NeutralChannel.Recharge.leftPrefix_bounded t (A++[8]) ((buffer t).headD 0) v
    change v ∈ middle t (A++[8])
    rw [middle_suffix]
    exact List.mem_append_left _ hv
  have he := low_le (t+1) _ hsb
  rw [middle_actual_exit,hl]
  omega

def source (t w q : Nat) (A S : List Nat) : List Nat :=
  word (((A++[8])++buffer t)++dual (S++[12+w])) (q+1) (S++[12+w])

def absorbed (t w : Nat) (S : List Nat) : List Nat :=
  capNext t (S++[12+w])++capPort t (S++[12+w])

def target (t w q : Nat) (A S : List Nat) : List Nat :=
  word (middle t (A++[8])++dual (absorbed t w S)) q (absorbed t w S)

/-- One COMPLETE original zero-trim edge from the reached terminal-eight
class. The consumed buffer is exactly the complement of the absorbed port.
The next actual opposition plus RIGHT port hold for both tail12 and tail13;
the physical next odd LEFT port remains a separate obligation. -/
theorem terminal_eight_absorption (t w q : Nat) (A S : List Nat)
    (ht : t%6=0) (hw : w≤1) (hA : ∀ v ∈ A, v≤18) (hS : ∀ v ∈ S, v≤18) :
    mwNextJ 10 (B t) (U t) (source t w q A S) (V t) (C t)=U (t+1)++target t w q A S ∧
    mwedgeOK 10 (trimEdge t 0 (source t w q A S) (target t w q A S))=true ∧
    lowCarry (t+1) (middle t (A++[8]))=1 ∧
    lowCarry (t+1) (middle t (A++[8])++dual (absorbed t w S))+
      highCarry (t+1) (absorbed t w S)=1 ∧
    capPort (t+1) (absorbed t w S)=V (t+2) := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have hr : rightCarry (t+1)=0 := by
    have hm : (t+1)%6=1 := by omega
    simp [rightCarry,hm]
  have hA8 : ∀ v ∈ A++[8], v≤18 := append_bound _ _ hA (by simp)
  have hP := append_bound _ _ hA8 (dual_bound (V t))
  have hR := source_bound S w hS hw
  obtain ⟨hport,hprefix⟩ := phase0_dual_port t w (A++[8]) S ht hw hA8 hS
  have hraw := even_raw_correlated t q ((A++[8])++buffer t) S (12+w) he hP hR
    (buffer_forces_exit t (A++[8]) hA8)
  rw [hprefix] at hraw
  have hs : mwNextJ 10 (B t) (U t) (source t w q A S) (V t) (C t)=
      U (t+1)++target t w q A S := by
    simpa only [source,target,absorbed,word,dual,V3ComplementBuffer.Transport.flip,
      List.reverse_append,List.map_append,List.append_assoc] using hraw
  have hsrc : ∀ v ∈ source t w q A S, v≤18 :=
    V3MovingRecharge.word_bound _ _ _ (append_bound _ _ hP (dual_bound _)) hR
  have hcheck := (trim_edge_iff_junction t 0 _ _ hsrc).mpr
    (by simpa only [rp_zero,List.append_nil] using hs)
  have hmid := middle_terminal_eight t A ht hA
  have hcap := cap_even_bound t w S he
  have hportbound : ∀ v ∈ capPort t (S++[12+w]), v≤18 := by
    rw [hport]
    intro v hv
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
    omega
  have hnext : ∀ v ∈ absorbed t w S, v≤18 := append_bound _ _ hcap hportbound
  have hop := actual_opposition (t+1) (middle t (A++[8])) (absorbed t w S) hnext
    (by simpa only [hr,Nat.sub_zero] using hmid)
  have hbefore : ∀ v ∈ capNext t (S++[12+w])++[4+w,2], v≤18 := by
    apply append_bound _ _ hcap
    intro v hv
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
    omega
  have hlow := norm_carry_le_one 10 (by decide)
    (capNext t (S++[12+w])++[4+w,2]) (capIn (t+1) (absorbed t w S)) hbefore
    (by unfold capIn; omega)
  have hzero : exitLow (t+1) (absorbed t w S)=0 := by
    have hshape : absorbed t w S=(capNext t (S++[12+w])++[4+w,2])++[5] := by
      simp [absorbed,hport,List.append_assoc]
    unfold exitLow
    rw [hshape,norm_append]
    simp only [norm_cons,norm_nil]
    change (5+(norm 10 (capNext t (S++[12+w])++[4+w,2])
      (capIn (t+1) ((capNext t (S++[12+w])++[4+w,2])++[5]))).2)/10=0
    rw [←hshape]
    omega
  have hright := (odd_port_arithmetic (t+1) 0 0 ho (by decide) (by decide)).2.mpr rfl
  refine ⟨hs,hcheck,hmid,hop,?_⟩
  simp only [capPort,ho,if_true]
  change rightPort (t+1) (exitLow (t+1) (absorbed t w S))=V (t+2)
  rw [hzero]
  simpa only [Nat.add_assoc,Nat.reduceAdd] using hright

#print axioms phase0_dual_port
#print axioms terminal_eight_absorption
end V3PostRefillContinuation.Absorption
