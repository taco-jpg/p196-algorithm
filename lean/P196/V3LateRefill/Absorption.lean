import P196.V3LateRefill.RightRefund
import P196.V3LateRefill.LeftPacket

/-! Complete physical absorption immediately after the attained phase-nine
refund. The actual mismatching RIGHT port is absorbed at zero trim, while
its full complement is supplied by the exact refunded source buffer.
All carries are scans of the displayed complete finite words. -/
namespace V3LateRefill.Absorption
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
open V3SourceConnection.Regroup V3LateRefill.RightRefund
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hQ : ∀ z ∈ Q,z≤18) :
    ∀ z ∈ P++Q,z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz

private theorem dual_bound (R : List Nat) : ∀ z ∈ dual R,z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ z ∈ P,z≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

/-- The entire refunded buffer supplies dual [9,5,2], although this actual
RIGHT port differs from the background V port. -/
theorem phase4_dual_port (t : Nat) (P : List Nat)
    (ht : t%6=4) (hP : ∀ z ∈ P,z≤18) :
    evenPrefix t (P++buffer t) [10,15,10,9] 5 =
      middle t P++dual absorbPort := by
  have hf : exitLow t ([10,15,10,9]++[5])=0 :=
    (actual_absorption t ht).2.1
  have hc := low_le t P hP
  have hb : buffer t=[8,8,14] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have hnorm : norm 10 (buffer t) (lowCarry t P)=([8+lowCarry t P,8,4],1) := by
    rw [hb]
    have hd : (8+lowCarry t P)/10=0 := by omega
    have hm : (8+lowCarry t P)%10=8+lowCarry t P := by omega
    simp [norm_cons,norm_nil,hd,hm]
  have hrev : norm 10 (buffer t).reverse 1=([5,9,8],0) := by
    rw [hb]
    decide +kernel
  have hlow : lowCarry t (P++buffer t)=1 := by
    unfold lowCarry
    rw [norm_append]
    change (norm 10 (buffer t) (lowCarry t P)).2=1
    rw [hnorm]
  unfold evenPrefix
  rw [hf,hlow]
  simp only [Nat.sub_zero,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMod,
    List.reverse_append,norm_append,hrev,hnorm,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append]
  change List.zipWith (·+·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++
      (norm 10 (buffer t) (lowCarry t P)).1)++[4])
    ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
      ((norm 10 P.reverse 0).1.reverse++[8,9,5]))=_
  rw [hnorm]
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[8+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hsplit : ((norm 10 P (mwcU 10 (B t) (U t))).1++[8+lowCarry t P,8,4])++[4]=
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[8+lowCarry t P])++[8,4,4] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hsplit]
  change List.zipWith (·+·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++[8+lowCarry t P])++[8,4,4])
    (((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
      (norm 10 P.reverse 0).1.reverse)++[8,9,5])=_
  rw [List.zipWith_append hlen]
  have hm : (8+(norm 10 P (mwcU 10 (B t) (U t))).2)%10=
      8+(norm 10 P (mwcU 10 (B t) (U t))).2 := by
    change (8+lowCarry t P)%10=8+lowCarry t P
    omega
  simp [middle,V3NeutralChannel.Recharge.leftPrefix,hb,lowCarry,hm,
    absorbPort,dual,V3ComplementBuffer.Transport.flip]

/-- The actual remaining prefix after absorption has exit one when the
attained input prefix ends in14. This uses the full computed stem. -/
theorem middle_terminal_fourteen (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    lowCarry (t+1) (middle t (A++[14]))=1 := by
  have hc := low_le t A hA
  have hz : lowCarry t (A++[14])=1 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (14+lowCarry t A)/10=1
    omega
  have hb : buffer t=[8,8,14] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have hl : lastMiddle t A 14=13 := by simp [lastMiddle,hb,hz]
  apply (middle_exit_one_iff t A 14).mpr
  rw [hl]
  omega

def source (t q : Nat) (H : List Nat) : List Nat :=
  correlated (H++buffer t) (q+2) refundCap

def target (t q : Nat) (H : List Nat) : List Nat :=
  correlated (middle t H) (q+1) absorbedCap

/-- Complete original phase4 zero-trim edge. The neutral count decreases
from q+2 to q+1 and the full actual RIGHT port is retained in absorbedCap. -/
theorem absorption_edge (t q : Nat) (H : List Nat)
    (ht : t%6=4) (hH : ∀ z ∈ H,z≤18) :
    mwNextJ 10 (B t) (U t) (source t q H) (V t) (C t)=
      U (t+1)++target t q H ∧
    mwedgeOK 10 (trimEdge t 0 (source t q H) (target t q H))=true := by
  have he : t%2=0 := by omega
  have hP := append_bound _ _ hH (dual_bound (V t))
  have hR : ∀ z ∈ [10,15,10,9]++[5],z≤18 := bounds.2.1
  have hp := phase4_dual_port t H ht hH
  have hn : capNext t ([10,15,10,9]++[5])=absorbCore :=
    (actual_absorption t ht).2.2.1
  have hr : capPort t ([10,15,10,9]++[5])=absorbPort :=
    (actual_absorption t ht).2.2.2.1
  have hraw := even_raw_correlated t (q+1) (H++buffer t) [10,15,10,9] 5
    he hP hR (buffer_forces_exit t H hH)
  rw [hp,hn,hr] at hraw
  have hs : mwNextJ 10 (B t) (U t) (source t q H) (V t) (C t)=
      U (t+1)++target t q H := by
    simpa only [source,target,correlated,absorbedCap,word,dual,
      V3ComplementBuffer.Transport.flip,List.reverse_append,List.map_append,
      List.append_assoc,Nat.add_assoc,Nat.reduceAdd,refundCap] using hraw
  have hsrc : ∀ z ∈ source t q H,z≤18 :=
    V3MovingRecharge.word_bound _ _ _ (append_bound _ _ hP (dual_bound _)) bounds.2.1
  refine ⟨hs,(trim_edge_iff_junction t 0 _ _ hsrc).mpr ?_⟩
  simpa only [rp_zero,List.append_nil] using hs

/-- The attained terminal14 class supplies the next actual opposition.
The next RIGHT port is also exact; the next odd LEFT port is not assumed. -/
theorem terminal_fourteen_absorption (t q : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    mwNextJ 10 (B t) (U t) (source t q (A++[14])) (V t) (C t)=
      U (t+1)++target t q (A++[14]) ∧
    mwedgeOK 10 (trimEdge t 0 (source t q (A++[14])) (target t q (A++[14])))=true ∧
    lowCarry (t+1) (middle t (A++[14]))=1 ∧
    lowCarry (t+1) (middle t (A++[14])++dual absorbedCap)+
      highCarry (t+1) absorbedCap=1 ∧
    capPort (t+1) absorbedCap=V (t+2) := by
  have hH : ∀ z ∈ A++[14],z≤18 := append_bound _ _ hA (by simp)
  have he := absorption_edge t q (A++[14]) ht hH
  have hm := middle_terminal_fourteen t A ht hA
  have hr : rightCarry (t+1)=0 := by
    have hp : (t+1)%6=5 := by omega
    simp [rightCarry,hp]
  have hop := actual_opposition (t+1) (middle t (A++[14])) absorbedCap bounds.2.2.1
    (by simpa only [hr,Nat.sub_zero] using hm)
  refine ⟨he.1,he.2,hm,hop,?_⟩
  have hp := (actual_after_absorption (t+1) (by omega)).2.2.2
  simpa only [Nat.add_assoc,Nat.reduceAdd] using hp

/-- Adapter for the exact phase9 packet already established in LeftPacket.
No freshly chosen source prefix or boundary carry is introduced. -/
theorem attained_absorption (u c q : Nat) (K : List Nat)
    (hu : u%6=3) (hc : c≤1) (hK : ∀ z ∈ K,z≤18) :
    mwNextJ 10 (B (u+1)) (U (u+1))
        (source (u+1) q (V3LateRefill.LeftPacket.nextPrefix u K c 1)) (V (u+1)) (C (u+1))=
      U (u+2)++target (u+1) q (V3LateRefill.LeftPacket.nextPrefix u K c 1) ∧
    mwedgeOK 10 (trimEdge (u+1) 0
      (source (u+1) q (V3LateRefill.LeftPacket.nextPrefix u K c 1))
      (target (u+1) q (V3LateRefill.LeftPacket.nextPrefix u K c 1)))=true ∧
    lowCarry (u+2) (middle (u+1) (V3LateRefill.LeftPacket.nextPrefix u K c 1))=1 ∧
    lowCarry (u+2) (middle (u+1) (V3LateRefill.LeftPacket.nextPrefix u K c 1)++
      dual absorbedCap)+highCarry (u+2) absorbedCap=1 ∧
    capPort (u+2) absorbedCap=V (u+3) := by
  let A := leftOdd u K 1++[1+4*c+lowCarry u K,8]
  have hk := low_le u K hK
  have hA : ∀ z ∈ A,z≤18 := by
    apply append_bound _ _ (odd_bound _ _ _)
    intro z hz
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    omega
  have hs : V3LateRefill.LeftPacket.nextPrefix u K c 1=A++[14] := by
    simp only [V3LateRefill.LeftPacket.nextPrefix,A,List.append_assoc,
      List.cons_append,List.nil_append,Nat.reduceAdd]
  simpa only [hs,Nat.add_assoc,Nat.reduceAdd] using
    terminal_fourteen_absorption (u+1) q A (by omega) hA

#print axioms phase4_dual_port
#print axioms middle_terminal_fourteen
#print axioms absorption_edge
#print axioms terminal_fourteen_absorption
#print axioms attained_absorption
end V3LateRefill.Absorption
