import P196.Boundaries.V3Junctions.PostRefillContinuation.Core
import P196.Boundaries.V3Junctions.PostRefillContinuation.LeftPacket
import P196.Boundaries.V3Junctions.MovingRecharge.Ordinary

/-! Complete original connection from the canonical phase4 frame to the
actual phase0 nextCore. The physical odd LEFT port remains explicit. -/
namespace V3PostRefillContinuation.OriginalPair
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Even V3ComplementBuffer.Boundary
open V3SourceConnection.Regroup V3RefillCompatibility.PostRefill
open V3RefillSupply.LateFrames V3RefillSupply.LateCore
open V3PostRefillContinuation.Core V3PostRefillContinuation.LeftPacket
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def start (t a q : Nat) (P : List Nat) : List Nat :=
  correlated (P++buffer t) (q+1) (second a)
def intermediate (t a q : Nat) (P : List Nat) : List Nat :=
  correlated (middle t P++buffer (t+1)) q (third t a)
def finish (t a q : Nat) (P : List Nat) : List Nat :=
  correlated (advance t P++buffer (t+2)) q (nextCore a)

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P, z≤18) (hQ : ∀ z ∈ Q, z≤18) : ∀ z ∈ P++Q, z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz
private theorem dual_bound (R : List Nat) : ∀ z ∈ dual R, z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega
private theorem correlated_bound (P R : List Nat) (q : Nat)
    (hP : ∀ z ∈ P, z≤18) (hR : ∀ z ∈ R, z≤18) :
    ∀ z ∈ correlated P q R, z≤18 :=
  V3MovingRecharge.word_bound _ _ _ (append_bound _ _ hP (dual_bound R)) hR

theorem complete_pair (t a q : Nat) (P : List Nat)
    (ht : t%6=4) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hleft : leftPort (t+1)
      (norm 10 (middle t P++buffer (t+1)).reverse 1).2=U (t+2)) :
    mwNextJ 10 (B t) (U t) (start t a q P) (V t) (C t)=
      U (t+1)++(intermediate t a q P++V (t+1)) ∧
    mwNextJ 10 (B (t+1)) (U (t+1)) (intermediate t a q P) (V (t+1)) (C (t+1))=
      U (t+2)++(finish t a q P++V (t+2)) := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have ht1 : (t+1)%6=5 := by omega
  have hb := core_data t a ht ha
  have hp0 : capPort t (second a)=V (t+1) := by
    simpa only [rp_zero,List.append_nil] using
      (phase4_tiles t 0 (second a) ht hb.1 (Or.inl (by simp [second]))).2
  have hp1 : capPort (t+1) (third t a)=V (t+2) := by
    simpa only [rp_zero,List.append_nil,Nat.add_assoc] using
      (phase5_tiles (t+1) 0 (third t a) ht1 hb.2.1
        ⟨6,by decide,hb.2.2.2.1⟩).2
  let S := (second a).take 5
  have hdecomp : S++[1]=second a := by simp [S,second]
  have hR : ∀ z ∈ S++[1], z≤18 := by simpa only [hdecomp] using hb.1
  have hPB := append_bound _ _ hP (dual_bound (V t))
  have hraw0 := even_raw_correlated t q (P++buffer t) S 1 he hPB hR
    (buffer_forces_exit t P hP)
  have hprefix : evenPrefix t (P++buffer t) S 1=middle t P++buffer (t+1) :=
    even_buffer_transport t 1 P S he hP hR (by simpa only [hdecomp] using hp0)
  rw [hprefix,hdecomp,hp0] at hraw0
  have hM := V3NeutralChannel.Recharge.leftPrefix_bounded t P ((buffer t).headD 0)
  have hMB := append_bound _ _ hM (dual_bound (V (t+1)))
  have hraw1 := odd_raw_correlated (t+1) q (middle t P++buffer (t+1))
    (third t a) ho hMB hb.2.1 (buffer_forces_exit (t+1) (middle t P) hM)
  have hprefix1 : oddPrefix (t+1) (middle t P++buffer (t+1)) (third t a)=
      advance t P++buffer (t+2) := by
    simpa only [advance,Nat.add_assoc] using
      (odd_buffer_exact_iff (t+1) (middle t P) (third t a) ho hM hb.2.1
        (by simpa only [Nat.add_assoc] using hp1)).mpr hmid
  have hlo := norm_carry_le_one 10 (by decide) (third t a)
    (capIn (t+1) (third t a)) hb.2.1 (by unfold capIn;omega)
  have hport : rightPort (t+1) (exitLow (t+1) (third t a))=V (t+1+1) := by
    simpa only [capPort,ho,if_true,exitLow,Nat.add_assoc] using hp1
  have hz : exitLow (t+1) (third t a)=0 :=
    (odd_port_arithmetic (t+1) _ 0 ho hlo (by decide)).2.mp hport
  have hf : capNext (t+1) (third t a)=nextCore a :=
    (phase5_core_formula t a ht ha).1
  simp only [hz,Nat.sub_zero,hleft,hprefix1,hf,hp1] at hraw1
  constructor
  · simpa only [start,intermediate,correlated,third] using hraw0
  · simpa only [intermediate,finish,correlated] using hraw1

theorem accepted_pair (t a q : Nat) (P : List Nat)
    (ht : t%6=4) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hleft : leftPort (t+1)
      (norm 10 (middle t P++buffer (t+1)).reverse 1).2=U (t+2)) :
    mwedgeOK 10 (trimEdge t 1 (start t a q P) (intermediate t a q P))=true ∧
    mwedgeOK 10 (trimEdge (t+1) 1 (intermediate t a q P) (finish t a q P))=true := by
  have hb := core_data t a ht ha
  have hs := complete_pair t a q P ht ha hP hmid hleft
  have h0 := correlated_bound (P++buffer t) (second a) (q+1)
    (append_bound _ _ hP (dual_bound (V t))) hb.1
  have h1 := correlated_bound (middle t P++buffer (t+1)) (third t a) q
    (append_bound _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
      (dual_bound (V (t+1)))) hb.2.1
  constructor
  · apply (trim_edge_iff_junction t 1 _ _ h0).mpr
    simpa only [rp_succ,rp_zero,List.append_nil] using hs.1
  · apply (trim_edge_iff_junction (t+1) 1 _ _ h1).mpr
    simpa only [rp_succ,rp_zero,List.append_nil,Nat.add_assoc] using hs.2

#print axioms complete_pair
#print axioms accepted_pair
end V3PostRefillContinuation.OriginalPair
