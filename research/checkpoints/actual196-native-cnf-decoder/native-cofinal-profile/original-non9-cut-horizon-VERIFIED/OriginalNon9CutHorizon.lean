import OriginalNon9PrefixCut
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Exact common literal prefix of length k, including existence of
    all k consumed pairs in both words. -/
def OriginalSharedPrefix (u v : Word) (k : Nat) : Prop :=
  ∃ p r r' : List Nat, p.length=k ∧ u.pairs=p++r ∧ v.pairs=p++r'

theorem originalSharedPrefix_mono {u v : Word} {k l : Nat}
    (h : OriginalSharedPrefix u v k) (hle : l≤k) : OriginalSharedPrefix u v l := by
  obtain ⟨p,r,r',hp,hu,hv⟩ := h
  have ht : l≤p.length := by omega
  refine ⟨p.take l,p.drop l++r,p.drop l++r',List.length_take_of_le ht,?_,?_⟩
  · rw [hu,←List.append_assoc,List.take_append_drop]
  · rw [hv,←List.append_assoc,List.take_append_drop]

theorem originalSharedPrefix_take {u v : Word} {k : Nat}
    (h : OriginalSharedPrefix u v k) : u.pairs.take k=v.pairs.take k := by
  obtain ⟨p,r,r',hp,hu,hv⟩ := h
  rw [hu,hv,List.take_append_of_le_length (by omega : k≤p.length),
    List.take_append_of_le_length (by omega : k≤p.length)]

/-- A non9 barrier occurs somewhere in the next R consumed
    coefficients beginning at the literal prefix depth k.
    Its precise position may vary on each original step. -/
def OriginalBarrierWindow (u : Word) (k R : Nat) : Prop :=
  ∃ p r : List Nat, ∃ a : Nat,
    u.pairs=p++a::r ∧ k≤p.length ∧ p.length+1≤k+R ∧ a≠9

/-- One step loses at most R shared prefix positions, provided
    there is an actual non9 barrier in that explicitly specified
    window. This permits both original overflow modes and every
    pair of actual or virtual input centers. -/
theorem original_shared_prefix_window_step {u v u' v' : Word}
    (hu : Link u u') (hv : Link v v') (k R : Nat)
    (hs : OriginalSharedPrefix u v (k+R)) (hb : OriginalBarrierWindow u k R) :
    OriginalSharedPrefix u' v' k := by
  obtain ⟨p,r,a,hp,hk,hR,ha⟩ := hb
  have hsmall := originalSharedPrefix_mono hs hR
  have htake := originalSharedPrefix_take hsmall
  have hx : u.pairs=(p++[a])++r := by simpa [List.append_assoc] using hp
  have hxt : u.pairs.take (p.length+1)=p++[a] := by
    rw [hx,List.take_append_of_le_length (by simp)]
    rw [show p.length+1=(p++[a]).length by simp,List.take_length]
  have hvp : v.pairs=p++a::(v.pairs.drop (p.length+1)) := by
    have hfull := List.take_append_drop (p.length+1) v.pairs
    rw [←htake,hxt] at hfull
    simpa [List.append_assoc] using hfull.symm
  obtain ⟨j,hj,hw,hw',ys,tail,tail',hy,hu',hv'⟩ :=
    original_link_common_non9_prefix hu hv p r (v.pairs.drop (p.length+1)) a hp hvp ha
  exact originalSharedPrefix_mono (show OriginalSharedPrefix u' v' p.length from ⟨ys,tail,tail',hy,hu',hv'⟩) hk

/-- Exact arbitrary-time cut horizon. Starting with k+nR common
    literal pairs, retain k common pairs after n original links
    whenever the actual-side shrinking R-windows all have a
    non9 barrier. No independent boundary carry hypothesis is
    added: it was derived from original transitions. -/
theorem original_shared_prefix_horizon (U V : Nat → Word) (k R n : Nat)
    (hU : ∀ j, j<n → Link (U j) (U (j+1)))
    (hV : ∀ j, j<n → Link (V j) (V (j+1)))
    (hwin : ∀ j, j<n → OriginalBarrierWindow (U j) (k+(n-(j+1))*R) R)
    (hs : OriginalSharedPrefix (U 0) (V 0) (k+n*R)) :
    OriginalSharedPrefix (U n) (V n) k := by
  induction n generalizing U V with
  | zero => simpa using hs
  | succ n ih =>
    have h0 := hwin 0 (by omega)
    have hsub : n+1-(0+1)=n := by omega
    rw [hsub] at h0
    have hs' : OriginalSharedPrefix (U 0) (V 0) (k+n*R+R) := by
      simpa [Nat.succ_mul,Nat.add_assoc] using hs
    have hstep := original_shared_prefix_window_step (hU 0 (by omega)) (hV 0 (by omega)) (k+n*R) R hs' h0
    refine ih (fun j => U (j+1)) (fun j => V (j+1)) ?_ ?_ ?_ hstep
    · intro j hj
      exact hU (j+1) (by omega)
    · intro j hj
      exact hV (j+1) (by omega)
    · intro j hj
      have h := hwin (j+1) (by omega)
      rw [show n+1-(j+1+1)=n-(j+1) by omega] at h
      exact h

/-- Actual-vs-virtual specialization. The virtual trajectory is
    any genuine sequence of original Links (in particular it may
    start from an absent-center truncation), not assumed to be
    the actual 196 orbit. -/
theorem original_actual_cut_horizon (t k R n : Nat) (V : Nat → Word)
    (hV : ∀ j, j<n → Link (V j) (V (j+1)))
    (hwin : ∀ j, j<n →
      OriginalBarrierWindow (actualWord (t+j)) (k+(n-(j+1))*R) R)
    (hs : OriginalSharedPrefix (actualWord t) (V 0) (k+n*R)) :
    OriginalSharedPrefix (actualWord (t+n)) (V n) k := by
  exact original_shared_prefix_horizon (fun j => actualWord (t+j)) V k R n
    (fun j _ => actual_link (t+j)) hV hwin hs

#print axioms OriginalSharedPrefix
#print axioms originalSharedPrefix_mono
#print axioms originalSharedPrefix_take
#print axioms OriginalBarrierWindow
#print axioms original_shared_prefix_window_step
#print axioms original_shared_prefix_horizon
#print axioms original_actual_cut_horizon
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
