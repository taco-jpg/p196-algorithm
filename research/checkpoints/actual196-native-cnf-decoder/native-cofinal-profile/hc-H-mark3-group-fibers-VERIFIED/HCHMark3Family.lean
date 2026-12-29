import HCHMark3Data
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K : Nat}

def h3Mid : MixedNode HCStates (223*29) := (1,8702,90)
def h3Anchor (flag : Bool) : MixedNode HCStates (223*29) :=
  if flag then (1,14357,188) else (1,14357,101)
def h3In (flag : Bool) : Nat := if flag then 3 else 2
def h3Out (flag : Bool) : Nat := if flag then 6 else 4
def h3X : FinalCell HCStates := (14357,4)
def h3Y (flag : Bool) : FinalCell (223*29) := ((h3Anchor flag).2.2,7)
def h3Finish : FinishRow := ⟨none,7⟩
def h3U (flag : Bool) (n : Nat) : Word := ⟨[1,h3In flag]++List.replicate n 0,slotCenter 4⟩
def h3V (flag : Bool) (n : Nat) : Word := ⟨[2,h3Out flag]++List.replicate n 0,slotCenter 7⟩

theorem h3_packed : h3X.1=hcPack 3 12 2 := by decide
theorem h3_origin : MixedArc hcProfile fullProfile (mixedOrigin hcProfile fullProfile) h3Mid 1 2 := by decide +kernel
theorem h3_entry : ∀ b : Bool, MixedArc hcProfile fullProfile h3Mid (h3Anchor b) (h3In b) (h3Out b) := by decide +kernel
theorem h3_loop : ∀ b : Bool, MixedArc hcProfile fullProfile (h3Anchor b) (h3Anchor b) 0 0 := by decide +kernel
theorem h3_finish : ∀ b : Bool, h3Finish∈finishRows (h3Anchor b).1.val 4 := by decide +kernel
theorem h3_anchor_source : ∀ b : Bool, (h3Anchor b).2.1=h3X.1 := by decide
theorem h3_rank_one : ∀ r : Fin 2, hcMinRankP h3X r=1 := by decide +kernel
theorem h3_good_rank : ∀ r : Fin 2, hcRankHP (h3Y false) r=0 := by decide +kernel
theorem h3_bad_rank : ∀ r : Fin 2, hcRankHP (h3Y true) r=7 := by decide +kernel

theorem h3_trace (b : Bool) (n : Nat) :
    MixedTrace hcProfile fullProfile (h3Anchor b)
      (h3U b n).pairs (h3V b n).pairs := by
  induction n with
  | zero =>
    exact mixed_trace_more hcProfile fullProfile
      (mixed_trace_more hcProfile fullProfile (mixed_trace_start hcProfile fullProfile) h3_origin) (h3_entry b)
  | succ n ih =>
    simpa only [h3U,h3V,List.append_assoc,hidden_replicate_snoc] using
      mixed_trace_more hcProfile fullProfile ih (h3_loop b)

theorem h3_family_link (b : Bool) (n : Nat) :
    Link (h3U b n) (h3V b n) ∧
      hcProfile.run hcProfile.start (h3U b n).pairs=h3X.1 ∧
      (h3U b n).center=slotCenter h3X.2.val ∧
      fullProfile.run fullProfile.start (h3V b n).pairs=(h3Y b).1 ∧
      (h3V b n).center=slotCenter (h3Y b).2.val := by
  have htr := h3_trace b n
  refine ⟨?_,htr.2.1.trans (h3_anchor_source b),rfl,htr.2.2,rfl⟩
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound (h3Anchor b).1.val 4 (h3Anchor b).1.isLt (by decide) h3Finish (h3_finish b)
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter 4) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  have hex : terminalExtra s (slotCenter 4)=none := by simpa only [h3Finish] using hExtra.symm
  have hcen : terminalCenter s (slotCenter 4)=slotCenter 7 := by simpa only [h3Finish] using hCenter.symm
  simpa only [hex,hcen,Option.toList,List.append_nil,h3U,h3V] using hw

/-- Positive H family: preserve arbitrary finite action with injective
    zero, by literal extension of [1,2]++0^m. Same source, target H rank0.
    No claim about all group-state fibers of the whole source cell. -/
theorem h3_good_action_matching (G : DFA K)
    (h0 : ∀ a b, G.step a 0=G.step b 0 → a=b) (B m : Nat) :
    ∃ n, B≤n ∧ n%2=0 ∧
      (∀ s, G.run s (h3U false (m+n)).pairs=G.run s (h3U false m).pairs) ∧
      Link (h3U false (m+n)) (h3V false (m+n)) ∧
      hcProfile.run hcProfile.start (h3U false (m+n)).pairs=h3X.1 ∧
      fullProfile.run fullProfile.start (h3V false (m+n)).pairs=(h3Y false).1 ∧
      ∀ r : Fin 2, hcRankHP (h3Y false) (cellParity r h3X.2 (h3Y false).2)<hcMinRankP h3X r := by
  obtain ⟨p,hp,hper⟩ := zero_action_exponent G h0
  let n := p*(2*(B+1))
  have hn : B≤n := by
    have h := Nat.mul_le_mul_right (2*(B+1)) (show 1≤p by omega)
    dsimp [n]; omega
  have hn2 : n%2=0 := by
    dsimp [n]
    rw [←Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_assoc,Nat.mul_mod_right]
  obtain ⟨hl,hx,_,hy,_⟩ := h3_family_link false (m+n)
  refine ⟨n,hn,hn2,?_,hl,hx,hy,?_⟩
  · intro s
    change G.run s ([1,h3In false]++List.replicate (m+n) 0)=G.run s ([1,h3In false]++List.replicate m 0)
    rw [←List.replicate_append_replicate,←List.append_assoc,G.run_append,run_replicate_unary]
    exact unary_period_mul _ _ p (2*(B+1)) (hper _)
  · intro r
    rw [h3_good_rank,h3_rank_one]; decide

#print axioms h3_packed
#print axioms h3_origin
#print axioms h3_entry
#print axioms h3_loop
#print axioms h3_finish
#print axioms h3_anchor_source
#print axioms h3_rank_one
#print axioms h3_good_rank
#print axioms h3_bad_rank
#print axioms h3_trace
#print axioms h3_family_link
#print axioms h3_good_action_matching
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
