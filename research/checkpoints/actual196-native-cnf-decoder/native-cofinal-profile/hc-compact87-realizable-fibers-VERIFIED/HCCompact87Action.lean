import HCCompact87Physical
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K : Nat}

def core87Potential (a : Fin 223) : Nat := if a=5 then 2 else if a=25 then 0 else 1
def core87Phase (a : Fin 223) : Nat := if a=26 then 1 else 0

theorem core87_edge_counts (a b : Fin 223) (q : Nat) (h : Compact87Edge a q b) :
    ([q] : List Nat).count 5+core87Potential a =
      2*([q] : List Nat).count 10+([q] : List Nat).count 15+core87Potential b ∧
    (core87Phase a+([q] : List Nat).count 15)%2=core87Phase b := by
  unfold Compact87Edge at h
  rcases h with h|h|h|h|h|h|h|h <;>
    obtain ⟨ha,hq,hb⟩ := h <;> subst a <;> subst q <;> subst b <;> decide

/-- Exact integer-balance and mod2 constraints on every word ending
    in the genuine backward cone, not merely the chosen paired SCC. -/
theorem core87_count_reverse (zs : List Nat) (hv : ∀ q∈zs.reverse,q<19)
    (hc : Compact87Core (compact.run compact.start zs.reverse)) :
    zs.reverse.count 5+1=2*zs.reverse.count 10+zs.reverse.count 15+
      core87Potential (compact.run compact.start zs.reverse) ∧
    zs.reverse.count 15%2=core87Phase (compact.run compact.start zs.reverse) := by
  induction zs with
  | nil => decide
  | cons q qs ih =>
    have hq : q<19 := hv q (by simp)
    have hp : ∀ r∈qs.reverse,r<19 := fun r hr => hv r (by simp [hr])
    let a := compact.run compact.start qs.reverse
    let b := compact.step a q
    have hstep : Compact87Core b := by
      simpa only [List.reverse_cons,DFA.run_append,DFA.run_singleton] using hc
    have he : Compact87Edge a q b := (compact87_gate a ⟨q,hq⟩).1 hstep
    obtain ⟨hprev,_⟩ := compact87_edge_source a b q he
    obtain ⟨hcharge,hphase⟩ := ih hp hprev
    obtain ⟨hedge,hpar⟩ := core87_edge_counts a b q he
    change qs.reverse.count 5+1=2*qs.reverse.count 10+qs.reverse.count 15+core87Potential a at hcharge
    change qs.reverse.count 15%2=core87Phase a at hphase
    simp only [List.reverse_cons,DFA.run_append,DFA.run_singleton,List.count_append]
    change qs.reverse.count 5+([q] : List Nat).count 5+1 =
      2*(qs.reverse.count 10+([q] : List Nat).count 10)+(qs.reverse.count 15+([q] : List Nat).count 15)+core87Potential b ∧
      (qs.reverse.count 15+([q] : List Nat).count 15)%2=core87Phase b
    constructor
    · omega
    · rw [Nat.add_mod (qs.reverse.count 15) (([q] : List Nat).count 15) 2,hphase]
      rw [Nat.add_mod (core87Phase a) (([q] : List Nat).count 15) 2] at hpar
      have hh : core87Phase a%2=core87Phase a := by unfold core87Phase; split <;> decide
      rwa [hh] at hpar

/-- Full-alphabet lattice is genuinely impossible in this entire
    compact87 source language, not merely one selected SCC. -/
theorem core87_source_counts (xs : List Nat) (hv : ∀ q∈xs,q<19)
    (hc : compact.run compact.start xs=87) :
    xs.count 5=2*xs.count 10+xs.count 15 ∧ xs.count 15%2=0 ∧
      (∀ q, ¬ Compact87Letter q → xs.count q=0) := by
  have hcore : Compact87Core (compact.run compact.start xs) := by rw [hc]; decide
  have h := core87_count_reverse xs.reverse
    (by simpa only [List.reverse_reverse] using hv) (by simpa only [List.reverse_reverse] using hcore)
  simp only [List.reverse_reverse,hc] at h
  have hp : core87Potential 87=1 := by decide
  have hz : core87Phase 87=0 := by decide
  rw [hp,hz] at h
  refine ⟨by omega,h.2,?_⟩
  intro q hq
  exact List.count_eq_zero_of_not_mem (fun hmem => hq (core87_alphabet xs hv hc q hmem))

/-- Only the zero transformation needs to be a finite permutation.
    All other letter actions may be arbitrary and may fail to commute. -/
theorem zero_action_exponent (G : DFA K) (h0 : ∀ a b, G.step a 0=G.step b 0 → a=b) :
    ∃ p, 0<p ∧ ∀ s, unaryLengthRun (fun z => G.step z 0) s p=s := by
  let P : Fin K → Nat → Prop := fun a p => unaryLengthRun (fun z => G.step z 0) a p=a
  obtain ⟨p,hp,h⟩ := finite_common_positive_multiple (List.finRange K) P
    (fun a _ => unary_permutation_period _ h0 a) (fun a p h n => unary_period_mul _ a p n h)
  exact ⟨p,hp,fun s => h s (List.mem_ofFn.mpr ⟨_,rfl⟩)⟩

/-- Genuine group action + parity lifting for ANY alphabet-valid word
    reaching compact87, by an append-only zero suffix. This avoids the
    unattainable full Parikh lattice and preserves literal input order. -/
theorem core87_action_matching (G : DFA K) (h0 : ∀ a b, G.step a 0=G.step b 0 → a=b)
    (B : Nat) (xs : List Nat) (hv : ∀ q∈xs,q<19) (hc : compact.run compact.start xs=87) :
    ∃ u w : Word, B≤u.pairs.length ∧ u.pairs.length%2=xs.length%2 ∧
      (∀ s, G.run s u.pairs=G.run s xs) ∧ Link u w ∧
      hcProfile.run hcProfile.start u.pairs=core87CX.1 ∧ u.center=slotCenter core87CX.2.val ∧
      center2Profile.run center2Profile.start w.pairs=core87CY.1 ∧ w.center=slotCenter core87CY.2.val ∧
      ∀ r : Fin 2, hcRankC core87CY<hcMinRankP core87CX r := by
  obtain ⟨p,hp,hper⟩ := zero_action_exponent G h0
  let d := p*(2*(B+1))
  have h2 : 2*(B+1)≤d := Nat.le_trans (by omega)
    (Nat.mul_le_mul_right (2*(B+1)) (show 1≤p by omega))
  have hd : 0<d := by omega
  have hlen : d-1+1=d := by omega
  obtain ⟨hl,hu,huc,hv',hwc⟩ := core87_suffix_link xs hv hc (d-1)
  refine ⟨core87U xs (d-1),core87V xs (d-1),?_,?_,?_,hl,hu,huc,hv',hwc,core87_lower⟩
  · change B≤(xs++List.replicate (d-1+1) 0).length
    rw [List.length_append,List.length_replicate,hlen]
    omega
  · change (xs++List.replicate (d-1+1) 0).length%2=xs.length%2
    rw [List.length_append,List.length_replicate,hlen]
    have hd2 : d%2=0 := by
      dsimp [d]
      rw [←Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_assoc,Nat.mul_mod_right]
    rw [Nat.add_mod,hd2,Nat.add_zero,Nat.mod_mod]
  · intro s
    change G.run s (xs++List.replicate (d-1+1) 0)=G.run s xs
    rw [G.run_append,run_replicate_unary,hlen]
    exact unary_period_mul _ _ p (2*(B+1)) (hper _)

/-- One additional exact portion of HCActionCover, proved for the wider
    class in which only the zero letter is injective, not assumed
    commuting/permuting all alphabet actions. -/
theorem core87_action_local_cover (G : DFA K) (h0 : ∀ a b, G.step a 0=G.step b 0 → a=b)
    (r : Fin 2) (g : Fin K) (hp : CofinalActionPhys G core87CX r g) :
    CofinalActionMixed G center2Profile core87CX core87CY r g ∧
      hcRankC core87CY<hcMinRankP core87CX r := by
  obtain ⟨a,⟨_,ha,_,v,hl⟩,hr,hg⟩ := hp 0
  rw [hc_run_pack,core87_packed] at ha
  obtain ⟨hcompact,_,_⟩ := hc_pack_injective ha
  refine ⟨?_,core87_lower r⟩
  intro B
  obtain ⟨u,w,hu,hur,hact,hlink,hq,hc,hv,hw,_⟩ :=
    core87_action_matching G h0 B a.pairs (link_source_alphabet hl) hcompact
  exact ⟨u,w,hlink,hu,Nat.le_trans hu (link_pairs_mono hlink),hq,hc,hv,hw,hur.trans hr,(hact G.start).trans hg⟩

#print axioms core87_edge_counts
#print axioms core87_count_reverse
#print axioms core87_source_counts
#print axioms zero_action_exponent
#print axioms core87_action_matching
#print axioms core87_action_local_cover
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
