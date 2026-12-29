import HCParityHiddenSplit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
variable {J K : Nat} {A : Type}

/-- Exact unary length-memory orbit. No assumption on the input-letter
    transitions of a hypothetical original DFA is made. -/
def unaryLengthRun (f : Fin K → Fin K) (s : Fin K) : Nat → Fin K
  | 0 => s
  | n+1 => f (unaryLengthRun f s n)

theorem unary_length_add_eq (f : Fin K → Fin K) (s : Fin K)
    (a b : Nat) (h : unaryLengthRun f s a=unaryLengthRun f s b) (k : Nat) :
    unaryLengthRun f s (a+k)=unaryLengthRun f s (b+k) := by
  induction k with
  | zero => simpa only [Nat.add_zero] using h
  | succ k ih =>
    rw [Nat.add_succ,Nat.add_succ,unaryLengthRun,unaryLengthRun,ih]

/-- A finite deterministic unary memory is eventually periodic by exact
    finite pigeonhole. This is not an assumption about arbitrary DFAs. -/
theorem unary_length_eventually_periodic (f : Fin K → Fin K) (s : Fin K) :
    ∃ B p, 0<p ∧ ∀ n, B≤n → unaryLengthRun f s (n+p)=unaryLengthRun f s n := by
  let P (a : Fin K) (B : Nat) := ∃ n, B≤n ∧ unaryLengthRun f s n=a
  have hm : ∀ a l m, l≤m → P a m → P a l := by
    intro a l m hle hp
    obtain ⟨n,hn,h⟩ := hp
    exact ⟨n,Nat.le_trans hle hn,h⟩
  have H : ∀ B, ∃ a∈List.finRange K, P a B := by
    intro B
    exact ⟨unaryLengthRun f s B,List.mem_ofFn.mpr ⟨_,rfl⟩,B,Nat.le_refl _,rfl⟩
  obtain ⟨a,_,ha⟩ := finite_cofinal_fiber (List.finRange K) P hm H
  obtain ⟨B,_,hB⟩ := ha 0
  obtain ⟨D,hD,hD'⟩ := ha (B+1)
  refine ⟨B,D-B,by omega,?_⟩
  intro n hn
  have h := unary_length_add_eq f s D B (hD'.trans hB.symm) (n-B)
  have hu : D+(n-B)=n+(D-B) := by omega
  have hv : B+(n-B)=n := by omega
  rwa [hu,hv] at h

theorem eventual_period_multiple (f : Nat → A) (B p n : Nat)
    (h : ∀ k, B≤k → f (k+p)=f k) (hn : B≤n) (d : Nat) :
    f (n+p*d)=f n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h _ (Nat.le_trans hn (Nat.le_add_right _ _)),ih]

theorem eventual_periodic_equal_residue (f : Nat → A) (B p : Nat)
    (h : ∀ n, B≤n → f (n+p)=f n) {m n : Nat}
    (hm : B≤m) (hn : B≤n) (hr : m%p=n%p) : f m=f n := by
  have H : ∀ a b, B≤a → a≤b → a%p=b%p → f a=f b := by
    intro a b ha hab hr
    have hdiv : a/p≤b/p := by
      by_cases hp : p=0
      · simp [hp]
      · exact (Nat.le_div_iff_mul_le (show 0<p by omega)).2
          (Nat.le_trans (Nat.div_mul_le_self a p) hab)
    have hsum : a/p+(b/p-a/p)=b/p := Nat.add_sub_of_le hdiv
    have hb : b=p*(a/p+(b/p-a/p))+a%p := by
      rw [hsum,hr]; exact (Nat.div_add_mod b p).symm
    rw [Nat.mul_add] at hb
    have ha' := Nat.div_add_mod a p
    have hEq : b=a+p*(b/p-a/p) := by omega
    rw [hEq]
    exact (eventual_period_multiple f B p a h ha _).symm
  rcases Nat.le_total m n with hmn|hnm
  · exact H m n hm hmn hr
  · exact (H n m hn hnm hr.symm).symm

/-- A hypothetical original DFA cannot factor even eventually through
    HC together with an arbitrary deterministic finite unary length orbit.
    A separate finite memory of non-length information may still work. -/
theorem no_original_hc_finite_unary_memory (M : DFA J) (f : Fin K → Fin K)
    (s : Fin K) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      hcProfile.run hcProfile.start u.pairs=hcProfile.run hcProfile.start v.pairs →
      u.center=v.center →
      unaryLengthRun f s u.pairs.length=unaryLengthRun f s v.pairs.length →
      (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  obtain ⟨D,p,hp,hper⟩ := unary_length_eventually_periodic f s
  obtain ⟨x,y,i,j,_,hall⟩ := original_mod_fixed_hidden_colors M hc hsafe hs
  obtain ⟨u,v,w,⟨hu,hru,hcu,_⟩,hau,_,hv,_,hrv,hcv,_,_,hvn,_,_,_,hr⟩ :=
    hall p (max B D) hp
  have hlen := eventual_periodic_equal_residue (unaryLengthRun f s) D p hper
    (Nat.le_trans (Nat.le_max_right B D) hu) (Nat.le_trans (Nat.le_max_right B D) hv) hr
  exact hvn ((hobs u v (Nat.le_trans (Nat.le_max_left B D) hu)
    (Nat.le_trans (Nat.le_max_left B D) hv) (hru.trans hrv.symm) (hcu.trans hcv.symm) hlen).1 hau)

/-- Explicit semantic version of the fixed-color physical splitting.
    The transition functions of u and v differ at M.start, so no equality
    of their entire finite transition-monoid actions is possible. -/
theorem original_mod_fixed_semantic_actions (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i j : Fin J, i≠j ∧ ∀ p B, 0<p →
      ∃ u v w : Word, (∃ u', Link u u') ∧ Link v w ∧
      B≤u.pairs.length ∧ B≤v.pairs.length ∧ B≤w.pairs.length ∧
      compact.run compact.start u.pairs=compact.run compact.start v.pairs ∧
      HeadResidual obs1 u.pairs v.pairs ∧ HeadResidual centerObs2 u.pairs v.pairs ∧
      OutputTerminalResidual u.pairs v.pairs ∧ u.center=v.center ∧
      u.pairs.length%p=v.pairs.length%p ∧
      M.accepts u ∧ ¬ M.accepts v ∧ ¬ M.accepts w ∧
      M.run M.start u.pairs=i ∧ M.run M.start v.pairs=j ∧
      ¬ (∀ s : Fin J, M.run s u.pairs=M.run s v.pairs) := by
  obtain ⟨x,y,i,j,hij,hall⟩ := original_mod_fixed_hidden_colors M hc hsafe hs
  refine ⟨i,j,hij,?_⟩
  intro p B hp
  obtain ⟨u,v,w,⟨hu,hru,hcu,hlu⟩,hua,hlv,hv,hw,hrv,hcv,_,_,hva,hwa,hi,hj,hr⟩ := hall p B hp
  have heq := hru.trans hrv.symm
  rw [hc_run_pack,hc_run_pack] at heq
  obtain ⟨ha,hh,hz⟩ := hc_pack_injective heq
  exact ⟨u,v,w,hlu,hlv,hu,hv,hw,ha,full_head1_residual hh,c2_residual hz,
    output_terminal_compact_factor ha,hcu.trans hcv.symm,hr,hua,hva,hwa,hi,hj,
    fun hact => hij (hi.symm.trans ((hact M.start).trans hj))⟩

#print axioms unary_length_add_eq
#print axioms unary_length_eventually_periodic
#print axioms eventual_period_multiple
#print axioms eventual_periodic_equal_residue
#print axioms no_original_hc_finite_unary_memory
#print axioms original_mod_fixed_semantic_actions
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
