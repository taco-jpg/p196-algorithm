import HCAbelianCover
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K : Nat}

/-- Exact original head predecessor gate, not the scalar SCC diagnostic. -/
theorem head10_predecessor : ∀ (h : Fin 29) (q : Fin 19),
    fullHead29.step h q.val=10 ↔ (h=0 ∨ h=10) ∧ q.val=9 := by decide +kernel

theorem head10_run_only9 (xs : List Nat) (h : Fin 29)
    (hv : ∀ q∈xs,q<19) (hr : fullHead29.run h xs=10) :
    (h=0 ∨ h=10) ∧ ∀ q∈xs,q=9 := by
  induction xs generalizing h with
  | nil => exact ⟨Or.inr hr,by simp⟩
  | cons q qs ih =>
    have hq : q<19 := hv q (by simp)
    obtain ⟨hh,ht⟩ := ih (fullHead29.step h q) (fun z hz => hv z (by simp [hz])) hr
    rcases hh with ha|ha
    · exact False.elim (full_head_step_nonzero h ⟨q,hq⟩ ha)
    · obtain ⟨ha',hq'⟩ := (head10_predecessor h ⟨q,hq⟩).1 ha
      refine ⟨ha',?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with he|he
      · exact he.trans hq'
      · exact ht z he

theorem all_nines_replicate (xs : List Nat) (h : ∀ q∈xs,q=9) :
    xs=List.replicate xs.length 9 := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons,List.replicate_succ]
    rw [←ht,hq]

def unaryC0 : MixedNode HCStates (223*145) := (1,35098,2482)
def unaryC1 : MixedNode HCStates (223*145) := (1,35098,5891)
def unaryCX : FinalCell HCStates := (unaryC1.2.1,0)
def unaryCY : FinalCell (223*145) := (unaryC1.2.2,0)
def unaryCFinish : FinishRow := ⟨none,0⟩

theorem unary_C_packed : unaryCX.1=hcPack 8 10 8 := by decide
theorem unary_C_first : MixedArc hcProfile center2Profile (mixedOrigin hcProfile center2Profile) unaryC0 9 18 := by decide +kernel
theorem unary_C_entry : MixedArc hcProfile center2Profile unaryC0 unaryC1 9 18 := by decide +kernel
theorem unary_C_loop : MixedArc hcProfile center2Profile unaryC1 unaryC1 9 18 := by decide +kernel
theorem unary_C_end : unaryCFinish∈finishRows unaryC1.1.val 0 := by decide +kernel
theorem unary_C_lower (r : Fin 2) : hcRankC unaryCY<hcMinRankP unaryCX r := by
  have h : ∀ r : Fin 2, hcRankC unaryCY<hcMinRankP unaryCX r := by decide +kernel
  exact h r

/-- All alphabet-valid words in the entire source HC cell are unary.
    Therefore every returning mixed SCC segment at this cell has
    source letters 9 only; no 19-dimensional loop basis is possible. -/
theorem unary_C_cell_only9 (xs : List Nat) (hv : ∀ q∈xs,q<19)
    (h : hcProfile.run hcProfile.start xs=unaryCX.1) :
    xs=List.replicate xs.length 9 := by
  rw [hc_run_pack,unary_C_packed] at h
  obtain ⟨_,hh,_⟩ := hc_pack_injective h
  exact all_nines_replicate xs (head10_run_only9 xs fullHead29.start hv hh).2

theorem unary_C_trace (n : Nat) :
    MixedTrace hcProfile center2Profile unaryC1 (List.replicate (n+2) 9) (List.replicate (n+2) 18) := by
  induction n with
  | zero =>
    exact mixed_trace_more hcProfile center2Profile
      (mixed_trace_more hcProfile center2Profile (mixed_trace_start hcProfile center2Profile) unary_C_first) unary_C_entry
  | succ n ih =>
    have h := mixed_trace_more hcProfile center2Profile ih unary_C_loop
    have hN : n+1+2=n+2+1 := by omega
    have h9 : List.replicate (n+1+2) 9=List.replicate (n+2) 9++[9] := by rw [hN]; exact List.replicate_succ'
    have h18 : List.replicate (n+1+2) 18=List.replicate (n+2) 18++[18] := by rw [hN]; exact List.replicate_succ'
    rw [h9,h18]
    exact h

def unaryCU (n : Nat) : Word := ⟨List.replicate (n+2) 9,slotCenter 0⟩
def unaryCV (n : Nat) : Word := ⟨List.replicate (n+2) 18,slotCenter 0⟩

theorem unary_C_link (n : Nat) : Link (unaryCU n) (unaryCV n) := by
  have htr := unary_C_trace n
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound unaryC1.1.val 0 unaryC1.1.isLt (by decide) unaryCFinish unary_C_end
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter 0) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  have hex : terminalExtra s (slotCenter 0)=none := by simpa only [unaryCFinish] using hExtra.symm
  have hcen : terminalCenter s (slotCenter 0)=slotCenter 0 := by simpa only [unaryCFinish] using hCenter.symm
  simpa only [unaryCU,unaryCV,hex,hcen,Option.toList,List.append_nil] using hw

/-- The rank-one unary basis covers ALL physically realizable finite
    abelian group-state fibers at this different source HC cell. -/
theorem unary_C_abelian_local_cover (G : DFA K) (hG : AbelianLetterAction G)
    (r : Fin 2) (g : Fin K) (hp : CofinalActionPhys G unaryCX r g) :
    CofinalActionMixed G center2Profile unaryCX unaryCY r g ∧
      hcRankC unaryCY<hcMinRankP unaryCX r := by
  obtain ⟨a,⟨_,ha,_,b,hl⟩,hr,hg⟩ := hp 0
  have he := unary_C_cell_only9 a.pairs (link_source_alphabet hl) ha
  obtain ⟨p,hp',hperiod⟩ := abelian_action_exponent G hG
  refine ⟨?_,unary_C_lower r⟩
  intro B
  obtain ⟨n,hn,hnmod⟩ := parikh_shift_residue (2*p) 2 (a.pairs.length%(2*p)) B (by omega) (Nat.mod_lt _ (by omega))
  have hmod : (n+2)%(2*p)=a.pairs.length%(2*p) := by rw [Nat.add_comm]; exact hnmod
  have hpar : (n+2)%2=r.val := by
    rw [←twice_mod_parity (n+2) p,hmod,twice_mod_parity,hr]
  have hmp : (n+2)%p=a.pairs.length%p := by
    rw [←twice_mod_original (n+2) p,hmod,twice_mod_original]
  have htr := unary_C_trace n
  refine ⟨unaryCU n,unaryCV n,unary_C_link n,?_,?_,htr.2.1,rfl,htr.2.2,rfl,?_,?_⟩
  · change B≤(List.replicate (n+2) 9).length
    rw [List.length_replicate]; omega
  · change B≤(List.replicate (n+2) 18).length
    rw [List.length_replicate]; omega
  · change (List.replicate (n+2) 9).length%2=r.val
    rwa [List.length_replicate]
  · change G.run G.start (List.replicate (n+2) 9)=g
    have hga : G.run G.start (List.replicate a.pairs.length 9)=g :=
      (congrArg (G.run G.start) he).symm.trans hg
    rw [run_replicate_unary] at hga ⊢
    calc
      unaryLengthRun (fun z => G.step z 9) G.start (n+2) =
          unaryLengthRun (fun z => G.step z 9) G.start ((n+2)%p) :=
        unary_permutation_mod _ G.start p (hperiod 9 (by decide) G.start) (n+2)
      _=unaryLengthRun (fun z => G.step z 9) G.start (a.pairs.length%p) := congrArg _ hmp
      _=unaryLengthRun (fun z => G.step z 9) G.start a.pairs.length :=
        (unary_permutation_mod _ G.start p (hperiod 9 (by decide) G.start) a.pairs.length).symm
      _=g := hga

 
#print axioms head10_predecessor
#print axioms head10_run_only9
#print axioms all_nines_replicate
#print axioms unary_C_packed
#print axioms unary_C_first
#print axioms unary_C_entry
#print axioms unary_C_loop
#print axioms unary_C_end
#print axioms unary_C_lower
#print axioms unary_C_cell_only9
#print axioms unary_C_trace
#print axioms unary_C_link
#print axioms unary_C_abelian_local_cover
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
