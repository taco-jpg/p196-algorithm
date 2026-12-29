import HCParityFullFinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
variable {K J : Nat}

/-- Stop at an accepted-residue boundary of the exact strictly descending
    physical rank. This requires NO observer-factor hypothesis. -/
theorem parity_residue_boundary (M : DFA J) (p : Nat) (hp : 0<p)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M hcProfile) :
    ∃ x y k, CofinalAcceptRes hcProfile M x (2*p) k ∧
      CofinalBetweenRes hcProfile hcProfile x y (2*p) k ∧
      ¬ CofinalAcceptRes hcProfile M y (2*p)
        ((k+linkPairDelta (slotCenter x.2.val) (slotCenter y.2.val))%(2*p)) := by
  let Goal := ∃ x y k, CofinalAcceptRes hcProfile M x (2*p) k ∧
      CofinalBetweenRes hcProfile hcProfile x y (2*p) k ∧
      ¬ CofinalAcceptRes hcProfile M y (2*p)
        ((k+linkPairDelta (slotCenter x.2.val) (slotCenter y.2.val))%(2*p))
  have H : ∀ n : Nat, ∀ x k, hcMinRankP x (parityOf k)=n →
      CofinalAcceptRes hcProfile M x (2*p) k → Goal := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x k hx ha
      have hphys := cofinal_res_phys hcProfile M x (2*p) k ha
      have hp2 := cofinal_twice_to_parity hcProfile x p k hphys
      obtain ⟨a,h,c,z,rfl⟩ := hc_cell_decomp x
      have he := hc_physical_parity_eligible a h c z (parityOf k) hp2
      by_cases hd : allowed compact (a,z)=false
      · have hn := hc_denial_from_compact a h c z hd
        obtain ⟨u,⟨hu,hq,hc',_⟩,_,hacc⟩ := ha 0
        exact False.elim (Bool.false_ne_true (hn.symm.trans (long_allowed hcProfile M 0 _ hsub ⟨u,hu,hq,hc',hacc⟩)))
      have hall : allowed compact (a,z)=true := by
        cases hb : allowed compact (a,z) with
        | false => exact False.elim (hd hb)
        | true => rfl
      rcases hc_parity_cover_checked a h c z (parityOf k) he hall with ⟨b,hb,hr⟩|⟨b,hb,hr⟩
      · obtain ⟨y,hy,he'⟩ := cofinal_between_res_lift hcProfile fullProfile hcProjH hc_run_projectsH
          (hcPack a h c,z) b (2*p) k (dense_to_even_res hcProfile fullProfile _ b p k hphys hb)
        let k' := (k+linkPairDelta (slotCenter z.val) (slotCenter y.2.val))%(2*p)
        have hys : y.2=b.2 := congrArg Prod.snd hy
        have hpk : parityOf k'=cellParity (parityOf k) z b.2 := by
          dsimp [k']; rw [even_target_cell_parity,hys]
        have hlt : hcMinRankP y (parityOf k')<n := by
          apply Nat.lt_of_le_of_lt (hc_parity_min_leH y _)
          rwa [hy,hpk,←hx]
        by_cases hyacc : CofinalAcceptRes hcProfile M y (2*p) k'
        · exact ih _ hlt y k' rfl hyacc
        · exact ⟨_,y,k,ha,he',hyacc⟩
      · obtain ⟨y,hy,he'⟩ := cofinal_between_res_lift hcProfile center2Profile hcProjC hc_run_projectsC
          (hcPack a h c,z) b (2*p) k (dense_to_even_res hcProfile center2Profile _ b p k hphys hb)
        let k' := (k+linkPairDelta (slotCenter z.val) (slotCenter y.2.val))%(2*p)
        have hlt : hcMinRankP y (parityOf k')<n := by
          apply Nat.lt_of_le_of_lt (hc_parity_min_leC y _)
          rwa [hy,←hx]
        by_cases hyacc : CofinalAcceptRes hcProfile M y (2*p) k'
        · exact ih _ hlt y k' rfl hyacc
        · exact ⟨_,y,k,ha,he',hyacc⟩
  obtain ⟨x,k,ha⟩ := cofinal_actual_res_exists hcProfile M hc hs (2*p) (by omega)
  exact H _ x k rfl ha

/-- The same source residue is witnessed by accepted and rejected
    physically reconstructible words. Their target need not be actual. -/
def PhysicalModOpposite (R : DFA K) (M : DFA J) (x y : FinalCell K)
    (p B : Nat) (i j : Fin J) : Prop :=
  ∃ u v w : Word,
    PhysicalAt R x B u ∧ M.accepts u ∧
    Link v w ∧ B≤v.pairs.length ∧ B≤w.pairs.length ∧
    R.run R.start v.pairs=x.1 ∧ v.center=slotCenter x.2.val ∧
    R.run R.start w.pairs=y.1 ∧ w.center=slotCenter y.2.val ∧
    ¬ M.accepts v ∧ ¬ M.accepts w ∧
    M.run M.start u.pairs=i ∧ M.run M.start v.pairs=j ∧
    u.pairs.length%p=v.pairs.length%p

theorem physical_mod_opposite_forget (R : DFA K) (M : DFA J) (x y : FinalCell K)
    (p B : Nat) (i j : Fin J) (h : PhysicalModOpposite R M x y p B i j) :
    PhysicalOpposite R M x y B i j := by
  obtain ⟨u,v,w,hu,ha,hl,hv,hw,hq,hc,hqw,hcw,hn,hnw,hi,hj,_⟩ := h
  exact ⟨u,v,w,hu,ha,hl,hv,hw,hq,hc,hqw,hcw,hn,hnw,hi,hj⟩

theorem physical_mod_opposite_mono (R : DFA K) (M : DFA J) (x y : FinalCell K)
    (p q B D : Nat) (i j : Fin J) (hBD : B≤D) (hpq : p∣q)
    (h : PhysicalModOpposite R M x y q D i j) :
    PhysicalModOpposite R M x y p B i j := by
  obtain ⟨u,v,w,⟨hu,hq,hc,hlu⟩,ha,hl,hv,hw,hqv,hcv,hqw,hcw,hn,hnw,hi,hj,hm⟩ := h
  exact ⟨u,v,w,⟨Nat.le_trans hBD hu,hq,hc,hlu⟩,ha,hl,Nat.le_trans hBD hv,Nat.le_trans hBD hw,
    hqv,hcv,hqw,hcw,hn,hnw,hi,hj,by rw [←Nat.mod_mod_of_dvd u.pairs.length hpq,←Nat.mod_mod_of_dvd v.pairs.length hpq,hm]⟩

theorem physical_mod_boundary_opposite (R : DFA K) (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) (x y : FinalCell K)
    (p k B : Nat) (ha : CofinalAcceptRes R M x p k)
    (he : CofinalBetweenRes R R x y p k)
    (hn : ¬ CofinalAcceptRes R M y p
      ((k+linkPairDelta (slotCenter x.2.val) (slotCenter y.2.val))%p)) :
    ∃ i j : Fin J, PhysicalModOpposite R M x y p B i j := by
  classical
  obtain ⟨D,hD⟩ := Classical.not_forall.mp hn
  obtain ⟨u,hu,hum,huacc⟩ := ha B
  obtain ⟨v,w,hvw,hv,hw,hrv,hcv,hrw,hcw,hvm⟩ := he (max B D)
  have hwmod := link_mod_delta hvw p k hvm
  rw [hcv,hcw] at hwmod
  have hnw : ¬ M.accepts w := by
    intro hwacc
    obtain ⟨z,hz⟩ := next_link_exists hvw
    exact hD ⟨w,⟨Nat.le_trans (Nat.le_max_right B D) hw,hrw,hcw,z,hz⟩,hwmod,hwacc⟩
  have hnv : ¬ M.accepts v := by
    intro hvacc
    exact hnw (((image_inclusion M).2 ⟨hc,hs⟩) _
      ((exact_image M _).2 (Or.inr ⟨v,hvacc,hvw⟩)))
  exact ⟨M.run M.start u.pairs,M.run M.start v.pairs,u,v,w,hu,huacc,hvw,
    Nat.le_trans (Nat.le_max_left B D) hv,Nat.le_trans (Nat.le_max_left B D) hw,
    hrv,hcv,hrw,hcw,hnv,hnw,rfl,rfl,hum.trans hvm.symm⟩

theorem original_mod_physical_split (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (p B : Nat) (hp : 0<p) :
    ∃ x y : FinalCell HCStates, ∃ i j : Fin J, PhysicalModOpposite hcProfile M x y p B i j := by
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q ha hw => hsafe L q ha (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  obtain ⟨x,y,k,ha,he,hn⟩ := parity_residue_boundary M p hp hc hs hsub
  obtain ⟨i,j,hm⟩ := physical_mod_boundary_opposite hcProfile M hc hs x y (2*p) k B ha he hn
  exact ⟨x,y,i,j,physical_mod_opposite_mono hcProfile M x y p (2*p) B B i j
    (Nat.le_refl _) ⟨2,Nat.mul_comm _ _⟩ hm⟩

/-- Common periods, growing by a new positive factor at each cutoff. -/
def hiddenPeriod : Nat → Nat
  | 0 => 1
  | n+1 => hiddenPeriod n*(n+1)
theorem hiddenPeriod_pos (n : Nat) : 0<hiddenPeriod n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (by omega)
theorem hiddenPeriod_mono_dvd (a b : Nat) (h : a≤b) : hiddenPeriod a∣hiddenPeriod b := by
  induction b with
  | zero => have : a=0 := by omega
            subst a; exact Nat.dvd_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) ⟨b+1,rfl⟩
theorem hiddenPeriod_dvd (p n : Nat) (hp : 0<p) (h : p≤n) : p∣hiddenPeriod n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : p=n+1
    · subst p; exact ⟨hiddenPeriod n,Nat.mul_comm _ _⟩
    · exact Nat.dvd_trans (ih (by omega)) ⟨n+1,rfl⟩

abbrev ModSplitKey (J : Nat) := FinalCell HCStates × FinalCell HCStates × Fin J × Fin J

def allProfileCells : List (FinalCell HCStates) :=
  (List.finRange HCStates).flatMap fun a => (List.finRange 11).map fun z => (a,z)
theorem allProfileCells_mem (x : FinalCell HCStates) : x∈allProfileCells := by
  apply List.mem_flatMap.mpr
  exact ⟨x.1,List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_map.mpr ⟨x.2,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩

def allModSplitKeys (J : Nat) : List (ModSplitKey J) :=
  allProfileCells.flatMap fun x => allProfileCells.flatMap fun y =>
    (List.finRange J).flatMap fun i => (List.finRange J).map fun j => (x,y,i,j)
theorem allModSplitKeys_mem (x y : FinalCell HCStates) (i j : Fin J) :
    (x,y,i,j)∈allModSplitKeys J := by
  apply List.mem_flatMap.mpr
  refine ⟨x,allProfileCells_mem x,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨y,allProfileCells_mem y,?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_map.mpr ⟨j,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩

/-- One fixed pair of distinct original DFA states in one fixed physical
    HC source cell suffices for the obstruction at EVERY cutoff and EVERY
    positive modulus, with a fixed target cell. This does not assert an
    increasing number of distinct hidden states. -/
theorem original_mod_fixed_hidden_colors (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ x y : FinalCell HCStates, ∃ i j : Fin J, i≠j ∧
      ∀ p B, 0<p → PhysicalModOpposite hcProfile M x y p B i j := by
  let P (k : ModSplitKey J) (n : Nat) :=
    PhysicalModOpposite hcProfile M k.1 k.2.1 (hiddenPeriod n) n k.2.2.1 k.2.2.2
  have hm : ∀ k l n, l≤n → P k n → P k l := fun k l n hle hn =>
    physical_mod_opposite_mono hcProfile M k.1 k.2.1 (hiddenPeriod l) (hiddenPeriod n)
      l n k.2.2.1 k.2.2.2 hle (hiddenPeriod_mono_dvd l n hle) hn
  have H : ∀ n, ∃ k∈allModSplitKeys J, P k n := by
    intro n
    obtain ⟨x,y,i,j,h⟩ := original_mod_physical_split M hc hsafe hs (hiddenPeriod n) n (hiddenPeriod_pos n)
    exact ⟨(x,y,i,j),allModSplitKeys_mem x y i j,h⟩
  obtain ⟨k,_,hk⟩ := finite_cofinal_fiber (allModSplitKeys J) P hm H
  refine ⟨k.1,k.2.1,k.2.2.1,k.2.2.2,?_,?_⟩
  · exact opposite_colors_ne hcProfile M _ _ _ _ 0 (physical_mod_opposite_forget hcProfile M _ _ _ 0 _ _ (hk 0))
  · intro p B hp
    exact physical_mod_opposite_mono hcProfile M _ _ p (hiddenPeriod (max p B)) B (max p B)
      _ _ (Nat.le_max_right p B) (hiddenPeriod_dvd p (max p B) hp (Nat.le_max_left p B)) (hk _)

#print axioms parity_residue_boundary
#print axioms physical_mod_opposite_forget
#print axioms physical_mod_opposite_mono
#print axioms physical_mod_boundary_opposite
#print axioms original_mod_physical_split
#print axioms hiddenPeriod_pos
#print axioms hiddenPeriod_mono_dvd
#print axioms hiddenPeriod_dvd
#print axioms allProfileCells_mem
#print axioms allModSplitKeys_mem
#print axioms original_mod_fixed_hidden_colors
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
