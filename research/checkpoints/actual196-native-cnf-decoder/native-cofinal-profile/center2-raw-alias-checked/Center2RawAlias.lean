import CenterRowsAdapter
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem center2_alias_compact : compact.run compact.start [5,13]=compact.run compact.start [6,13] := by decide +kernel

def center2RawObs := preObs (preObs centerObs0)

theorem center1_raw_exact (w : Word) (h : Option Nat) :
    h∈Heads (preObs centerObs0) w ↔ ∃ v, Link w v ∧ v.center=h := by
  unfold Heads
  rw [pre_exact]
  change (∃ v, Link w v ∧ h∈Heads centerObs0 v) ↔ _
  simp only [center0_exact]

theorem center2_raw_exact (w : Word) (h : Option Nat) :
    h∈Heads center2RawObs w ↔ ∃ v z, Link w v ∧ Link v z ∧ z.center=h := by
  unfold center2RawObs Heads
  rw [pre_exact]
  change (∃ v, Link w v ∧ h∈Heads (preObs centerObs0) v) ↔ _
  simp only [center1_raw_exact]
  constructor
  · rintro ⟨v,hv,z,hz,he⟩
    exact ⟨v,z,hv,hz,he⟩
  · rintro ⟨v,z,hv,hz,he⟩
    exact ⟨v,hv,z,hz,he⟩

/-- Literal nested ORIGINAL transducer row equality, not a claim about
    the still-pending finite 145-state quotient. It includes all suffixes. -/
theorem center2_alias_raw : seen center2RawObs [5,13]=seen center2RawObs [6,13] := by decide +kernel

theorem center2_alias_raw_residual : HeadResidual center2RawObs [5,13] [6,13] := by
  intro tail c h
  unfold Heads
  rw [seen_append,seen_append,center2_alias_raw]


def qCenterPair (x y i : Nat) : Nat := if i=0 ∨ i=3 then x else y

theorem qCenterAlias_adm : Admissible 4 (qCenterPair 5 13) := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> decide
  · intro i hi he; omega

theorem qCenterNext_adm : Admissible 4 (qCenterPair 11 7) := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> decide
  · intro i hi he; omega

theorem center2_alias_link : Link ⟨[5,13],none⟩ ⟨[11,7],none⟩ :=
  ⟨4,qCenterPair 5 13,qCenterAlias_adm,by decide +kernel,by decide +kernel⟩

theorem center2_alias_next : Link ⟨[11,7],none⟩ ⟨[2,9],some 14⟩ :=
  ⟨4,qCenterPair 11 7,qCenterNext_adm,by decide +kernel,by decide +kernel⟩

theorem center2_alias_forbidden : ¬ learner54.accepts ⟨[2,9],some 14⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [2,9]) (some 14)=false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)

/-- This exact two-step terminal center observer cannot repair the
    compact223 language, regardless of the candidate's state budget.
    This small witness is an all-input profile result; it does NOT cover
    eventual profiles with arbitrary finite exceptions. -/
theorem no_center2_raw_profile_repair {J : Nat} (M : DFA J)
    (hobs : ∀ u v : Word, compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual center2RawObs u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) : checkSparseRepair M=false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hi := (image_inclusion M).2 ⟨h.1,h.2.1⟩
    have h15 : M.accepts ⟨[15],some 16⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h.2.1,seed_actual_link⟩))
    have h613 : M.accepts ⟨[6,13],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h15,actual_second_link⟩))
    have h513 : M.accepts ⟨[5,13],none⟩ := (hobs ⟨[5,13],none⟩ ⟨[6,13],none⟩ center2_alias_compact
      center2_alias_raw_residual rfl).2 h613
    have h117 : M.accepts ⟨[11,7],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h513,center2_alias_link⟩))
    have h29 : M.accepts ⟨[2,9],some 14⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h117,center2_alias_next⟩))
    exact False.elim (center2_alias_forbidden ((learner_maximal M).1 h.2.2 _ h29))

theorem no_original_center2_raw_profile {J : Nat} (M : DFA J)
    (hobs : ∀ u v : Word, compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual center2RawObs u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hseed
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have hs : Safe (image M) := fun L p ha hw => hsafe L p ha (hi _ hw)
  have hpass : checkSparseRepair M=true := by rw [checkSparseRepair_eq,checkRepair_iff]; exact ⟨hc,hseed,hs⟩
  exact Bool.false_ne_true ((no_center2_raw_profile_repair M hobs).symm.trans hpass)

#print axioms center2_alias_compact
#print axioms center1_raw_exact
#print axioms center2_raw_exact
#print axioms center2_alias_raw
#print axioms center2_alias_raw_residual
#print axioms qCenterAlias_adm
#print axioms qCenterNext_adm
#print axioms center2_alias_link
#print axioms center2_alias_next
#print axioms center2_alias_forbidden
#print axioms no_center2_raw_profile_repair
#print axioms no_original_center2_raw_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
