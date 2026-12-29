import PairwiseSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer Fusion196.Forward
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
def target3 : DFA 3 where
  positive := by decide
  step a q := if a.val=0 then if q=3 then 1 else 2 else a
  final a _ := decide (a.val ≠ 1)
def twoOutputs {K : Nat} (P : DFA K) (u : Word) : Prop :=
  ∀ v, Link u v → ∀ z, Link v z → P.accepts z
theorem twoOutputs_exact {K : Nat} (P : DFA K) (u v z : Word) (h1 : Link u v) (h2 : Link v z) :
    twoOutputs P u ↔ P.accepts z := by
  constructor
  · exact fun h => h v h1 z h2
  · intro h v' hv z' hz
    have he := link_deterministic h1 hv
    subst v'
    exact (link_deterministic h2 hz) ▸ h
def qActual (i : Nat) : Nat := if i=1 then 16 else 15
theorem qActual_adm : Admissible 3 qActual := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hh with rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hh with rfl|rfl|rfl <;> decide
  · intro i hi he
    have hh : i=1 := by omega
    subst i
    decide
theorem actual_second_link : Link ⟨[15],some 16⟩ ⟨[6,13],none⟩ :=
  ⟨3,qActual,qActual_adm,by decide +kernel,by decide +kernel⟩
def qOther (i : Nat) : Nat := if i=0 ∨ i=4 then 10 else if i=2 then 16 else 1
theorem qOther_adm : Admissible 5 qOther := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have hh : i=2 := by omega
    subst i
    decide
theorem other_second_link : Link ⟨[10,1],some 16⟩ ⟨[1,2,8],none⟩ :=
  ⟨5,qOther,qOther_adm,by decide +kernel,by decide +kernel⟩
/-- The small eight-state experimental observer is checked against the exact
two-output-head condition on the three distinguished words. No global
quotient theorem for the eight-state table is claimed. -/
theorem head3_witness_seed :
    head3Observer.accepts ⟨[7],some 18⟩ ↔ twoOutputs target3 ⟨[7],some 18⟩ := by
  rw [twoOutputs_exact target3 _ _ _ seed_actual_link actual_second_link]
  exact ⟨fun _ => rfl,fun _ => head3_seed⟩
theorem head3_witness_first :
    head3Observer.accepts ⟨[5,0],some 18⟩ ↔ twoOutputs target3 ⟨[5,0],some 18⟩ := by
  rw [twoOutputs_exact target3 _ _ _ clash_link other_second_link]
  exact ⟨fun _ => rfl,fun _ => head3_first⟩
theorem head3_witness_second :
    head3Observer.accepts ⟨[6,7],some 18⟩ ↔ twoOutputs target3 ⟨[6,7],some 18⟩ := by
  rw [twoOutputs_exact target3 _ _ _ raw_first_link raw_second_link]
  have hn : ¬ target3.accepts ⟨[3,9,13],none⟩ := by
    intro h
    exact Bool.false_ne_true h
  exact ⟨fun h => False.elim (head3_second h),fun h => False.elim (hn h)⟩
#print axioms twoOutputs_exact
#print axioms qActual_adm
#print axioms actual_second_link
#print axioms qOther_adm
#print axioms other_second_link
#print axioms head3_witness_seed
#print axioms head3_witness_first
#print axioms head3_witness_second
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
