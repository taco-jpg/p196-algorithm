import P196.UniformSixRelaxationProbe.FinitePrefixMonitor

/-! Exact little-endian three-column packing for inherited monitor components.
The numeric code is qw + b*qz + b*b*qx. Every component keeps its own
local state, predicates, terminal condition and parity convention.
The generic scan theorem is reused after proving the local packed identities.
No saved tuple, physical nonoccurrence or retained-parent coverage is assumed
without an explicit hypothesis. -/
namespace UniformSixRelaxationProbe.FiniteThreeColumnCodec

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

universe u

abbrev Column := Fin 3
abbrev PackedState (b : Nat) := Fin (b*b*b)
abbrev Observation (α : Type u) := Column → α

private theorem pair_lt {a b c d : Nat} (ha : a<b) (hd : d<c) :
    a+b*d<b*c := by
  calc
    a+b*d < b+b*d := Nat.add_lt_add_right ha _
    _ = b*(d+1) := by simp only [Nat.mul_add,Nat.mul_one,Nat.add_comm]
    _ ≤ b*c := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hd)

def pack {b : Nat} (f : Column → Fin b) : PackedState b :=
  ⟨(f 0).val+b*((f 1).val+b*(f 2).val),by
    have h12 := pair_lt (f 1).isLt (f 2).isLt
    have h := pair_lt (f 0).isLt h12
    simpa only [Nat.mul_assoc] using h⟩

theorem pack_value {b : Nat} (f : Column → Fin b) :
    (pack f).val=(f 0).val+b*(f 1).val+b*b*(f 2).val := by
  simp only [pack,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def digit {b : Nat} (hb : 0<b) (q : PackedState b) (d : Column) : Fin b :=
  if d.val=0 then ⟨q.val%b,Nat.mod_lt _ hb⟩
  else if d.val=1 then ⟨(q.val/b)%b,Nat.mod_lt _ hb⟩
  else ⟨q.val/(b*b),by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hb hb)).2
    simpa only [Nat.mul_assoc] using q.isLt⟩

theorem digit_pack {b : Nat} (hb : 0<b)
    (f : Column → Fin b) (d : Column) :
    digit hb (pack f) d=f d := by
  have hd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by
    have h := d.isLt
    omega
  rcases hd with hd | hd | hd
  · have he : d=0 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change ((f 0).val+b*((f 1).val+b*(f 2).val))%b=(f 0).val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f 0).isLt]
  · have he : d=1 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change (((f 0).val+b*((f 1).val+b*(f 2).val))/b)%b=(f 1).val
    rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (f 0).isLt,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f 1).isLt]
  · have he : d=2 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change ((f 0).val+b*((f 1).val+b*(f 2).val))/(b*b)=(f 2).val
    rw [← Nat.div_div_eq_div_mul _ b b,
      Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (f 0).isLt,
      Nat.zero_add,Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (f 1).isLt,Nat.zero_add]

theorem pack_digit {b : Nat} (hb : 0<b) (q : PackedState b) :
    pack (digit hb q)=q := by
  apply Fin.eq_of_val_eq
  change q.val%b+b*((q.val/b)%b+b*(q.val/(b*b)))=q.val
  rw [← Nat.div_div_eq_div_mul _ b b,Nat.mod_add_div,Nat.mod_add_div]

/-- Variant-major ordering: three consecutive columns for each family. -/
def familyVariant {pCount : Nat} (i : Fin (pCount*3)) : Fin pCount :=
  ⟨i.val/3,by have hi := i.isLt; omega⟩

def familyColumn {pCount : Nat} (i : Fin (pCount*3)) : Column :=
  ⟨i.val%3,Nat.mod_lt _ (by decide)⟩

def familyIndex {pCount : Nat} (v : Fin pCount) (d : Column) :
    Fin (pCount*3) :=
  ⟨v.val*3+d.val,by have hv := v.isLt; have hd := d.isLt; omega⟩

theorem family_variant_index {pCount : Nat} (v : Fin pCount) (d : Column) :
    familyVariant (familyIndex v d)=v := by
  apply Fin.eq_of_val_eq
  change (v.val*3+d.val)/3=v.val
  have hd := d.isLt
  omega

theorem family_column_index {pCount : Nat} (v : Fin pCount) (d : Column) :
    familyColumn (familyIndex v d)=d := by
  apply Fin.eq_of_val_eq
  change (v.val*3+d.val)%3=d.val
  have hd := d.isLt
  omega

def packedLength {pCount : Nat} (length : Fin pCount → Nat)
    (i : Fin (pCount*3)) : Nat :=
  length (familyVariant i)

def packedPredicate {pCount : Nat} {α : Type u}
    (predicate : Fin pCount → Nat → α → Prop)
    (i : Fin (pCount*3)) (j : Nat) (x : Observation α) : Prop :=
  predicate (familyVariant i) j (x (familyColumn i))

def packedReset {b : Nat} (seed : Fin b) : PackedState b :=
  pack (fun _ => seed)

def packedDelta {b : Nat} {α : Type u} (hb : 0<b)
    (delta : Fin b → α → Fin b) (q : PackedState b)
    (x : Observation α) : PackedState b :=
  pack (fun d => delta (digit hb q d) (x d))

def packedDecode {b pCount : Nat} (hb : 0<b)
    (decode : Fin b → Fin pCount → Nat → Prop)
    (q : PackedState b) (i : Fin (pCount*3)) (k : Nat) : Prop :=
  decode (digit hb q (familyColumn i)) (familyVariant i) k

def packedMonitorOK {b : Nat} {α : Type u} (hb : 0<b)
    (monitorOK : Fin b → α → Prop) (q : PackedState b)
    (x : Observation α) : Prop :=
  ∀ d : Column, monitorOK (digit hb q d) (x d)

theorem packed_decode_reset {b pCount : Nat} (hb : 0<b)
    (seed : Fin b) (decode : Fin b → Fin pCount → Nat → Prop)
    (hseed : ∀ v, decode seed v=FinitePrefixMonitor.empty)
    (i : Fin (pCount*3)) :
    packedDecode hb decode (packedReset seed) i=FinitePrefixMonitor.empty := by
  unfold packedDecode packedReset
  rw [digit_pack]
  exact hseed (familyVariant i)

theorem packed_decode_step {b pCount : Nat} {α : Type u} (hb : 0<b)
    (length : Fin pCount → Nat) (predicate : Fin pCount → Nat → α → Prop)
    (delta : Fin b → α → Fin b)
    (decode : Fin b → Fin pCount → Nat → Prop)
    (hstep : ∀ q x v, decode (delta q x) v=
      FinitePrefixMonitor.step (length v) (predicate v) (decode q v) x)
    (q : PackedState b) (x : Observation α) (i : Fin (pCount*3)) :
    packedDecode hb decode (packedDelta hb delta q x) i=
      FinitePrefixMonitor.step (packedLength length i)
        (packedPredicate predicate i) (packedDecode hb decode q i) x := by
  unfold packedDecode packedDelta
  rw [digit_pack]
  exact hstep (digit hb q (familyColumn i)) (x (familyColumn i)) (familyVariant i)

theorem packed_monitorOK_iff {b pCount : Nat} {α : Type u} (hb : 0<b)
    (length : Fin pCount → Nat) (predicate : Fin pCount → Nat → α → Prop)
    (decode : Fin b → Fin pCount → Nat → Prop) (monitorOK : Fin b → α → Prop)
    (hallow : ∀ q x, monitorOK q x ↔
      ∀ v, ¬FinitePrefixMonitor.hit (length v) (predicate v) (decode q v) x)
    (q : PackedState b) (x : Observation α) :
    packedMonitorOK hb monitorOK q x ↔
      ∀ i : Fin (pCount*3),
        ¬FinitePrefixMonitor.hit (packedLength length i)
          (packedPredicate predicate i) (packedDecode hb decode q i) x := by
  constructor
  · intro h i
    exact ((hallow _ _).1 (h (familyColumn i))) (familyVariant i)
  · intro h d
    apply (hallow _ _).2
    intro v
    have hi := h (familyIndex v d)
    simpa only [packedLength,packedPredicate,packedDecode,
      FinitePrefixMonitor.hit,family_variant_index,family_column_index] using hi

/-- Component-local identities plus actual nonoccurrence imply packed acceptance.
This applies the accepted scan theorem; no scan induction is repeated. -/
theorem packed_scan_monitorOK {b pCount : Nat} {α : Type u} (hb : 0<b)
    (length : Fin pCount → Nat) (predicate : Fin pCount → Nat → α → Prop)
    (delta : Fin b → α → Fin b) (seed : Fin b)
    (decode : Fin b → Fin pCount → Nat → Prop) (monitorOK : Fin b → α → Prop)
    (xs : Nat → Observation α) (n : Nat)
    (hlength : ∀ v, 2≤length v)
    (hseed : ∀ v, decode seed v=FinitePrefixMonitor.empty)
    (hstep : ∀ q x v, decode (delta q x) v=
      FinitePrefixMonitor.step (length v) (predicate v) (decode q v) x)
    (hallow : ∀ q x, monitorOK q x ↔
      ∀ v, ¬FinitePrefixMonitor.hit (length v) (predicate v) (decode q v) x)
    (hNo : ∀ i : Fin (pCount*3),
      FinitePrefixMonitor.NoWord (packedLength length i)
        (packedPredicate predicate i) xs n) :
    ∀ t, t<n →
      packedMonitorOK hb monitorOK
        (FinitePrefixMonitor.encodedScan (packedDelta hb delta)
          (packedReset seed) xs t) (xs t) := by
  exact FinitePrefixMonitor.encoded_family_monitorOK
    (packedLength length) (packedPredicate predicate)
    (packedDelta hb delta) (packedReset seed) (packedDecode hb decode)
    (packedMonitorOK hb monitorOK) xs n
    (fun i => hlength (familyVariant i))
    (packed_decode_reset hb seed decode hseed)
    (packed_decode_step hb length predicate delta decode hstep)
    (packed_monitorOK_iff hb length predicate decode monitorOK hallow) hNo

#print axioms pack_value
#print axioms digit_pack
#print axioms pack_digit
#print axioms family_variant_index
#print axioms family_column_index
#print axioms packed_decode_reset
#print axioms packed_decode_step
#print axioms packed_monitorOK_iff
#print axioms packed_scan_monitorOK

end UniformSixRelaxationProbe.FiniteThreeColumnCodec
