import P196.UniformSixRelaxationProbe.FinitePrefixMonitor
import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor

/-! Exact nine-state codec for the original binary-last interval component.
States0..6 record the common prefix length. States7/8 record length7
with the actual source low6 equal to0/1. The incoming terminal inlet is free.

The local decoder retains both classified families before position6.
Coefficient8 occurs only at the head of the proper prefix, so a fresh
head cannot simultaneously extend a nonempty proper prefix. Every
original offset retains its parity test. The total update is separated
from rejection, as required by the accepted generic scan theorem.

No inherited parent table, reset-after-five literal, physical coverage,
or retained-edge completeness is asserted by this module. -/
namespace UniformSixRelaxationProbe.FiniteBinaryLastIntervalCodec

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev Token := FiniteFourteenStateEightWordMonitor.Token
abbrev State := Fin 9
abbrev Variant := Fin 2

def prefixValue : Nat → Nat
  | 0 => 8
  | 1 => 16
  | 2 => 14
  | 3 => 9
  | _ => 0

def common (j : Nat) (x : Token) : Prop :=
  x.value.val=prefixValue j ∧ x.phase.val%2=j%2

instance (j : Nat) (x : Token) : Decidable (common j x) := by
  unfold common
  infer_instance

/-- The bounds depend on the stored SOURCE inlet, never the target inlet. -/
def outside (low value : Nat) : Prop :=
  value<2+4*low ∨ 6+2*low<value

def terminal (v : Variant) (x : Token) : Prop :=
  x.phase.val%2=1 ∧ outside v.val x.value.val

def familyPredicate (v : Variant) (j : Nat) (x : Token) : Prop :=
  if j<7 then common j x ∧ (j=6 → x.low.val=v.val)
  else if j=7 then terminal v x
  else False

/-- The two families share lengths1..6; length7 also records low6. -/
def decode (q : State) (v : Variant) (k : Nat) : Prop :=
  0<k ∧ k<8 ∧
    ((k≤6 ∧ q.val=k) ∨ (k=7 ∧ q.val=7+v.val))

def reset : State := ⟨0,by decide⟩

/-- Original extension-first update after separating the rejection test. -/
def delta (q : State) (x : Token) : State :=
  if hq : q.val<7 then
    if common q.val x then
      if q.val=6 then
        ⟨7+x.low.val,by have hl : x.low.val<2 := x.low.isLt; omega⟩
      else
        ⟨q.val+1,by omega⟩
    else if common 0 x then ⟨1,by decide⟩ else reset
  else if common 0 x then ⟨1,by decide⟩ else reset

def monitorOK (q : State) (x : Token) : Prop :=
  ¬(7≤q.val ∧ x.phase.val%2=1 ∧ outside (q.val-7) x.value.val)

instance (q : State) (x : Token) : Decidable (monitorOK q x) := by
  unfold monitorOK outside
  infer_instance

/-- None is the original negative rejection result. -/
def advance (q : State) (x : Token) : Option State :=
  if monitorOK q x then some (delta q x) else none

theorem decode_reset (v : Variant) :
    decode reset v=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  change (0<k ∧ k<8 ∧
    ((k≤6 ∧ 0=k) ∨ (k=7 ∧ 0=7+v.val))) ↔ False
  constructor
  · rintro ⟨hpos,_hlt,hcode⟩
    rcases hcode with ⟨_,heq⟩ | ⟨_,heq⟩ <;> omega
  · intro h
    exact False.elim h

/-- Only the nine state labels, two classes, and eight prefix indices split.
The token remains symbolic; no state/token table is introduced. -/
theorem decode_step (q : State) (x : Token) (v : Variant) :
    decode (delta q x) v =
      FinitePrefixMonitor.step 8 (familyPredicate v) (decode q v) x := by
  have hdelta : (delta q x).val =
      (if q.val<7 then
        if common q.val x then
          if q.val=6 then 7+x.low.val else q.val+1
        else if common 0 x then 1 else 0
      else if common 0 x then 1 else 0) := by
    by_cases hlt : q.val<7
    · by_cases hc : common q.val x
      · by_cases hlast : q.val=6
        · have hc6 : common 6 x := by simpa only [hlast] using hc
          simp [delta,hlt,hc,hlast,hc6]
        · simp [delta,hlt,hc,hlast]
      · by_cases hs : common 0 x <;> simp [delta,reset,hlt,hc,hs]
    · by_cases hs : common 0 x <;> simp [delta,reset,hlt,hs]
  funext k
  apply propext
  change (0<k ∧ k<8 ∧
      ((k≤6 ∧ (delta q x).val=k) ∨
        (k=7 ∧ (delta q x).val=7+v.val))) ↔
    (0<k ∧ k<8 ∧ familyPredicate v (k-1) x ∧
      (k=1 ∨ (0<k-1 ∧ k-1<8 ∧
        (((k-1)≤6 ∧ q.val=k-1) ∨ (k-1=7 ∧ q.val=7+v.val)))))
  simp only [hdelta]
  clear hdelta
  by_cases hk : k<8
  · rcases q with ⟨q,hq⟩
    rcases v with ⟨v,hv⟩
    have hqs : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 := by
      omega
    have hvs : v=0 ∨ v=1 := by omega
    have hks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by
      omega
    have hl : x.low.val<2 := x.low.isLt
    have hls : x.low.val=0 ∨ x.low.val=1 := by omega
    by_cases hstart : common 0 x <;>
      by_cases hnext : common q x <;>
      simp only [Fin.val_mk,hstart,hnext,ite_true,ite_false] <;>
      rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hvs with rfl | rfl <;>
      rcases hks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hls with hl0 | hl1 <;>
      simp_all [decode,delta,reset,familyPredicate,common,prefixValue,
        FinitePrefixMonitor.step,and_assoc,and_left_comm,and_comm]
  · simp [decode,FinitePrefixMonitor.step,hk]

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔
      ∀ v : Variant,
        ¬FinitePrefixMonitor.hit 8 (familyPredicate v) (decode q v) x := by
  rcases q with ⟨q,hq⟩
  have hqs : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 := by
    omega
  constructor
  · intro h v
    rcases v with ⟨v,hv⟩
    have hvs : v=0 ∨ v=1 := by omega
    rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hvs with rfl | rfl <;>
      simp_all [monitorOK,FinitePrefixMonitor.hit,decode,familyPredicate,terminal]
  · intro h
    have h0 := h (⟨0,by decide⟩ : Variant)
    have h1 := h (⟨1,by decide⟩ : Variant)
    rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [monitorOK,FinitePrefixMonitor.hit,decode,familyPredicate,terminal]

/-- Reuse the accepted scan theorem with the exact two local families. -/
theorem scan_noWord_monitorOK (xs : Nat → Token) (n : Nat)
    (hNo : ∀ v : Variant,
      FinitePrefixMonitor.NoWord 8 (familyPredicate v) xs n) :
    ∀ t, t<n →
      monitorOK (FinitePrefixMonitor.encodedScan delta reset xs t) (xs t) := by
  exact FinitePrefixMonitor.encoded_family_monitorOK
    (fun _ : Variant => 8) familyPredicate delta reset decode monitorOK xs n
    (fun _ => (show 2≤8 from by decide)) decode_reset decode_step monitorOK_iff hNo

#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
#print axioms scan_noWord_monitorOK
end UniformSixRelaxationProbe.FiniteBinaryLastIntervalCodec
