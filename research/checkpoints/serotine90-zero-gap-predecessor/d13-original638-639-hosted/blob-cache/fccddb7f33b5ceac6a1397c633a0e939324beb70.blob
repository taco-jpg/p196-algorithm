import Lean.Elab.Tactic.Omega

/-! Exact semantics for an all-prefix monitor.

After t observations, every nonempty proper pattern prefix that is also a
suffix of the consumed stream is retained. The semantics allows all overlaps.
A completed match is reported before consuming the next token into the proper
prefix state. No longest-prefix approximation, packed-bit representation,
retained graph coverage, physical stream, or P196 conclusion is supplied.

The finite encoded-state theorems require explicit seed, transition, and
acceptance identities. They derive monitor admissibility from absence of
actual forbidden windows; pointwise admissibility is not an assumption. -/

namespace UniformSixRelaxationProbe.FinitePrefixMonitor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

/-- A logical state records every active proper prefix length. -/
def empty : Nat → Prop := fun _ => False

/-- Exactly k trailing consumed tokens match the first k pattern predicates. -/
def Active {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) (t k : Nat) : Prop :=
  0<k ∧ k<m ∧ k≤t ∧ ∀ j, j<k → p j (xs (t-k+j))

/-- Extend every active prefix, while independently starting a new length one. -/
def step {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (q : Nat → Prop) (x : α) (k : Nat) : Prop :=
  0<k ∧ k<m ∧ p (k-1) x ∧ (k=1 ∨ q (k-1))

/-- Logical scan after exactly t observations, starting from the empty reset. -/
def scan {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) : Nat → (Nat → Prop)
  | 0 => empty
  | t+1 => step m p (scan m p xs t) (xs t)

/-- Completion at the incoming token; correctness below assumes m≥2. -/
def hit {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (q : Nat → Prop) (x : α) : Prop :=
  q (m-1) ∧ p (m-1) x

/-- A complete actual word starting at s. -/
def Matches {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) (s : Nat) : Prop :=
  ∀ j, j<m → p j (xs (s+j))

/-- A complete actual word ending after the first t observations. -/
def WordEnding {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) (t : Nat) : Prop :=
  m≤t ∧ ∀ j, j<m → p j (xs (t-m+j))

/-- Only windows fully contained in the first n observations are excluded. -/
def NoWord {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) (n : Nat) : Prop :=
  ∀ s, s+m≤n → ¬Matches m p xs s

/-- One transition preserves every overlapping suffix-prefix, in both directions. -/
theorem step_active {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) (t : Nat) :
    step m p (Active m p xs t) (xs t)=Active m p xs (t+1) := by
  funext k
  apply propext
  constructor
  · intro hs
    rcases hs with ⟨hk0,hkm,hlast,hprev⟩
    have hkt : k≤t+1 := by
      rcases hprev with hunit | hactive
      · omega
      · have hp := hactive.2.2.1
        omega
    refine ⟨hk0,hkm,hkt,?_⟩
    intro j hj
    by_cases hjlast : j=k-1
    · subst j
      have hindex : t+1-k+(k-1)=t := by omega
      simpa only [hindex] using hlast
    · rcases hprev with hunit | hactive
      · have hfalse : False := by omega
        exact False.elim hfalse
      · have hjprev : j<k-1 := by omega
        have hmatch := hactive.2.2.2 j hjprev
        have hindex : t-(k-1)+j=t+1-k+j := by omega
        simpa only [hindex] using hmatch
  · intro ha
    rcases ha with ⟨hk0,hkm,hkt,hall⟩
    refine ⟨hk0,hkm,?_,?_⟩
    · have hlastlt : k-1<k := by omega
      have hindex : t+1-k+(k-1)=t := by omega
      simpa only [hindex] using hall (k-1) hlastlt
    · by_cases hunit : k=1
      · exact Or.inl hunit
      · apply Or.inr
        refine ⟨by omega,by omega,by omega,?_⟩
        intro j hj
        have hjlt : j<k := by omega
        have hindex : t+1-k+j=t-(k-1)+j := by omega
        simpa only [hindex] using hall j hjlt

/-- The empty-reset scan is precisely the active-prefix semantics. -/
theorem scan_active {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) (t : Nat) :
    scan m p xs t=Active m p xs t := by
  induction t with
  | zero =>
    funext k
    apply propext
    constructor
    · intro h
      exact False.elim h
    · intro h
      have hk0 := h.1
      have hkt := h.2.2.1
      omega
  | succ t ih =>
    change step m p (scan m p xs t) (xs t)=Active m p xs (t+1)
    rw [ih]
    exact step_active m p xs t

private theorem hit_active_iff {α : Type u} (m : Nat)
    (p : Nat → α → Prop) (xs : Nat → α) (hm : 2≤m) (t : Nat) :
    hit m p (Active m p xs t) (xs t) ↔ WordEnding m p xs (t+1) := by
  constructor
  · intro hh
    rcases hh with ⟨⟨_hk0,_hkm,hkt,hprefix⟩,hlast⟩
    have hmt : m≤t+1 := by omega
    refine ⟨hmt,?_⟩
    intro j hj
    by_cases hjlast : j=m-1
    · subst j
      have hindex : t+1-m+(m-1)=t := by omega
      simpa only [hindex] using hlast
    · have hjprev : j<m-1 := by omega
      have hindex : t-(m-1)+j=t+1-m+j := by omega
      simpa only [hindex] using hprefix j hjprev
  · intro hw
    rcases hw with ⟨hmt,hall⟩
    refine ⟨⟨by omega,by omega,by omega,?_⟩,?_⟩
    · intro j hj
      have hjlt : j<m := by omega
      have hindex : t+1-m+j=t-(m-1)+j := by omega
      simpa only [hindex] using hall j hjlt
    · have hlastlt : m-1<m := by omega
      have hindex : t+1-m+(m-1)=t := by omega
      simpa only [hindex] using hall (m-1) hlastlt

/-- A hit is equivalent to a full actual word ending at this incoming token. -/
theorem hit_scan_iff {α : Type u} (m : Nat) (p : Nat → α → Prop)
    (xs : Nat → α) (hm : 2≤m) (t : Nat) :
    hit m p (scan m p xs t) (xs t) ↔ WordEnding m p xs (t+1) := by
  rw [scan_active]
  exact hit_active_iff m p xs hm t

/-- The full-word equivalence also exposes its exact start index. -/
theorem hit_scan_iff_occurrence {α : Type u} (m : Nat)
    (p : Nat → α → Prop) (xs : Nat → α) (hm : 2≤m) (t : Nat) :
    hit m p (scan m p xs t) (xs t) ↔
      ∃ s, s+m=t+1 ∧ Matches m p xs s := by
  rw [hit_scan_iff m p xs hm t]
  constructor
  · intro h
    refine ⟨t+1-m,?_,h.2⟩
    have hbound := h.1
    omega
  · intro h
    rcases h with ⟨s,hs,hmatch⟩
    have hbound : m≤t+1 := by omega
    have hindex : t+1-m=s := by omega
    refine ⟨hbound,?_⟩
    simpa only [hindex] using hmatch

private theorem noWord_not_ending {α : Type u} (m : Nat)
    (p : Nat → α → Prop) (xs : Nat → α) (n t : Nat)
    (hn : NoWord m p xs n) (ht : t≤n) :
    ¬WordEnding m p xs t := by
  intro hw
  have hbound := hw.1
  have hstart : t-m+m≤n := by omega
  exact (hn (t-m) hstart) hw.2

/-- The finite encoded state uses the same Nat.rec fold as retained-history scan. -/
def encodedScan {α : Type u} {qCount : Nat}
    (delta : Fin qCount → α → Fin qCount)
    (seed : Fin qCount) (xs : Nat → α) (t : Nat) : Fin qCount :=
  Nat.rec seed (fun j state => delta state (xs j)) t

/-- Explicit local decoding identities propagate from ONE empty encoded seed. -/
theorem encoded_scan_active {α : Type u} {qCount : Nat}
    (m : Nat) (p : Nat → α → Prop)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Nat → Prop) (xs : Nat → α)
    (hseed : decode seed=empty)
    (hstep : ∀ q x, decode (delta q x)=step m p (decode q) x)
    (t : Nat) :
    decode (encodedScan delta seed xs t)=Active m p xs t := by
  induction t with
  | zero =>
    change decode seed=Active m p xs 0
    exact hseed.trans (scan_active m p xs 0)
  | succ t ih =>
    change decode (delta (encodedScan delta seed xs t) (xs t))=
      Active m p xs (t+1)
    rw [hstep,ih]
    exact step_active m p xs t

/-- An encoded rejection identity gives the same exact actual-window meaning. -/
theorem encoded_hit_iff {α : Type u} {qCount : Nat}
    (m : Nat) (p : Nat → α → Prop)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Nat → Prop)
    (reject : Fin qCount → α → Prop) (xs : Nat → α)
    (hm : 2≤m) (hseed : decode seed=empty)
    (hstep : ∀ q x, decode (delta q x)=step m p (decode q) x)
    (hreject : ∀ q x, reject q x ↔ hit m p (decode q) x)
    (t : Nat) :
    reject (encodedScan delta seed xs t) (xs t) ↔
      WordEnding m p xs (t+1) := by
  rw [hreject,encoded_scan_active m p delta seed decode xs hseed hstep t]
  exact hit_active_iff m p xs hm t

/-- No actual forbidden window implies every permitted finite scan step is
monitor-admissible. There is no pointwise admissibility input. -/
theorem encoded_monitorOK {α : Type u} {qCount : Nat}
    (m : Nat) (p : Nat → α → Prop)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Nat → Prop)
    (monitorOK : Fin qCount → α → Prop) (xs : Nat → α) (n : Nat)
    (hm : 2≤m) (hseed : decode seed=empty)
    (hstep : ∀ q x, decode (delta q x)=step m p (decode q) x)
    (hallow : ∀ q x, monitorOK q x ↔ ¬hit m p (decode q) x)
    (hNo : NoWord m p xs n) :
    ∀ t, t<n → monitorOK (encodedScan delta seed xs t) (xs t) := by
  intro t ht
  apply (hallow _ _).2
  intro hhit
  have hdecode :=
    encoded_scan_active m p delta seed decode xs hseed hstep t
  have hactual : hit m p (Active m p xs t) (xs t) := by
    simpa only [hdecode] using hhit
  have hword := (hit_active_iff m p xs hm t).1 hactual
  exact (noWord_not_ending m p xs n (t+1) hNo (by omega)) hword

/-- One finite encoded state may package any finite family of overlapping
prefix trackers, including several words or several observed columns.
The acceptance identity is explicit; no concrete bit encoding is asserted. -/
theorem encoded_family_monitorOK {α : Type u} {qCount pCount : Nat}
    (length : Fin pCount → Nat) (predicate : Fin pCount → Nat → α → Prop)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Fin pCount → Nat → Prop)
    (monitorOK : Fin qCount → α → Prop) (xs : Nat → α) (n : Nat)
    (hlength : ∀ i, 2≤length i)
    (hseed : ∀ i, decode seed i=empty)
    (hstep : ∀ q x i,
      decode (delta q x) i=step (length i) (predicate i) (decode q i) x)
    (hallow : ∀ q x,
      monitorOK q x ↔ ∀ i, ¬hit (length i) (predicate i) (decode q i) x)
    (hNo : ∀ i, NoWord (length i) (predicate i) xs n) :
    ∀ t, t<n → monitorOK (encodedScan delta seed xs t) (xs t) := by
  intro t ht
  apply (hallow _ _).2
  intro i hhit
  have hdecode :=
    encoded_scan_active (length i) (predicate i) delta seed
      (fun q => decode q i) xs (hseed i) (fun q x => hstep q x i) t
  have hactual :
      hit (length i) (predicate i)
        (Active (length i) (predicate i) xs t) (xs t) := by
    simpa only [hdecode] using hhit
  have hword :=
    (hit_active_iff (length i) (predicate i) xs (hlength i) t).1 hactual
  exact
    (noWord_not_ending (length i) (predicate i) xs n (t+1)
      (hNo i) (by omega)) hword

#print axioms step_active
#print axioms scan_active
#print axioms hit_scan_iff
#print axioms hit_scan_iff_occurrence
#print axioms encoded_scan_active
#print axioms encoded_hit_iff
#print axioms encoded_monitorOK
#print axioms encoded_family_monitorOK

end UniformSixRelaxationProbe.FinitePrefixMonitor
