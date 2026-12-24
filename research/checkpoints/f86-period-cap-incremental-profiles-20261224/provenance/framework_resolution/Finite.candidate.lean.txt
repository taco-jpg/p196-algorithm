import P196.PeriodicCapReturn.Full684QuadCertificate.Rank

/-! Finite certificate checks. Optional labels may use dense, sparse, or
generated lookup implementations. Every possible bounded four-cell source
is covered; only labelled sources invoke the19*2 physical witness checker.
Lookup metadata is untrusted data, never an assumed graph-completeness fact. -/
namespace PeriodicCapReturn.Full684QuadCertificate
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Label where
  rank : Nat
  color : Nat
deriving DecidableEq, Repr, Inhabited

structure Certificate where
  label : Nat → List Nat → Option Label
  period : Nat → Nat

def packedCode : List Nat → Nat
  | [a,b,c,d] => ((a*19+b)*19+c)*19+d
  | _ => 0

/-- Missing entries cannot witness root membership or transition closure.
An unlisted period defaults to1. It cannot satisfy a root guard; constant
color0 satisfies its internal-edge rule without imposing bulk heads. -/
def Certificate.ofArrays (rows : Array (Array (Option Label)))
    (periods : Array Nat) : Certificate where
  label := fun t A =>
    match rows[t]? with
    | none => none
    | some row =>
      match row[packedCode A]? with
      | none => none
      | some l => l
  period := fun r => (periods[r]?).getD 1

def validB (A : List Nat) : Bool :=
  decide (A.length=4) && A.all (fun x => decide (x≤18))

theorem validB_of (A : List Nat) (hlen : A.length=4) (hb : bounded A) :
    validB A=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true_iff.mpr hlen,?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  exact decide_eq_true_iff.mpr (hb x hx)

theorem four_of_length (A : List Nat) (hlen : A.length=4) :
    ∃ a b c d, A=[a,b,c,d] := by
  cases A with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons a A =>
    cases A with
    | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
    | cons b B =>
      cases B with
      | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
      | cons c C =>
        cases C with
        | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
        | cons d D =>
          cases D with
          | nil => exact ⟨a,b,c,d,rfl⟩
          | cons e E => simp only [List.length_cons] at hlen; omega

def allStatesB (ok : List Nat → Bool) : Bool :=
  (List.range 19).all (fun a => (List.range 19).all (fun b =>
    (List.range 19).all (fun c => (List.range 19).all (fun d =>
      ok [a,b,c,d]))))

theorem allStatesB_sound (ok : List Nat → Bool) (A : List Nat)
    (hlen : A.length=4) (hb : bounded A) (h : allStatesB ok=true) :
    ok A=true := by
  obtain ⟨a,b,c,d,rfl⟩ := four_of_length A hlen
  have ha : a<19 := by have hh := hb a (by simp); omega
  have hb' : b<19 := by have hh := hb b (by simp); omega
  have hc : c<19 := by have hh := hb c (by simp); omega
  have hd : d<19 := by have hh := hb d (by simp); omega
  unfold allStatesB at h
  have h0 := (List.all_eq_true.mp h) a (List.mem_range.mpr ha)
  have h1 := (List.all_eq_true.mp h0) b (List.mem_range.mpr hb')
  have h2 := (List.all_eq_true.mp h1) c (List.mem_range.mpr hc)
  exact (List.all_eq_true.mp h2) d (List.mem_range.mpr hd)

def stepB (C : Certificate) (t : Nat) (l : Label) (B : List Nat) : Bool :=
  match C.label ((t+1)%228) B with
  | none => false
  | some m =>
    decide (l.rank≤m.rank) &&
    decide (l.rank=m.rank → C.period l.rank≠0 →
      ColorStep (C.period l.rank) l.color m.color)

theorem stepB_sound (C : Certificate) (t : Nat) (l : Label) (B : List Nat)
    (h : stepB C t l B=true) :
    ∃ m, C.label ((t+1)%228) B=some m ∧ l.rank≤m.rank ∧
      (l.rank=m.rank → C.period l.rank≠0 →
        ColorStep (C.period l.rank) l.color m.color) := by
  cases he : C.label ((t+1)%228) B with
  | none => simp only [stepB,he] at h; cases h
  | some m =>
    simp only [stepB,he] at h
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨m,rfl,decide_eq_true_iff.mp hh.1,decide_eq_true_iff.mp hh.2⟩

def edgeTargetB (C : Certificate) (t : Nat) (l : Label) (B : List Nat) : Bool :=
  if validB B then stepB C t l B else true

def nodeB (C : Certificate) (s t : Nat) (A : List Nat) (l : Label) : Bool :=
  decide (C.period l.rank=0 → A.headD 0=cell t s) &&
    edgeCheckB s t A (edgeTargetB C t l)

def nodeAtB (C : Certificate) (s t : Nat) (A : List Nat) : Bool :=
  match C.label t A with
  | none => true
  | some l => nodeB C s t A l

def rowB (C : Certificate) (s t : Nat) : Bool :=
  allStatesB (nodeAtB C s t)

def blockB (C : Certificate) (s t a b : Nat) : Bool :=
  (List.range 19).all (fun c => (List.range 19).all (fun d =>
    nodeAtB C s t [a,b,c,d]))

/-- Allows independent kernel leaves for each phase and first-two-cell block. -/
theorem rowB_of_blocks (C : Certificate) (s t : Nat)
    (h : ∀ a b : Fin 19, blockB C s t a.val b.val=true) :
    rowB C s t=true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  exact h ⟨a,List.mem_range.mp ha⟩ ⟨b,List.mem_range.mp hb⟩

def rootB (C : Certificate) (roots : List (List Nat)) : Bool :=
  roots.all (fun A =>
    match C.label 0 A with
    | none => false
    | some l => decide (C.period l.rank=0 ∨ ¬C.period l.rank∣684))

def checkB (C : Certificate) (s : Nat) (roots : List (List Nat)) : Bool :=
  rootB C roots && (List.range 228).all (fun t => rowB C s t)

/-- No monolithic numerical proof is required: separately checked row leaves
and the complete root check can be assembled propositionally. -/
theorem checkB_of_rows (C : Certificate) (s : Nat) (roots : List (List Nat))
    (hr : rootB C roots=true) (h : ∀ t : Fin 228, rowB C s t.val=true) :
    checkB C s roots=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hr,?_⟩
  apply List.all_eq_true.mpr
  intro t ht
  exact h ⟨t,List.mem_range.mp ht⟩

theorem rootB_sound (C : Certificate) (roots : List (List Nat)) (A : List Nat)
    (h : rootB C roots=true) (hm : A∈roots) :
    ∃ l, C.label 0 A=some l ∧ (C.period l.rank=0 ∨ ¬C.period l.rank∣684) := by
  have hh := (List.all_eq_true.mp h) A hm
  cases he : C.label 0 A with
  | none => simp only [he] at hh; cases hh
  | some l =>
    simp only [he] at hh
    exact ⟨l,rfl,decide_eq_true_iff.mp hh⟩

theorem local_check_sound (C : Certificate) (s : Nat) (roots : List (List Nat))
    (hc : checkB C s roots=true) (t : Nat) (ht : t<228)
    (A : List Nat) (hlen : A.length=4) (hb : bounded A)
    (l : Label) (hl : C.label t A=some l) :
    (C.period l.rank=0 → A.headD 0=cell t s) ∧
    ∀ B : List Nat, B.length=4 → bounded B →
      Full684RetainedPrefix.Edge s t A B →
      ∃ m, C.label ((t+1)%228) B=some m ∧ l.rank≤m.rank ∧
        (l.rank=m.rank → C.period l.rank≠0 →
          ColorStep (C.period l.rank) l.color m.color) := by
  have rows := (Bool.and_eq_true_iff.mp hc).2
  have hr := (List.all_eq_true.mp rows) t (List.mem_range.mpr ht)
  have ha := allStatesB_sound (nodeAtB C s t) A hlen hb hr
  simp only [nodeAtB,hl] at ha
  have hn := Bool.and_eq_true_iff.mp ha
  refine ⟨decide_eq_true_iff.mp hn.1,?_⟩
  intro B hBlen hBb hEdge
  have hv := validB_of B hBlen hBb
  have hs := edgeCheckB_sound s t A B (edgeTargetB C t l) hn.2 hBlen hEdge
  simp only [edgeTargetB,hv,ite_true] at hs
  exact stepB_sound C t l B hs

/-- Expand a previously proved initial pair filter by exactly two bounded
free cells. This is root-set bookkeeping, not a new domain census. -/
def rootsFromPairs (pairs : List (List Nat)) : List (List Nat) :=
  pairs.flatMap (fun ab => (List.range 19).flatMap (fun c =>
    (List.range 19).map (fun d => ab++[c,d])))

theorem mem_rootsFromPairs (pairs : List (List Nat)) (A : List Nat)
    (hlen : A.length=4) (hb : bounded A) (hp : A.take 2∈pairs) :
    A∈rootsFromPairs pairs := by
  obtain ⟨a,b,c,d,rfl⟩ := four_of_length A hlen
  have hc : c<19 := by have hh := hb c (by simp); omega
  have hd : d<19 := by have hh := hb d (by simp); omega
  apply List.mem_flatMap.mpr
  refine ⟨[a,b],hp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_range.mpr hc,?_⟩
  exact List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩

#print axioms allStatesB_sound
#print axioms rowB_of_blocks
#print axioms checkB_of_rows
#print axioms rootB_sound
#print axioms local_check_sound
#print axioms mem_rootsFromPairs
end PeriodicCapReturn.Full684QuadCertificate
