import HC28GrowthPrefixObstruction
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Exact inverse output-prefix enumeration retains the literal input
    coefficients, not only reachable carry states. Terminal-extra
    emission is deliberately excluded. -/
def gc28InvPrefix (s : State) : List Nat → List (List Nat)
  | [] => [[]]
  | o::os => (List.finRange 19).flatMap fun q =>
      (List.finRange 2).flatMap fun b =>
        if Transition s q.val (nextState s q.val b.val) ∧ emit s q.val b.val=o
        then (gc28InvPrefix (nextState s q.val b.val) os).map (fun tail => q.val::tail)
        else []

theorem gc28InvPrefix_complete {s : State} {u v : Word} (hw : Walk s u v)
    (p r : List Nat) (hp : v.pairs=p++r) (hlen : p.length≤u.pairs.length) :
    u.pairs.take p.length ∈ gc28InvPrefix s p := by
  induction hw generalizing p r with
  | stop s c ht =>
    have hnil : p=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst p
    simp [gc28InvPrefix]
  | more s t q u v he hw ih =>
    cases p with
    | nil => simp [gc28InvPrefix]
    | cons a p =>
      have hcons : emit s q t.high::v.pairs=a::(p++r) := hp
      have ha := (List.cons.inj hcons).1
      have hv := (List.cons.inj hcons).2
      have hlen' : p.length≤u.pairs.length := by
        change p.length+1≤u.pairs.length+1 at hlen
        omega
      have hmem := ih p r hv hlen'
      let i : Fin 19 := ⟨q,by have := he.1; omega⟩
      let j : Fin 2 := ⟨t.high,by have := he.2.2.1; omega⟩
      have ht : nextState s i.val j.val=t := he.2.2.2.2.symm
      have he' : Transition s i.val (nextState s i.val j.val) := by rw [ht]; exact he
      have hg : emit s i.val j.val=a := ha
      change q::(u.pairs.take p.length)∈gc28InvPrefix s (a::p)
      unfold gc28InvPrefix
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_flatMap.mpr
        ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩⟩
      rw [if_pos ⟨he',hg⟩,ht]
      exact List.mem_map.mpr ⟨_,hmem,rfl⟩

def gc28FlatParent (b : Fin 4) : List Nat :=
  [3,7,7,5,7+b.val/2,5+10*(b.val%2)]

/-- Exact single literal inverse prefix for each b. Multiplicity of
    carry paths is irrelevant but all retained literal inputs agree. -/
theorem gc28_flat_inverse_six_check : ∀ b : Fin 4,
    (gc28InvPrefix (initial 0) [6,14,14,10,14+b.val,10]).all
      (fun p => decide (p=gc28FlatParent b))=true := by
  decide +kernel

/-- No overflow path exists for any sufficiently long physical Link to
    a target with the initial gc28 six coefficients. Its genuine
    input prefix is forced to the flat inverse independently of every
    remaining coefficient or literal center. -/
theorem gc28_link_inverse_six {u v : Word} (hl : Link u v)
    (hlen : 6≤u.pairs.length) (b : Fin 4) (r : List Nat)
    (hp : v.pairs=[6,14,14,10,14+b.val,10]++r) :
    Walk (initial 0) u v ∧ u.pairs.take 6=gc28FlatParent b := by
  obtain ⟨k,hk,hw⟩ := (link_iff u v).mp hl
  have he : k=0 ∨ k=1 := by omega
  rcases he with rfl|rfl
  · have hmem := gc28InvPrefix_complete hw [6,14,14,10,14+b.val,10] r hp (by simpa using hlen)
    exact ⟨hw,of_decide_eq_true (List.all_eq_true.mp (gc28_flat_inverse_six_check b) _ hmem)⟩
  · have hne := gc28OutPrefix_complete hw [initial 1] (by simp)
      [6,14,14,10,14+b.val,10] r hp (by simpa using hlen)
    exact False.elim (hne (gc28_growth_dead_six b))

/-- Uniform prefix shift iff demanded target occurs; no assumption of
    any actual occurrence. This retains the actual source and literal
    forward Walk, not a virtual arbitrary finite word. -/
theorem gc28_actual_flat_inverse_six (t : Nat)
    (hlen : 6≤(actualWord t).pairs.length) (b : Fin 4) (r : List Nat)
    (hp : (actualWord (t+1)).pairs=[6,14,14,10,14+b.val,10]++r) :
    Walk (initial 0) (actualWord t) (actualWord (t+1)) ∧
    (actualWord t).pairs=gc28FlatParent b++(actualWord t).pairs.drop 6 := by
  obtain ⟨hw,he⟩ := gc28_link_inverse_six (actual_link t) hlen b r hp
  exact ⟨hw,by rw [←he,List.take_append_drop]⟩

#print axioms gc28InvPrefix
#print axioms gc28InvPrefix_complete
#print axioms gc28FlatParent
#print axioms gc28_flat_inverse_six_check
#print axioms gc28_link_inverse_six
#print axioms gc28_actual_flat_inverse_six
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
