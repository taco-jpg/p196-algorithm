import HCParityUnaryObstruction
import HCParikhAllLetters
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K : Nat}

/-- A finite abelian transition group action on the original alphabet:
    all original letter transformations are injective (hence finite
    permutations), and they commute. The totalization outside 0..18
    is irrelevant. -/
def AbelianLetterAction (G : DFA K) : Prop :=
    (∀ q, q<19 → ∀ a b, G.step a q=G.step b q → a=b) ∧
    (∀ q r, q<19 → r<19 → ∀ s, G.step (G.step s q) r=G.step (G.step s r) q)

theorem unary_power_add (f : Fin K → Fin K) (s : Fin K) (a b : Nat) :
    unaryLengthRun f s (a+b)=unaryLengthRun f (unaryLengthRun f s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,unaryLengthRun,unaryLengthRun,ih]

theorem unary_power_injective (f : Fin K → Fin K) (hf : ∀ a b, f a=f b → a=b) (n : Nat) :
    ∀ a b, unaryLengthRun f a n=unaryLengthRun f b n → a=b := by
  induction n with
  | zero => intro a b h; exact h
  | succ n ih =>
    intro a b h
    exact ih a b (hf _ _ h)

theorem unary_permutation_period (f : Fin K → Fin K) (hf : ∀ a b, f a=f b → a=b) (s : Fin K) :
    ∃ p, 0<p ∧ unaryLengthRun f s p=s := by
  obtain ⟨B,p,hp,hper⟩ := unary_length_eventually_periodic f s
  have h := hper B (Nat.le_refl _)
  rw [Nat.add_comm B p,unary_power_add] at h
  exact ⟨p,hp,unary_power_injective f hf B _ _ h⟩

theorem unary_period_mul (f : Fin K → Fin K) (s : Fin K) (p n : Nat)
    (hp : unaryLengthRun f s p=s) :
    unaryLengthRun f s (p*n)=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,unary_power_add,ih,hp]

theorem finite_common_positive_multiple {A : Type} (L : List A) (P : A → Nat → Prop)
    (hex : ∀ a∈L, ∃ p, 0<p ∧ P a p)
    (hmul : ∀ a p, P a p → ∀ n, P a (p*n)) :
    ∃ p, 0<p ∧ ∀ a∈L, P a p := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,hp,hxp⟩ := hex x (by simp)
    obtain ⟨m,hm,hxm⟩ := ih (fun a ha => hex a (by simp [ha]))
    refine ⟨p*m,Nat.mul_pos hp hm,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a; exact hmul x p hxp m
    · rw [Nat.mul_comm]; exact hmul a m (hxm a h) p

/-- Exponent exists simultaneously for all 19 original letters and all
    finite states; no supplied exponent or algebra library assumption. -/
theorem abelian_action_exponent (G : DFA K) (hG : AbelianLetterAction G) :
    ∃ p, 0<p ∧ ∀ q, q<19 → ∀ s, unaryLengthRun (fun z => G.step z q) s p=s := by
  let L := (List.range 19).flatMap (fun q => (List.finRange K).map (fun s => (q,s)))
  let P : Nat × Fin K → Nat → Prop := fun a p => unaryLengthRun (fun z => G.step z a.1) a.2 p=a.2
  have hL : ∀ a∈L, ∃ p, 0<p ∧ P a p := by
    intro a ha
    obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp ha
    obtain ⟨s',hs',rfl⟩ := List.mem_map.mp he
    exact unary_permutation_period _ (hG.1 q (List.mem_range.mp hq)) _
  have hm : ∀ a p, P a p → ∀ n, P a (p*n) := by
    intro a p hp n
    exact unary_period_mul _ _ p n hp
  obtain ⟨p,hp,h⟩ := finite_common_positive_multiple L P hL hm
  refine ⟨p,hp,?_⟩
  intro q hq s
  apply h (q,s)
  exact List.mem_flatMap.mpr ⟨q,List.mem_range.mpr hq,List.mem_map.mpr ⟨s,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩

theorem unary_permutation_mod (f : Fin K → Fin K) (s : Fin K) (p : Nat)
    (hp : unaryLengthRun f s p=s) (n : Nat) :
    unaryLengthRun f s n = unaryLengthRun f s (n%p) := by
  calc
    unaryLengthRun f s n = unaryLengthRun f s (p*(n/p)+n%p) := congrArg _ (Nat.div_add_mod n p).symm
    _ = _ := by rw [unary_power_add,unary_period_mul f s p (n/p) hp]

theorem run_replicate_unary (G : DFA K) (s : Fin K) (q n : Nat) :
    G.run s (List.replicate n q)=unaryLengthRun (fun z => G.step z q) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',G.run_append,G.run_singleton,ih,unaryLengthRun]

#print axioms unary_power_add
#print axioms unary_power_injective
#print axioms unary_permutation_period
#print axioms unary_period_mul
#print axioms finite_common_positive_multiple
#print axioms abelian_action_exponent
#print axioms unary_permutation_mod
#print axioms run_replicate_unary
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
