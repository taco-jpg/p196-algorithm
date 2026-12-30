import P196.InterfaceDynamics.MultibandSafety.Partition

/-! The exact output-palindrome test depends only on finite interface data.
It may be evaluated with every paired run set to length2. -/

namespace PaperMultiBandSafety

open Agent109 PaperMultiBand

def CorePal (a : Nat) (g : Nat) : List Layer → Word → Prop
  | [],C => (coreDigits a C g).reverse=coreDigits a C g
  | l::ls,C => (innerRight a l.symbol l.block g).reverse=innerLeft a l.symbol l.block g ∧
      CorePal l.symbol g ls C

theorem core_palindrome_iff (a g : Nat) (ls : List Layer) (C : Word)
    (hl : ValidLayers ls) (hC : Bounded C) (hg : g≤1) :
    (coreDigits a (source ls C) g).reverse=coreDigits a (source ls C) g ↔
      CorePal a g ls C := by
  induction ls generalizing a with
  | nil => rfl
  | cons l ls ih =>
    have h := valid_tail l ls hl
    rw [source,core_partition a l.symbol l.extra g l.block (source ls C)
      h.1.1 (source_bounded ls C h.2 hC) h.1.2.1 h.1.2.2 hg,
      palindrome_padded _ _ _ _ _ (inner_lengths _ _ _ _),ih l.symbol h.2]
    rfl

def OutputPal (S : Config) : Prop :=
  (outerRight S.first.symbol S.first.block S.clock).reverse=
      outerLeft S.first.symbol S.first.block ∧
    CorePal S.first.symbol S.clock S.rest S.center

theorem normalized_palindrome_iff (S : Config) (hv : S.Valid) :
    (normalize S.word 0).reverse=normalize S.word 0 ↔ OutputPal S := by
  have hl := valid_tail S.first S.rest hv.1
  rw [Config.word,outer_partition S.first S.rest S.center hv.1 hv.2,
    palindrome_padded _ _ _ _ _ (outer_lengths _ _ _),
    core_palindrome_iff S.first.symbol _ S.rest S.center hl.2 hv.2
      (actual_overflow_bit S.first.symbol S.first.block hl.1.1 hl.1.2.1)]
  rfl

def shortLayer (l : Layer) : Layer := {l with extra:=0}
def shorten (ls : List Layer) : List Layer := ls.map shortLayer
def short (S : Config) : Config := ⟨shortLayer S.first,shorten S.rest,S.center⟩

theorem shorten_valid (ls : List Layer) (hl : ValidLayers ls) : ValidLayers (shorten ls) := by
  intro l hl'
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl'
  exact hl a ha

theorem short_valid (S : Config) (hv : S.Valid) : (short S).Valid := by
  have hs : shortLayer S.first::shorten S.rest=shorten (S.first::S.rest) := rfl
  exact ⟨hs ▸ shorten_valid _ hv.1,hv.2⟩

theorem corePal_shorten (a g : Nat) (ls : List Layer) (C : Word) :
    CorePal a g (shorten ls) C ↔ CorePal a g ls C := by
  induction ls generalizing a with
  | nil => rfl
  | cons l ls ih =>
    change (_ ∧ CorePal l.symbol g (shorten ls) C) ↔
      (_ ∧ CorePal l.symbol g ls C)
    rw [ih]
    rfl

theorem outputPal_short (S : Config) : OutputPal (short S) ↔ OutputPal S := by
  change (_ ∧ CorePal S.first.symbol S.clock (shorten S.rest) S.center) ↔
    (_ ∧ CorePal S.first.symbol S.clock S.rest S.center)
  rw [corePal_shorten]
  rfl

theorem length_two_test (S : Config) (hv : S.Valid) :
    (normalize S.word 0).reverse=normalize S.word 0 ↔
      (normalize (short S).word 0).reverse=normalize (short S).word 0 := by
  rw [normalized_palindrome_iff S hv,
    normalized_palindrome_iff (short S) (short_valid S hv),outputPal_short]

def palindromeTest (S : Config) : Bool :=
  decide ((normalize (short S).word 0).reverse=normalize (short S).word 0)

theorem exact_palindrome_test (S : Config) (hv : S.Valid) (n : Nat)
    (hn : pairWord n=S.word) :
    Lychrel196.Palindrome (Lychrel196.step n) ↔ palindromeTest S=true := by
  rw [Agent109.Compat.palindrome_eq,Agent109.Compat.step_eq,step_palindrome_iff,hn,
    length_two_test S hv]
  simp only [palindromeTest,decide_eq_true_eq]

theorem short_idempotent (S : Config) : short (short S)=short S := by
  cases S with
  | mk l ls C =>
    simp only [short,shortLayer,shorten,List.map_map]
    congr 1

theorem test_shape_invariant (S T : Config) (h : short S=short T) :
    palindromeTest S=palindromeTest T := by
  simp only [palindromeTest,h]

end PaperMultiBandSafety
