import P196.SeamPeriod76.LiteralCheckerBridge.Adapter

namespace N76RootSuffixObstruction
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 2000000

def HasTail (tails : List (List Nat)) (Q : List Nat) : Prop :=
  ∃ S ∈ tails, ∃ P, Q = P ++ S

def Good (tails : List (List Nat)) (r : Nat) (U : List Nat) : Prop :=
  U ≠ [] ∧ (U.getLastD 0 = r → U.dropLast ∈ tails)

instance (tails : List (List Nat)) (r : Nat) (U : List Nat) :
    Decidable (Good tails r U) := by
  unfold Good
  infer_instance

def evenTail (S : List Nat) (c h k : Nat) : List Nat :=
  List.zipWith (· + ·) ((digits S c).drop 1 ++ [k + exitCarry S c])
    (digits S.reverse h).reverse

def oddTail (S : List Nat) (c k : Nat) : List Nat :=
  aligned S c 0 ++ [2*k + exitCarry S c]

theorem last_decomposition (U : List Nat) (hn : U ≠ []) :
    U.dropLast ++ [U.getLastD 0] = U := by
  have he := List.dropLast_concat_getLast hn
  simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hn,
    Option.getD_some] using he

theorem suffix_conclude (P U Z : List Nat) (T : List (List Nat))
    (r : Nat) (he : P ++ U = Z ++ [r]) (hg : Good T r U) : HasTail T Z := by
  have hu := last_decomposition U hg.1
  have he' : (P ++ U.dropLast) ++ [U.getLastD 0] = Z ++ [r] := by
    rw [List.append_assoc, hu]
    exact he
  have hr : U.getLastD 0 = r := by
    have h := congrArg (fun L : List Nat => L.getLastD 0) he'
    simpa only [List.getLastD_concat] using h
  rw [hr] at he'
  exact ⟨U.dropLast, hg.2 hr, P, (List.append_cancel_right he').symm⟩

theorem even_window_split (P A : List Nat) (a l h k j : Nat) :
    ∃ W, window (P ++ a::A) l h [k + exitCarry (P ++ a::A) l] [j] [] =
      W ++ evenTail (a::A) (exitCarry P l) h k := by
  let W := List.zipWith (· + ·)
    (digits P l ++ [(a+exitCarry P l)%10])
    ([j] ++ (digits P.reverse (exitCarry (a::A).reverse h)).reverse)
  refine ⟨W, ?_⟩
  unfold window evenTail
  rw [digits_append, List.reverse_append, digits_append, List.reverse_append,
    exit_append]
  simp only [digits, List.drop_succ_cons, List.drop_zero, List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits P l ++ [(a+exitCarry P l)%10])
    (l₂ := [j] ++ (digits P.reverse (exitCarry (a::A).reverse h)).reverse)
    (l₁' := digits A ((a+exitCarry P l)/10) ++ [k+exitCarry (a::A) (exitCarry P l)])
    (l₂' := (digits (a::A).reverse h).reverse) (by simp [digits_length])
  simpa only [W, List.append_assoc, List.cons_append, List.nil_append] using hz

theorem odd_window_split (P S : List Nat) (l k : Nat) :
    ∃ W, window (P ++ S) l 0 [k + exitCarry (P ++ S) l] [] [k] =
      W ++ oddTail S (exitCarry P l) k := by
  refine ⟨aligned P l (exitCarry S.reverse 0), ?_⟩
  rw [odd_window, aligned_append, exit_append]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [oddTail, List.append_assoc, Nat.two_mul,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem even_step (P S Z : List Nat) (l h k j r : Nat)
    (hl : l ≤ 1) (hb : bounded (P ++ S)) (hs : S ≠ [])
    (he : window (P ++ S) l h [k + exitCarry (P ++ S) l] [j] [] = Z ++ [r])
    (T : List (List Nat))
    (cert : ∀ c : Fin 2, Good T r (evenTail S c.val h k)) : HasTail T Z := by
  have hc : exitCarry P l ≤ 1 := exit_bound P l hl
    (fun x hx => hb x (List.mem_append_left S hx))
  obtain ⟨a,A,rfl⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨W,hw⟩ := even_window_split P A a l h k j
  have ht : W ++ evenTail (a::A) (exitCarry P l) h k = Z ++ [r] := hw.symm.trans he
  exact suffix_conclude W _ Z T r ht (cert ⟨exitCarry P l, by omega⟩)

theorem odd_step (P S Z : List Nat) (l k : Nat)
    (hl : l ≤ 1) (hb : bounded (P ++ S))
    (he : window (P ++ S) l 0 [k + exitCarry (P ++ S) l] [] [k] = Z ++ [2*k])
    (T : List (List Nat))
    (cert : ∀ c : Fin 2, Good T (2*k) (oddTail S c.val k)) : HasTail T Z := by
  have hc : exitCarry P l ≤ 1 := exit_bound P l hl
    (fun x hx => hb x (List.mem_append_left S hx))
  obtain ⟨W,hw⟩ := odd_window_split P S l k
  have ht : W ++ oddTail S (exitCarry P l) k = Z ++ [2*k] := hw.symm.trans he
  exact suffix_conclude W _ Z T (2*k) ht (cert ⟨exitCarry P l, by omega⟩)

#print axioms even_step
#print axioms odd_step
end N76RootSuffixObstruction
