import P196.N76LiteralBridge.SevenModulus

/-! In a bounded decimal word the carry after a non-nine coefficient
is independent of the entering bit. Track the remaining bit explicitly. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def ResetAt (A : List Nat) (i a : Nat) : Prop :=
  (A.getD i 0 ≤ 8 → a = 0) ∧ (10 ≤ A.getD i 0 → a = 1)

def normTwo (u v a : Nat) := (v + (u+a)/10)%10

private theorem scan_aux (A : List Nat) (c : Nat) (hb : bounded A) (hc : c ≤ 1)
    (n : Nat) (hn : n+1 < A.length) :
    ∃ a, a ≤ 1 ∧ (n=0 → a=c) ∧ (0<n → ResetAt A (n-1) a) ∧
      (digits A c).getD (n+1) 0 = normTwo (A.getD n 0) (A.getD (n+1) 0) a := by
  induction n generalizing A c with
  | zero =>
    cases A with
    | nil => simp at hn
    | cons v A =>
      cases A with
      | nil => simp at hn
      | cons w A => exact ⟨c,hc,fun _ => rfl,by omega,rfl⟩
  | succ n ih =>
    cases A with
    | nil => simp at hn
    | cons v A =>
      have hv := hb v (by simp)
      have hA : bounded A := fun b h => hb b (by simp [h])
      have hn' : n+1 < A.length := by simpa using hn
      obtain ⟨a,ha,hz,hr,he⟩ := ih A ((v+c)/10) hA (by omega) hn'
      refine ⟨a,ha,by omega,?_,he⟩
      intro _
      cases n with
      | zero =>
        have heq := hz rfl
        change (v ≤ 8 → a = 0) ∧ (10 ≤ v → a = 1)
        omega
      | succ m => exact hr (by omega)

theorem scan_low (A : List Nat) (c : Nat) (hb : bounded A) (hc : c ≤ 1)
    (j : Nat) (hl : 1 ≤ j) (hj : j < A.length) :
    ∃ a, a ≤ 1 ∧ (2 ≤ j → ResetAt A (j-2) a) ∧
      (digits A c).getD j 0 = normTwo (A.getD (j-1) 0) (A.getD j 0) a := by
  obtain ⟨a,ha,_,hr,he⟩ := scan_aux A c hb hc (j-1) (by omega)
  rw [show j-1+1=j by omega] at he
  exact ⟨a,ha,fun h => hr (by omega),he⟩

private theorem rev_get (A : List Nat) (i : Nat) (hi : i < A.length) :
    A.reverse.getD i 0 = A.getD (A.length-1-i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
      List.getElem?_eq_getElem (by omega), List.getElem_reverse]

theorem scan_high (A : List Nat) (c : Nat) (hb : bounded A) (hc : c ≤ 1)
    (k : Nat) (hk : k+1 < A.length) :
    ∃ a, a ≤ 1 ∧ (k+2 < A.length → ResetAt A (k+2) a) ∧
      (digits A.reverse c).reverse.getD k 0 =
        normTwo (A.getD (k+1) 0) (A.getD k 0) a := by
  let j := A.length-1-k
  have hbr : bounded A.reverse := fun b h => hb b (List.mem_reverse.mp h)
  obtain ⟨a,ha,hr,he⟩ := scan_low A.reverse c hbr hc j (by dsimp [j]; omega)
    (by rw [List.length_reverse]; dsimp [j]; omega)
  refine ⟨a,ha,?_,?_⟩
  · intro h
    have hh := hr (by dsimp [j]; omega)
    unfold ResetAt at hh
    rw [rev_get A _ (by dsimp [j]; omega),
        show A.length-1-(j-2)=k+2 by dsimp [j]; omega] at hh
    exact hh
  · rw [rev_get _ _ (by rw [digits_length,List.length_reverse]; omega),
        digits_length, List.length_reverse, he]
    rw [rev_get A _ (by dsimp [j]; omega),rev_get A _ (by dsimp [j]; omega),
        show A.length-1-(j-1)=k+1 by dsimp [j]; omega,
        show A.length-1-j=k by dsimp [j]; omega]

#print axioms scan_low
#print axioms scan_high
end N76LiteralBridge.FlatComplete
