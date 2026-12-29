import TailRefinement
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem value_const_bound (q : Nat → Nat) (L : Nat) (h : ∀ i, i<L → q i≤18) :
    value q L ≤ value (fun _ => 18) L := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    change value q L + q L * 10^L ≤ value (fun _ => 18) L + 18*10^L
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (Nat.mul_le_mul_right _ (h L (by omega)))

theorem value_const_mono (L W : Nat) (h : L≤W) :
    value (fun _ => 18) L ≤ value (fun _ => 18) W := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    change value (fun _ => 18) L ≤ value (fun _ => 18) (L+k) + 18*10^(L+k)
    omega

theorem actual_rank_time (t : Nat) : t≤rank (actualWord t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hh := rank_link (actual_link t)
    omega

theorem actual_long_pairs (B : Nat) : ∃ t, B<(actualWord t).pairs.length := by
  let t := value (fun _ => 18) (2*B+1)+1
  refine ⟨t,?_⟩
  by_cases h : B<(actualWord t).pairs.length
  · exact h
  · have hL : (actualState t).1 ≤ 2*B+1 := by
      have he := width_fold (actualState t).1 (actualState t).2
      change foldedWidth (actualWord t) = (actualState t).1 at he
      unfold foldedWidth at he
      have hc : (actualWord t).center.toList.length ≤ 1 := by
        cases (actualWord t).center <;> simp
      omega
    have hv := value_const_bound (actualState t).2 (actualState t).1 (actual_admissible t).2.2.1
    have hm := value_const_mono _ _ hL
    have hr := rank_fold (actualState t).1 (actualState t).2 (actual_admissible t).2.2.2.1
    change rank (actualWord t) = value (actualState t).2 (actualState t).1 at hr
    have ht := actual_rank_time t
    rw [hr] at ht
    have he : value (fun _ => 18) (2*B+1)+1 ≤ t := Nat.le_refl _
    exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans he (Nat.le_trans ht (Nat.le_trans hv hm))))

theorem fold_pairs_lt (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    ∀ x ∈ (foldPrefix L q).pairs, x<19 := by
  intro x hx
  change x ∈ List.ofFn (fun i : Fin (L/2) => q i.val) at hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  have h := ha.2.2.1 i.val (by have := i.isLt; omega)
  omega

theorem fold_head_positive (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (h : 0<(foldPrefix L q).pairs.length) :
    ∃ x xs, (foldPrefix L q).pairs = x::xs ∧ 0<x := by
  cases hp : (foldPrefix L q).pairs with
  | nil => simp [hp] at h
  | cons x xs =>
    have he : ((foldPrefix L q).pairs)[0]'h = x := by simp [hp]
    have hq : ((foldPrefix L q).pairs)[0]'h = q 0 := by
      change (List.ofFn (fun i : Fin (L/2) => q i.val))[0]'h = q 0
      rw [List.getElem_ofFn]
    have hpos := ha.2.1
    rw [hq.symm.trans he] at hpos
    exact ⟨x,xs,rfl,hpos⟩

theorem fold_center_valid (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    CenterValid (foldPrefix L q).center := by
  change CenterValid (inputCenter L q)
  unfold inputCenter
  split
  · trivial
  · change q (L/2)<19 ∧ q (L/2)%2=0
    have hi : L/2<L := by have := ha.1; omega
    exact ⟨by have := ha.2.2.1 (L/2) hi; omega,ha.2.2.2.2 (L/2) hi (by omega)⟩

theorem actual_accepts_every {K : Nat} (M : DFA K) (hc : Closed M)
    (hseed : M.accepts ⟨[7],some 18⟩) (t : Nat) : M.accepts (actualWord t) := by
  induction t with
  | zero => exact hseed
  | succ t ih =>
    exact ((image_inclusion M).2 ⟨hc,hseed⟩) _ ((exact_image M _).2 (Or.inr ⟨_,ih,actual_link t⟩))

#print axioms value_const_bound
#print axioms value_const_mono
#print axioms actual_rank_time
#print axioms actual_long_pairs
#print axioms fold_pairs_lt
#print axioms fold_head_positive
#print axioms fold_center_valid
#print axioms actual_accepts_every
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
