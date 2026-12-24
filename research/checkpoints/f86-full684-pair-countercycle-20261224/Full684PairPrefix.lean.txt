import P196.PeriodicCapReturn.RightRootDomain

/-! Necessary two-coefficient edge relation for arbitrary complete spatial-three
right caps. The third source coefficient and actual reverse carry of the
uninspected suffix remain explicit. No cap or global exclusion is asserted. -/
namespace PeriodicCapReturn.Full684PairPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def targetPrefix (s t x y : Nat) : List Nat :=
  (rightFrameAt t s).targetLeft ++ word (t+1) s ++ [x,y]

def Edge (s t a b x y : Nat) : Prop :=
  ∃ c : Fin 19, ∃ e : Fin 2,
    (prefixFrame (rightFrameAt t s) (word t s ++ [a,b,c.val]) e.val).take
      (targetPrefix s t x y).length = targetPrefix s t x y

instance (s t a b x y : Nat) : Decidable (Edge s t a b x y) := by
  unfold Edge
  infer_instance

theorem edge_of_accept (s t a b c x y : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt t s) (word t s ++ (a::b::c::T))
      (word (t+1) s ++ (x::y::U))) : Edge s t a b x y := by
  have hc : c≤18 := h.1 c (by
    apply List.mem_append_right
    simp)
  let e := exitCarry T.reverse (rightFrameAt t s).highIn
  have hf := Dynamics.right_shape (fun u=>tile u s) t
  have he : e≤1 := by
    apply exit_bound _ _ hf.highIn
    intro v hv
    exact h.1 v (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_reverse.mp hv)))))
  have hcrop : (rightFrameAt t s).targetLeft.length≤1 := by
    have hs := hf.targetSum
    omega
  have hlen : (targetPrefix s t x y).length≤6 := by
    simp only [targetPrefix,List.length_append,List.length_cons,List.length_nil]
    change (rightFrameAt t s).targetLeft.length+3+(1+(1+0))≤6
    omega
  have hp := take_window_prefix (rightFrameAt t s) (word t s++[a,b,c]) T
  have hs : (word t s++[a,b,c])++T=word t s++(a::b::c::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hs,h.2.2.1] at hp
  have htarget :
      (rightFrameAt t s).targetLeft ++ (word (t+1) s++(x::y::U)) ++
        (rightFrameAt t s).targetRight =
      targetPrefix s t x y ++ (U++(rightFrameAt t s).targetRight) := by
    simp only [targetPrefix,List.append_assoc,List.cons_append,List.nil_append]
  rw [htarget] at hp
  have hp' := congrArg (List.take (targetPrefix s t x y).length) hp
  have hpLen : (word t s++[a,b,c]).length=6 := rfl
  rw [hpLen,List.take_take,Nat.min_eq_left hlen,List.take_left] at hp'
  refine ⟨⟨c,by omega⟩,⟨e,by omega⟩,?_⟩
  exact hp'.symm

/-- Independent actual rows with the genuine683-to0 closure. -/
def Cycle684 (s : Nat) (p : Nat → Nat × Nat) : Prop :=
  (∀ t, t<684 → (p t).1≤18 ∧ (p t).2≤18) ∧
    ∀ t, t<684 → Edge s t (p t).1 (p t).2
      (p ((t+1)%684)).1 (p ((t+1)%684)).2


private theorem three_cells (Q : List Nat) (h : 3≤Q.length) :
    ∃ a b c T, Q=a::b::c::T := by
  cases Q with
  | nil => simp at h
  | cons a A =>
    cases A with
    | nil => simp at h
    | cons b B =>
      cases B with
      | nil => simp at h
      | cons c T => exact ⟨a,b,c,T,rfl⟩

def capPairs (R : Nat → List Nat) (t : Nat) : Nat × Nat :=
  ((R t).headD 0,(R t).tail.headD 0)

/-- The width assumption is explicit. Every original row, its actual
remaining suffix and the closing683-to0 edge survive this abstraction. -/
theorem cycle_of_right_caps (s : Nat) (R : Nat → List Nat)
    (hw : 3≤(R 0).length)
    (h : RightCaps 684 (fun t=>tile t s) R) : Cycle684 s (capPairs R) := by
  have hwidth : ∀ t, t<684 → 3≤(R t).length := by
    intro t ht
    have he := Dynamics.right_caps_constant_width 684 (fun u=>tile u s)
      (fun _=>rfl) R h t ht
    omega
  constructor
  · intro t ht
    obtain ⟨a,b,c,T,hQ⟩ := three_cells (R t) (hwidth t ht)
    have hb : bounded (R t) := by
      intro v hv
      exact (h t ht).1 v (List.mem_append_right _ hv)
    change (R t).headD 0≤18 ∧ (R t).tail.headD 0≤18
    rw [hQ]
    exact ⟨hb a (by rw [hQ]; simp),hb b (by rw [hQ]; simp)⟩
  · intro t ht
    obtain ⟨a,b,c,T,hQ⟩ := three_cells (R t) (hwidth t ht)
    obtain ⟨x,y,z,U,hZ⟩ := three_cells (R ((t+1)%684))
      (hwidth _ (Nat.mod_lt _ (by decide)))
    have ha := h t ht
    change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%684)) at ha
    rw [hQ,hZ] at ha
    change Edge s t ((R t).headD 0) ((R t).tail.headD 0)
      ((R ((t+1)%684)).headD 0) ((R ((t+1)%684)).tail.headD 0)
    rw [hQ,hZ]
    exact edge_of_accept s t a b c x y T (z::U) ha

#print axioms cycle_of_right_caps

#print axioms edge_of_accept
end PeriodicCapReturn.Full684PairPrefix
