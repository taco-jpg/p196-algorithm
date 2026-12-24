import P196.PeriodicCapReturn.RightRootDomain

/-! Necessary three-coefficient graph for complete spatial-three right caps.
The fourth source coefficient and the actual reverse carry of the remaining
suffix are explicit witnesses. All 684 rows and the closing edge are retained.
This source contains no graph enumeration, candidate, or cap exclusion. -/
namespace PeriodicCapReturn.Full684TriplePrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Physical right-frame geometry, with the frame alias made explicit. -/
theorem right_prefix_fields (s t : Nat) :
    (rightFrameAt t s).highLeft0 = (rightFrameAt t s).highLeft1 ∧
    (rightFrameAt t s).targetLeft.length =
      (N76LiteralBridge.tableFrame (t%76)).targetLeft.length ∧
    (rightFrameAt t s).targetLeft.length≤1 := by
  have hf : N76UniformCapGluing.Shape (rightFrameAt t s) :=
    Dynamics.right_shape (fun u=>tile u s) t
  have hsum : (rightFrameAt t s).targetLeft.length +
      (rightFrameAt t s).targetRight.length = 1 := hf.targetSum
  refine ⟨?_,?_,?_⟩
  · rw [right_frame_formula]
    rfl
  · rw [right_frame_formula]
    simp only [PeriodicCapGluing.rightFrame,List.length_replicate]
  · omega

/-- The high-left list is independent of the inspected-prefix exit carry.
The actual remaining-suffix carry is still an argument to normalization. -/
theorem fixed_right_prefix (s t : Nat) (P : List Nat) (e : Nat) :
    prefixFrame (rightFrameAt t s) P e =
      List.zipWith (·+·) (digits P (rightFrameAt t s).lowIn)
        ((rightFrameAt t s).highLeft0 ++ (digits P.reverse e).reverse) := by
  have hh := (right_prefix_fields s t).1
  have hi :
      (if exitCarry P.reverse e=0 then (rightFrameAt t s).highLeft0
        else (rightFrameAt t s).highLeft1) =
      (rightFrameAt t s).highLeft0 := by
    split
    · rfl
    · exact hh.symm
  simp only [prefixFrame,hi]

def targetPrefix (s t x y z : Nat) : List Nat :=
  (rightFrameAt t s).targetLeft ++ word (t+1) s ++ [x,y,z]

/-- Inspect seven source cells: the three bulk cells and four free cells.
Keep the complete target prefix, including all three target free cells. -/
def Edge (s t a b c x y z : Nat) : Prop :=
  ∃ d : Fin 19, ∃ e : Fin 2,
    (prefixFrame (rightFrameAt t s) (word t s ++ [a,b,c,d.val]) e.val).take
      (targetPrefix s t x y z).length = targetPrefix s t x y z

private theorem targetPrefix_length_le (s t x y z : Nat) :
    (targetPrefix s t x y z).length≤7 := by
  have hcrop := (right_prefix_fields s t).2.2
  simp only [targetPrefix,List.length_append,List.length_cons,List.length_nil]
  change (rightFrameAt t s).targetLeft.length+3+(1+(1+(1+0)))≤7
  omega

/-- The existential witnesses are the actual fourth source coefficient and
the carry obtained by normalizing the actual uninspected suffix in reverse. -/
theorem edge_of_accept (s t a b c d x y z : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt t s) (word t s ++ (a::b::c::d::T))
      (word (t+1) s ++ (x::y::z::U))) : Edge s t a b c x y z := by
  have hd : d≤18 := h.1 d (by
    apply List.mem_append_right
    simp)
  let e := exitCarry T.reverse (rightFrameAt t s).highIn
  have hf : N76UniformCapGluing.Shape (rightFrameAt t s) :=
    Dynamics.right_shape (fun u=>tile u s) t
  have he : e≤1 := by
    apply exit_bound _ _ hf.highIn
    intro v hv
    exact h.1 v (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_reverse.mp hv))))))
  have hlen := targetPrefix_length_le s t x y z
  have hp := take_window_prefix (rightFrameAt t s) (word t s++[a,b,c,d]) T
  have hs : (word t s++[a,b,c,d])++T=word t s++(a::b::c::d::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hs,h.2.2.1] at hp
  have htarget :
      (rightFrameAt t s).targetLeft ++ (word (t+1) s++(x::y::z::U)) ++
        (rightFrameAt t s).targetRight =
      targetPrefix s t x y z ++ (U++(rightFrameAt t s).targetRight) := by
    simp only [targetPrefix,List.append_assoc,List.cons_append,List.nil_append]
  rw [htarget] at hp
  have hp' := congrArg (List.take (targetPrefix s t x y z).length) hp
  have hpLen : (word t s++[a,b,c,d]).length=7 := rfl
  rw [hpLen,List.take_take,Nat.min_eq_left hlen,List.take_left] at hp'
  refine ⟨⟨d,by omega⟩,⟨e,by omega⟩,?_⟩
  exact hp'.symm

/-- Every vertex is reused on both incident edges. Only the hidden fourth
coefficient and remaining-suffix carry are existential on each edge. -/
def Cycle684 (s : Nat) (p : Nat → Nat × Nat × Nat) : Prop :=
  (∀ t, t<684 → (p t).1≤18 ∧ (p t).2.1≤18 ∧ (p t).2.2≤18) ∧
    ∀ t, t<684 → Edge s t (p t).1 (p t).2.1 (p t).2.2
      (p ((t+1)%684)).1 (p ((t+1)%684)).2.1 (p ((t+1)%684)).2.2

private theorem four_cells (Q : List Nat) (h : 4≤Q.length) :
    ∃ a b c d T, Q=a::b::c::d::T := by
  cases Q with
  | nil => simp at h
  | cons a A =>
    cases A with
    | nil => simp at h
    | cons b B =>
      cases B with
      | nil => simp at h
      | cons c C =>
        cases C with
        | nil => simp at h
        | cons d T => exact ⟨a,b,c,d,T,rfl⟩

def capTriples (R : Nat → List Nat) (t : Nat) : Nat × Nat × Nat :=
  ((R t).headD 0,(R t).tail.headD 0,(R t).tail.tail.headD 0)

/-- Width at least four is explicit. Constant width follows from the accepted
physical width theorem; no equality between the three 228-row laps is used. -/
theorem cycle_of_right_caps (s : Nat) (R : Nat → List Nat)
    (hw : 4≤(R 0).length)
    (h : RightCaps 684 (fun t=>tile t s) R) : Cycle684 s (capTriples R) := by
  have hwidth : ∀ t, t<684 → 4≤(R t).length := by
    intro t ht
    have he := Dynamics.right_caps_constant_width 684 (fun u=>tile u s)
      (fun _=>rfl) R h t ht
    omega
  constructor
  · intro t ht
    obtain ⟨a,b,c,d,T,hQ⟩ := four_cells (R t) (hwidth t ht)
    have hb : bounded (R t) := by
      intro v hv
      exact (h t ht).1 v (List.mem_append_right _ hv)
    change (R t).headD 0≤18 ∧ (R t).tail.headD 0≤18 ∧
      (R t).tail.tail.headD 0≤18
    rw [hQ]
    exact ⟨hb a (by rw [hQ]; simp),hb b (by rw [hQ]; simp),
      hb c (by rw [hQ]; simp)⟩
  · intro t ht
    obtain ⟨a,b,c,d,T,hQ⟩ := four_cells (R t) (hwidth t ht)
    obtain ⟨x,y,z,w,U,hZ⟩ := four_cells (R ((t+1)%684))
      (hwidth _ (Nat.mod_lt _ (by decide)))
    have ha := h t ht
    change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%684)) at ha
    rw [hQ,hZ] at ha
    change Edge s t ((R t).headD 0) ((R t).tail.headD 0)
      ((R t).tail.tail.headD 0) ((R ((t+1)%684)).headD 0)
      ((R ((t+1)%684)).tail.headD 0) ((R ((t+1)%684)).tail.tail.headD 0)
    rw [hQ,hZ]
    exact edge_of_accept s t a b c d x y z T (w::U) ha

#print axioms right_prefix_fields
#print axioms fixed_right_prefix
#print axioms edge_of_accept
#print axioms cycle_of_right_caps
end PeriodicCapReturn.Full684TriplePrefix
