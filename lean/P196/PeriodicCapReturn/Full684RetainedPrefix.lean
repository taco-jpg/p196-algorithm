import P196.PeriodicCapReturn.Full684TriplePrefix

/-! Necessary retained-prefix graphs for complete spatial-three right caps.
The prefix length is arbitrary. One additional actual source coefficient and
the actual reverse carry of the remaining suffix supply each edge witness.
No graph enumeration, cap candidate or exclusion is included. -/
namespace PeriodicCapReturn.Full684RetainedPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def targetPrefix (s t : Nat) (B : List Nat) : List Nat :=
  (rightFrameAt t s).targetLeft ++ word (t+1) s ++ B

/-- The extra cell and suffix carry remain explicit existential witnesses.
The complete target prefix is retained even on one-cell cropping phases. -/
def Edge (s t : Nat) (A B : List Nat) : Prop :=
  ∃ d : Fin 19, ∃ e : Fin 2,
    (prefixFrame (rightFrameAt t s) ((word t s++A)++[d.val]) e.val).take
      (targetPrefix s t B).length = targetPrefix s t B

private theorem targetPrefix_length_le (s t d : Nat) (A B : List Nat)
    (hlen : A.length=B.length) :
    (targetPrefix s t B).length≤((word t s++A)++[d]).length := by
  have hcrop := (Full684TriplePrefix.right_prefix_fields s t).2.2
  have hw : (word t s).length=3 := rfl
  have hv : (word (t+1) s).length=3 := rfl
  simp only [targetPrefix,List.length_append,List.length_cons,List.length_nil,hw,hv]
  omega

/-- This implication uses the actual source coefficient d and actual suffix T.
There is no assumption that independent hidden witnesses reconstruct a cap. -/
theorem edge_of_accept (s t : Nat) (A B : List Nat) (d : Nat) (T U : List Nat)
    (hlen : A.length=B.length)
    (h : Accept (rightFrameAt t s) (word t s++(A++(d::T)))
      (word (t+1) s++(B++U))) : Edge s t A B := by
  have hd : d≤18 := h.1 d (by
    apply List.mem_append_right
    apply List.mem_append_right
    simp)
  let e := exitCarry T.reverse (rightFrameAt t s).highIn
  have hf : N76UniformCapGluing.Shape (rightFrameAt t s) :=
    Dynamics.right_shape (fun u=>tile u s) t
  have he : e≤1 := by
    apply exit_bound _ _ hf.highIn
    intro v hv
    exact h.1 v (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hv))))
  have hp := take_window_prefix (rightFrameAt t s) ((word t s++A)++[d]) T
  have hs : (((word t s++A)++[d])++T)=word t s++(A++(d::T)) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hs,h.2.2.1] at hp
  have htarget :
      (rightFrameAt t s).targetLeft ++ (word (t+1) s++(B++U)) ++
        (rightFrameAt t s).targetRight =
      targetPrefix s t B ++ (U++(rightFrameAt t s).targetRight) := by
    simp only [targetPrefix,List.append_assoc]
  rw [htarget] at hp
  have hp' := congrArg (List.take (targetPrefix s t B).length) hp
  rw [List.take_take,Nat.min_eq_left (targetPrefix_length_le s t d A B hlen),
    List.take_left] at hp'
  refine ⟨⟨d,by omega⟩,⟨e,by omega⟩,?_⟩
  exact hp'.symm

/-- Every retained list is shared by both adjacent original edges. -/
def Cycle684 (n s : Nat) (p : Nat → List Nat) : Prop :=
  (∀ t, t<684 → (p t).length=n ∧ bounded (p t)) ∧
    ∀ t, t<684 → Edge s t (p t) (p ((t+1)%684))

def capPrefixes (n : Nat) (R : Nat → List Nat) (t : Nat) : List Nat :=
  (R t).take n

private theorem split_after_prefix (n : Nat) (Q : List Nat) (h : n+1≤Q.length) :
    ∃ d T, Q=Q.take n++(d::T) := by
  cases hd : Q.drop n with
  | nil =>
    have hz := congrArg List.length hd
    simp only [List.length_drop,List.length_nil] at hz
    omega
  | cons d T =>
    refine ⟨d,T,?_⟩
    have he := (List.take_append_drop n Q).symm
    rw [hd] at he
    exact he

/-- The only added premise is enough original width to inspect n+1 free
source cells. Constant width follows from the existing physical cap theorem.
All 684 independent rows and the real 683-to-0 edge remain in the conclusion. -/
theorem cycle_of_right_caps (n s : Nat) (R : Nat → List Nat)
    (hw : n+1≤(R 0).length)
    (h : RightCaps 684 (fun t=>tile t s) R) :
    Cycle684 n s (capPrefixes n R) := by
  have hwidth : ∀ t, t<684 → n+1≤(R t).length := by
    intro t ht
    have he := Dynamics.right_caps_constant_width 684 (fun u=>tile u s)
      (fun _=>rfl) R h t ht
    omega
  have hlength : ∀ t, t<684 → ((R t).take n).length=n := by
    intro t ht
    rw [List.length_take,Nat.min_eq_left (by
      have hh := hwidth t ht
      omega)]
  constructor
  · intro t ht
    refine ⟨hlength t ht,?_⟩
    intro v hv
    change v∈(R t).take n at hv
    have hm : v∈(R t).take n++(R t).drop n := List.mem_append_left _ hv
    rw [List.take_append_drop] at hm
    exact (h t ht).1 v (List.mem_append_right _ hm)
  · intro t ht
    have ht' : (t+1)%684<684 := Nat.mod_lt _ (by decide)
    obtain ⟨d,T,hQ⟩ := split_after_prefix n (R t) (hwidth t ht)
    have hZ : R ((t+1)%684)=
        (R ((t+1)%684)).take n++(R ((t+1)%684)).drop n :=
      (List.take_append_drop n (R ((t+1)%684))).symm
    have ha := h t ht
    change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%684)) at ha
    rw [hQ,hZ] at ha
    change Edge s t ((R t).take n) ((R ((t+1)%684)).take n)
    exact edge_of_accept s t ((R t).take n) ((R ((t+1)%684)).take n)
      d T ((R ((t+1)%684)).drop n)
      (by rw [hlength t ht,hlength _ ht']) ha

/-- Four retained free coefficients require five actual source cells.
The fifth cell and the actual carry of T are the two edge witnesses. -/
theorem edge_four_of_accept (s t a b c d q x y z w : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++(a::b::c::d::q::T))
      (word (t+1) s++(x::y::z::w::U))) :
    Edge s t [a,b,c,d] [x,y,z,w] :=
  edge_of_accept s t [a,b,c,d] [x,y,z,w] q T U rfl h

theorem cycle_four_of_right_caps (s : Nat) (R : Nat → List Nat)
    (hw : 5≤(R 0).length)
    (h : RightCaps 684 (fun t=>tile t s) R) :
    Cycle684 4 s (capPrefixes 4 R) :=
  cycle_of_right_caps 4 s R hw h

#print axioms edge_of_accept
#print axioms cycle_of_right_caps
#print axioms edge_four_of_accept
#print axioms cycle_four_of_right_caps
end PeriodicCapReturn.Full684RetainedPrefix
