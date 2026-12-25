import P196.NeutralNineCap.EightBulkActualInterfaceSplice

/-! A symbolic fixed-period width bound for the original physical model.
A complete temporal profile records the six actual interface fields at
every original edge, including the modular closing edge. More cuts than
profiles force a genuine interior deletion. The bound depends on the
period; it does not bound the unknown lap count or exclude all returns.
No list of profiles, normalizer, transition table or finite query is run. -/
namespace NeutralNineCap.EightBulkFixedPeriodWidth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkActualInterfaceSplice
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Two binary carries, three decimal digits, and one coefficient below19. -/
def interfaceCode (p : Interface) : Nat :=
  p.lo+2*(p.hi+2*(p.lowFirst+10*(p.highFirst+10*(p.highLast+10*p.targetFirst))))

private theorem interfaceCode_bound (p : Interface) (hp : InterfaceBound p) :
    interfaceCode p<76000 := by
  rcases hp with ⟨h0,h1,h2,h3,h4,h5⟩
  unfold interfaceCode
  omega

private theorem radix_two_unique (a b c d : Nat)
    (ha : a<2) (hc : c<2) (he : a+2*b=c+2*d) : a=c ∧ b=d := by
  omega

private theorem radix_ten_unique (a b c d : Nat)
    (ha : a<10) (hc : c<10) (he : a+10*b=c+10*d) : a=c ∧ b=d := by
  omega

private theorem interfaceCode_injective (p q : Interface)
    (hp : InterfaceBound p) (hq : InterfaceBound q)
    (he : interfaceCode p=interfaceCode q) : p=q := by
  rcases p with ⟨a,b,c,d,e,f⟩
  rcases q with ⟨u,v,w,x,y,z⟩
  change a<2 ∧ b<2 ∧ c<10 ∧ d<10 ∧ e<10 ∧ f<19 at hp
  change u<2 ∧ v<2 ∧ w<10 ∧ x<10 ∧ y<10 ∧ z<19 at hq
  change a+2*(b+2*(c+10*(d+10*(e+10*f))))=
    u+2*(v+2*(w+10*(x+10*(y+10*z)))) at he
  obtain ⟨ha,hb⟩ := radix_two_unique a _ u _ hp.1 hq.1 he
  obtain ⟨hb,hc⟩ := radix_two_unique b _ v _ hp.2.1 hq.2.1 hb
  obtain ⟨hc,hd⟩ := radix_ten_unique c _ w _ hp.2.2.1 hq.2.2.1 hc
  obtain ⟨hd,he⟩ := radix_ten_unique d _ x _ hp.2.2.2.1 hq.2.2.2.1 hd
  obtain ⟨he,hf⟩ := radix_ten_unique e f y z hp.2.2.2.2.1 hq.2.2.2.2.1 he
  simp only [ha,hb,hc,hd,he,hf]

/-- A positional encoding is defined symbolically; no temporal profile
space is generated or evaluated. -/
def profileCode : Nat → (Nat → Interface) → Nat
  | 0,_ => 0
  | n+1,F => interfaceCode (F 0)+76000*profileCode n (fun t => F (t+1))

private theorem profileCode_bound (n : Nat) (F : Nat → Interface)
    (hF : ∀ t, t<n → InterfaceBound (F t)) : profileCode n F<76000^n := by
  induction n generalizing F with
  | zero => simp only [profileCode,Nat.pow_zero] <;> omega
  | succ n ih =>
      have hhead := interfaceCode_bound (F 0) (hF 0 (by omega))
      have htail := ih (fun t => F (t+1)) (fun t ht => hF (t+1) (by omega))
      simp only [profileCode,Nat.pow_succ]
      omega

private theorem radix_profile_unique (a b c d : Nat)
    (ha : a<76000) (hc : c<76000) (he : a+76000*b=c+76000*d) :
    a=c ∧ b=d := by
  have hbd : b=d := by
    by_cases hlt : b<d
    · omega
    · by_cases hgt : d<b
      · omega
      · omega
  exact ⟨by omega,hbd⟩

private theorem profileCode_injective (n : Nat) (F G : Nat → Interface)
    (hF : ∀ t, t<n → InterfaceBound (F t))
    (hG : ∀ t, t<n → InterfaceBound (G t))
    (he : profileCode n F=profileCode n G) :
    ∀ t, t<n → F t=G t := by
  induction n generalizing F G with
  | zero => intro t ht; omega
  | succ n ih =>
      have hf0 := hF 0 (by omega)
      have hg0 := hG 0 (by omega)
      have hf := interfaceCode_bound (F 0) hf0
      have hg := interfaceCode_bound (G 0) hg0
      change interfaceCode (F 0)+76000*profileCode n (fun t => F (t+1))=
        interfaceCode (G 0)+76000*profileCode n (fun t => G (t+1)) at he
      have hs : interfaceCode (F 0)=interfaceCode (G 0) ∧
          profileCode n (fun t => F (t+1))=profileCode n (fun t => G (t+1)) := by
        exact radix_profile_unique _ _ _ _ hf hg he
      have hzero : F 0=G 0 := interfaceCode_injective (F 0) (G 0) hf0 hg0 hs.1
      have htail := ih (fun t => F (t+1)) (fun t => G (t+1))
        (fun t ht => hF (t+1) (by omega))
        (fun t ht => hG (t+1) (by omega)) hs.2
      intro t ht
      cases t with
      | zero => exact hzero
      | succ t => exact htail t (by omega)

private theorem nodup_subset_length (xs ys : List Nat) (hn : xs.Nodup)
    (hs : ∀ x, x∈xs → x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp only [List.length_nil] <;> omega
  | cons a xs ih =>
      have hh := List.nodup_cons.mp hn
      have ha : a∈ys := hs a List.mem_cons_self
      have ht : ∀ x, x∈xs → x∈ys.erase a := by
        intro x hx
        have hxa : x≠a := by
          intro he
          subst x
          exact hh.1 hx
        exact (List.mem_erase_of_ne hxa).mpr (hs x (List.mem_cons_of_mem a hx))
      have hle := ih (ys.erase a) hh.2 ht
      have he := List.length_erase_of_mem ha
      have hp : 0<ys.length := by
        cases ys with
        | nil => simp only [List.not_mem_nil] at ha
        | cons b ys => simp only [List.length_cons] <;> omega
      simp only [List.length_cons]
      omega

private theorem bounded_collision (w b : Nat) (f : Nat → Nat)
    (hw : b<w) (hf : ∀ i, i<w → f i<b) :
    ∃ i j, i<j ∧ j<w ∧ f i=f j := by
  apply Classical.byContradiction
  intro hn
  have hinj : ∀ i j, i<w → j<w → f i=f j → i=j := by
    intro i j hi hj he
    by_cases hij : i<j
    · exact False.elim (hn ⟨i,j,hij,hj,he⟩)
    · by_cases hji : j<i
      · exact False.elim (hn ⟨j,i,hji,hi,he.symm⟩)
      · omega
  have hnodup : ((List.range w).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun {i j} hi hj hne he => hne
        (hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) he))
      (List.nodup_range (n:=w))
  have hsub : ∀ x, x∈(List.range w).map f → x∈List.range b := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := List.mem_map.mp hx
    rw [←hix]
    exact List.mem_range.mpr (hf i (List.mem_range.mp hi))
  have hle := nodup_subset_length ((List.range w).map f) (List.range b) hnodup hsub
  simp only [List.length_map,List.length_range] at hle
  omega

/-- If the width exceeds the number of complete temporal interfaces,
two actual cuts agree at every original edge. Their interval can be
deleted while keeping the bulk, the outer suffix, and the full clock. -/
theorem shorter_return_of_large_width
    (period : Nat) (R : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R)
    (hw : 76000^period<(R 0).length) :
    ∃ i j, i<j ∧ j<(R 0).length ∧
      EightBulkMass.ReturningRightCaps period
        (fun t => (R t).take i++(R t).drop j) ∧
      ((R 0).take i++(R 0).drop j).length<(R 0).length := by
  let F : Nat → Nat → Interface := fun i t => rowInterface period R t i
  let code : Nat → Nat := fun i => profileCode period (F i)
  have hb : ∀ i, i<(R 0).length → ∀ t, t<period → InterfaceBound (F i t) := by
    intro i hi t ht
    exact (actual_cut_data period R hp h t i ht hi).2
  have hc : ∀ i, i<(R 0).length → code i<76000^period := by
    intro i hi
    exact profileCode_bound period (F i) (hb i hi)
  obtain ⟨i,j,hij,hj,he⟩ := bounded_collision (R 0).length (76000^period) code hw hc
  have hi : i<(R 0).length := by omega
  have hprofiles : ∀ t, t<period →
      rowInterface period R t i=rowInterface period R t j :=
    profileCode_injective period (F i) (F j) (hb i hi) (hb j hj) he
  obtain ⟨hs,hlen⟩ :=
    returning_erase_equal_actual_interfaces period R hp h i j hij hj hprofiles
  exact ⟨i,j,hij,hj,hs,hlen⟩

/-- A minimum-width return at a fixed period has this explicit bound.
There is no claim of a bound uniform in the unknown temporal period. -/
theorem minimal_return_width_bound
    (period : Nat) (R : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R)
    (hmin : ∀ S, EightBulkMass.ReturningRightCaps period S →
      (R 0).length≤(S 0).length) : (R 0).length≤76000^period := by
  by_cases hw : (R 0).length≤76000^period
  · exact hw
  · obtain ⟨i,j,_hij,_hj,hs,hlen⟩ :=
      shorter_return_of_large_width period R hp h (by omega)
    have hh := hmin (fun t => (R t).take i++(R t).drop j) hs
    change (R 0).length≤((R 0).take i++(R 0).drop j).length at hh
    omega

/-- Existence at a fixed period implies existence within the width bound.
Strong induction only composes the original-frame deletion theorem; no
candidate family or finite transition search is evaluated. -/
theorem bounded_return_same_period
    (period : Nat) (R : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R) :
    ∃ S, EightBulkMass.ReturningRightCaps period S ∧ (S 0).length≤76000^period := by
  have aux : ∀ w : Nat, ∀ T : Nat → List Nat, (T 0).length=w →
      EightBulkMass.ReturningRightCaps period T →
      ∃ S, EightBulkMass.ReturningRightCaps period S ∧ (S 0).length≤76000^period := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
        intro T hwidth hT
        by_cases hb : (T 0).length≤76000^period
        · exact ⟨T,hT,hb⟩
        · obtain ⟨i,j,_hij,_hj,hS,hlen⟩ :=
            shorter_return_of_large_width period T hp hT (by omega)
          have hshort : ((T 0).take i++(T 0).drop j).length<w := by
            simpa only [hwidth] using hlen
          exact ih ((T 0).take i++(T 0).drop j).length hshort
            (fun t => (T t).take i++(T t).drop j) rfl hS
  exact aux (R 0).length R rfl h

/-- In a genuine whole-clock return the shortened family's root charge
is a consequence of its complete physical return, including closure. -/
theorem shorter_whole_clock_return_with_charge
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 76000^(304*k)<(R 0).length) :
    ∃ i j, i<j ∧ j<(R 0).length ∧
      EightBulkMass.ReturningRightCaps (304*k)
        (fun t => (R t).take i++(R t).drop j) ∧
      ((R 0).take i++(R 0).drop j).length<(R 0).length ∧
      alternatingSum ((R 0).take i++(R 0).drop j)%11=
        (-1-2*paritySign ((R 0).take i++(R 0).drop j).length)%11 := by
  obtain ⟨i,j,hij,hj,hs,hlen⟩ :=
    shorter_return_of_large_width (304*k) R (by omega) h hw
  exact ⟨i,j,hij,hj,hs,hlen,
    EightBulkRootCharge.returning_right_cap_root_charge
      k (fun t => (R t).take i++(R t).drop j) hk hs⟩

#print axioms shorter_return_of_large_width
#print axioms minimal_return_width_bound
#print axioms bounded_return_same_period
#print axioms shorter_whole_clock_return_with_charge
end NeutralNineCap.EightBulkFixedPeriodWidth
