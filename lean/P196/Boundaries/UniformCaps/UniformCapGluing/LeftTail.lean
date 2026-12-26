import P196.Boundaries.Seam152.CarrySeparation.SevenFrameLiteralBridge

/-! Necessary tail constraints for the synthetic left cap, using the original
normalization window. The bulk coefficients are the published six-cycle.
The result does not assert that any cap returns. -/
namespace N76UniformCapGluing.LeftTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false

def Six (u : Nat) : Prop := u=2 ∨ u=4 ∨ u=8 ∨ u=16 ∨ u=14 ∨ u=10

private theorem shifted_arithmetic (u x a : Nat) (hu : Six u)
    (hx : x≤18) (ha : a≤1)
    (h : (u+(x+a)/10)%10+(x+u/10)%10 = 2*((u+u/10)%10)) :
    x%9=u%9 ∧ x≠9 ∧ ∀ b, b≤1 → (x+b)/10=(x+a)/10 := by
  have checked : ∀ u : Fin 19, ∀ x : Fin 19, ∀ a : Fin 2,
      Six u.val → (u.val+(x.val+a.val)/10)%10+(x.val+u.val/10)%10 =
        2*((u.val+u.val/10)%10) → x.val%9=u.val%9 ∧ x.val≠9 ∧
        ∀ b : Fin 2, (x.val+b.val)/10=(x.val+a.val)/10 := by
    unfold Six
    decide
  have hub : u<19 := by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hc := checked ⟨u,hub⟩ ⟨x,by omega⟩ ⟨a,by omega⟩ hu h
  exact ⟨hc.1,hc.2.1,fun b hb => hc.2.2 ⟨b,by omega⟩⟩

private theorem unshifted_arithmetic (u x a : Nat) (hu : Six u)
    (hx : x≤18) (ha : a≤1)
    (h : (u+(x+a)/10)%10=(u+u/10)%10) : (x+a)/10=u/10 := by
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem normalize_tail (P : List Nat) (u x l : Nat)
    (hu : Six u) (hx : x≤18) (hl : l≤1) (hp : ∀ y∈P, y≤18) :
    let c := u/10
    let d := (u+c)%10
    let a := exitCarry P l
    (digits (P++[x,u,u]) l).reverse =
      d::((u+(x+a)/10)%10)::((x+a)%10)::(digits P l).reverse ∧
    digits (P++[x,u,u]).reverse c =
      d::d::((x+c)%10)::digits P.reverse ((x+c)/10) := by
  dsimp only
  have ha := exit_bound P l hl hp
  have h1 : (u+(x+exitCarry P l)/10)/10=u/10 := by
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have h2 : (u+u/10)/10=u/10 := by
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  constructor
  · simp only [digits_append,digits,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,h1]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,digits,h2]

/-- In a shifted high window with no target-left border, the last actual cap
coefficient has the same residue modulo9 as the bulk. It is not a 9-cell,
so its outgoing low carry is independent of its incoming low carry. -/
theorem shifted_left_tail (P Z : List Nat) (u x l p : Nat)
    (hu : Six u) (hx : x≤18) (hl : l≤1) (hp : ∀ y∈P, y≤18)
    (h : window (P++[x,u,u]) l (u/10) [(u+u/10)%10] [p] [] =
      Z ++ List.replicate 3 (2*((u+u/10)%10))) :
    x%9=u%9 ∧ x≠9 ∧ ∀ b, b≤1 → (x+b)/10=(x+exitCarry P l)/10 := by
  have ht := normalize_tail P u x l hu hx hl hp
  dsimp only at ht
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] at ht
  have hh := congrArg (fun A : List Nat => A.reverse.take 3) h
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,ht.1,ht.2,
    List.replicate_succ,List.replicate_zero,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  exact shifted_arithmetic u x (exitCarry P l) hu hx (exit_bound P l hl hp) hh.2.2.1

/-- In the unshifted high window with no target-left border, the outgoing
low carry from the actual cap is the uniform reset carry. -/
theorem unshifted_left_tail (P Z : List Nat) (u x l : Nat)
    (hu : Six u) (hx : x≤18) (hl : l≤1) (hp : ∀ y∈P, y≤18)
    (h : window (P++[x,u,u]) l (u/10) [(u+u/10)%10] [] [(u+u/10)%10] =
      Z ++ List.replicate 3 (2*((u+u/10)%10))) :
    (x+exitCarry P l)/10=u/10 := by
  have ht := normalize_tail P u x l hu hx hl hp
  dsimp only at ht
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] at ht
  have hh := congrArg (fun A : List Nat => A.reverse.take 3) h
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,ht.1,ht.2,
    List.replicate_succ,List.replicate_zero,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  have he := hh.2.2.1
  apply unshifted_arithmetic u x (exitCarry P l) hu hx (exit_bound P l hl hp)
  omega

/-- Complete original-frame acceptance, with the left-cap synthetic interface,
forces the shifted tail constraint. The prefix selector is the actual exit
of the reverse normalization, rather than a freely chosen carry. -/
theorem shifted_accept_tail (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P Z : List Nat) (u x : Nat)
    (hu : Six u) (hl : f.lowIn≤1) (hhi : f.highIn=u/10)
    (hL0 : f.lowHead0=[(u+u/10)%10]) (hL1 : f.lowHead1=[(u+u/10)%10])
    (hH0 : f.highLeft0.length=1) (hH1 : f.highLeft1.length=1)
    (hR0 : f.highRight0=[]) (hR1 : f.highRight1=[])
    (hTL : f.targetLeft=[]) (hTR : f.targetRight=[2*((u+u/10)%10)])
    (hcap : Accept f (P++[x,u,u]) (Z++List.replicate 2 (2*((u+u/10)%10)))) :
    x%9=u%9 ∧ x≠9 ∧ ∀ b, b≤1 → (x+b)/10=(x+exitCarry P f.lowIn)/10 := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : ∀ y∈P, y≤18 := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  let H := if exitCarry (P++[x,u,u]).reverse (u/10)=0 then f.highLeft0 else f.highLeft1
  have hlen : H.length=1 := by dsimp [H]; split <;> assumption
  obtain ⟨p,hp'⟩ := List.length_eq_one_iff.mp hlen
  have hw := hcap.2.2.1
  simp only [frameWindow,hhi,hL0,hL1,hR0,hR1,ite_self,hTL,hTR,List.nil_append] at hw
  change window (P++[x,u,u]) f.lowIn (u/10) [(u+u/10)%10] H [] = _ at hw
  rw [hp'] at hw
  apply shifted_left_tail P Z u x f.lowIn p hu hx hl hp
  simpa [List.replicate_succ,List.append_assoc] using hw

/-- Complete acceptance in the unshifted alignment forces the true cap exit. -/
theorem unshifted_accept_tail (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P Z : List Nat) (u x : Nat)
    (hu : Six u) (hl : f.lowIn≤1) (hhi : f.highIn=u/10)
    (hL0 : f.lowHead0=[(u+u/10)%10]) (hL1 : f.lowHead1=[(u+u/10)%10])
    (hH0 : f.highLeft0=[]) (hH1 : f.highLeft1=[])
    (hR0 : f.highRight0=[(u+u/10)%10]) (hR1 : f.highRight1=[(u+u/10)%10])
    (hTL : f.targetLeft=[]) (hTR : f.targetRight=[2*((u+u/10)%10)])
    (hcap : Accept f (P++[x,u,u]) (Z++List.replicate 2 (2*((u+u/10)%10)))) :
    (x+exitCarry P f.lowIn)/10=u/10 := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : ∀ y∈P, y≤18 := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  have hw := hcap.2.2.1
  simp only [frameWindow,hhi,hL0,hL1,hH0,hH1,hR0,hR1,ite_self,hTL,hTR,List.nil_append] at hw
  apply unshifted_left_tail P Z u x f.lowIn hu hx hl hp
  simpa [List.replicate_succ,List.append_assoc] using hw

#print axioms shifted_accept_tail
#print axioms unshifted_accept_tail
#print axioms shifted_left_tail
#print axioms unshifted_left_tail
end N76UniformCapGluing.LeftTail
