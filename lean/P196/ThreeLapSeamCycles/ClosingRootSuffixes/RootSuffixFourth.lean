import P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffixThird
import Lean

/-!
A coupled fourth-last restriction for original First228 roots.
The same closing row and outgoing phases0 through4 are retained.
RootSuffixThird remains an explicit kernel-acceptance prerequisite.
No finite-word enumeration or independent carry choice is used.
-/
namespace N228ClosingTail
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false

/-- Necessary adjacent fourth/third-last coefficient relation. -/
def FourthLastAllowed (e d : Nat) : Prop :=
  e≤18 ∧ (
    (d=1 ∧ e≤17 ∧ e≠9) ∨
    (d=10 ∧ e≤17) ∨
    (d=3 ∧ ((6≤e ∧ e≤9) ∨ 15≤e)) ∨
    (d=12 ∧ ((6≤e ∧ e≤8) ∨ 15≤e)) ∨
    (d=5 ∧ ((4≤e ∧ e≤9) ∨ 13≤e)) ∨
    (d=14 ∧ ((4≤e ∧ e≤8) ∨ 13≤e)))

private theorem suffix4_split_last :
    ∀ (A : List Nat), A≠[] → ∃ B a, A=B++[a] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.split_last
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_snoc_inj :
    ∀ (A B : List Nat) (a b : Nat), A++[a]=B++[b] → A=B ∧ a=b := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.snoc_inj
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_aligned_snoc :
    ∀ (A : List Nat) (a l h : Nat),
      NeutralRunInverse.aligned (A++[a]) l h =
        NeutralRunInverse.aligned A l ((a+h)/10) ++
          [(a+exitCarry A l)%10+(a+h)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.aligned_snoc
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_shifted_snoc :
    ∀ (A : List Nat) (a l h L B : Nat),
      window (A++[a]) l h [L] [B] [] =
        window A l ((a+h)/10) [(a+exitCarry A l)%10] [B] [] ++
          [L+(a+h)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.shifted_snoc
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_aligned_window :
    ∀ (A : List Nat) (l h L R : Nat),
      window A l h [L] [] [R] =
        NeutralRunInverse.aligned A l h ++ [L+R] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.aligned_window
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_double_scalar :
    ∀ (y j : Nat), y+j<10 →
      (y+j)%10+y%10=2*y+j := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffixThird
      `N228ClosingTail.suffix3_double_scalar
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_last_scalar :
    ∀ (c p : Nat), c≤1 → p≤1 →
      (10+c+p)/10+(10+c+1)%10=2 → c=0 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffixThird
      `N228ClosingTail.suffix3_last_scalar
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_middle_tail_ten :
    ∀ (G Q3 Q4 Q5 : List Nat) (v : Nat),
      Accept f2 ((G++[v])++[10]) Q3 →
      Accept f3 Q3 Q4 → Accept f4 Q4 Q5 →
      v=4 ∨ (v=9 ∧ exitCarry G 0=0) ∨ v=13 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffixThird
      `N228ClosingTail.suffix3_middle_tail_ten
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_classes (d u c r j : Nat)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (hu : u=1 ∨ u=10) (hc : c≤1)
    (hr : r=(u+(d+c)/10)%10+(d+u/10)%10)
    (hj : (r=2 ∧ j=0) ∨ (r=4 ∧ j=1) ∨ (r=6 ∧ j=1)) :
    (d=1 ∧ j=0) ∨ (d=10 ∧ j=0) ∨
    (d=3 ∧ j=1) ∨ (d=12 ∧ j=1) ∨
    (d=5 ∧ j=1) ∨ (d=14 ∧ j=1) := by
  have hc' : c=0 ∨ c=1 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hc' with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hr <;> omega

private theorem suffix4_small_zero (e p q : Nat)
    (he : e≤18) (hp : p≤1) (hq : q≤1)
    (h : (1+(e+p)/10+e%10+q)/10=0) :
    e≤17 ∧ e≠9 := by
  by_cases hs : e<9
  · omega
  · by_cases h9 : e=9
    · subst e
      simp only [Nat.reduceMod] at h
      omega
    · have hb : 10≤e := by omega
      have hc : (e+p)/10=1 := by omega
      have hm : e%10+10=e := by omega
      rw [hc] at h
      omega

private theorem suffix4_large_zero (e p q : Nat)
    (he : e≤18) (hp : p≤1) (hq : q≤1)
    (h : ((e+p)/10+(e+1)%10+q)/10=0) :
    e≤17 := by
  by_cases hs : e≤17
  · exact hs
  · have he18 : e=18 := by omega
    subst e
    have hc : (18+p)/10=1 := by omega
    rw [hc] at h
    simp only [Nat.reduceAdd,Nat.reduceMod] at h
    omega

private theorem suffix4_small_positive (a e p q : Nat)
    (he : e≤18) (hp : p≤1) (hq : q≤1)
    (h : (a+(e+p)/10+e%10+q)/10=1) :
    (e≤9 ∧ 9≤a+e) ∨ 18≤a+e := by
  by_cases hs : e<9
  · have hc : (e+p)/10=0 := by omega
    have hm : e%10=e := by omega
    rw [hc,hm] at h
    exact Or.inl ⟨by omega,by omega⟩
  · by_cases h9 : e=9
    · exact Or.inl ⟨by omega,by omega⟩
    · have hb : 10≤e := by omega
      have hc : (e+p)/10=1 := by omega
      have hm : e%10+10=e := by omega
      rw [hc] at h
      exact Or.inr (by omega)

private theorem suffix4_large_positive (a e p q : Nat)
    (ha : a≤4) (he : e≤18) (hp : p≤1) (hq : q≤1)
    (h : (a+(e+p)/10+(e+1)%10+q)/10=1) :
    (e≤8 ∧ 8≤a+e) ∨ 17≤a+e := by
  by_cases hs : e<9
  · have hc : (e+p)/10=0 := by omega
    have hm : (e+1)%10=e+1 := by omega
    rw [hc,hm] at h
    exact Or.inl ⟨by omega,by omega⟩
  · by_cases h9 : e=9
    · subst e
      have hc : (9+p)/10≤1 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod] at h
      omega
    · have hb : 10≤e := by omega
      have hc : (e+p)/10=1 := by omega
      have hm : (e+1)%10+9=e := by omega
      rw [hc] at h
      exact Or.inr (by omega)

private theorem suffix4_bound_from_ports (d e u p q j : Nat)
    (he : e≤18) (hp : p≤1) (hq : q≤1) (hu : u=1 ∨ u=10)
    (hc : (d=1 ∧ j=0) ∨ (d=10 ∧ j=0) ∨
      (d=3 ∧ j=1) ∨ (d=12 ∧ j=1) ∨
      (d=5 ∧ j=1) ∨ (d=14 ∧ j=1))
    (hj : j=((d+(e+p)/10)%10+(e+(d+u/10)/10)%10+q)/10) :
    FourthLastAllowed e d := by
  have hp' : (e+p)/10≤1 := by omega
  have hu' : u/10≤1 := by rcases hu with rfl|rfl <;> decide
  unfold FourthLastAllowed
  refine ⟨he,?_⟩
  rcases hc with ⟨rfl,hj0⟩|⟨rfl,hj0⟩|⟨rfl,hj1⟩|
    ⟨rfl,hj1⟩|⟨rfl,hj1⟩|⟨rfl,hj1⟩
  · rw [hj0] at hj
    have hm : (1+(e+p)/10)%10=1+(e+p)/10 := by omega
    have hh : (1+u/10)/10=0 := by omega
    have h : (1+(e+p)/10+e%10+q)/10=0 := by
      simpa only [hh,Nat.add_zero,hm] using hj.symm
    have hf := suffix4_small_zero e p q he hp hq h
    omega
  · rw [hj0] at hj
    have hm : (10+(e+p)/10)%10=(e+p)/10 := by omega
    have hh : (10+u/10)/10=1 := by omega
    have h : ((e+p)/10+(e+1)%10+q)/10=0 := by
      simpa only [hh,hm] using hj.symm
    have hf := suffix4_large_zero e p q he hp hq h
    omega
  · rw [hj1] at hj
    have hm : (3+(e+p)/10)%10=3+(e+p)/10 := by omega
    have hh : (3+u/10)/10=0 := by omega
    have h : (3+(e+p)/10+e%10+q)/10=1 := by
      simpa only [hh,Nat.add_zero,hm] using hj.symm
    have hf := suffix4_small_positive 3 e p q he hp hq h
    omega
  · rw [hj1] at hj
    have hm : (12+(e+p)/10)%10=2+(e+p)/10 := by omega
    have hh : (12+u/10)/10=1 := by omega
    have h : (2+(e+p)/10+(e+1)%10+q)/10=1 := by
      simpa only [hh,hm] using hj.symm
    have hf := suffix4_large_positive 2 e p q (by decide) he hp hq h
    omega
  · rw [hj1] at hj
    have hm : (5+(e+p)/10)%10=5+(e+p)/10 := by omega
    have hh : (5+u/10)/10=0 := by omega
    have h : (5+(e+p)/10+e%10+q)/10=1 := by
      simpa only [hh,Nat.add_zero,hm] using hj.symm
    have hf := suffix4_small_positive 5 e p q he hp hq h
    omega
  · rw [hj1] at hj
    have hm : (14+(e+p)/10)%10=4+(e+p)/10 := by omega
    have hh : (14+u/10)/10=1 := by omega
    have h : (4+(e+p)/10+(e+1)%10+q)/10=1 := by
      simpa only [hh,hm] using hj.symm
    have hf := suffix4_large_positive 4 e p q (by decide) he hp hq h
    omega

private theorem suffix4_next_four_ports (D Q2 Q3 Q4 Q5 : List Nat) (r : Nat)
    (h1 : Accept f1 ((D++[r])++[5]) Q2)
    (h2 : Accept f2 Q2 Q3) (h3 : Accept f3 Q3 Q4)
    (h4 : Accept f4 Q4 Q5) :
    (r=2 ∧ exitCarry D 1=0) ∨
    (r=4 ∧ exitCarry D 1=1 ∧
      exitCarry (NeutralRunInverse.aligned D 1 0) 0=0) ∨
    (r=6 ∧ exitCarry D 1=1) := by
  have bDr : bounded (D++[r]) := fun x hx =>
    h1.1 x (List.mem_append.mpr (Or.inl hx))
  have bD : bounded D := fun x hx => h1.1 x (by simp [hx])
  have hc := exit_bound (D++[r]) 1 (by decide) bDr
  have hj := exit_bound D 1 (by decide) bD
  let c : Nat := exitCarry (D++[r]) 1
  let F : List Nat := NeutralRunInverse.aligned (D++[r]) 1 0
  have hm : (5+c)%10=5+c := by dsimp [c]; omega
  have w1 := (accept1 ((D++[r])++[5]) Q2).mp h1
  rw [suffix4_aligned_window] at w1
  have p1 := suffix4_snoc_inj _ _ _ _ w1.2.2
  have q2 : Q2=F++[10+c] := by
    rw [suffix4_aligned_snoc] at p1
    have he : (5+c)%10+5=10+c := by rw [hm]; omega
    simpa only [F,c,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,he] using p1.1.symm
  have bF : bounded F := fun x hx => h2.1 x (by simp [q2,hx])
  have hp := exit_bound F 0 (by decide) bF
  have w2 := (accept2 Q2 Q3).mp h2
  rw [q2,suffix4_shifted_snoc] at w2
  have p2 := suffix4_snoc_inj _ _ _ _ w2.2
  have hr : (10+c+exitCarry F 0)/10+(10+c+1)%10=2 := by
    simpa only [exit_append,exitCarry] using p2.2
  have hc0 : c=0 := suffix4_last_scalar c (exitCarry F 0) hc hp hr
  have hq : (r+exitCarry D 1)/10=0 := by
    simpa only [c,exit_append,exitCarry] using hc0
  have hsmall : r+exitCarry D 1<10 := by omega
  have hr0 : r/10=0 := by omega
  let v : Nat := (r+exitCarry D 1)%10+r%10
  let G : List Nat := NeutralRunInverse.aligned D 1 0
  have hv : v=2*r+exitCarry D 1 :=
    suffix4_double_scalar r (exitCarry D 1) hsmall
  have q2v : Q2=(G++[v])++[10] := by
    simpa only [F,hc0,Nat.add_zero,suffix4_aligned_snoc,hr0,G,v] using q2
  have hvset := suffix4_middle_tail_ten G Q3 Q4 Q5 v
    (by simpa only [q2v] using h2) h3 h4
  rcases hvset with hv4|⟨hv9,hcarry⟩|hv13
  · have hr2 : r=2 := by omega
    have hj0 : exitCarry D 1=0 := by omega
    exact Or.inl ⟨hr2,hj0⟩
  · have hr4 : r=4 := by omega
    have hj1 : exitCarry D 1=1 := by omega
    exact Or.inr (Or.inl ⟨hr4,hj1,hcarry⟩)
  · have hr6 : r=6 := by omega
    have hj1 : exitCarry D 1=1 := by omega
    exact Or.inr (Or.inr ⟨hr6,hj1⟩)

private theorem suffix4_first_ports
    (C Q1 Q2 Q3 Q4 Q5 : List Nat) (d u : Nat)
    (hu : u=1 ∨ u=10)
    (h0 : Accept f0 (((C++[d])++[u])++[4]) Q1)
    (h1 : Accept f1 Q1 Q2) (h2 : Accept f2 Q2 Q3)
    (h3 : Accept f3 Q3 Q4) (h4 : Accept f4 Q4 Q5) :
    let B := 3+exitCarry (((C++[d])++[u])++[4]).reverse 1
    let r := (u+(d+exitCarry C 1)/10)%10+(d+u/10)%10
    let D := window C 1 ((d+u/10)/10)
      [(d+exitCarry C 1)%10] [B] []
    Q1=(D++[r])++[5] ∧ (
      (r=2 ∧ exitCarry D 1=0) ∨
      (r=4 ∧ exitCarry D 1=1 ∧
        exitCarry (NeutralRunInverse.aligned D 1 0) 0=0) ∨
      (r=6 ∧ exitCarry D 1=1)) := by
  have bd : d≤18 := h0.1 d (by simp)
  have bA : bounded C := fun x hx => h0.1 x (by simp [hx])
  have bD : bounded (C++[d]) := fun x hx =>
    h0.1 x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))))
  have bDu : bounded ((C++[d])++[u]) := fun x hx =>
    h0.1 x (List.mem_append.mpr (Or.inl hx))
  have hp := exit_bound C 1 (by decide) bA
  have hk := exit_bound (C++[d]) 1 (by decide) bD
  have ht := exit_bound ((C++[d])++[u]) 1 (by decide) bDu
  have hm : (4+exitCarry ((C++[d])++[u]) 1)%10 =
      4+exitCarry ((C++[d])++[u]) 1 := by omega
  have hs : 4+(u+exitCarry (C++[d]) 1)/10+u%10=5 := by
    rcases hu with rfl|rfl <;> omega
  have hDu : exitCarry ((C++[d])++[u]) 1 =
      (u+exitCarry (C++[d]) 1)/10 := by
    rw [exit_append]
    rfl
  let B : Nat := 3+exitCarry (((C++[d])++[u])++[4]).reverse 1
  have w0 := (accept0 (((C++[d])++[u])++[4]) Q1).mp h0
  rw [suffix4_shifted_snoc] at w0
  have p0 := suffix4_snoc_inj _ _ _ _ w0.2
  have q1 : Q1=window ((C++[d])++[u]) 1 0
      [4+exitCarry ((C++[d])++[u]) 1] [B] [] := by
    simpa only [B,hm,Nat.reduceAdd,Nat.reduceDiv] using p0.1.symm
  rw [suffix4_shifted_snoc] at q1
  have q1u : Q1=
      window (C++[d]) 1 (u/10)
        [(u+exitCarry (C++[d]) 1)%10] [B] []++[5] := by
    simpa only [hDu,Nat.add_zero,hs] using q1
  let r : Nat := (u+(d+exitCarry C 1)/10)%10+(d+u/10)%10
  let D : List Nat := window C 1 ((d+u/10)/10)
    [(d+exitCarry C 1)%10] [B] []
  have q1r : Q1=(D++[r])++[5] := by
    rw [suffix4_shifted_snoc] at q1u
    simpa only [D,r,exit_append,exitCarry] using q1u
  have hpairs := suffix4_next_four_ports D Q2 Q3 Q4 Q5 r
    (by simpa only [q1r] using h1) h2 h3 h4
  exact ⟨q1r,hpairs⟩

private theorem suffix4_first_five
    (A Q1 Q2 Q3 Q4 Q5 : List Nat) (e d u : Nat)
    (hu : u=1 ∨ u=10)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (h0 : Accept f0 ((((A++[e])++[d])++[u])++[4]) Q1)
    (h1 : Accept f1 Q1 Q2) (h2 : Accept f2 Q2 Q3)
    (h3 : Accept f3 Q3 Q4) (h4 : Accept f4 Q4 Q5) :
    FourthLastAllowed e d := by
  let C := A++[e]
  let B := 3+exitCarry (((C++[d])++[u])++[4]).reverse 1
  let r := (u+(d+exitCarry C 1)/10)%10+(d+u/10)%10
  let high := (d+u/10)/10
  let D := window C 1 high [(d+exitCarry C 1)%10] [B] []
  have he : e≤18 := h0.1 e (by simp)
  have bA : bounded A := fun x hx => h0.1 x (by simp [hx])
  have bC : bounded C := fun x hx => h0.1 x (by
    change x∈((C++[d])++[u])++[4]
    have hCd : x∈C++[d] := List.mem_append.mpr (Or.inl hx)
    have hCdu : x∈(C++[d])++[u] := List.mem_append.mpr (Or.inl hCd)
    exact List.mem_append.mpr (Or.inl hCdu))
  have hp := exit_bound A 1 (by decide) bA
  have hc := exit_bound C 1 (by decide) bC
  have hpairs := suffix4_first_ports C Q1 Q2 Q3 Q4 Q5 d u hu h0 h1 h2 h3 h4
  have q1r : Q1=(D++[r])++[5] := hpairs.1
  have hports : (r=2 ∧ exitCarry D 1=0) ∨
      (r=4 ∧ exitCarry D 1=1) ∨ (r=6 ∧ exitCarry D 1=1) := by
    rcases hpairs.2 with h|⟨hr,hj,_⟩|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hr,hj⟩)
    · exact Or.inr (Or.inr h)
  have hclasses := suffix4_classes d u (exitCarry C 1) r (exitCarry D 1)
    hd hu hc rfl hports
  let E := window A 1 ((e+high)/10)
    [(e+exitCarry A 1)%10] [B] []
  let s := (d+exitCarry C 1)%10+(e+high)%10
  have hDs : D=E++[s] := by
    change window (A++[e]) 1 high
      [(d+exitCarry C 1)%10] [B] []=E++[s]
    rw [suffix4_shifted_snoc]
  have bD : bounded D := fun x hx => h1.1 x (by simp [q1r,hx])
  have bE : bounded E := fun x hx => bD x (by simp [hDs,hx])
  have hq := exit_bound E 1 (by decide) bE
  have hC : exitCarry C 1=(e+exitCarry A 1)/10 := by
    change exitCarry (A++[e]) 1=(e+exitCarry A 1)/10
    rw [exit_append]
    rfl
  have hj : exitCarry D 1=(s+exitCarry E 1)/10 := by
    rw [hDs,exit_append]
    rfl
  have hj' : exitCarry D 1=
      ((d+(e+exitCarry A 1)/10)%10+
        (e+(d+u/10)/10)%10+exitCarry E 1)/10 := by
    simpa only [s,high,hC] using hj
  exact suffix4_bound_from_ports d e u (exitCarry A 1)
    (exitCarry E 1) (exitCarry D 1) he hp hq hu hclasses hj'

/-- Original closing75 and the same five outgoing edges constrain
the adjacent fourth/third-last coefficients with arbitrary earlier cells. -/
theorem literal_closing_first_five_fourth_last
    (P Q Q1 Q2 Q3 Q4 Q5 : List Nat)
    (h75 : Accept closingOdd P Q) (h0 : Accept f0 Q Q1)
    (h1 : Accept f1 Q1 Q2) (h2 : Accept f2 Q2 Q3)
    (h3 : Accept f3 Q3 Q4) (h4 : Accept f4 Q4 Q5)
    (hlen : 4≤Q.length) :
    ∃ A e d u, (u=1 ∨ u=10) ∧ FourthLastAllowed e d ∧
      Q=A++[e,d,u,4] := by
  obtain ⟨C,d,u,hu,hd,hQ⟩ :=
    literal_closing_first_five_third_last P Q Q1 Q2 Q3 Q4 Q5
      h75 h0 h1 h2 h3 h4 (by omega)
  have hC : C≠[] := by
    intro hnil
    simp only [hQ,hnil,List.nil_append,List.length_cons,List.length_nil] at hlen
    omega
  obtain ⟨A,e,he⟩ := suffix4_split_last C hC
  subst C
  have hQ' : Q=(((A++[e])++[d])++[u])++[4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ
  have hb := suffix4_first_five A Q1 Q2 Q3 Q4 Q5 e d u hu hd
    (by simpa only [hQ'] using h0) h1 h2 h3 h4
  refine ⟨A,e,d,u,hu,hb,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ'

/-- The same coupled fourth-last relation holds independently at all three original roots. -/
theorem first228_root_fourth_last (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (hlen : 4≤(Q (76*k.val)).length) :
    ∃ A e d u, (u=1 ∨ u=10) ∧ FourthLastAllowed e d ∧
      Q (76*k.val)=A++[e,d,u,4] := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+227)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hm : s%76=75 := by dsimp [s]; omega
  have hz : (s+1)%228=76*k.val := by dsimp [s]; omega
  have h75 : Accept closingOdd (Q s) (Q (76*k.val)) := by
    simpa only [hm,table75,Nat.mod_eq_of_lt hs,hz] using hl s hs
  have ht0 : 76*k.val<228 := by omega
  have ht1 : 76*k.val+1<228 := by omega
  have ht2 : 76*k.val+2<228 := by omega
  have ht3 : 76*k.val+3<228 := by omega
  have ht4 : 76*k.val+4<228 := by omega
  have ht5 : 76*k.val+5<228 := by omega
  have hm0 : (76*k.val)%76=0 := by omega
  have hm01 : (76*k.val+1)%76=1 := by omega
  have hm02 : (76*k.val+2)%76=2 := by omega
  have hm03 : (76*k.val+3)%76=3 := by omega
  have hm04 : (76*k.val+4)%76=4 := by omega
  have h0 : Accept f0 (Q (76*k.val)) (Q (76*k.val+1)) := by
    simpa only [hm0,frame0_eq,Nat.mod_eq_of_lt ht0,
      Nat.mod_eq_of_lt ht1] using hl (76*k.val) ht0
  have h1 : Accept f1 (Q (76*k.val+1)) (Q (76*k.val+2)) := by
    have heq : 76*k.val+1+1=76*k.val+2 := by omega
    simpa only [hm01,frame1_eq,Nat.mod_eq_of_lt ht1,heq,
      Nat.mod_eq_of_lt ht2] using hl (76*k.val+1) ht1
  have h2 : Accept f2 (Q (76*k.val+2)) (Q (76*k.val+3)) := by
    have heq : 76*k.val+2+1=76*k.val+3 := by omega
    simpa only [hm02,frame2_eq,Nat.mod_eq_of_lt ht2,heq,
      Nat.mod_eq_of_lt ht3] using hl (76*k.val+2) ht2
  have h3 : Accept f3 (Q (76*k.val+3)) (Q (76*k.val+4)) := by
    have heq : 76*k.val+3+1=76*k.val+4 := by omega
    simpa only [hm03,frame3_eq,Nat.mod_eq_of_lt ht3,heq,
      Nat.mod_eq_of_lt ht4] using hl (76*k.val+3) ht3
  have h4 : Accept f4 (Q (76*k.val+4)) (Q (76*k.val+5)) := by
    have heq : 76*k.val+4+1=76*k.val+5 := by omega
    simpa only [hm04,frame4_eq,Nat.mod_eq_of_lt ht4,heq,
      Nat.mod_eq_of_lt ht5] using hl (76*k.val+4) ht4
  exact literal_closing_first_five_fourth_last (Q s) (Q (76*k.val))
    (Q (76*k.val+1)) (Q (76*k.val+2)) (Q (76*k.val+3))
    (Q (76*k.val+4)) (Q (76*k.val+5)) h75 h0 h1 h2 h3 h4 hlen


/-- A fourth-last nine retains only three of the six third-last choices.
The prefix A remains arbitrary; no compatible-cap existence is asserted. -/
theorem first228_root_fourth_nine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (A : List Nat) (d u : Nat)
    (hQ : Q (76*k.val)=A++[9,d,u,4]) :
    d=3 ∨ d=5 ∨ d=10 := by
  have hlen : 4≤(Q (76*k.val)).length := by
    simp only [hQ,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨B,e,d',u',hu,hb,hroot⟩ := first228_root_fourth_last Q h k hlen
  have heq : (((A++[9])++[d])++[u])++[4] =
      (((B++[e])++[d'])++[u'])++[4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hQ.symm.trans hroot
  have h1 := (suffix4_snoc_inj _ _ _ _ heq).1
  have h2 := suffix4_snoc_inj _ _ _ _ h1
  have h3 := suffix4_snoc_inj _ _ _ _ h2.1
  have h4 := suffix4_snoc_inj _ _ _ _ h3.1
  have hb' : FourthLastAllowed 9 d := by
    simpa only [←h4.2,←h3.2] using hb
  unfold FourthLastAllowed at hb'
  omega

#print axioms literal_closing_first_five_fourth_last
#print axioms first228_root_fourth_last
#print axioms first228_root_fourth_nine
end N228ClosingTail
