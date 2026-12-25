## Accepted original First228 fourth-last relation — exact source, object, fresh replay 和 three inventories

**P196 remains UNRESOLVED.** The unchanged official gate accepted `P196.N228ClosingTail.RootSuffixFourth` at exact head `35aa7fb7e3e3add098cc0c1dbfccd5c2c5da0fb9`. Original-byte intake 和 independent semantic binding are complete.

### Mathematical result

For `N228Construction.First228 Q`, each independent root `Q (76*k.val)`, `k : Fin 3`, with length at least 4 has the SAME form `A ++ [e,d,u,4]`, where the earlier prefix `A` is arbitrary, `u=1 ∨ u=10`, 和 the following necessary ranges hold:

| Third-last coefficient d | Allowed fourth-last coefficient e |
| --- | --- |
| 1 | 0 through 17, excluding 9 |
| 10 | 0 through 17 |
| 3 | 6 through 9, or 15 through 18 |
| 12 | 6 through 8, or 15 through 18 |
| 5 | 4 through 9, or 13 through 18 |
| 14 | 4 through 8, or 13 through 18 |

In particular, an actual root of the form `A ++ [9,d,u,4]` has `d=3 ∨ d=5 ∨ d=10`.

The local endpoint consumes the true closing edge plus the next five literal Accept edges. The original First228 endpoint retains the genuine 227→0 closure 和 independent roots 0/76/152. Actual source/next-row carries remain correlated. These are necessary restrictions; existence, a converse, independent port choices, uniform original width, 和 an isolated LEFT-cap exclusion are outside this result.

### Original verification evidence

- Actual run [51744544953](https://github.com/taco-jpg/p196-algorithm/actions/runs/51744544953), job `159963003052`; strict verification `30.487673628` seconds.
- All four official phases passed: rules, build, kernel replay, axiom audit. Tooling regressions also passed.
- Exactly 77 source identities, 76 unchanged accepted parents, one selected object, one fresh replay, 和 three registered inventories are bound. The complete original report retains 6690 repository identities; acceptance here is scoped to the selected 77.
- Exact target source SHA256 `9bc15795c30b4c0bb1c45788b5b1b8f8fd84221da6c183ffbb4a84c0809a7b53`.
- Original object SHA256 `34b248972bdde08a6cdc2ac0d0de3e77e1e905db6f7b19ab841d3de1d5a63320`, `3337280` bytes.
- Fresh replay key `b1ba98e1894d8531477701fd7a66e2ddfca0385a0cce93b933db54a2d7f2e9b0`.
- All three original inventories are log-visible 和 contain exactly `propext, Classical.choice, Quot.sound`.
- The source repair removed only the redundant `rfl` after an `rw` that had already closed the observed goal. The first failed source, actual diagnostic, full original report 和 original-byte failure intake remain preserved.
- Later maintenance failed because `tools/audit_checkpoints.py` was absent. That later failure is separate from the successful official gate.
- The wrapper's pre-execution status label is preserved verbatim below; its historical wording does not replace the actual completed phase/object/replay evidence.

### Immutable final records

[PROOF.json](https://github.com/taco-jpg/p196-algorithm/blob/5b489c8a0bd77ac4da2af2153cab09cb3ce92421/research/checkpoints/13b-original-root-fourth-last-recovery/acceptance/PROOF.json), SHA256 `bf9c39f84e7bf89743fabcdd3c8cd03adcae5ececba3a964cb123e0b8d5ae274`.

Original intake 和 final independent review are frozen at `9c1c098ee6824bf12af9965b0d634e518ab4ee0c`. The exact original ZIP 和 all 93 members are retained at `80f999bc0e90a5847a409b6ec60db3ae9ea19583` under `research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/`.

Transfer accounting is explicit: one prior connector transfer plus one independently reviewed hosted transfer of the SAME immutable artifact; one member pass. Final binding reused that completed pass with zero extra download, ZIP pass, compiler, replay, query, model, or control.

Library delivery remains **PENDING ACTUAL SAVE** while native access is offline. Intended filename: `P196_OriginalRootFourthLast_Verified_2026-12-23.zip`. This publication makes no Library-version or runtime-application claim.

### Complete accepted Lean source

```lean
import P196.N228ClosingTail.RootSuffixThird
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
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffix
      `N228ClosingTail.split_last
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_snoc_inj :
    ∀ (A B : List Nat) (a b : Nat), A++[a]=B++[b] → A=B ∧ a=b := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffix
      `N228ClosingTail.snoc_inj
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_aligned_snoc :
    ∀ (A : List Nat) (a l h : Nat),
      NeutralRunInverse.aligned (A++[a]) l h =
        NeutralRunInverse.aligned A l ((a+h)/10) ++
          [(a+exitCarry A l)%10+(a+h)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffix
      `N228ClosingTail.aligned_snoc
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_shifted_snoc :
    ∀ (A : List Nat) (a l h L B : Nat),
      window (A++[a]) l h [L] [B] [] =
        window A l ((a+h)/10) [(a+exitCarry A l)%10] [B] [] ++
          [L+(a+h)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffix
      `N228ClosingTail.shifted_snoc
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_aligned_window :
    ∀ (A : List Nat) (l h L R : Nat),
      window A l h [L] [] [R] =
        NeutralRunInverse.aligned A l h ++ [L+R] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffix
      `N228ClosingTail.aligned_window
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_double_scalar :
    ∀ (y j : Nat), y+j<10 →
      (y+j)%10+y%10=2*y+j := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffixThird
      `N228ClosingTail.suffix3_double_scalar
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_last_scalar :
    ∀ (c p : Nat), c≤1 → p≤1 →
      (10+c+p)/10+(10+c+1)%10=2 → c=0 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffixThird
      `N228ClosingTail.suffix3_last_scalar
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix4_middle_tail_ten :
    ∀ (G Q3 Q4 Q5 : List Nat) (v : Nat),
      Accept f2 ((G++[v])++[10]) Q3 →
      Accept f3 Q3 Q4 → Accept f4 Q4 Q5 →
      v=4 ∨ (v=9 ∧ exitCarry G 0=0) ∨ v=13 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingTail.RootSuffixThird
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
```

### Final proof record

```json
{
  "schema": "p196-original-root-fourth-last-proof-v1",
  "status": "ACCEPTED_EXACT_SOURCE_OBJECT_REPLAY_AXIOMS_AND_INDEPENDENT_REVIEW",
  "module": "P196.N228ClosingTail.RootSuffixFourth",
  "source": {
    "path": "lean/P196/N228ClosingTail/RootSuffixFourth.lean",
    "sha256": "9bc15795c30b4c0bb1c45788b5b1b8f8fd84221da6c183ffbb4a84c0809a7b53",
    "bytes": 20477
  },
  "mathematical_scope": {
    "premise": "N228Construction.First228 Q",
    "root": "Q (76*k.val), k:Fin3",
    "length_minimum": 4,
    "form": "A ++ [e,d,u,4]",
    "earlier_A": "arbitrary finite list",
    "terminal_u": [
      1,
      10
    ],
    "coupled_ranges": [
      {
        "d": 1,
        "e": "0..17 except9"
      },
      {
        "d": 10,
        "e": "0..17"
      },
      {
        "d": 3,
        "e": "6..9 or15..18"
      },
      {
        "d": 12,
        "e": "6..8 or15..18"
      },
      {
        "d": 5,
        "e": "4..9 or13..18"
      },
      {
        "d": 14,
        "e": "4..8 or13..18"
      }
    ],
    "fourth_last_nine_retains": [
      3,
      5,
      10
    ],
    "same_actual_ports": true,
    "closing_edge": "genuine227-to0 at first root; independent roots0/76/152",
    "not_claimed": [
      "existence",
      "converse",
      "independent port choices",
      "isolated LEFT-cap exclusion",
      "uniform original width"
    ]
  },
  "endpoints": [
    "N228ClosingTail.literal_closing_first_five_fourth_last",
    "N228ClosingTail.first228_root_fourth_last",
    "N228ClosingTail.first228_root_fourth_nine"
  ],
  "actual_gate": {
    "run_id": 51744544953,
    "job_id": 159963003052,
    "head": "35aa7fb7e3e3add098cc0c1dbfccd5c2c5da0fb9",
    "strict_seconds": 30.48767362800004,
    "source_sha256": "9bc15795c30b4c0bb1c45788b5b1b8f8fd84221da6c183ffbb4a84c0809a7b53",
    "object_sha256": "34b248972bdde08a6cdc2ac0d0de3e77e1e905db6f7b19ab841d3de1d5a63320",
    "object_bytes": 3337280,
    "replay_key": "b1ba98e1894d8531477701fd7a66e2ddfca0385a0cce93b933db54a2d7f2e9b0",
    "source_closure": 77,
    "unchanged_parents": 76,
    "axiom_inventories": {
      "observed_axioms": {
        "N228ClosingTail.first228_root_fourth_last": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "N228ClosingTail.first228_root_fourth_nine": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "N228ClosingTail.literal_closing_first_five_fourth_last": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      "requested": [
        "N228ClosingTail.literal_closing_first_five_fourth_last",
        "N228ClosingTail.first228_root_fourth_last",
        "N228ClosingTail.first228_root_fourth_nine"
      ]
    }
  },
  "official_phases": {
    "rules": "PASS",
    "build": "PASS",
    "kernel_replay": "PASS",
    "axioms": "PASS"
  },
  "evidence": {
    "records_commit": "9c1c098ee6824bf12af9965b0d634e518ab4ee0c",
    "directory": "research/checkpoints/13b-original-root-fourth-last-recovery/acceptance/",
    "final_manifest_sha256": "f1427ef2f8f24876c7bbffb39c8e432deb312f89c4d2834f3225b0f90e205894",
    "actual_byte_intake_sha256": "90c0a30094a2e48a9c220f45ef0b106cd49bad1865c23522191b553405184db2",
    "source_bindings_sha256": "02637f0992a2538b6e86ea859c165e45bdb677975114915fd006631c8f07baa8",
    "report_selected_sha256": "77157cf701d71284f0d35a477527a4f2413b085aafa3e66c54df8c0a4557a243",
    "independent_final_peer_sha256": "438d196a728f0d104d3afa865eaa19153ecfe4a71149fc1d80414d16c4d0ac99",
    "publisher_binding_path": "research/checkpoints/13b-original-root-fourth-last-recovery/acceptance/PUBLISHER_FINAL_BINDING.json",
    "publisher_binding_sha256": "5d898860737a581ab6762392cc4fa344438af0c5852c47c6b24a8674c743a60e",
    "complete_original_collector": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/MANIFEST.json",
      "sha256": "b0a8a2d30499ecda08147578c16c665e8366469d067070b0a97aa1ddb9582d61",
      "run_id": 51750012545,
      "job_id": 159980503035,
      "member_count": 93,
      "archive": {
        "bytes": 1596082,
        "git_blob_sha1": "61a892dcfb4c5d1741e763456cf64025d47415ef",
        "name": "ORIGINAL_ARTIFACT.zip",
        "sha256": "cf453edcd1a4af2773029a9acbc073cb61268737b5d52b5c0d74ebc696f976bc"
      },
      "transport_accounting": {
        "previous_connector_transfers": 1,
        "same_immutable_artifact_id_and_sha256": true,
        "this_hosted_transfer": 1,
        "total_known_original_zip_transfers": 2
      },
      "sole_member_passes": 1
    },
    "original_report": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/verification.json",
      "bytes": 774768,
      "git_blob_sha1": "6f958f99fc9aea6f6b17cbe1a42e532cdc4c8a6b",
      "name": "verification.json",
      "sha256": "31f607e4a169a16d4d7250ae11530727366af2c0e20d09500f7625dcc61188ea"
    },
    "original_source": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/source/lean/P196/N228ClosingTail/RootSuffixFourth.lean",
      "bytes": 20477,
      "git_blob_sha1": "801300698789cbacf6aa7c262f34a3ca4ab78841",
      "name": "source/lean/P196/N228ClosingTail/RootSuffixFourth.lean",
      "sha256": "9bc15795c30b4c0bb1c45788b5b1b8f8fd84221da6c183ffbb4a84c0809a7b53"
    },
    "original_object": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/objects/P196/N228ClosingTail/RootSuffixFourth.olean",
      "bytes": 3337280,
      "git_blob_sha1": "0a00db112cd8a877fe5ce9879c28eb34fcfcc3d6",
      "name": "objects/P196/N228ClosingTail/RootSuffixFourth.olean",
      "sha256": "34b248972bdde08a6cdc2ac0d0de3e77e1e905db6f7b19ab841d3de1d5a63320"
    },
    "original_records": {
      "report": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/verification.json",
        "bytes": 774768,
        "git_blob_sha1": "6f958f99fc9aea6f6b17cbe1a42e532cdc4c8a6b",
        "name": "verification.json",
        "sha256": "31f607e4a169a16d4d7250ae11530727366af2c0e20d09500f7625dcc61188ea"
      },
      "wrapper": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/wrapper_receipt.json",
        "bytes": 1240,
        "git_blob_sha1": "59c69b5b6373b8c81de09d60b6e08c9507ababdc",
        "name": "wrapper_receipt.json",
        "sha256": "46123663cf91cf976b976fd90dc06ccd039453ea170a90a9aa8938bdde4974bd"
      },
      "input_check": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/input_check.json",
        "bytes": 15907,
        "git_blob_sha1": "fa5e3c981c31a886be6a454dfcd406e773b55078",
        "name": "input_check.json",
        "sha256": "bef66ff707b15d30483f80e0aab834947cc67b439159ae958d812d2b96a95b2f"
      },
      "inputs": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/inputs.json",
        "bytes": 39565,
        "git_blob_sha1": "fc3a75113de7a8e94cb62a9dd003f19aebc687a7",
        "name": "inputs.json",
        "sha256": "cee3dd7f310725ce6f610f18762eb0d825104b4c3c099333c4adaf4dbbe5b533"
      },
      "gate_log": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/original/verification.log",
        "bytes": 5128,
        "git_blob_sha1": "13a0586a6b8bc3ca7c04ceca5debb6c6e03f51ba",
        "name": "verification.log",
        "sha256": "40b3fd2713e55bffe5af8bafc96a353dbaf76cad0915ad1d0d15c947c56b83b5"
      },
      "metadata": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/fourth_last_accepted02/ORIGINAL_API_METADATA.json",
        "bytes": 19466,
        "git_blob_sha1": "e69e7b8d90af3a1c8b689ddba872d40d4f12109a",
        "name": "ORIGINAL_API_METADATA.json",
        "sha256": "5c8629f5aa361aa31d2ff9386ccc6ce52a66fcbdfd65d94c092b25463af2f817"
      }
    },
    "report_scope": "Exactly 77 selected source identities from the complete original 6690-source report, one selected object/replay and three endpoint inventories.",
    "binary_binding_method": "Reuse the completed data-only collector member pass. Independently read and rehash the selected original text records; compare every selected source identity against the original member inventory, input manifest, input-check report and official report. Bind the actual object bytes through the collector SHA256 and official wrapper, with no second binary/ZIP pass."
  },
  "upstream": {
    "proof": {
      "commit": "14ba3c8788596e1bbb6d4f6e2652c59a9c429572",
      "path": "research/checkpoints/13b-original-root-third-last-recovery/acceptance/PROOF.json",
      "sha256": "631b344150f96b0ea8a3f509727a50c5c41d211214d19b5d1d84ff4fd109ddc0",
      "bytes": 9769
    },
    "records_commit": "2480918a8f3a01571555c4d14b3ac461c80cae15",
    "final_manifest_sha256": "b0a40dc9ac6512278f054d8ab45226347ab16709c1d784042971c16728718eb0",
    "actual_byte_intake_sha256": "c1718e8e8f28e89a71bbb7be1fced237e1244883c4b5d7f6f15b2076431c10ca",
    "source_bindings_sha256": "5361e401a4ad1eb75af604666ad7d86d7c56f9d4f1f36886efacec2abd4a2e0d",
    "final_semantic_peer_sha256": "8b3850d4c6d5e40042baa8767bbdb89b0588833d1a5c3afcfcfbc46beb2f10e6",
    "source_sha256": "2bdb348461a73f26a9d27ffeeb09adc9804d5e82b2be93a1d5f5f6aed139cd09",
    "object_sha256": "263f23c1380de0c5757aa6e8c9c33474856c7999a206df2f7a17f059d10710ae",
    "replay_key": "0bffaf15bef2186ac8b298613a5a85738ce789598ba4526144a431557ae1c1d8",
    "source_count": 76,
    "member_count": 93,
    "registered_inventories": 2,
    "original_intake_owner": "audit_prior",
    "final_proof_owner": "publication_audit",
    "new_archive_pass": 0,
    "new_artifact_download": 0,
    "new_gate": 0
  },
  "prior_semantic_review": {
    "commit": "96abeb2e67d08c3b7738aff1d2fd564132d407e2",
    "path": "research/checkpoints/13b-original-root-fourth-last-recovery/reviews/audit_prior_semantic_and_prelaunch.json",
    "sha256": "2c83e0a2f84e34f8c81d598be0b61aa19236c4d8153d9fa4eedea4cb9dc62c54"
  },
  "repair_review": {
    "commit": "35aa7fb7e3e3add098cc0c1dbfccd5c2c5da0fb9",
    "path": "research/checkpoints/13b-original-root-fourth-last-recovery/reviews/audit_prior_repair02_review.json",
    "sha256": "ab07f6f14edec80538ca52d266629e42b3489a3285f8f5d49b2f32e564d212d4"
  },
  "repair_scope": "Only the observed redundant rfl after rw was removed; all original statements and public proof suffixes remain unchanged.",
  "failure_history": {
    "commit": "bdc39d035a63e8239bc760d9e1b23512a1537201",
    "run_id": 51737314281,
    "job_id": 159939857642,
    "manifest_sha256": "b8fe0969c08fe25df7bca60d9fc4723cf948c31fee06e42b1d4ace70be54155d",
    "original_job_log_sha256": "5b3b1865bf331f4489a10eea1235158f6ad74a3e7e0f37453deb259f853cbb70",
    "diagnostic": "RootSuffixFourth.lean:379:4: no goals to be solved",
    "target_object_exists": false,
    "replay": "NOT_REACHED",
    "failed_sorryAx_prints_are_not_acceptance": true
  },
  "later_maintenance": {
    "conclusion": "failure",
    "cause": "python3 could not open tools/audit_checkpoints.py: [Errno 2] No such file or directory",
    "original_job_log_commit": "d50a2e19d0b8e8af9b07cd55a10ba1436e912a40",
    "original_job_log_sha256": "ae93dfc86fee3ee0f3c194bd1b2a4eb32cc00857299d4e508be98aa79c5df0ee",
    "separate_from_official_verification": true
  },
  "historical_preexecution_label": "UNEXECUTED_REDUNDANT_RFL_REPAIR_ORIGINAL_FAILURE_PRESERVED",
  "actual_outcome_from": "The four completed official phases, actual original object, fresh replay and exact original axiom inventories.",
  "protected_settings": {
    "cpu_affinity": [
      0
    ],
    "virtual_memory_limit_bytes": 8589934592,
    "per_process_cpu_limit_seconds": 1200,
    "per_native_process_wall_limit_seconds": 1210,
    "whole_gate_wall_limit_seconds": 19500
  },
  "policy_pins": {
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "lean/lakefile.toml": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647",
    "lean/lake-manifest.json": "93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331",
    "lean/registry.json": "3a28ec38651f5bc7f52d0f16fcd6c70c0438019435dc7143790363c8087c7814"
  },
  "execution_during_final_binding": {
    "compiler": 0,
    "kernel_replay": 0,
    "mathematical_query": 0,
    "normalizer": 0,
    "model": 0,
    "control": 0,
    "new_artifact_download": 0,
    "new_zip_member_pass": 0,
    "ref_activation": 0
  },
  "runtime_applied": false,
  "library_delivery": {
    "status": "PENDING_ACTUAL_SAVE_NATIVE_OFFLINE",
    "intended_filename": "P196_OriginalRootFourthLast_Verified_2026-12-23.zip",
    "library_file_id": null,
    "version": null,
    "receipt": null
  },
  "P196_verdict": "UNRESOLVED"
}
```

### Independent final semantic binding

```json
{
  "schema": "p196-fourth-last-final-independent-semantic-review-v1",
  "status": "PASS_ACTUAL_KERNEL_AND_ORIGINAL_RECORDS_BOUND",
  "reviewer": "audit_prior",
  "source": {
    "path": "lean/P196/N228ClosingTail/RootSuffixFourth.lean",
    "sha256": "9bc15795c30b4c0bb1c45788b5b1b8f8fd84221da6c183ffbb4a84c0809a7b53",
    "bytes": 20477
  },
  "scope": {
    "premise": "N228Construction.First228 Q",
    "root": "Q (76*k.val), k:Fin3",
    "length_minimum": 4,
    "form": "A ++ [e,d,u,4]",
    "earlier_A": "arbitrary finite list",
    "terminal_u": [
      1,
      10
    ],
    "coupled_ranges": [
      {
        "d": 1,
        "e": "0..17 except9"
      },
      {
        "d": 10,
        "e": "0..17"
      },
      {
        "d": 3,
        "e": "6..9 or15..18"
      },
      {
        "d": 12,
        "e": "6..8 or15..18"
      },
      {
        "d": 5,
        "e": "4..9 or13..18"
      },
      {
        "d": 14,
        "e": "4..8 or13..18"
      }
    ],
    "fourth_last_nine_retains": [
      3,
      5,
      10
    ],
    "same_actual_ports": true,
    "closing_edge": "genuine227-to0 at first root; independent roots0/76/152",
    "not_claimed": [
      "existence",
      "converse",
      "independent port choices",
      "isolated LEFT-cap exclusion",
      "uniform original width"
    ]
  },
  "semantic_findings_reused_without_change": [
    "Eight exact whole-forall aliases were checked against the actual accepted RootSuffix/ThirdLast declaration types.",
    "The phase1/2 physical block through hvset is byte-identical after suffix4/suffix3 name transport; the new branch conclusion retains the actual intermediate carry and the v9 exit correlation.",
    "The phase0 crop through q1r is byte-identical after only C/A and helper-name transport. The inherited repaired append-membership proofs remain exact.",
    "Splitting C=A++[e] retains the same source and next-row ports: c=(e+exitCarry A1)/10 and j=(s+exitCarry E1)/10. The six scalar ranges use these correlated equations, not separately chosen carries.",
    "The requested bC clarification is exactly three left-membership inclusions. It is a preventative static source clarification, not an observed compiler failure.",
    "The original modulo-index lap proof body is exact after the endpoint-name substitution. The final nine corollary uses successive snoc injectivity on the same displayed word."
  ],
  "prior_semantic_review": {
    "commit": "96abeb2e67d08c3b7738aff1d2fd564132d407e2",
    "path": "research/checkpoints/13b-original-root-fourth-last-recovery/reviews/audit_prior_semantic_and_prelaunch.json",
    "sha256": "2c83e0a2f84e34f8c81d598be0b61aa19236c4d8153d9fa4eedea4cb9dc62c54"
  },
  "prior_repair_review": {
    "commit": "35aa7fb7e3e3add098cc0c1dbfccd5c2c5da0fb9",
    "path": "research/checkpoints/13b-original-root-fourth-last-recovery/reviews/audit_prior_repair02_review.json",
    "sha256": "ab07f6f14edec80538ca52d266629e42b3489a3285f8f5d49b2f32e564d212d4"
  },
  "actual_gate": {
    "run_id": 51744544953,
    "job_id": 159963003052,
    "head": "35aa7fb7e3e3add098cc0c1dbfccd5c2c5da0fb9",
    "strict_seconds": 30.48767362800004,
    "source_sha256": "9bc15795c30b4c0bb1c45788b5b1b8f8fd84221da6c183ffbb4a84c0809a7b53",
    "object_sha256": "34b248972bdde08a6cdc2ac0d0de3e77e1e905db6f7b19ab841d3de1d5a63320",
    "object_bytes": 3337280,
    "replay_key": "b1ba98e1894d8531477701fd7a66e2ddfca0385a0cce93b933db54a2d7f2e9b0",
    "source_closure": 77,
    "unchanged_parents": 76,
    "axiom_inventories": {
      "observed_axioms": {
        "N228ClosingTail.first228_root_fourth_last": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "N228ClosingTail.first228_root_fourth_nine": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "N228ClosingTail.literal_closing_first_five_fourth_last": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      "requested": [
        "N228ClosingTail.literal_closing_first_five_fourth_last",
        "N228ClosingTail.first228_root_fourth_last",
        "N228ClosingTail.first228_root_fourth_nine"
      ]
    }
  },
  "original_byte_binding_sha256": "90c0a30094a2e48a9c220f45ef0b106cd49bad1865c23522191b553405184db2",
  "upstream": {
    "proof": {
      "commit": "14ba3c8788596e1bbb6d4f6e2652c59a9c429572",
      "path": "research/checkpoints/13b-original-root-third-last-recovery/acceptance/PROOF.json",
      "sha256": "631b344150f96b0ea8a3f509727a50c5c41d211214d19b5d1d84ff4fd109ddc0",
      "bytes": 9769
    },
    "records_commit": "2480918a8f3a01571555c4d14b3ac461c80cae15",
    "final_manifest_sha256": "b0a40dc9ac6512278f054d8ab45226347ab16709c1d784042971c16728718eb0",
    "actual_byte_intake_sha256": "c1718e8e8f28e89a71bbb7be1fced237e1244883c4b5d7f6f15b2076431c10ca",
    "source_bindings_sha256": "5361e401a4ad1eb75af604666ad7d86d7c56f9d4f1f36886efacec2abd4a2e0d",
    "final_semantic_peer_sha256": "8b3850d4c6d5e40042baa8767bbdb89b0588833d1a5c3afcfcfbc46beb2f10e6",
    "source_sha256": "2bdb348461a73f26a9d27ffeeb09adc9804d5e82b2be93a1d5f5f6aed139cd09",
    "object_sha256": "263f23c1380de0c5757aa6e8c9c33474856c7999a206df2f7a17f059d10710ae",
    "replay_key": "0bffaf15bef2186ac8b298613a5a85738ce789598ba4526144a431557ae1c1d8",
    "source_count": 76,
    "member_count": 93,
    "registered_inventories": 2,
    "original_intake_owner": "audit_prior",
    "final_proof_owner": "publication_audit",
    "new_archive_pass": 0,
    "new_artifact_download": 0,
    "new_gate": 0
  },
  "qualification": "The original official kernel/replay/axiom observations now discharge the pending-kernel status of the exact reviewed source. Necessary coupled suffix restrictions only; no existence, converse or whole P196 verdict.",
  "execution": {
    "compiler": 0,
    "kernel_replay": 0,
    "mathematical_query": 0,
    "normalizer": 0,
    "model": 0,
    "control": 0,
    "new_artifact_download": 0,
    "new_zip_member_pass": 0,
    "ref_activation": 0
  },
  "final_proof_publication_owner": "publication_audit",
  "P196_verdict": "UNRESOLVED"
}
```

### Exact original wrapper

```json
{
  "status": "PASS",
  "exit_code": 0,
  "seconds": 30.48767362800004,
  "command": [
    "/usr/bin/python3",
    "/home/runner/work/p196-algorithm/p196-algorithm/tools/verify.py",
    "--changed",
    "60554bf0890599a270e6bfbac4dea6f027f6f597",
    "--report-json",
    "/home/runner/work/_temp/13b-original-root-fourth-last/verification.json"
  ],
  "cpu_affinity": [
    0
  ],
  "virtual_memory_limit_bytes": 8589934592,
  "per_process_cpu_limit_seconds": 1200,
  "per_native_process_wall_limit_seconds": 1210,
  "whole_gate_wall_limit_seconds": 19500,
  "official_verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
  "official_report_sha256": "31f607e4a169a16d4d7250ae11530727366af2c0e20d09500f7625dcc61188ea",
  "log_sha256": "40b3fd2713e55bffe5af8bafc96a353dbaf76cad0915ad1d0d15c947c56b83b5",
  "objects": {
    "P196.N228ClosingTail.RootSuffixFourth": {
      "source_sha256": "9bc15795c30b4c0bb1c45788b5b1b8f8fd84221da6c183ffbb4a84c0809a7b53",
      "object_exists": true,
      "object_sha256": "34b248972bdde08a6cdc2ac0d0de3e77e1e905db6f7b19ab841d3de1d5a63320",
      "object_bytes": 3337280
    }
  },
  "native_attempt_status": "UNEXECUTED_REDUNDANT_RFL_REPAIR_ORIGINAL_FAILURE_PRESERVED"
}
```

### Exact original official gate log

```text
[rules] reading registries and source files
[rules] hashed 1000 source files
[rules] hashed 2000 source files
[rules] hashed 3000 source files
[rules] hashed 4000 source files
[rules] hashed 5000 source files
[rules] hashed 6000 source files
[rules] scanned 1000/6690 source files
[rules] scanned 2000/6690 source files
[rules] scanned 3000/6690 source files
[rules] scanned 4000/6690 source files
[rules] scanned 5000/6690 source files
[rules] scanned 6000/6690 source files
[rules] 6690 Lean files, 551 projects, OK
[changed] against 60554bf0890599a270e6bfbac4dea6f027f6f597: 1 new/changed Lean file(s), 0 removed module(s); building 1 module(s); auditing 1 project(s)
[build] up to 1 Lean file(s) at a time
././P196/N76LiteralBridge/Adapter.lean:233:0: 'N76LiteralBridge.accept13_iff_original' depends on axioms: [propext, Quot.sound]
info: ././././P196/N76LiteralBridge/Adapter.lean:234:0: 'N76LiteralBridge.accept14_iff_original' depends on axioms: [propext, Quot.sound]
info: ././././P196/N76LiteralBridge/Adapter.lean:235:0: 'N76LiteralBridge.accept15_iff_original' depends on axioms: [propext, Quot.sound]
info: ././././P196/N76LiteralBridge/Adapter.lean:236:0: 'N76LiteralBridge.seven_original_iff_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [72/78] Replayed P196.N228ClosingPrefix.Core
info: ././././P196/N228ClosingPrefix/Core.lean:143:0: 'N228ClosingPrefix.phase75_exact_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingPrefix/Core.lean:144:0: 'N228ClosingPrefix.phase74_prefix64_next' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingPrefix/Core.lean:145:0: 'N228ClosingPrefix.literal_closing_head8_second' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [73/78] Replayed P196.N228CycleLift.PhaseReduction
info: ././././P196/N228CycleLift/PhaseReduction.lean:28:0: 'N76Fixture.localEdge_mod76' depends on axioms: [propext, Quot.sound]
ℹ [74/78] Replayed P196.N228CycleLift.Target
info: ././././P196/N228CycleLift/Target.lean:64:0: 'N228Construction.displacement_rate' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228CycleLift/Target.lean:65:0: 'N228Construction.three_lap_targets' does not depend on any axioms
info: ././././P196/N228CycleLift/Target.lean:66:0: 'N228Construction.first228_seams_bounded' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228CycleLift/Target.lean:67:0: 'N228Construction.all456_from_first228' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228CycleLift/Target.lean:68:0: 'N228Construction.first228_iff_target' depends on axioms: [propext, Quot.sound]
ℹ [75/78] Replayed P196.N76LiteralBridge.PeriodicAdapter
info: ././././P196/N76LiteralBridge/PeriodicAdapter.lean:43:0: 'N76LiteralBridge.table_accept_iff_original_mod76' depends on axioms: [propext, Quot.sound]
info: ././././P196/N76LiteralBridge/PeriodicAdapter.lean:44:0: 'N76LiteralBridge.literal_first228_iff_original' depends on axioms: [propext, Quot.sound]
info: ././././P196/N76LiteralBridge/PeriodicAdapter.lean:45:0: 'N76LiteralBridge.literal_first228_all456' depends on axioms: [propext, Quot.sound]
ℹ [76/78] Replayed P196.N228ClosingTail.RootSuffix
info: ././././P196/N228ClosingTail/RootSuffix.lean:231:0: 'N228ClosingTail.literal_closing_first_three_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffix.lean:232:0: 'N228ClosingTail.first228_root_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffix.lean:233:0: 'N228ClosingTail.first228_prefix1714_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [77/78] Replayed P196.N228ClosingTail.RootSuffixThird
info: ././././P196/N228ClosingTail/RootSuffixThird.lean:375:0: 'N228ClosingTail.literal_closing_first_five_third_last' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffixThird.lean:376:0: 'N228ClosingTail.first228_root_third_last' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [78/78] Built P196.N228ClosingTail.RootSuffixFourth
info: ././././P196/N228ClosingTail/RootSuffixFourth.lean:494:0: 'N228ClosingTail.literal_closing_first_five_fourth_last' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffixFourth.lean:495:0: 'N228ClosingTail.first228_root_fourth_last' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffixFourth.lean:496:0: 'N228ClosingTail.first228_root_fourth_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
[build] OK
[kernel replay] 1 module(s); 0 unchanged since lean4checker last accepted them; 1 to re-check
[kernel replay] 1 chunk(s) of up to 1 modules, 1 at a time, budget 270 min
[kernel replay] 1/1 re-checked, 0.1 min
[kernel replay] 1 module(s) re-checked by lean4checker in 0.1 min
[axioms] 3 endpoints checked
ALL CHECKS PASSED (changed files only, against 60554bf0890599a270e6bfbac4dea6f027f6f597)
```
