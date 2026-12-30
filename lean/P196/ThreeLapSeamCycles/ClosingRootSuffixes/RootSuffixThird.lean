import P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
import Lean

/-!
A necessary third-last coefficient restriction for the original First228
trace. The same closing row and five outgoing edges are retained.
Both previously proved terminal pairs remain possible. RootSuffix is an
explicit pending prerequisite until its repaired source is kernel accepted.
-/
namespace N228ClosingTail
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false

private theorem suffix3_split_last :
    ∀ (A : List Nat), A≠[] → ∃ B a, A=B++[a] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.split_last
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix3_snoc_inj :
    ∀ (A B : List Nat) (a b : Nat), A++[a]=B++[b] → A=B ∧ a=b := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.snoc_inj
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix3_aligned_snoc :
    ∀ (A : List Nat) (a l h : Nat),
      NeutralRunInverse.aligned (A++[a]) l h =
        NeutralRunInverse.aligned A l ((a+h)/10) ++
          [(a+exitCarry A l)%10+(a+h)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.aligned_snoc
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix3_shifted_snoc :
    ∀ (A : List Nat) (a l h L B : Nat),
      window (A++[a]) l h [L] [B] [] =
        window A l ((a+h)/10) [(a+exitCarry A l)%10] [B] [] ++
          [L+(a+h)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.shifted_snoc
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix3_aligned_window :
    ∀ (A : List Nat) (l h L R : Nat),
      window A l h [L] [] [R] =
        NeutralRunInverse.aligned A l h ++ [L+R] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.aligned_window
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix3_root_scalar :
    ∀ (u d : Nat), u≤18 → d≤1 →
      4+(u+d)/10+u%10=5 → u=1 ∨ u=10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffix
      `N228ClosingTail.first_three_root_scalar
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem suffix3_double_scalar (y j : Nat) (h : y+j<10) :
    (y+j)%10+y%10=2*y+j := by omega

private theorem suffix3_last_scalar (c p : Nat)
    (hc : c≤1) (hp : p≤1)
    (h : (10+c+p)/10+(10+c+1)%10=2) : c=0 := by
  have hc' : c=0 ∨ c=1 := by omega
  rcases hc' with rfl|rfl
  · rfl
  · have hq : (11+p)/10=1 := by omega
    simp only [Nat.reduceAdd,Nat.reduceMod,hq] at h <;> omega

private theorem suffix3_halves_scalar (y z j : Nat)
    (hj : j≤1) (hz : z=2*y+j) (h : z=1 ∨ z=10) :
    y=0 ∨ y=5 := by omega

private theorem suffix3_middle_scalar (v p y : Nat)
    (hv : v≤18) (hp : p≤1)
    (hy : y=(v+p)/10+(v+1)%10) (hc : y=0 ∨ y=5) :
    v=4 ∨ (v=9 ∧ p=0) ∨ v=13 := by
  by_cases hsmall : v<9
  · have hq : (v+p)/10=0 := by omega
    have hm : (v+1)%10=v+1 := by omega
    rw [hq,hm] at hy
    have hv4 : v=4 := by omega
    exact Or.inl hv4
  · by_cases heq : v=9
    · subst v
      have hp0 : p=0 := by
        by_cases hz : p=0
        · exact hz
        · have hp1 : p=1 := by omega
          simp only [hp1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
          omega
      exact Or.inr (Or.inl ⟨rfl,hp0⟩)
    · have hlarge : 10≤v := by omega
      have hq : (v+p)/10=1 := by omega
      have hm : (v+1)%10+10=v+1 := by omega
      rw [hq] at hy
      have hv13 : v=13 := by omega
      exact Or.inr (Or.inr hv13)

private theorem suffix3_half_choices (r j v : Nat)
    (hj : j≤1) (hv : v=2*r+j) (h : v=4 ∨ v=9 ∨ v=13) :
    r=2 ∨ r=4 ∨ r=6 := by omega

private theorem suffix3_third_scalar (d u p r : Nat)
    (bd : d≤18) (hp : p≤1) (hu : u=1 ∨ u=10)
    (hr : r=(u+(d+p)/10)%10+(d+u/10)%10)
    (hc : r=2 ∨ r=4 ∨ r=6) :
    d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14 := by
  have hk : (d+p)/10≤1 := by omega
  rcases hu with rfl|rfl
  · have hm : (1+(d+p)/10)%10=1+(d+p)/10 := by omega
    simp only [Nat.reduceDiv,Nat.add_zero,hm] at hr
    by_cases hl : d<10
    · have hdmod : d%10=d := by omega
      rw [hdmod] at hr
      have hd5 : d≤5 := by omega
      have hq : (d+p)/10=0 := by omega
      rw [hq] at hr
      omega
    · have hq : (d+p)/10=1 := by omega
      have hdmod : d%10+10=d := by omega
      rw [hq] at hr
      omega
  · have hm : (10+(d+p)/10)%10=(d+p)/10 := by omega
    simp only [Nat.reduceDiv,hm] at hr
    by_cases hl : d<9
    · have hq : (d+p)/10=0 := by omega
      have hdmod : (d+1)%10=d+1 := by omega
      rw [hq,hdmod] at hr
      omega
    · by_cases heq : d=9
      · subst d
        simp only [Nat.reduceAdd,Nat.reduceMod] at hr
        omega
      · have hq : (d+p)/10=1 := by omega
        have hdmod : (d+1)%10+10=d+1 := by omega
        rw [hq] at hr
        omega

/-- The same phase2 suffix is joined through the actual phase3 and
phase4 rows. The v=9 alternative retains its true incoming carry zero. -/
private theorem suffix3_middle_tail_ten (G Q3 Q4 Q5 : List Nat) (v : Nat)
    (h2 : Accept f2 ((G++[v])++[10]) Q3)
    (h3 : Accept f3 Q3 Q4) (h4 : Accept f4 Q4 Q5) :
    v=4 ∨ (v=9 ∧ exitCarry G 0=0) ∨ v=13 := by
  have bv : v≤18 := h2.1 v (by simp)
  have bG : bounded G := fun x hx => h2.1 x (by simp [hx])
  have bGv : bounded (G++[v]) := fun x hx =>
    h2.1 x (List.mem_append.mpr (Or.inl hx))
  have hp := exit_bound G 0 (by decide) bG
  have hk := exit_bound (G++[v]) 0 (by decide) bGv
  have hmod : (10+exitCarry (G++[v]) 0)%10=exitCarry (G++[v]) 0 := by omega
  let B : Nat := 4+exitCarry ((G++[v])++[10]).reverse 1
  have w2 := (accept2 ((G++[v])++[10]) Q3).mp h2
  rw [suffix3_shifted_snoc] at w2
  have p2 := suffix3_snoc_inj _ _ _ _ w2.2
  have q3 : Q3=window (G++[v]) 0 1
      [exitCarry (G++[v]) 0] [B] [] := by
    simpa only [B,hmod,Nat.reduceAdd,Nat.reduceDiv] using p2.1.symm
  let y : Nat := (v+exitCarry G 0)/10+(v+1)%10
  let H : List Nat := window G 0 ((v+1)/10)
    [(v+exitCarry G 0)%10] [B] []
  have q3s : Q3=H++[y] := by
    rw [suffix3_shifted_snoc] at q3
    simpa only [H,y,exit_append,exitCarry] using q3
  have bH : bounded H := fun x hx => h3.1 x (by simp [q3s,hx])
  have hj := exit_bound H 1 (by decide) bH
  have w3 := (accept3 Q3 Q4).mp h3
  rw [suffix3_aligned_window] at w3
  have p3 := suffix3_snoc_inj _ _ _ _ w3.2.2
  have hL : exitCarry Q3 1=0 := by omega
  have hq : (y+exitCarry H 1)/10=0 := by
    simpa only [q3s,exit_append,exitCarry] using hL
  have hsmall : y+exitCarry H 1<10 := by omega
  let z : Nat := (y+exitCarry H 1)%10+y%10
  let I : List Nat := NeutralRunInverse.aligned H 1 (y/10)
  have hz : z=2*y+exitCarry H 1 :=
    suffix3_double_scalar y (exitCarry H 1) hsmall
  have q4 : Q4=I++[z] := by
    rw [q3s,suffix3_aligned_snoc] at p3
    exact p3.1.symm
  have bz : z≤18 := h4.1 z (by simp [q4])
  have bI : bounded I := fun x hx => h4.1 x (by simp [q4,hx])
  have ht := exit_bound I 0 (by decide) bI
  have w4 := (accept4 Q4 Q5).mp h4
  rw [q4,suffix3_shifted_snoc] at w4
  have p4 := suffix3_snoc_inj _ _ _ _ w4.2
  have hr : 4+(z+exitCarry I 0)/10+z%10=5 := by
    simpa only [exit_append,exitCarry,Nat.add_zero] using p4.2
  have hzset := suffix3_root_scalar z (exitCarry I 0) bz ht hr
  have hyset := suffix3_halves_scalar y z (exitCarry H 1) hj hz hzset
  exact suffix3_middle_scalar v (exitCarry G 0) y bv hp rfl hyset

/-- Both incidents of the phase1 suffix use one actual intermediate
word. No independent carry choice is introduced. -/
private theorem suffix3_next_four_tail (D Q2 Q3 Q4 Q5 : List Nat) (r : Nat)
    (h1 : Accept f1 ((D++[r])++[5]) Q2)
    (h2 : Accept f2 Q2 Q3) (h3 : Accept f3 Q3 Q4)
    (h4 : Accept f4 Q4 Q5) :
    r=2 ∨ r=4 ∨ r=6 := by
  have bDr : bounded (D++[r]) := fun x hx =>
    h1.1 x (List.mem_append.mpr (Or.inl hx))
  have bD : bounded D := fun x hx => h1.1 x (by simp [hx])
  have hc := exit_bound (D++[r]) 1 (by decide) bDr
  have hj := exit_bound D 1 (by decide) bD
  let c : Nat := exitCarry (D++[r]) 1
  let F : List Nat := NeutralRunInverse.aligned (D++[r]) 1 0
  have hm : (5+c)%10=5+c := by dsimp [c]; omega
  have w1 := (accept1 ((D++[r])++[5]) Q2).mp h1
  rw [suffix3_aligned_window] at w1
  have p1 := suffix3_snoc_inj _ _ _ _ w1.2.2
  have q2 : Q2=F++[10+c] := by
    rw [suffix3_aligned_snoc] at p1
    have he : (5+c)%10+5=10+c := by rw [hm]; omega
    simpa only [F,c,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,he] using p1.1.symm
  have bF : bounded F := fun x hx => h2.1 x (by simp [q2,hx])
  have hp := exit_bound F 0 (by decide) bF
  have w2 := (accept2 Q2 Q3).mp h2
  rw [q2,suffix3_shifted_snoc] at w2
  have p2 := suffix3_snoc_inj _ _ _ _ w2.2
  have hr : (10+c+exitCarry F 0)/10+(10+c+1)%10=2 := by
    simpa only [exit_append,exitCarry] using p2.2
  have hc0 : c=0 := suffix3_last_scalar c (exitCarry F 0) hc hp hr
  have hq : (r+exitCarry D 1)/10=0 := by
    simpa only [c,exit_append,exitCarry] using hc0
  have hsmall : r+exitCarry D 1<10 := by omega
  have hr0 : r/10=0 := by omega
  let v : Nat := (r+exitCarry D 1)%10+r%10
  let G : List Nat := NeutralRunInverse.aligned D 1 0
  have hv : v=2*r+exitCarry D 1 :=
    suffix3_double_scalar r (exitCarry D 1) hsmall
  have q2v : Q2=(G++[v])++[10] := by
    simpa only [F,hc0,Nat.add_zero,suffix3_aligned_snoc,hr0,G,v] using q2
  have hvset := suffix3_middle_tail_ten G Q3 Q4 Q5 v
    (by simpa only [q2v] using h2) h3 h4
  have hvset' : v=4 ∨ v=9 ∨ v=13 := by
    rcases hvset with h|⟨h,_⟩|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact suffix3_half_choices r (exitCarry D 1) v hj hv hvset'

private theorem suffix3_first_five (A Q1 Q2 Q3 Q4 Q5 : List Nat) (d u : Nat)
    (hu : u=1 ∨ u=10)
    (h0 : Accept f0 (((A++[d])++[u])++[4]) Q1)
    (h1 : Accept f1 Q1 Q2) (h2 : Accept f2 Q2 Q3)
    (h3 : Accept f3 Q3 Q4) (h4 : Accept f4 Q4 Q5) :
    d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14 := by
  have bd : d≤18 := h0.1 d (by simp)
  have bA : bounded A := fun x hx => h0.1 x (by simp [hx])
  have bD : bounded (A++[d]) := fun x hx =>
    h0.1 x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))))
  have bDu : bounded ((A++[d])++[u]) := fun x hx =>
    h0.1 x (List.mem_append.mpr (Or.inl hx))
  have hp := exit_bound A 1 (by decide) bA
  have hk := exit_bound (A++[d]) 1 (by decide) bD
  have ht := exit_bound ((A++[d])++[u]) 1 (by decide) bDu
  have hm : (4+exitCarry ((A++[d])++[u]) 1)%10 =
      4+exitCarry ((A++[d])++[u]) 1 := by omega
  have hs : 4+(u+exitCarry (A++[d]) 1)/10+u%10=5 := by
    rcases hu with rfl|rfl <;> omega
  have hDu : exitCarry ((A++[d])++[u]) 1 =
      (u+exitCarry (A++[d]) 1)/10 := by
    rw [exit_append]
    rfl
  let B : Nat := 3+exitCarry (((A++[d])++[u])++[4]).reverse 1
  have w0 := (accept0 (((A++[d])++[u])++[4]) Q1).mp h0
  rw [suffix3_shifted_snoc] at w0
  have p0 := suffix3_snoc_inj _ _ _ _ w0.2
  have q1 : Q1=window ((A++[d])++[u]) 1 0
      [4+exitCarry ((A++[d])++[u]) 1] [B] [] := by
    simpa only [B,hm,Nat.reduceAdd,Nat.reduceDiv] using p0.1.symm
  rw [suffix3_shifted_snoc] at q1
  have q1u : Q1=
      window (A++[d]) 1 (u/10)
        [(u+exitCarry (A++[d]) 1)%10] [B] []++[5] := by
    simpa only [hDu,Nat.add_zero,hs] using q1
  let r : Nat := (u+(d+exitCarry A 1)/10)%10+(d+u/10)%10
  let D : List Nat := window A 1 ((d+u/10)/10)
    [(d+exitCarry A 1)%10] [B] []
  have q1r : Q1=(D++[r])++[5] := by
    rw [suffix3_shifted_snoc] at q1u
    simpa only [D,r,exit_append,exitCarry] using q1u
  have hrset := suffix3_next_four_tail D Q2 Q3 Q4 Q5 r
    (by simpa only [q1r] using h1) h2 h3 h4
  exact suffix3_third_scalar d u (exitCarry A 1) r bd hp hu rfl hrset

/-- Closing75 and the same five outgoing original edges restrict the
third-last coefficient, retaining both terminal pairs and arbitrary
finite earlier coefficients. -/
theorem literal_closing_first_five_third_last
    (P Q Q1 Q2 Q3 Q4 Q5 : List Nat)
    (h75 : Accept closingOdd P Q) (h0 : Accept f0 Q Q1)
    (h1 : Accept f1 Q1 Q2) (h2 : Accept f2 Q2 Q3)
    (h3 : Accept f3 Q3 Q4) (h4 : Accept f4 Q4 Q5)
    (hlen : 3≤Q.length) :
    ∃ A d u, (u=1 ∨ u=10) ∧
      (d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14) ∧
      Q=A++[d,u,4] := by
  obtain ⟨D,u,hu,hQ⟩ :=
    literal_closing_first_three_suffix P Q Q1 Q2 Q3 h75 h0 h1 h2 (by omega)
  have hD : D≠[] := by
    intro he
    simp only [hQ,he,List.nil_append,List.length_cons,List.length_nil] at hlen
    omega
  obtain ⟨A,d,hd⟩ := suffix3_split_last D hD
  subst D
  have hQ' : Q=((A++[d])++[u])++[4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ
  have hds := suffix3_first_five A Q1 Q2 Q3 Q4 Q5 d u hu
    (by simpa only [hQ'] using h0) h1 h2 h3 h4
  refine ⟨A,d,u,hu,hds,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ'

/-- The third-last relation holds independently at all three original
roots. The first root uses the genuine227-to0 closing edge. -/
theorem first228_root_third_last (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (hlen : 3≤(Q (76*k.val)).length) :
    ∃ A d u, (u=1 ∨ u=10) ∧
      (d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14) ∧
      Q (76*k.val)=A++[d,u,4] := by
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
  exact literal_closing_first_five_third_last (Q s) (Q (76*k.val))
    (Q (76*k.val+1)) (Q (76*k.val+2)) (Q (76*k.val+3))
    (Q (76*k.val+4)) (Q (76*k.val+5)) h75 h0 h1 h2 h3 h4 hlen

#print axioms literal_closing_first_five_third_last
#print axioms first228_root_third_last
end N228ClosingTail
