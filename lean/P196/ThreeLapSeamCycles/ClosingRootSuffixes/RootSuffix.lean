import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

/-!
Original right-border necessity through the closing edge and the next
three original edges. This scalar assembly needs only accepted parents.
The separately frozen Second14Suffix package retains the more detailed
incoming A/C witness refinement and its pending prerequisites.
-/
namespace N228ClosingTail
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false

private theorem split_last (A : List Nat) :
    A≠[] → ∃ B a, A=B++[a] := by
  induction A with
  | nil => simp
  | cons a A ih =>
    intro _
    cases A with
    | nil => exact ⟨[],a,rfl⟩
    | cons b B =>
      obtain ⟨D,d,hD⟩ := ih (by simp)
      exact ⟨a::D,d,by simpa only [List.cons_append] using congrArg (List.cons a) hD⟩

private theorem snoc_inj (A B : List Nat) (a b : Nat)
    (h : A++[a]=B++[b]) : A=B ∧ a=b := by
  have hp := List.append_inj' h (by simp)
  exact ⟨hp.1,by simpa using hp.2⟩

private theorem aligned_snoc (A : List Nat) (a l h : Nat) :
    NeutralRunInverse.aligned (A++[a]) l h =
      NeutralRunInverse.aligned A l ((a+h)/10) ++
        [(a+exitCarry A l)%10+(a+h)%10] := by
  induction A generalizing l with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry]
  | cons b A ih =>
    simp only [List.cons_append,aligned_cons,exitCarry]
    rw [ih]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,List.cons_append]

private theorem shifted_snoc (A : List Nat) (a l h L B : Nat) :
    window (A++[a]) l h [L] [B] [] =
      window A l ((a+h)/10) [(a+exitCarry A l)%10] [B] [] ++
        [L+(a+h)%10] := by
  induction A generalizing l B with
  | nil => simp [window,digits,exitCarry]
  | cons b A ih =>
    simp only [List.cons_append,window_cons,exitCarry]
    rw [ih]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,List.cons_append]

private theorem aligned_window (A : List Nat) (l h L R : Nat) :
    window A l h [L] [] [R] =
      NeutralRunInverse.aligned A l h ++ [L+R] := by
  change List.zipWith (·+·) (digits A l++[L])
      ((digits A.reverse h).reverse++[R]) =
    List.zipWith (·+·) (digits A l) (digits A.reverse h).reverse++[L+R]
  rw [List.zipWith_append (by simp [digits_length])]
  rfl

private theorem first_three_middle_scalar (s x j p : Nat)
    (hs4 : 4≤s) (hj : j≤1) (hp : p≤1)
    (hx : x=2*s+j) (bx : x≤18)
    (hr : (x+p)/10+(x+1)%10=2) : s=5 := by
  have hx8 : 8≤x := by omega
  have hx10 : x=10 := by
    by_cases hlt : x<10
    · have hc : x=8 ∨ x=9 := by omega
      rcases hc with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod] at hr <;> omega
    · have hq : (x+p)/10=1 := by omega
      rw [hq] at hr
      omega
  omega

private theorem first_three_root_scalar (u d : Nat)
    (hu : u≤18) (hd : d≤1)
    (h : 4+(u+d)/10+u%10=5) : u=1 ∨ u=10 := by
  have hq : (u+d)/10≤1 := by omega
  by_cases hz : (u+d)/10=0
  · have hu1 : u=1 := by omega
    exact Or.inl hu1
  · have hq1 : (u+d)/10=1 := by omega
    have hu10 : u=10 := by omega
    exact Or.inr hu10

/-- The three original outgoing right-border equations are coupled through
their actual intermediate words, including the carry entering each last cell. -/
private theorem first_three_tail (B Q1 Q2 Q3 : List Nat) (c : Nat)
    (hB : B≠[]) (hc : c≤1)
    (h0 : Accept f0 (B++[4+c]) Q1)
    (h1 : Accept f1 Q1 Q2) (h2 : Accept f2 Q2 Q3) :
    c=0 ∧ ∃ D u, B=D++[u] ∧ (u=1 ∨ u=10) := by
  have bB : bounded B := fun x hx => h0.1 x (by simp [hx])
  have hk := exit_bound B 1 (by decide) bB
  have hL : exitCarry (B++[4+c]) 1=0 := by
    rw [exit_append]
    change (4+c+exitCarry B 1)/10=0
    omega
  have w0 := (accept0 (B++[4+c]) Q1).mp h0
  rw [hL,shifted_snoc] at w0
  have p0 := snoc_inj _ _ _ _ w0.2
  have hc0 : c=0 := by omega
  subst c
  have hmod : (4+exitCarry B 1)%10=4+exitCarry B 1 := by omega
  have q1 :
      Q1=window B 1 0 [4+exitCarry B 1]
        [3+exitCarry (B++[4]).reverse 1] [] := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hmod] using p0.1.symm
  obtain ⟨D,u,hD⟩ := split_last B hB
  subst B
  have bu : u≤18 := bB u (by simp)
  have bD : bounded D := fun x hx => bB x (by simp [hx])
  have hd := exit_bound D 1 (by decide) bD
  let j0 : Nat := exitCarry D 1
  let k0 : Nat := (u+j0)/10
  let s : Nat := 4+k0+u%10
  let E : List Nat := window D 1 (u/10) [(u+j0)%10]
    [3+exitCarry ((D++[u])++[4]).reverse 1] []
  have q1s : Q1=E++[s] := by
    rw [shifted_snoc] at q1
    simpa only [E,s,k0,j0,exit_append,exitCarry,Nat.add_zero] using q1
  have bs : s≤18 := h1.1 s (by simp [q1s])
  have bE : bounded E := fun x hx => h1.1 x (by simp [q1s,hx])
  have hj := exit_bound E 1 (by decide) bE
  have w1 := (accept1 Q1 Q2).mp h1
  rw [aligned_window] at w1
  have p1 := snoc_inj _ _ _ _ w1.2.2
  have hL1 : exitCarry Q1 1=0 := by omega
  have hj0 : (s+exitCarry E 1)/10=0 := by
    simpa only [q1s,exit_append,exitCarry] using hL1
  have hs : s+exitCarry E 1<10 := by omega
  let x : Nat := (s+exitCarry E 1)%10+s%10
  let F : List Nat := NeutralRunInverse.aligned E 1 (s/10)
  have hx : x=2*s+exitCarry E 1 := by
    dsimp [x]
    omega
  have q2 : Q2=F++[x] := by
    rw [q1s,aligned_snoc] at p1
    exact p1.1.symm
  have bx : x≤18 := h2.1 x (by simp [q2])
  have bF : bounded F := fun v hv => h2.1 v (by simp [q2,hv])
  have hp := exit_bound F 0 (by decide) bF
  have w2 := (accept2 Q2 Q3).mp h2
  rw [q2,shifted_snoc] at w2
  have p2 := snoc_inj _ _ _ _ w2.2
  have hr : (x+exitCarry F 0)/10+(x+1)%10=2 := by
    simpa only [exit_append,exitCarry] using p2.2
  have hs4 : 4≤s := by dsimp [s]; omega
  have hs5 : s=5 := first_three_middle_scalar
    s x (exitCarry E 1) (exitCarry F 0) hs4 hj hp hx bx hr
  have hu : u=1 ∨ u=10 := first_three_root_scalar
    u (exitCarry D 1) bu hd (by simpa only [s,k0,j0] using hs5)
  exact ⟨rfl,D,u,rfl,hu⟩

/-- Coupled original closing and outgoing edges retain both possible
terminal pairs, at any word width at least two. -/
theorem literal_closing_first_three_suffix (P Q Q1 Q2 Q3 : List Nat)
    (h75 : Accept closingOdd P Q) (h0 : Accept f0 Q Q1)
    (h1 : Accept f1 Q1 Q2) (h2 : Accept f2 Q2 Q3)
    (hlen : 2≤Q.length) :
    ∃ U s, (s=1 ∨ s=10) ∧ Q=U++[s,4] := by
  obtain ⟨A,hP,bA,hA,hQ⟩ := phase75_exact_cut P Q h75
  have hc := exit_bound A 0 (by decide) bA
  have hB : NeutralRunInverse.aligned A 0 0≠[] := by
    intro hz
    rw [hz] at hQ
    have hl := congrArg List.length hQ
    simp only [List.nil_append,List.length_cons,List.length_nil] at hl
    omega
  have h0' : Accept f0
      (NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0]) Q1 := by
    simpa only [hQ] using h0
  obtain ⟨hc0,U,s,hU,hs⟩ := first_three_tail
    (NeutralRunInverse.aligned A 0 0) Q1 Q2 Q3
    (exitCarry A 0) hB hc h0' h1 h2
  refine ⟨U,s,hs,?_⟩
  rw [hQ,hc0,hU]
  simp only [Nat.add_zero,List.append_assoc,List.singleton_append]

/-- The true closing edge is followed by the actual first three edges
at each of the three independent original roots. -/
theorem first228_root_suffix (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (hlen : 2≤(Q (76*k.val)).length) :
    ∃ U s, (s=1 ∨ s=10) ∧ Q (76*k.val)=U++[s,4] := by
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
  have hm0 : (76*k.val)%76=0 := by omega
  have hm01 : (76*k.val+1)%76=1 := by omega
  have hm02 : (76*k.val+2)%76=2 := by omega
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
  exact literal_closing_first_three_suffix (Q s) (Q (76*k.val))
    (Q (76*k.val+1)) (Q (76*k.val+2)) (Q (76*k.val+3)) h75 h0 h1 h2 hlen

theorem first228_prefix1714_suffix (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::14::T) :
    ∃ U s, (s=1 ∨ s=10) ∧ Q (76*k.val)=U++[s,4] := by
  apply first228_root_suffix Q h k
  rw [hroot]
  simp only [List.length_cons]
  omega

#print axioms literal_closing_first_three_suffix
#print axioms first228_root_suffix
#print axioms first228_prefix1714_suffix
end N228ClosingTail
