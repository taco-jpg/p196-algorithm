import P196.W20ScalarT240.Terminal56SixSixteenTwelveThreeSeventhsAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackward
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Families : List (Nat × Nat × Nat × Nat) :=
  [(1,0,2,3),(3,1,7,8),(5,1,11,3),(8,0,16,8),(5,0,11,3),(7,1,16,8)]
def SourcePort (y a t z : Nat) : Prop := (y,a,t,z)∈Families
def next54 (n p : Nat) : Nat := n%10+(n+p)%10
def cut54 (n p q : Nat) : Nat := (next54 n p+q)/10
def next55 (t n p q : Nat) : Nat :=
  (next54 n p+(t+1)/10)%10+(t+cut54 n p q)%10
def next56 (t n p q r : Nat) : Nat :=
  next55 t n p q%10+(next55 t n p q+r)%10
def Incoming (y a t z n p q : Nat) : Prop :=
  (y=1 ∧ a=0 ∧ t=2 ∧ z=3 ∧ ((n=4 ∧ p=1 ∧ q=0) ∨ (n=9 ∧ p=0))) ∨
  (y=5 ∧ a=0 ∧ t=11 ∧ z=3 ∧ n=9 ∧ p=0)

theorem source_port (y a t z b : Nat)
    (source : Terminal56SixSixteenTwelveThreeSevenths.MiddleImage y a t z b ∨
      Terminal56SixSixteenTwelveThreeSevenths.OuterImage y a t z b)
    (tail : z=3 ∨ z=8) : SourcePort y a t z := by
  rcases source with middle | outer
  · simp only [Terminal56SixSixteenTwelveThreeSevenths.MiddleImage,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at middle
    rcases middle with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    all_goals simp_all [SourcePort,Families]
  · simp only [Terminal56SixSixteenTwelveThreeSevenths.OuterImage,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at outer
    rcases outer with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩
    all_goals simp_all [SourcePort,Families]

private theorem jvalues (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  have hj := j.isLt
  have values : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases values with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem coordinate53 (j : Fin 3) (x y n p : Nat)
    (low : (y+x/10)/10=0) :
    ((step 53 (Terminal56SixSixteenSixthSource.source53 j ++ [x,y,n]) p).take 8).getD 7 0=
      next54 n p := by
  rcases jvalues j with rfl | rfl | rfl
  all_goals
    change (n+(y+x/10)/10)%10+(n+p)%10=n%10+(n+p)%10
    rw [low]
    rfl

theorem coordinate54 (j : Fin 3) (t n q : Nat) :
    ((step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [10,t,n]) q).take 8).getD 7 0=
      (n+(t+1)/10)%10+(t+(n+q)/10)%10 := by
  rcases jvalues j with rfl | rfl | rfl <;> rfl

theorem coordinate55 (z n r : Nat) (source : z=3 ∨ z=8) :
    ((step 55 [7,6,3,5,8,6,z,n] r).take 8).getD 7 0=
      n%10+(n+r)%10 := by
  rcases source with rfl | rfl <;> rfl

private theorem backward_checked_0 : ∀ (n : Fin 19) (p q r : Fin 2),
    (n.val+p.val)/10=0 →
    (next55 2 n.val p.val q.val+r.val)/10=1 →
    (next56 2 n.val p.val q.val r.val=2 ∨
      next56 2 n.val p.val q.val r.val=11) →
    next56 2 n.val p.val q.val r.val=2 ∧
    next55 2 n.val p.val q.val=11 ∧ r.val=0 ∧ 3=3 ∧
      Incoming 1 0 2 3 n.val p.val q.val := by
  intro n p q r
  have hn_bound := n.isLt
  have hp_bound := p.isLt
  have hq_bound := q.isLt
  have hr_bound := r.isLt
  have n_cases : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 ∨ n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8 ∨ n.val=9 ∨ n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14 ∨ n.val=15 ∨ n.val=16 ∨ n.val=17 ∨ n.val=18 := by omega
  have p_cases : p.val=0 ∨ p.val=1 := by omega
  have q_cases : q.val=0 ∨ q.val=1 := by omega
  have r_cases : r.val=0 ∨ r.val=1 := by omega
  rcases n_cases with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases p_cases with hp | hp <;>
    rcases q_cases with hq | hq <;>
    rcases r_cases with hr | hr <;>
    simp only [hn,hp,hq,hr,Incoming] <;> decide +kernel

private theorem backward_checked_1 : ∀ (n : Fin 19) (p q r : Fin 2),
    (n.val+p.val)/10=1 →
    (next55 7 n.val p.val q.val+r.val)/10=0 →
    (next56 7 n.val p.val q.val r.val=2 ∨
      next56 7 n.val p.val q.val r.val=11) →
    next56 7 n.val p.val q.val r.val=2 ∧
    next55 7 n.val p.val q.val=11 ∧ r.val=0 ∧ 8=3 ∧
      Incoming 3 1 7 8 n.val p.val q.val := by
  intro n p q r
  have hn_bound := n.isLt
  have hp_bound := p.isLt
  have hq_bound := q.isLt
  have hr_bound := r.isLt
  have n_cases : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 ∨ n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8 ∨ n.val=9 ∨ n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14 ∨ n.val=15 ∨ n.val=16 ∨ n.val=17 ∨ n.val=18 := by omega
  have p_cases : p.val=0 ∨ p.val=1 := by omega
  have q_cases : q.val=0 ∨ q.val=1 := by omega
  have r_cases : r.val=0 ∨ r.val=1 := by omega
  rcases n_cases with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases p_cases with hp | hp <;>
    rcases q_cases with hq | hq <;>
    rcases r_cases with hr | hr <;>
    simp only [hn,hp,hq,hr,Incoming] <;> decide +kernel

private theorem backward_checked_2 : ∀ (n : Fin 19) (p q r : Fin 2),
    (n.val+p.val)/10=1 →
    (next55 11 n.val p.val q.val+r.val)/10=1 →
    (next56 11 n.val p.val q.val r.val=2 ∨
      next56 11 n.val p.val q.val r.val=11) →
    next56 11 n.val p.val q.val r.val=2 ∧
    next55 11 n.val p.val q.val=11 ∧ r.val=0 ∧ 3=3 ∧
      Incoming 5 1 11 3 n.val p.val q.val := by
  intro n p q r
  have hn_bound := n.isLt
  have hp_bound := p.isLt
  have hq_bound := q.isLt
  have hr_bound := r.isLt
  have n_cases : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 ∨ n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8 ∨ n.val=9 ∨ n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14 ∨ n.val=15 ∨ n.val=16 ∨ n.val=17 ∨ n.val=18 := by omega
  have p_cases : p.val=0 ∨ p.val=1 := by omega
  have q_cases : q.val=0 ∨ q.val=1 := by omega
  have r_cases : r.val=0 ∨ r.val=1 := by omega
  rcases n_cases with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases p_cases with hp | hp <;>
    rcases q_cases with hq | hq <;>
    rcases r_cases with hr | hr <;>
    simp only [hn,hp,hq,hr,Incoming] <;> decide +kernel

private theorem backward_checked_3 : ∀ (n : Fin 19) (p q r : Fin 2),
    (n.val+p.val)/10=0 →
    (next55 16 n.val p.val q.val+r.val)/10=0 →
    (next56 16 n.val p.val q.val r.val=2 ∨
      next56 16 n.val p.val q.val r.val=11) →
    next56 16 n.val p.val q.val r.val=2 ∧
    next55 16 n.val p.val q.val=11 ∧ r.val=0 ∧ 8=3 ∧
      Incoming 8 0 16 8 n.val p.val q.val := by
  intro n p q r
  have hn_bound := n.isLt
  have hp_bound := p.isLt
  have hq_bound := q.isLt
  have hr_bound := r.isLt
  have n_cases : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 ∨ n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8 ∨ n.val=9 ∨ n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14 ∨ n.val=15 ∨ n.val=16 ∨ n.val=17 ∨ n.val=18 := by omega
  have p_cases : p.val=0 ∨ p.val=1 := by omega
  have q_cases : q.val=0 ∨ q.val=1 := by omega
  have r_cases : r.val=0 ∨ r.val=1 := by omega
  rcases n_cases with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases p_cases with hp | hp <;>
    rcases q_cases with hq | hq <;>
    rcases r_cases with hr | hr <;>
    simp only [hn,hp,hq,hr,Incoming] <;> decide +kernel

private theorem backward_checked_4 : ∀ (n : Fin 19) (p q r : Fin 2),
    (n.val+p.val)/10=0 →
    (next55 11 n.val p.val q.val+r.val)/10=1 →
    (next56 11 n.val p.val q.val r.val=2 ∨
      next56 11 n.val p.val q.val r.val=11) →
    next56 11 n.val p.val q.val r.val=2 ∧
    next55 11 n.val p.val q.val=11 ∧ r.val=0 ∧ 3=3 ∧
      Incoming 5 0 11 3 n.val p.val q.val := by
  intro n p q r
  have hn_bound := n.isLt
  have hp_bound := p.isLt
  have hq_bound := q.isLt
  have hr_bound := r.isLt
  have n_cases : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 ∨ n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8 ∨ n.val=9 ∨ n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14 ∨ n.val=15 ∨ n.val=16 ∨ n.val=17 ∨ n.val=18 := by omega
  have p_cases : p.val=0 ∨ p.val=1 := by omega
  have q_cases : q.val=0 ∨ q.val=1 := by omega
  have r_cases : r.val=0 ∨ r.val=1 := by omega
  rcases n_cases with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases p_cases with hp | hp <;>
    rcases q_cases with hq | hq <;>
    rcases r_cases with hr | hr <;>
    simp only [hn,hp,hq,hr,Incoming] <;> decide +kernel

private theorem backward_checked_5 : ∀ (n : Fin 19) (p q r : Fin 2),
    (n.val+p.val)/10=1 →
    (next55 16 n.val p.val q.val+r.val)/10=0 →
    (next56 16 n.val p.val q.val r.val=2 ∨
      next56 16 n.val p.val q.val r.val=11) →
    next56 16 n.val p.val q.val r.val=2 ∧
    next55 16 n.val p.val q.val=11 ∧ r.val=0 ∧ 8=3 ∧
      Incoming 7 1 16 8 n.val p.val q.val := by
  intro n p q r
  have hn_bound := n.isLt
  have hp_bound := p.isLt
  have hq_bound := q.isLt
  have hr_bound := r.isLt
  have n_cases : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 ∨ n.val=4 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8 ∨ n.val=9 ∨ n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14 ∨ n.val=15 ∨ n.val=16 ∨ n.val=17 ∨ n.val=18 := by omega
  have p_cases : p.val=0 ∨ p.val=1 := by omega
  have q_cases : q.val=0 ∨ q.val=1 := by omega
  have r_cases : r.val=0 ∨ r.val=1 := by omega
  rcases n_cases with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases p_cases with hp | hp <;>
    rcases q_cases with hq | hq <;>
    rcases r_cases with hr | hr <;>
    simp only [hn,hp,hq,hr,Incoming] <;> decide +kernel

theorem backward_selection (y a t z : Nat) (n : Fin 19) (p q r : Fin 2)
    (source : SourcePort y a t z)
    (gate53 : (n.val+p.val)/10=a)
    (gate55 : (next55 t n.val p.val q.val+r.val)/10=if z=3 then 1 else 0)
    (future : next56 t n.val p.val q.val r.val=2 ∨
      next56 t n.val p.val q.val r.val=11) :
    next56 t n.val p.val q.val r.val=2 ∧
    next55 t n.val p.val q.val=11 ∧ r.val=0 ∧ z=3 ∧
      Incoming y a t z n.val p.val q.val := by
  simp only [SourcePort,Families,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at source
  rcases source with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact backward_checked_0 n p q r gate53 gate55 future
  · exact backward_checked_1 n p q r gate53 gate55 future
  · exact backward_checked_2 n p q r gate53 gate55 future
  · exact backward_checked_3 n p q r gate53 gate55 future
  · exact backward_checked_4 n p q r gate53 gate55 future
  · exact backward_checked_5 n p q r gate53 gate55 future

theorem low55_literal :
    (norm [7,6,3,5,8,6,3,11] (leftLow 55 (cut 55))).2=1 := by rfl

#print axioms source_port
#print axioms coordinate53
#print axioms coordinate54
#print axioms coordinate55
#print axioms backward_selection
#print axioms low55_literal
end W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackward
