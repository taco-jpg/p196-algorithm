import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSeventeenLateNext
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def u66 (s a : Nat) : Nat := (s+1)%10+(s+a)%10
def v67 (s a b : Nat) : Nat := (u66 s a+1)%10+8+(u66 s a+b)/10
def w68 (s a b c : Nat) : Nat := (v67 s a b+1)%10+(v67 s a b+c)%10
def x69 (s a b c : Nat) : Nat := (w68 s a b c+1)%10

def SixthPort (s a b c d x : Nat) : Prop :=
  (s=9 ∧ a=1 ∧ c=0 ∧ d=1 ∧ x=0) ∨
  (s=14 ∧ a=0 ∧ b=0 ∧ c=1 ∧ x=9) ∨
  (s=14 ∧ a=0 ∧ b=1 ∧ c=0 ∧ d=1 ∧ x=0)

theorem coordinate65 (s a : Nat) :
    ((step 65 [5,13,8,14,18,s] a).take 6).getD 5 0=u66 s a := by
  rfl

theorem coordinate66 (u b : Nat) (hu : u≤18) (hb : b≤1) :
    ((step 66 [11,6,18,9,18,u] b).take 6).getD 5 0=
      (u+1)%10+8+(u+b)/10 := by
  change (u+1)%10+(18+(u+b)/10)%10=(u+1)%10+8+(u+b)/10
  have hq : (u+b)/10≤1 := by omega
  omega

theorem coordinate67 (v c : Nat) :
    ((step 67 [11,8,15,9,9,v] c).take 6).getD 5 0=
      (v+1)%10+(v+c)%10 := by
  rfl

theorem coordinate68 (w d : Nat) (hd : (w+d)/10=1) :
    ((step 68 [3,18,10,9,9,w] d).take 5).getD 4 0=(w+1)%10 := by
  change (w+1)%10+(9+(w+d)/10)%10=(w+1)%10
  rw [hd]
  rfl

theorem u66_bound (s a : Nat) : u66 s a≤18 := by
  unfold u66
  omega

/-- New sixth-column inversion. The actual66 cut6 and actual67 cut6
are separate; the same-row shifted66 obstruction supplies the last premise. -/
theorem sixth_certificate (s : Fin 19) (a b c d : Fin 2)
    (first : (s.val+a.val)/10=1)
    (third : (v67 s a b+c.val)/10=0)
    (fourth : (w68 s a b c+d.val)/10=1)
    (noDual : u66 s a=9 → b.val=0 → c.val≠0) :
    SixthPort s a b c d (x69 s a b c) := by
  have hs := s.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have huBound := u66_bound s a
  have hvBound : v67 s a b+c.val≤9 := by omega
  have huCases : u66 s a=0 ∨ u66 s a=9 := by
    unfold v67 at hvBound
    by_cases small : u66 s a≤8
    · left
      omega
    · right
      omega
  rcases huCases with hu | hu
  · have source : s.val=9 ∧ a.val=1 := by
      have normalized := hu
      unfold u66 at normalized
      omega
    have hv : v67 s a b=9 := by
      unfold v67
      rw [hu]
      omega
    have hc0 : c.val=0 := by rw [hv] at third; omega
    have hw : w68 s a b c=9 := by
      unfold w68
      rw [hv,hc0]
    have hd1 : d.val=1 := by rw [hw] at fourth; omega
    have hx : x69 s a b c=0 := by
      unfold x69
      rw [hw]
    exact Or.inl ⟨source.1,source.2,hc0,hd1,hx⟩
  · have source : s.val=14 ∧ a.val=0 := by
      have normalized := hu
      unfold u66 at normalized
      omega
    have bits : b.val=0 ∨ b.val=1 := by omega
    rcases bits with hb0 | hb1
    · have hc1 : c.val=1 := by
        have hn := noDual hu hb0
        omega
      have hv : v67 s a b=8 := by
        unfold v67
        rw [hu,hb0]
      have hw : w68 s a b c=18 := by
        unfold w68
        rw [hv,hc1]
      have hx : x69 s a b c=9 := by
        unfold x69
        rw [hw]
      exact Or.inr (Or.inl ⟨source.1,source.2,hb0,hc1,hx⟩)
    · have hv : v67 s a b=9 := by
        unfold v67
        rw [hu,hb1]
      have hc0 : c.val=0 := by rw [hv] at third; omega
      have hw : w68 s a b c=9 := by
        unfold w68
        rw [hv,hc0]
      have hd1 : d.val=1 := by rw [hw] at fourth; omega
      have hx : x69 s a b c=0 := by
        unfold x69
        rw [hw]
      exact Or.inr (Or.inr ⟨source.1,source.2,hb1,hc0,hd1,hx⟩)

theorem sixth_values (s a b c d x : Nat) (h : SixthPort s a b c d x) :
    s∈[9,14] ∧ (x=0 ∨ x=9) := by
  rcases h with ⟨rfl,_,_,_,rfl⟩ | ⟨rfl,_,_,_,rfl⟩ |
    ⟨rfl,_,_,_,_,rfl⟩ <;> simp

theorem low66_one (l : Fin 2) :
    (norm [11,6,18,9,18,9] l.val).2=1 := by
  have hl := l.isLt
  change (9+(18+(9+(18+(6+(11+l.val)/10)/10)/10)/10)/10)/10=1
  omega

def row70 (x : Nat) (e : Fin 2) : List Nat :=
  (step 69 [12,10,1,0,x] e.val).take 5
def row71 (x : Nat) (e f : Fin 2) : List Nat :=
  (step 70 (row70 x e) f.val).take 5
def row72 (x : Nat) (e f g : Fin 2) : List Nat :=
  (step 71 (row71 x e f) g.val).take 5
def row73 (x : Nat) (e f g h : Fin 2) : List Nat :=
  (step 72 (row72 x e f g) h.val).take 4

/-- Thirty-two NEW five-column literal chains. The accepted four-column
69 classifier is not rerun; the two source fifth values come from sixth_certificate. -/
private theorem fifth_checked : ∀ i : Fin 2, ∀ e f g h : Fin 2,
    (row73 (if i.val=0 then 0 else 9) e f g h).getD 2 0∈[14,15,17] := by
  decide +kernel

theorem fifth_certificate (x : Nat) (e f g h : Fin 2) (hx : x=0 ∨ x=9) :
    (row73 x e f g h).getD 2 0∈[14,15,17] := by
  rcases hx with rfl | rfl
  · exact fifth_checked 0 e f g h
  · exact fifth_checked 1 e f g h

#print axioms sixth_certificate
#print axioms fifth_certificate
end W20ScalarT240.Terminal56SixSixteenSeventeenLateNext
