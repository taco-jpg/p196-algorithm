import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69OneSixSevenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 20000

def row70 (k : Nat) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 69 [12,10,1,k,w.val] a.val).take 5
def row71 (k : Nat) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 70 (row70 k w a) b.val).take 5
def row72 (k : Nat) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 k w a b) c.val).take 5
def row73 (k : Nat) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 k w a b c) d.val).take 4

def Allowed (q : List Nat) : Prop :=
  q.take 2=[11,12] ∧
  q.getD 2 0∈[11,12,13,15,16] ∧
  (q.getD 2 0=13 → q.getD 3 0≤5 ∨ 15≤q.getD 3 0) ∧
  (q.getD 2 0=15 → q.getD 3 0=13 ∨ q.getD 3 0=18) ∧
  (q.getD 2 0=16 → q.getD 3 0=18)

def Gate (k : Nat) (w : Fin 19) (a b c d : Fin 2) : Prop :=
  ((row71 k w a b).getD 3 0+
    ((row71 k w a b).getD 4 0+c.val)/10)/10=0 ∧
  Allowed (row73 k w a b c d)

def SixCover (w a b c d : Nat) (q70 q71 q72 q73 : List Nat) : Prop :=
  (w=9 ∧ a=0 ∧
    q70=[5,1,3,12,18] ∧ q71=[13,6,4,6,12] ∧
    q72=[7,13,8,13,4+c] ∧ q73=[11,12,12,8+c]) ∨
  (w=9 ∧ a=1 ∧ b=1 ∧ c=1 ∧
    q70=[5,1,3,13,9] ∧ q71=[13,6,4,7,4] ∧
    q72=[7,13,8,14,9] ∧ q73=[11,12,13,4+d]) ∨
  (w=10 ∧ a=0 ∧ c=1 ∧
    q70=[5,1,3,13,0] ∧ q71=[13,6,4,7,4] ∧
    q72=[7,13,8,14,9] ∧ q73=[11,12,13,4+d]) ∨
  (w=14 ∧ a=1 ∧ b=1 ∧ c=1 ∧
    q70=[5,1,3,13,9] ∧ q71=[13,6,4,7,4] ∧
    q72=[7,13,8,14,9] ∧ q73=[11,12,13,4+d])

private theorem six9 : ∀ a b c d : Fin 2,
    Gate 6 (9 : Fin 19) a b c d →
    SixCover 9 a.val b.val c.val d.val
      (row70 6 9 a) (row71 6 9 a b)
      (row72 6 9 a b c) (row73 6 9 a b c d) := by
  unfold Gate Allowed SixCover
  decide +kernel

private theorem six10 : ∀ a b c d : Fin 2,
    Gate 6 (10 : Fin 19) a b c d →
    SixCover 10 a.val b.val c.val d.val
      (row70 6 10 a) (row71 6 10 a b)
      (row72 6 10 a b c) (row73 6 10 a b c d) := by
  unfold Gate Allowed SixCover
  decide +kernel

private theorem six11 : ∀ a b c d : Fin 2,
    Gate 6 (11 : Fin 19) a b c d →
    SixCover 11 a.val b.val c.val d.val
      (row70 6 11 a) (row71 6 11 a b)
      (row72 6 11 a b c) (row73 6 11 a b c d) := by
  unfold Gate Allowed SixCover
  decide +kernel

private theorem six12 : ∀ a b c d : Fin 2,
    Gate 6 (12 : Fin 19) a b c d →
    SixCover 12 a.val b.val c.val d.val
      (row70 6 12 a) (row71 6 12 a b)
      (row72 6 12 a b c) (row73 6 12 a b c d) := by
  unfold Gate Allowed SixCover
  decide +kernel

private theorem six13 : ∀ a b c d : Fin 2,
    Gate 6 (13 : Fin 19) a b c d →
    SixCover 13 a.val b.val c.val d.val
      (row70 6 13 a) (row71 6 13 a b)
      (row72 6 13 a b c) (row73 6 13 a b c d) := by
  unfold Gate Allowed SixCover
  decide +kernel

private theorem six14 : ∀ a b c d : Fin 2,
    Gate 6 (14 : Fin 19) a b c d →
    SixCover 14 a.val b.val c.val d.val
      (row70 6 14 a) (row71 6 14 a b)
      (row72 6 14 a b c) (row73 6 14 a b c d) := by
  unfold Gate Allowed SixCover
  decide +kernel

private theorem six15 : ∀ a b c d : Fin 2,
    Gate 6 (15 : Fin 19) a b c d →
    SixCover 15 a.val b.val c.val d.val
      (row70 6 15 a) (row71 6 15 a b)
      (row72 6 15 a b c) (row73 6 15 a b c d) := by
  unfold Gate Allowed SixCover
  decide +kernel

theorem six_certificate (w : Fin 19) (a b c d : Fin 2)
    (lower : 9≤w.val) (upper : w.val≤15)
    (gate : Gate 6 w a b c d) :
    SixCover w.val a.val b.val c.val d.val
      (row70 6 w a) (row71 6 w a b)
      (row72 6 w a b c) (row73 6 w a b c d) := by
  have choices : w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨
      w.val=13 ∨ w.val=14 ∨ w.val=15 := by omega
  rcases choices with h | h | h | h | h | h | h
  · have equal : w=(9 : Fin 19) := Fin.ext h
    subst w
    exact six9 a b c d gate
  · have equal : w=(10 : Fin 19) := Fin.ext h
    subst w
    exact six10 a b c d gate
  · have equal : w=(11 : Fin 19) := Fin.ext h
    subst w
    exact six11 a b c d gate
  · have equal : w=(12 : Fin 19) := Fin.ext h
    subst w
    exact six12 a b c d gate
  · have equal : w=(13 : Fin 19) := Fin.ext h
    subst w
    exact six13 a b c d gate
  · have equal : w=(14 : Fin 19) := Fin.ext h
    subst w
    exact six14 a b c d gate
  · have equal : w=(15 : Fin 19) := Fin.ext h
    subst w
    exact six15 a b c d gate

private theorem seven6 : ∀ a b c d : Fin 2,
    Gate 7 (6 : Fin 19) a b c d → False := by
  unfold Gate Allowed
  decide +kernel

private theorem seven7 : ∀ a b c d : Fin 2,
    Gate 7 (7 : Fin 19) a b c d → False := by
  unfold Gate Allowed
  decide +kernel

private theorem seven8 : ∀ a b c d : Fin 2,
    Gate 7 (8 : Fin 19) a b c d → False := by
  unfold Gate Allowed
  decide +kernel

private theorem seven9 : ∀ a b c d : Fin 2,
    Gate 7 (9 : Fin 19) a b c d → False := by
  unfold Gate Allowed
  decide +kernel

private theorem seven10 : ∀ a b c d : Fin 2,
    Gate 7 (10 : Fin 19) a b c d → False := by
  unfold Gate Allowed
  decide +kernel

private theorem seven11 : ∀ a b c d : Fin 2,
    Gate 7 (11 : Fin 19) a b c d → False := by
  unfold Gate Allowed
  decide +kernel

private theorem seven12 : ∀ a b c d : Fin 2,
    Gate 7 (12 : Fin 19) a b c d → False := by
  unfold Gate Allowed
  decide +kernel

theorem seven_excluded (w : Fin 19) (a b c d : Fin 2)
    (lower : 6≤w.val) (upper : w.val≤12)
    (gate : Gate 7 w a b c d) : False := by
  have choices : w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨
      w.val=10 ∨ w.val=11 ∨ w.val=12 := by omega
  rcases choices with h | h | h | h | h | h | h
  · have equal : w=(6 : Fin 19) := Fin.ext h
    subst w
    exact seven6 a b c d gate
  · have equal : w=(7 : Fin 19) := Fin.ext h
    subst w
    exact seven7 a b c d gate
  · have equal : w=(8 : Fin 19) := Fin.ext h
    subst w
    exact seven8 a b c d gate
  · have equal : w=(9 : Fin 19) := Fin.ext h
    subst w
    exact seven9 a b c d gate
  · have equal : w=(10 : Fin 19) := Fin.ext h
    subst w
    exact seven10 a b c d gate
  · have equal : w=(11 : Fin 19) := Fin.ext h
    subst w
    exact seven11 a b c d gate
  · have equal : w=(12 : Fin 19) := Fin.ext h
    subst w
    exact seven12 a b c d gate

theorem six_ports (w a b c d : Nat) (q70 q71 q72 q73 : List Nat)
    (h : SixCover w a b c d q70 q71 q72 q73) :
    (w=9 ∧ a=0) ∨
    (w=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (w=10 ∧ a=0 ∧ c=1) ∨
    (w=14 ∧ a=1 ∧ b=1 ∧ c=1) := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩))

#print axioms six_certificate
#print axioms seven_excluded
#print axioms six_ports
end W20ScalarT240.Terminal69OneSixSevenFifth
