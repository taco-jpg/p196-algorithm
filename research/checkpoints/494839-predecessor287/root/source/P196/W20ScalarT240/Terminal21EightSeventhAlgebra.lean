import P196.W20ScalarT240.Terminal21EightTenTailAlgebra

namespace W20ScalarT240.Terminal21EightSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seven22 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,10,8,x.val] a.val).take 7
def seven23 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (seven22 x a) b.val).take 7
def seven24 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (seven23 x a b) c.val).take 7
def six25 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (seven24 x a b c) d.val).take 6

def Seed (x a : Nat) : Prop :=
  (x=10 ∧ a=0) ∨ ((x=9 ∨ x=14) ∧ a=1)

def SeedGate (x : Fin 19) (a b c : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((seven23 x a b).getD 6 0+c.val)/10=0 →
  Seed x.val a.val

def BeforeTrap (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val=10 ∧ a.val=0 ∧ c.val=0 ∧ d.val=1 ∧
    seven22 x a=[18,11,6,18,0,18,0] ∧
    seven23 x a b=[16,11,8,15,9,9,9] ∧
    seven24 x a b c=[14,3,18,10,9,9,9] ∧
    six25 x a b c d=[8,12,10,1,0,0]) ∨
  ((x.val=9 ∨ x.val=14) ∧ a.val=1 ∧ b.val=1 ∧ c.val=0 ∧ d.val=1 ∧
    seven22 x a=[18,11,6,18,0,18,9] ∧
    seven23 x a b=[16,11,8,15,9,9,9] ∧
    seven24 x a b c=[14,3,18,10,9,9,9] ∧
    six25 x a b c d=[8,12,10,1,0,0]) ∨
  ((x.val=9 ∨ x.val=14) ∧ a.val=1 ∧ b.val=0 ∧
    seven22 x a=[18,11,6,18,0,18,9] ∧
    seven23 x a b=[16,11,8,15,9,9,8] ∧
    seven24 x a b c=[14,3,18,10,9,9,17+c.val] ∧
    six25 x a b c d=[8,12,10,1,0,8+c.val])

def TailGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((seven23 x a b).getD 6 0+c.val)/10=0 →
  ((seven24 x a b c).getD 6 0+d.val)/10=1 →
  BeforeTrap x a b c d

private theorem seed_0 :
    ∀ a b c : Fin 2, SeedGate (0 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_1 :
    ∀ a b c : Fin 2, SeedGate (1 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_2 :
    ∀ a b c : Fin 2, SeedGate (2 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_3 :
    ∀ a b c : Fin 2, SeedGate (3 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_4 :
    ∀ a b c : Fin 2, SeedGate (4 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_5 :
    ∀ a b c : Fin 2, SeedGate (5 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_6 :
    ∀ a b c : Fin 2, SeedGate (6 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_7 :
    ∀ a b c : Fin 2, SeedGate (7 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_8 :
    ∀ a b c : Fin 2, SeedGate (8 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_9 :
    ∀ a b c : Fin 2, SeedGate (9 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_10 :
    ∀ a b c : Fin 2, SeedGate (10 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_11 :
    ∀ a b c : Fin 2, SeedGate (11 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_12 :
    ∀ a b c : Fin 2, SeedGate (12 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_13 :
    ∀ a b c : Fin 2, SeedGate (13 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_14 :
    ∀ a b c : Fin 2, SeedGate (14 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_15 :
    ∀ a b c : Fin 2, SeedGate (15 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_16 :
    ∀ a b c : Fin 2, SeedGate (16 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_17 :
    ∀ a b c : Fin 2, SeedGate (17 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_18 :
    ∀ a b c : Fin 2, SeedGate (18 : Fin 19) a b c := by
  unfold SeedGate Seed
  decide +kernel

private theorem seed_certificate (x : Fin 19) (a b c : Fin 2) :
    SeedGate x a b c := by
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound := x.isLt
    omega
  rcases values with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  · have xx : x=(0 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_0 a b c
  · have xx : x=(1 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_1 a b c
  · have xx : x=(2 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_2 a b c
  · have xx : x=(3 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_3 a b c
  · have xx : x=(4 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_4 a b c
  · have xx : x=(5 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_5 a b c
  · have xx : x=(6 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_6 a b c
  · have xx : x=(7 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_7 a b c
  · have xx : x=(8 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_8 a b c
  · have xx : x=(9 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_9 a b c
  · have xx : x=(10 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_10 a b c
  · have xx : x=(11 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_11 a b c
  · have xx : x=(12 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_12 a b c
  · have xx : x=(13 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_13 a b c
  · have xx : x=(14 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_14 a b c
  · have xx : x=(15 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_15 a b c
  · have xx : x=(16 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_16 a b c
  · have xx : x=(17 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_17 a b c
  · have xx : x=(18 : Fin 19) := Fin.ext v
    rw [xx]
    exact seed_18 a b c

private theorem ten_tail :
    ∀ b c d : Fin 2, TailGate (10 : Fin 19) (0 : Fin 2) b c d := by
  unfold TailGate BeforeTrap
  decide +kernel

private theorem nine_tail :
    ∀ b c d : Fin 2, TailGate (9 : Fin 19) (1 : Fin 2) b c d := by
  unfold TailGate BeforeTrap
  decide +kernel

private theorem fourteen_tail :
    ∀ b c d : Fin 2, TailGate (14 : Fin 19) (1 : Fin 2) b c d := by
  unfold TailGate BeforeTrap
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (gate21 : (x.val+a.val)/10=1)
    (gate23 : ((seven23 x a b).getD 6 0+c.val)/10=0)
    (gate24 : ((seven24 x a b c).getD 6 0+d.val)/10=1) :
    BeforeTrap x a b c d := by
  have seed := seed_certificate x a b c gate21 gate23
  rcases seed with ⟨xx,aa⟩ | ⟨xx,aa⟩
  · have xe : x=(10 : Fin 19) := Fin.ext xx
    have ae : a=(0 : Fin 2) := Fin.ext aa
    subst x
    subst a
    exact ten_tail b c d gate21 gate23 gate24
  · have ae : a=(1 : Fin 2) := Fin.ext aa
    subst a
    rcases xx with xx | xx
    · have xe : x=(9 : Fin 19) := Fin.ext xx
      subst x
      exact nine_tail b c d gate21 gate23 gate24
    · have xe : x=(14 : Fin 19) := Fin.ext xx
      subst x
      exact fourteen_tail b c d gate21 gate23 gate24

def Selected (x a b c d y : Nat) : Prop :=
  (x=10 ∧ a=0 ∧ c=0 ∧ d=1 ∧ y=0) ∨
  ((x=9 ∨ x=14) ∧ a=1 ∧ b=1 ∧ c=0 ∧ d=1 ∧ y=0) ∨
  ((x=9 ∨ x=14) ∧ a=1 ∧ b=0 ∧ c=1 ∧ y=9)

theorem selected_values (x a b c d y : Nat) (h : Selected x a b c d y) :
    (x=9 ∨ x=10 ∨ x=14) ∧ (y=0 ∨ y=9) := by
  rcases h with ⟨hx,ha,hc,hd,hy⟩ |
    ⟨hx,ha,hb,hc,hd,hy⟩ | ⟨hx,ha,hb,hc,hy⟩ <;> omega

theorem nine_ports (x a b c d y : Nat) (h : Selected x a b c d y)
    (hy : y=9) : (x=9 ∨ x=14) ∧ a=1 ∧ b=0 ∧ c=1 := by
  rcases h with ⟨hx,ha,hc,hd,hzero⟩ |
    ⟨hx,ha,hb,hc,hd,hzero⟩ | ⟨hx,ha,hb,hc,_hy⟩
  · omega
  · omega
  · exact ⟨hx,ha,hb,hc⟩

#print axioms certificate
#print axioms selected_values
#print axioms nine_ports
end W20ScalarT240.Terminal21EightSeventh
