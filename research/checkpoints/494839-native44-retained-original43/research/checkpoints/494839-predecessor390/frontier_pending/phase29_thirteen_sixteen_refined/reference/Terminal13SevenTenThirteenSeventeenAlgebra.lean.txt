import P196.W20ScalarT240.Terminal13SevenTenThirteenNextAlgebra
import P196.W20ScalarT240.Terminal25OtherFourthAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenSeventeen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source_ports (x a b c t : Nat)
    (p : Terminal13SevenTenThirteenNext.SourceCases x a b c t)
    (xx : x=9) (tt : t=17) : a=1 ∧ b=0 ∧ c=1 := by
  rcases p with p | p | p <;> omega

theorem source_rows :
    Terminal13SevenTenThirteenNext.row14 9 1=[17,12,12,16,15,0,18,9] ∧
    Terminal13SevenTenThirteenNext.row15 9 1 0=[8,11,6,10,13,6,9,8] ∧
    Terminal13SevenTenThirteenNext.row16 9 1 0 1=[17,2,14,1,7,13,18,17] := by
  exact ⟨rfl,rfl,rfl⟩

theorem value21 (g h : Nat) (gb : g≤1) (hb : h≤1) :
    Terminal13SevenTenThirteenNext.value21 0 1 g h=6+g := by
  have gs : g=0 ∨ g=1 := by omega
  have hs : h=0 ∨ h=1 := by omega
  rcases gs with rfl | rfl <;> rcases hs with rfl | rfl <;> rfl

def row14 (y a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,9,y] a).take 9
def row15 (y a b : Nat) : List Nat := (step 14 (row14 y a) b).take 9
def row16 (y a b c : Nat) : List Nat := (step 15 (row15 y a b) c).take 9
def row17 (y a b c d : Nat) : List Nat := (step 16 (row16 y a b c) d).take 8

private theorem early_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=1 →
    ((row14 9 a.val).getD 8 0+b.val)/10=0 →
    ((row15 9 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 9 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤9 ∧ 9≤14 ∧
      9≤(row17 9 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 9 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_10 : ∀ a b c d e : Fin 2,
    (10+a.val)/10=1 →
    ((row14 10 a.val).getD 8 0+b.val)/10=0 →
    ((row15 10 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 10 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤10 ∧ 10≤14 ∧
      9≤(row17 10 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 10 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_11 : ∀ a b c d e : Fin 2,
    (11+a.val)/10=1 →
    ((row14 11 a.val).getD 8 0+b.val)/10=0 →
    ((row15 11 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 11 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤11 ∧ 11≤14 ∧
      9≤(row17 11 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 11 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_12 : ∀ a b c d e : Fin 2,
    (12+a.val)/10=1 →
    ((row14 12 a.val).getD 8 0+b.val)/10=0 →
    ((row15 12 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 12 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤12 ∧ 12≤14 ∧
      9≤(row17 12 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 12 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_13 : ∀ a b c d e : Fin 2,
    (13+a.val)/10=1 →
    ((row14 13 a.val).getD 8 0+b.val)/10=0 →
    ((row15 13 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 13 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤13 ∧ 13≤14 ∧
      9≤(row17 13 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 13 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_14 : ∀ a b c d e : Fin 2,
    (14+a.val)/10=1 →
    ((row14 14 a.val).getD 8 0+b.val)/10=0 →
    ((row15 14 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 14 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤14 ∧ 14≤14 ∧
      9≤(row17 14 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 14 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_15 : ∀ a b c d e : Fin 2,
    (15+a.val)/10=1 →
    ((row14 15 a.val).getD 8 0+b.val)/10=0 →
    ((row15 15 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 15 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤15 ∧ 15≤14 ∧
      9≤(row17 15 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 15 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_16 : ∀ a b c d e : Fin 2,
    (16+a.val)/10=1 →
    ((row14 16 a.val).getD 8 0+b.val)/10=0 →
    ((row15 16 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 16 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤16 ∧ 16≤14 ∧
      9≤(row17 16 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 16 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

private theorem early_17 : ∀ a b c d e : Fin 2,
    (17+a.val)/10=1 →
    ((row14 17 a.val).getD 8 0+b.val)/10=0 →
    ((row15 17 a.val b.val).getD 8 0+c.val)/10=1 →
    ((row17 17 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    10≤17 ∧ 17≤14 ∧
      9≤(row17 17 a.val b.val c.val d.val).getD 7 0 ∧
      (row17 17 a.val b.val c.val d.val).getD 7 0≤16 := by
  decide +kernel

theorem early_certificate (y : Fin 19) (a b c d e : Fin 2)
    (lower : 9≤y.val) (upper : y.val≤17)
    (gate13 : (y.val+a.val)/10=1)
    (gate14 : ((row14 y.val a.val).getD 8 0+b.val)/10=0)
    (gate15 : ((row15 y.val a.val b.val).getD 8 0+c.val)/10=1)
    (gate17 : ((row17 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1) :
    10≤y.val ∧ y.val≤14 ∧
      9≤(row17 y.val a.val b.val c.val d.val).getD 7 0 ∧
      (row17 y.val a.val b.val c.val d.val).getD 7 0≤16 := by
  have ys : y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 := by omega
  rcases ys with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · simpa only [hy] using early_9 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_10 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_11 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_12 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_13 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_14 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_15 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_16 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)
  · simpa only [hy] using early_17 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using gate17)

def source21 (g : Nat) : List Nat := [9,5,13,7,8,6+g]
def middle22 (g i : Nat) : List Nat := (step 21 (source21 g) i).take 6
def middle23 (g i j : Nat) : List Nat := (step 22 (middle22 g i) j).take 6
def middle24 (g i j c : Nat) : List Nat := (step 23 (middle23 g i j) c).take 6
def middle25 (g i j c d : Nat) : List Nat := (step 24 (middle24 g i j c) d).take 5
def fifth25 (g i c : Nat) : Nat := 9+4*g+2*i+c

def MiddleRows (g i j c d : Nat) : Prop :=
  middle22 g i=[18,11,6,15,16,12+2*g+i] ∧
  middle23 g i j=[16,11,8,12,13,10+2*g+i] ∧
  middle24 g i j c=[14,3,18,5,8,1+4*g+2*i+c] ∧
  middle25 g i j c d=[8,12,14,13,fifth25 g i c]

theorem middle_certificate : ∀ g i j c d : Fin 2,
    MiddleRows g.val i.val j.val c.val d.val := by
  unfold MiddleRows
  decide +kernel

def return26 (s a : Nat) : List Nat :=
  (step 25 [8,12,14,13,s] a).take 5
def return27 (s a b : Nat) : List Nat := (step 26 (return26 s a) b).take 5

theorem other_fourth_ports (p c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (prior : Terminal25OtherFourth.Profile 14 13 p c d h q26 q27 q28 q29) :
    p+c=1 ∧ h=1 := by
  rcases prior with low | high
  · rcases low.2.2 with p0 | p0 | p0 | p0 | p0 | p0 <;> omega
  · omega

def ReturnCases (g i c p a z : Nat) : Prop :=
  (g=0 ∧ i=0 ∧ c=0 ∧ p=0 ∧ a=0) ∨
  (g=0 ∧ i=0 ∧ c=0 ∧ p=1 ∧ a=1) ∨
  (g=0 ∧ i=0 ∧ c=1 ∧ p=1 ∧ a=0 ∧ z=0) ∨
  (g=1 ∧ i=0 ∧ c=1 ∧ p=1 ∧ a=1 ∧ z=0)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (g i c p a z : Nat) :
    Decidable (ReturnCases g i c p a z) := by
  unfold ReturnCases
  infer_instance

private theorem return_0_0_0 : ∀ p a b z : Fin 2,
    (fifth25 0 0 0+a.val)/10=p.val →
    p.val+((return27 (fifth25 0 0 0) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 0 0 0 p.val a.val z.val := by
  decide +kernel

private theorem return_0_0_1 : ∀ p a b z : Fin 2,
    (fifth25 0 0 1+a.val)/10=p.val →
    p.val+((return27 (fifth25 0 0 1) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 0 0 1 p.val a.val z.val := by
  decide +kernel

private theorem return_0_1_0 : ∀ p a b z : Fin 2,
    (fifth25 0 1 0+a.val)/10=p.val →
    p.val+((return27 (fifth25 0 1 0) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 0 1 0 p.val a.val z.val := by
  decide +kernel

private theorem return_0_1_1 : ∀ p a b z : Fin 2,
    (fifth25 0 1 1+a.val)/10=p.val →
    p.val+((return27 (fifth25 0 1 1) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 0 1 1 p.val a.val z.val := by
  decide +kernel

private theorem return_1_0_0 : ∀ p a b z : Fin 2,
    (fifth25 1 0 0+a.val)/10=p.val →
    p.val+((return27 (fifth25 1 0 0) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 1 0 0 p.val a.val z.val := by
  decide +kernel

private theorem return_1_0_1 : ∀ p a b z : Fin 2,
    (fifth25 1 0 1+a.val)/10=p.val →
    p.val+((return27 (fifth25 1 0 1) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 1 0 1 p.val a.val z.val := by
  decide +kernel

private theorem return_1_1_0 : ∀ p a b z : Fin 2,
    (fifth25 1 1 0+a.val)/10=p.val →
    p.val+((return27 (fifth25 1 1 0) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 1 1 0 p.val a.val z.val := by
  decide +kernel

private theorem return_1_1_1 : ∀ p a b z : Fin 2,
    (fifth25 1 1 1+a.val)/10=p.val →
    p.val+((return27 (fifth25 1 1 1) a.val b.val).getD 4 0+z.val)/10=1 →
    ReturnCases 1 1 1 p.val a.val z.val := by
  decide +kernel

theorem return_certificate (g i c p a b z : Fin 2)
    (gate25 : (fifth25 g.val i.val c.val+a.val)/10=p.val)
    (gate27 : p.val+((return27 (fifth25 g.val i.val c.val) a.val b.val).getD 4 0+z.val)/10=1) :
    ReturnCases g.val i.val c.val p.val a.val z.val := by
  have gs : g.val=0 ∨ g.val=1 := by omega
  have ics : i.val=0 ∨ i.val=1 := by omega
  have cs : c.val=0 ∨ c.val=1 := by omega
  rcases gs with hg | hg <;> rcases ics with hi | hi <;> rcases cs with hc | hc
  · simpa only [hg,hi,hc] using return_0_0_0 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)
  · simpa only [hg,hi,hc] using return_0_0_1 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)
  · simpa only [hg,hi,hc] using return_0_1_0 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)
  · simpa only [hg,hi,hc] using return_0_1_1 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)
  · simpa only [hg,hi,hc] using return_1_0_0 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)
  · simpa only [hg,hi,hc] using return_1_0_1 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)
  · simpa only [hg,hi,hc] using return_1_1_0 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)
  · simpa only [hg,hi,hc] using return_1_1_1 p a b z
      (by simpa only [hg,hi,hc] using gate25)
      (by simpa only [hg,hi,hc] using gate27)

theorem return_values (g i c p a z : Nat) (selected : ReturnCases g i c p a z) :
    i=0 ∧ (fifth25 g i c=9 ∨ fifth25 g i c=10 ∨ fifth25 g i c=14) := by
  unfold fifth25
  rcases selected with selected | selected | selected | selected <;> omega

#print axioms source_ports
#print axioms source_rows
#print axioms value21
#print axioms early_certificate
#print axioms middle_certificate
#print axioms other_fourth_ports
#print axioms return_certificate
#print axioms return_values
end W20ScalarT240.Terminal13SevenTenThirteenSeventeen
