import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackwardAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenSeventeenClosed
open Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source_t_le_sixteen (y a t z : Nat) (h : SourcePort y a t z) : t≤16 := by
  simp only [SourcePort,Families,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem eighth54_ports (y a t z : Nat) (n : Fin 19) (p q r : Fin 2)
    (source : SourcePort y a t z)
    (gate53 : (n.val+p.val)/10=a)
    (gate55 : (next55 t n.val p.val q.val+r.val)/10=if z=3 then 1 else 0)
    (future : next56 t n.val p.val q.val r.val=17) :
    next54 n.val p.val=1 ∨ next54 n.val p.val=10 := by
  have checked : ∀ (i : Fin 6) (n : Fin 19) (p q r : Fin 2),
      let f := Families.getD i.val (0,0,0,0)
      (n.val+p.val)/10=f.2.1 →
      (next55 f.2.2.1 n.val p.val q.val+r.val)/10=(if f.2.2.2=3 then 1 else 0) →
      next56 f.2.2.1 n.val p.val q.val r.val=17 →
      next54 n.val p.val=1 ∨ next54 n.val p.val=10 := by
    decide +kernel
  simp only [SourcePort,Families,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at source
  rcases source with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact checked 0 n p q r gate53 gate55 future
  · exact checked 1 n p q r gate53 gate55 future
  · exact checked 2 n p q r gate53 gate55 future
  · exact checked 3 n p q r gate53 gate55 future
  · exact checked 4 n p q r gate53 gate55 future
  · exact checked 5 n p q r gate53 gate55 future

theorem selected_seventeen_fields (z l r : Nat)
    (h : Terminal56SixSixteenTwelveSixteenBackward.Selected z l r 17) :
    z=8 ∧ l=8 ∧ r=1 := by
  rcases h with first | second | third <;> omega

private theorem jvalues (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  have hj := j.isLt
  have values : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases values with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem coordinate54_ninth (j : Fin 3) (t m u b : Nat) :
    ((step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m,u]) b).take 9).getD 8 0=
      (u+(m+(t+1)/10)/10)%10+(m+(u+b)/10)%10 := by
  rcases jvalues j with rfl | rfl | rfl <;> rfl

theorem ninth55_le_eleven (t m u b : Nat)
    (ht : t≤16) (hm : m=1 ∨ m=10) (hu : u≤18) (hb : b≤1) :
    (u+(m+(t+1)/10)/10)%10+(m+(u+b)/10)%10≤11 := by
  have quotient : (u+b)/10=0 ∨ (u+b)/10=1 := by omega
  have remainder : (u+(m+(t+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hm with rfl | rfl <;>
    rcases quotient with hq | hq <;> rw [hq] <;> omega

theorem coordinate55_ninth (u a : Nat) :
    ((step 55 [7,6,3,5,8,6,8,8,u] a).take 9).getD 8 0=
      u%10+(u+a)%10 := by rfl

theorem coordinate56_eighth (s v b : Nat) (hs : s=7 ∨ s=16) :
    ((step 56 [14,12,6,10,16,12,s,17,v] b).take 8).getD 7 0=
      (v+1)%10+(17+(v+b)/10)%10 := by
  rcases hs with rfl | rfl <;> rfl

def out56 (u a : Nat) : Nat := u%10+(u+a)%10
def out57 (u a b : Nat) : Nat :=
  (out56 u a+1)%10+(17+(out56 u a+b)/10)%10

theorem eighth57_le_eleven (u : Fin 19) (a b : Fin 2)
    (upper : u.val≤11) (gate55 : (u.val+a.val)/10=1) :
    out57 u.val a.val b.val≤11 := by
  have checked : ∀ (u : Fin 19) (a b : Fin 2),
      u.val≤11 → (u.val+a.val)/10=1 → out57 u.val a.val b.val≤11 := by
    decide +kernel
  exact checked u a b upper gate55

def out58 (u a : Nat) : Nat := (u+1)%10+(u+a)%10
def out59 (u a b : Nat) : Nat :=
  (out58 u a+1)%10+(12+(out58 u a+b)/10)%10
def out60 (u a b c : Nat) : Nat :=
  out59 u a b%10+(out59 u a b+c)%10
def out61 (u a b c d : Nat) : Nat :=
  (out60 u a b c+1)%10+(10+(out60 u a b c+d)/10)%10

theorem coordinate57_eighth (u a : Nat) :
    ((step 57 [8,9,7,8,10,10,15,u] a).take 8).getD 7 0=out58 u a := by rfl

theorem coordinate58_eighth (u b : Nat) :
    ((step 58 [16,18,14,17,1,2,12,u] b).take 8).getD 7 0=
      (u+1)%10+(12+(u+b)/10)%10 := by rfl

theorem coordinate59_eighth (u c : Nat) :
    ((step 59 [15,16,14,13,9,3,5,u] c).take 8).getD 7 0=
      u%10+(u+c)%10 := by rfl

theorem coordinate60_seventh (u d : Nat) :
    ((step 60 [11,14,10,7,9,7,10,u] d).take 7).getD 6 0=
      (u+1)%10+(10+(u+d)/10)%10 := by rfl

theorem seventh61_forced (u : Fin 19) (a b c d e : Fin 2)
    (upper : u.val≤11)
    (gate57 : (u.val+a.val)/10=1)
    (gate59 : (out59 u.val a.val b.val+c.val)/10=0)
    (gate61 : (out61 u.val a.val b.val c.val d.val+e.val)/10=1) :
    out61 u.val a.val b.val c.val d.val=9 ∧ e.val=1 := by
  have checked : ∀ (u : Fin 19) (a b c d e : Fin 2),
      u.val≤11 →
      (u.val+a.val)/10=1 →
      (out59 u.val a.val b.val+c.val)/10=0 →
      (out61 u.val a.val b.val c.val d.val+e.val)/10=1 →
      out61 u.val a.val b.val c.val d.val=9 ∧ e.val=1 := by
    decide +kernel
  exact checked u a b c d e upper gate57 gate59 gate61

theorem row62_literal :
    (step 61 [7,6,8,16,16,8,9] 1).take 7=[15,12,17,13,13,18,9] := by rfl

def row63 (b : Fin 2) : List Nat :=
  (step 62 [15,12,17,13,13,18,9] b.val).take 7
def row64 (b c : Fin 2) : List Nat := (step 63 (row63 b) c.val).take 7
def row65 (b c d : Fin 2) : List Nat := (step 64 (row64 b c) d.val).take 6

theorem sixth65_forced (b c d : Fin 2)
    (gate63 : ((row63 b).getD 6 0+c.val)/10=1) :
    row65 b c d=[5,13,8,14,16,7] := by
  have checked : ∀ b c d : Fin 2,
      ((row63 b).getD 6 0+c.val)/10=1 →
      row65 b c d=[5,13,8,14,16,7] := by
    decide +kernel
  exact checked b c d gate63

#print axioms source_t_le_sixteen
#print axioms eighth54_ports
#print axioms selected_seventeen_fields
#print axioms coordinate54_ninth
#print axioms ninth55_le_eleven
#print axioms coordinate55_ninth
#print axioms coordinate56_eighth
#print axioms eighth57_le_eleven
#print axioms coordinate57_eighth
#print axioms coordinate58_eighth
#print axioms coordinate59_eighth
#print axioms coordinate60_seventh
#print axioms seventh61_forced
#print axioms row62_literal
#print axioms sixth65_forced
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenSeventeenClosed
