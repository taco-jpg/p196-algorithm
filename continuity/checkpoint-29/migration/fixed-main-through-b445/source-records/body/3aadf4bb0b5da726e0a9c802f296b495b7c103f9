import P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedAlgebra

namespace W20ScalarT240.Terminal69SixSeventhNinthAncestry
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev eighth67 (p t a : Nat) : Nat :=
  Terminal65EightSeventhRefined.eighth67 p t ((t+a)/10)
def ninth67 (t r d : Nat) : Nat :=
  (r+t/10)%10+(t+(r+d)/10)%10
def ninth68 (m b : Nat) : Nat := m%10+(m+b)%10
abbrev eighth69 := Terminal69SixSeventhColumnRefined.eighth69

def FirstPort (s t : Nat) : Prop :=
  (s=2 ∧ (t=1 ∨ t=10)) ∨ (s=7 ∧ (t=6 ∨ t=15))

theorem image66_eighth (p t a : Nat) :
    (step 66 [11,15,4,5,9,18,p,t] a).getD 7 0=eighth67 p t a :=
  Terminal65EightSeventhRefined.image66_eighth p t a

theorem first_certificate : ∀ (p : Fin 2) (t : Fin 19) (a : Fin 2),
    let s := eighth67 (1+9*p.val) t.val a.val
    (s=2 ∨ s=7) → FirstPort s t.val := by
  unfold FirstPort
  decide +kernel

theorem first_sources (p t a s : Nat)
    (hp : p=1 ∨ p=10) (ht : t≤18) (ha : a≤1)
    (hs : s=2 ∨ s=7) (image : s=eighth67 p t a) : FirstPort s t := by
  rcases hp with rfl | rfl
  · have cert := first_certificate 0 ⟨t,by omega⟩ ⟨a,by omega⟩
    change (eighth67 1 t a=2 ∨ eighth67 1 t a=7) →
      FirstPort (eighth67 1 t a) t at cert
    rw [←image] at cert
    exact cert hs
  · have cert := first_certificate 1 ⟨t,by omega⟩ ⟨a,by omega⟩
    change (eighth67 10 t a=2 ∨ eighth67 10 t a=7) →
      FirstPort (eighth67 10 t a) t at cert
    rw [←image] at cert
    exact cert hs

theorem first_values (s t : Nat) (port : FirstPort s t) :
    t=1 ∨ t=10 ∨ t=6 ∨ t=15 := by
  unfold FirstPort at port
  omega

theorem image66_ninth (p t r d : Nat)
    (hp : p=1 ∨ p=10) (ht : t=1 ∨ t=10 ∨ t=6 ∨ t=15) :
    (step 66 [11,15,4,5,9,18,p,t,r] d).getD 8 0=ninth67 t r d := by
  rcases hp with rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl <;> rfl

theorem image67_ninth (s m b : Nat) (hs : s=2 ∨ s=7) :
    (step 67 [11,8,10,9,15,8,10,s,m] b).getD 8 0=ninth68 m b := by
  rcases hs with rfl | rfl <;>
    change (m+0)%10+(m+b)%10=m%10+(m+b)%10 <;> rw [Nat.add_zero]

theorem low66_nine (p t r c : Nat)
    (hp : p=1 ∨ p=10) (ht : t=1 ∨ t=10 ∨ t=6 ∨ t=15)
    (hc : c≤1) :
    (norm [11,15,4,5,9,18,p,t,r] c).2=(r+t/10)/10 := by
  have cc : c=0 ∨ c=1 := by omega
  rcases hp with rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl <;>
    rcases cc with rfl | rfl <;> rfl

def NoTrap (t r d b : Nat) : Prop :=
  ¬((r+t/10)/10=0 ∧ d=1 ∧ b=1 ∧ (r+d)%10=0) ∧
  ¬((r+t/10)/10=1 ∧ d=0 ∧ b=0 ∧ (r+d)%10=9)

def NinthPort (s m b n v : Nat) : Prop :=
  (s=2 ∧ m=10 ∧ b=1 ∧ n=1 ∧ v=7) ∨
  (s=2 ∧ m=11 ∧ b=0 ∧ n=2 ∧ v=8) ∨
  (s=7 ∧ m=5 ∧ b=1 ∧ n=11 ∧ v=8) ∨
  (s=7 ∧ m=6 ∧ b=0 ∧ n=12 ∧ v=9)

def NinthGate (s t r d b c : Nat) : Prop :=
  let m := ninth67 t r d
  let n := ninth68 m b
  let v := eighth69 (if s=2 then 6 else 15) n c
  (m+b)/10=(if s=2 then 1 else 0) ∧ 7≤v ∧ v≤9 ∧ NoTrap t r d b

/-- Exactly 608 finite inputs; the existing traps are hypotheses here. -/
theorem ninth_certificate : ∀ (i j : Fin 2) (r : Fin 19) (d b c : Fin 2),
    NinthGate (2+5*i.val) (1+5*i.val+9*j.val) r.val d.val b.val c.val →
    NinthPort (2+5*i.val)
      (ninth67 (1+5*i.val+9*j.val) r.val d.val) b.val
      (ninth68 (ninth67 (1+5*i.val+9*j.val) r.val d.val) b.val)
      (eighth69 (if 2+5*i.val=2 then 6 else 15)
        (ninth68 (ninth67 (1+5*i.val+9*j.val) r.val d.val) b.val) c.val) := by
  unfold NinthGate NinthPort NoTrap
  decide +kernel

theorem ninth_ports (s t r m n v : Nat) (d b c : Fin 2)
    (hr : r≤18) (first : FirstPort s t)
    (image66 : m=ninth67 t r d.val)
    (image67 : n=ninth68 m b.val)
    (image68 : v=eighth69 (if s=2 then 6 else 15) n c.val)
    (gate67 : (m+b.val)/10=(if s=2 then 1 else 0))
    (range69 : 7≤v ∧ v≤9) (no_trap : NoTrap t r d.val b.val) :
    NinthPort s m b.val n v := by
  have gate : NinthGate s t r d.val b.val c.val := by
    unfold NinthGate
    rw [←image66,←image67,←image68]
    exact ⟨gate67,range69.1,range69.2,no_trap⟩
  have selected : NinthPort s (ninth67 t r d.val) b.val
      (ninth68 (ninth67 t r d.val) b.val)
      (eighth69 (if s=2 then 6 else 15)
        (ninth68 (ninth67 t r d.val) b.val) c.val) := by
    rcases first with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · rcases ht with rfl | rfl
      · exact ninth_certificate 0 0 ⟨r,by omega⟩ d b c gate
      · exact ninth_certificate 0 1 ⟨r,by omega⟩ d b c gate
    · rcases ht with rfl | rfl
      · exact ninth_certificate 1 0 ⟨r,by omega⟩ d b c gate
      · exact ninth_certificate 1 1 ⟨r,by omega⟩ d b c gate
  simpa only [←image66,←image67,←image68] using selected

theorem ninth_values (s m b n v : Nat) (port : NinthPort s m b n v) :
    m∈[5,6,10,11] ∧ n∈[1,2,11,12] := by
  unfold NinthPort at port
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem seven_source (s m b n v : Nat) (port : NinthPort s m b n v)
    (seven : v=7) : s=2 ∧ m=10 ∧ b=1 ∧ n=1 := by
  unfold NinthPort at port
  omega

theorem nine_source (s m b n v : Nat) (port : NinthPort s m b n v)
    (nine : v=9) : s=7 ∧ m=6 ∧ b=0 ∧ n=12 := by
  unfold NinthPort at port
  omega

#print axioms image66_eighth
#print axioms first_certificate
#print axioms first_sources
#print axioms first_values
#print axioms image66_ninth
#print axioms image67_ninth
#print axioms low66_nine
#print axioms ninth_certificate
#print axioms ninth_ports
#print axioms ninth_values
#print axioms seven_source
#print axioms nine_source
end W20ScalarT240.Terminal69SixSeventhNinthAncestry
