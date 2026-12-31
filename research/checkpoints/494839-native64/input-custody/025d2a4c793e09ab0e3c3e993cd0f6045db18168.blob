import P196.W20ScalarT240.Terminal69FiveSixSeventhRemainingAlgebra
import P196.W20ScalarT240.Terminal69EightSeventhHighCutAlgebra

namespace W20ScalarT240.Terminal69FiveSeventhColumnRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev eighth68 := Terminal69EightSeventhHighCut.eighth68
abbrev seventh69 := Terminal69EightSeventhHighCut.seventh69
abbrev eighth69 := Terminal69EightSeventhHighCut.eighth69
abbrev eighth70 := Terminal69EightSeventhHighCut.eighth70
def eighth71 (u b : Nat) : Nat := (u+1)%10+(12+(u+b)/10)%10
def eighth72 (v c : Nat) : Nat := v%10+(v+c)%10
def seventh73 (w d : Nat) : Nat := w%10+6+(w+d)/10
def seventh74 (t e : Nat) : Nat := (t+1)%10+(t+e)%10
def seventh75 (u p f : Nat) : Nat := (p+u/10)%10+(u+(p+f)/10)%10

theorem source_fibres (s e a b k : Nat)
    (hs : s≤18) (he : e≤18) (ha : a≤1) (hb : b≤1)
    (gate67 : (s+a)/10=0)
    (image67 : e=eighth68 s a) (image68 : 5=seventh69 e b)
    (link68 : k=(e+b)/10) :
    (s=2 ∧ a=0 ∧ e=5 ∧ k=0) ∨
    (s=6 ∧ a=1 ∧ e=14 ∧ k=1) := by
  have evalues : e=5 ∨ e=14 := by
    change 5=e%10+(e+b)/10 at image68
    by_cases small : e<10
    · rw [Nat.mod_eq_of_lt small] at image68
      have eb : e≤5 := by omega
      have sum_small : e+b<10 := by omega
      have quotient : (e+b)/10=0 := Nat.div_eq_of_lt sum_small
      rw [quotient] at image68
      exact Or.inl (by omega)
    · have quotient : (e+b)/10=1 := by omega
      have residue : e%10=e-10 := by omega
      rw [quotient,residue] at image68
      exact Or.inr (by omega)
  have sum_small : s+a<10 := by omega
  have sb : s≤9 := by omega
  have not9 : s≠9 := by
    intro nine
    have a0 : a=0 := by omega
    rw [nine,a0] at image67
    change e=9 at image67
    omega
  have next_small : s+1<10 := by omega
  change e=(s+1)%10+(s+a)%10 at image67
  rw [Nat.mod_eq_of_lt next_small,Nat.mod_eq_of_lt sum_small] at image67
  rcases evalues with five | fourteen
  · exact Or.inl ⟨by omega,by omega,five,by omega⟩
  · exact Or.inr ⟨by omega,by omega,fourteen,by omega⟩

theorem scalar67_disjoint (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s=2 ∨ s=6) :
    s≠scalar (base+67) := by
  rcases hb with rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> decide

theorem upper69 (e n b : Nat)
    (he : e=5 ∨ e=14) (hn : n≤18) (hb : b≤1) :
    eighth69 e n b≤15 := by
  change (n+e/10)%10+(e+(n+b)/10)%10≤15
  have quotient : (n+b)/10=0 ∨ (n+b)/10=1 := by omega
  rcases he with rfl | rfl <;> rcases quotient with h | h <;>
    rw [h] <;> omega

theorem image69_eighth (r a : Nat) :
    (step 69 [12,10,1,2,11,9,5,r] a).getD 7 0=eighth70 r a := by
  change (r+0)%10+(r+a)%10=r%10+(r+a)%10
  rw [Nat.add_zero]

theorem image70_eighth (u b : Nat) :
    (step 70 [5,1,3,5,2,9,12,u] b).getD 7 0=eighth71 u b := by rfl

theorem image71_eighth (v c : Nat) :
    (step 71 [13,6,4,8,7,12,2,v] c).getD 7 0=eighth72 v c := by
  change (v+0)%10+(v+c)%10=v%10+(v+c)%10
  rw [Nat.add_zero]

theorem image72_seventh (w d : Nat) (hw : w≤18) (hd : d≤1) :
    (step 72 [7,13,8,16,15,4,6,w] d).getD 6 0=seventh73 w d := by
  change (w+0)%10+(6+(w+d)/10)%10=w%10+6+(w+d)/10
  have q : (w+d)/10≤1 := by omega
  have small : 6+(w+d)/10<10 := by omega
  rw [Nat.add_zero,Nat.mod_eq_of_lt small]
  omega

theorem image73_seventh (t e : Nat) :
    (step 73 [11,12,15,13,10,10,t] e).getD 6 0=seventh74 t e := by rfl

theorem image74_seventh (u p f : Nat) (hu : u=1 ∨ u=2) :
    (step 74 [4,6,12,8,2,u,p] f).getD 6 0=seventh75 u p f := by
  rcases hu with rfl | rfl <;> rfl

def RawEarlyPort (r a u v c w : Nat) : Prop :=
  (r=13 ∧ a=0 ∧ u=6 ∧ v=9 ∧ c=1 ∧ w=9) ∨
  (r=13 ∧ a=1 ∧ u=7 ∧ v=10 ∧ w=c) ∨
  (r=14 ∧ a=0 ∧ u=8 ∧ v=11 ∧ w=2+c)

theorem raw_early_certificate : ∀ (r : Fin 16) (a b c : Fin 2),
    (r.val+a.val)/10=1 →
    (eighth71 (eighth70 r.val a.val) b.val+c.val)/10=1 →
    RawEarlyPort r.val a.val (eighth70 r.val a.val)
      (eighth71 (eighth70 r.val a.val) b.val) c.val
      (eighth72 (eighth71 (eighth70 r.val a.val) b.val) c.val) := by
  unfold RawEarlyPort
  decide +kernel

theorem raw_early (r a u b v c w : Nat)
    (hr : r≤15) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (gate69 : (r+a)/10=1)
    (im69 : u=eighth70 r a) (im70 : v=eighth71 u b)
    (im71 : w=eighth72 v c) (gate71 : (v+c)/10=1) :
    RawEarlyPort r a u v c w := by
  subst u
  subst v
  subst w
  exact raw_early_certificate ⟨r,by omega⟩ ⟨a,by omega⟩
    ⟨b,by omega⟩ ⟨c,by omega⟩ gate69 gate71

theorem zero_incoming (u v w r a c d : Nat)
    (port : Terminal73TenSixthIncoming.IncomingPort 10 u v w r a c d)
    (zero : a=0) : u=1 ∧ c=1 := by
  unfold Terminal73TenSixthIncoming.IncomingPort at port
  omega

theorem small_late_impossible
    (w d t e p f z g u v w76 r77 a c d76 : Nat)
    (hw : w≤1) (hd : d≤1) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (im72 : t=seventh73 w d) (im73 : p=seventh74 t e)
    (im74 : z=seventh75 u p f)
    (gate73 : a=(t+e)/10) (gate75 : c=(z+g)/10)
    (incoming : Terminal73TenSixthIncoming.IncomingPort 10 u v w76 r77 a c d76) :
    False := by
  have wm : w%10=w := Nat.mod_eq_of_lt (by omega)
  have wd : (w+d)/10=0 := Nat.div_eq_of_lt (by omega)
  have tb : 6≤t ∧ t≤7 := by
    unfold seventh73 at im72
    rw [wm,wd] at im72
    omega
  have azero : a=0 := by
    rw [gate73]
    exact Nat.div_eq_of_lt (by omega)
  obtain ⟨uone,cone⟩ := zero_incoming u v w76 r77 a c d76 incoming azero
  have t1 : t+1<10 := by omega
  have te : t+e<10 := by omega
  have pb : 13≤p ∧ p≤16 := by
    unfold seventh74 at im73
    rw [Nat.mod_eq_of_lt t1,Nat.mod_eq_of_lt te] at im73
    omega
  have pq : (p+f)/10=1 := by omega
  have pm : p%10=p-10 := by omega
  rw [uone] at im74
  change z=(p+0)%10+(1+(p+f)/10)%10 at im74
  rw [Nat.add_zero,pq,pm] at im74
  have zb : z≤8 := by omega
  have czero : c=0 := by
    rw [gate75]
    exact Nat.div_eq_of_lt (by omega)
  omega

def EarlyPort (r a u v c w : Nat) : Prop :=
  (r=13 ∧ a=0 ∧ u=6 ∧ v=9 ∧ c=1 ∧ w=9) ∨
  (r=14 ∧ a=0 ∧ u=8 ∧ v=11 ∧ w=2+c)

theorem early_without_ten (r a u v c w : Nat)
    (raw : RawEarlyPort r a u v c w) (not_ten : v≠10) :
    EarlyPort r a u v c w := by
  rcases raw with first | middle | last
  · exact Or.inl first
  · exact False.elim (not_ten middle.2.2.2.1)
  · exact Or.inr last

theorem late_refined
    (r a u v c w d t e p f z g u74 v75 w76 r77 a73 c75 d76 : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (raw : RawEarlyPort r a u v c w)
    (im72 : t=seventh73 w d) (im73 : p=seventh74 t e)
    (im74 : z=seventh75 u74 p f)
    (gate73 : a73=(t+e)/10) (gate75 : c75=(z+g)/10)
    (incoming : Terminal73TenSixthIncoming.IncomingPort 10 u74 v75 w76 r77 a73 c75 d76) :
    EarlyPort r a u v c w := by
  have not_ten : v≠10 := by
    intro ten
    have small : w≤1 := by
      unfold RawEarlyPort at raw
      omega
    exact small_late_impossible w d t e p f z g u74 v75 w76 r77 a73 c75 d76
      small hd he hf hg im72 im73 im74 gate73 gate75 incoming
  exact early_without_ten r a u v c w raw not_ten

theorem source_values (r a u v c w : Nat) (port : EarlyPort r a u v c w) :
    (r=13 ∨ r=14) ∧ a=0 := by
  unfold EarlyPort at port
  omega

#print axioms source_fibres
#print axioms scalar67_disjoint
#print axioms upper69
#print axioms image69_eighth
#print axioms image70_eighth
#print axioms image71_eighth
#print axioms image72_seventh
#print axioms image73_seventh
#print axioms image74_seventh
#print axioms raw_early_certificate
#print axioms raw_early
#print axioms zero_incoming
#print axioms small_late_impossible
#print axioms early_without_ten
#print axioms late_refined
#print axioms source_values
end W20ScalarT240.Terminal69FiveSeventhColumnRefined
