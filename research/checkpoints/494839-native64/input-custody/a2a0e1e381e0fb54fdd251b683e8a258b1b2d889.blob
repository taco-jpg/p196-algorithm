import P196.W20ScalarT240.Terminal5TenSixLowFifthAlgebra

namespace W20ScalarT240.Terminal5TenSixHighFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def v7 (w u b : Nat) : Nat := Terminal5TenSixLowFifth.v7 u b+2*(w-5)
def w8 (v c : Nat) : Nat := v%10+(v+c)%10
def z9 (w x d : Nat) : Nat := Terminal5TenSixLowFifth.z9 x d+1+4*(w-5)
def r11 (w t f : Nat) : Nat :=
  (t+(w-5))%10+(if w=5 then 1 else 0)+(t+f)/10

theorem image5 (w y a : Nat) (scope : w=5 ∨ w=6) (gate : (y+a)/10=0) :
    step 5 [7,10,6,w,y] a=[15,0,13,2*w,Terminal5TenSixLowFifth.u6 y a] := by
  rcases scope with rfl | rfl
  · exact Terminal5TenSixLowFifth.image5 y a gate
  · change [7+(7+(10+(6+(6+(y+a)/10)/10)/10)/10)%10,
      0+(10+(6+(6+(y+a)/10)/10)/10)%10,
      7+(6+(6+(y+a)/10)/10)%10,
      6+(6+(y+a)/10)%10,y%10+(y+a)%10]=
      [15,0,13,12,Terminal5TenSixLowFifth.u6 y a]
    have last : y%10+(y+a)%10=Terminal5TenSixLowFifth.u6 y a := by
      unfold Terminal5TenSixLowFifth.u6
      omega
    rw [gate,last]

theorem image6 (w u b : Nat) (scope : w=5 ∨ w=6) (hu : u≤18) (hb : b≤1) :
    step 6 [15,0,13,2*w,u] b=[10,6,4,2*w-5,v7 w u b] := by
  rcases scope with rfl | rfl
  · simpa only [v7,Nat.sub_self,Nat.mul_zero,Nat.add_zero] using
      Terminal5TenSixLowFifth.image6 u b hu hb
  · change [10,1+(15+(0+(13+(12+(u+b)/10)/10)/10)/10)%10,
      3+(0+(13+(12+(u+b)/10)/10)/10)%10,
      3+(13+(12+(u+b)/10)/10)%10,
      (u+1)%10+(12+(u+b)/10)%10]=[10,6,4,7,v7 6 u b]
    have quotient : (u+b)/10≤1 := by omega
    have second : 1+(15+(0+(13+(12+(u+b)/10)/10)/10)/10)%10=6 := by omega
    have third : 3+(0+(13+(12+(u+b)/10)/10)/10)%10=4 := by omega
    have fourth : 3+(13+(12+(u+b)/10)/10)%10=7 := by omega
    have last : (u+1)%10+(12+(u+b)/10)%10=v7 6 u b := by
      unfold v7 Terminal5TenSixLowFifth.v7
      omega
    rw [second,third,fourth,last]

theorem image7 (w v c : Nat) (scope : w=5 ∨ w=6) (gate : (v+c)/10=1) :
    step 7 [10,6,4,2*w-5,v] c=[1,13,8,4*w-9,w8 v c] := by
  rcases scope with rfl | rfl
  · change [1+(10+(6+(4+(5+(v+c)/10)/10)/10)/10)%10,
      7+(6+(4+(5+(v+c)/10)/10)/10)%10,
      4+(4+(5+(v+c)/10)/10)%10,
      5+(5+(v+c)/10)%10,v%10+(v+c)%10]=[1,13,8,11,w8 v c]
    simp only [gate,w8]
  · change [1+(10+(6+(4+(7+(v+c)/10)/10)/10)/10)%10,
      7+(6+(4+(7+(v+c)/10)/10)/10)%10,
      4+(4+(7+(v+c)/10)/10)%10,
      7+(7+(v+c)/10)%10,v%10+(v+c)%10]=[1,13,8,15,w8 v c]
    simp only [gate,w8]

theorem image8 (w x d : Nat) (scope : w=5 ∨ w=6) (hx : x≤18) (hd : d≤1) :
    step 8 [1,13,8,4*w-9,x] d=[5,12,4*w-10,z9 w x d] := by
  have quotient : (x+d)/10≤1 := by omega
  rcases scope with rfl | rfl
  · change [3+(1+(13+(8+(11+(x+d)/10)/10)/10)/10)%10,
      9+(13+(8+(11+(x+d)/10)/10)/10)%10,
      1+(8+(11+(x+d)/10)/10)%10,
      (x+1)%10+(11+(x+d)/10)%10]=[5,12,10,z9 5 x d]
    have first : 3+(1+(13+(8+(11+(x+d)/10)/10)/10)/10)%10=5 := by omega
    have second : 9+(13+(8+(11+(x+d)/10)/10)/10)%10=12 := by omega
    have third : 1+(8+(11+(x+d)/10)/10)%10=10 := by omega
    have last : (x+1)%10+(11+(x+d)/10)%10=z9 5 x d := by
      unfold z9 Terminal5TenSixLowFifth.z9
      omega
    rw [first,second,third,last]
  · change [3+(1+(13+(8+(15+(x+d)/10)/10)/10)/10)%10,
      9+(13+(8+(15+(x+d)/10)/10)/10)%10,
      5+(8+(15+(x+d)/10)/10)%10,
      (x+1)%10+(15+(x+d)/10)%10]=[5,12,14,z9 6 x d]
    have first : 3+(1+(13+(8+(15+(x+d)/10)/10)/10)/10)%10=5 := by omega
    have second : 9+(13+(8+(15+(x+d)/10)/10)/10)%10=12 := by omega
    have third : 5+(8+(15+(x+d)/10)/10)%10=14 := by omega
    have last : (x+1)%10+(15+(x+d)/10)%10=z9 6 x d := by
      unfold z9 Terminal5TenSixLowFifth.z9
      omega
    rw [first,second,third,last]

theorem image9 (w z e : Nat) (scope : w=5 ∨ w=6) (gate : (z+e)/10=w-5) :
    step 9 [5,12,4*w-10,z] e=
      [11,5,(if w=5 then 1 else 10),Terminal5TenSixLowFifth.t10 z e] := by
  rcases scope with rfl | rfl
  · change [5+(5+(12+(10+(z+e)/10)/10)/10)%10,
      2+(12+(10+(z+e)/10)/10)%10,1+(10+(z+e)/10)%10,
      (z+1)%10+(z+e)%10]=[11,5,1,Terminal5TenSixLowFifth.t10 z e]
    simp only [gate,Terminal5TenSixLowFifth.t10]
  · change [5+(5+(12+(14+(z+e)/10)/10)/10)%10,
      2+(12+(14+(z+e)/10)/10)%10,5+(14+(z+e)/10)%10,
      (z+1)%10+(z+e)%10]=[11,5,10,Terminal5TenSixLowFifth.t10 z e]
    simp only [gate,Terminal5TenSixLowFifth.t10]

theorem image10 (w t f : Nat) (scope : w=5 ∨ w=6) (ht : t≤18) (hf : f≤1) :
    step 10 [11,5,(if w=5 then 1 else 10),t] f=[1,7,6,r11 w t f] := by
  have quotient : (t+f)/10≤1 := by omega
  rcases scope with rfl | rfl
  · change [1,6+(11+(5+(1+(t+f)/10)/10)/10)%10,
      1+(5+(1+(t+f)/10)/10)%10,
      t%10+(1+(t+f)/10)%10]=[1,7,6,r11 5 t f]
    have second : 6+(11+(5+(1+(t+f)/10)/10)/10)%10=7 := by omega
    have third : 1+(5+(1+(t+f)/10)/10)%10=6 := by omega
    have last : t%10+(1+(t+f)/10)%10=r11 5 t f := by
      change t%10+(1+(t+f)/10)%10=t%10+1+(t+f)/10
      omega
    rw [second,third,last]
  · change [1,6+(11+(5+(10+(t+f)/10)/10)/10)%10,
      0+(5+(10+(t+f)/10)/10)%10,
      (t+1)%10+(10+(t+f)/10)%10]=[1,7,6,r11 6 t f]
    have second : 6+(11+(5+(10+(t+f)/10)/10)/10)%10=7 := by omega
    have third : 0+(5+(10+(t+f)/10)/10)%10=6 := by omega
    have last : (t+1)%10+(10+(t+f)/10)%10=r11 6 t f := by
      change (t+1)%10+(10+(t+f)/10)%10=(t+1)%10+(t+f)/10
      omega
    rw [second,third,last]

private theorem low_middle_upper (y a b : Nat) (ha : a≤1) (hb : b≤1)
    (gate5 : (y+a)/10=0) :
    Terminal5TenSixLowFifth.v7 (Terminal5TenSixLowFifth.u6 y a) b≤10 := by
  have upper : Terminal5TenSixLowFifth.u6 y a≤18 := by
    unfold Terminal5TenSixLowFifth.u6
    omega
  have quotient : (Terminal5TenSixLowFifth.u6 y a+b)/10≤1 := by omega
  unfold Terminal5TenSixLowFifth.v7
  omega

private theorem middle_values (w y a b c d e : Nat)
    (scope : w=5 ∨ w=6)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (gate5 : (y+a)/10=0)
    (gate7 : (v7 w (Terminal5TenSixLowFifth.u6 y a) b+c)/10=1)
    (gate9 : (z9 w (w8 (v7 w (Terminal5TenSixLowFifth.u6 y a) b) c) d+e)/10=w-5) :
    Terminal5TenSixLowFifth.v7 (Terminal5TenSixLowFifth.u6 y a) b=9 ∨
    Terminal5TenSixLowFifth.v7 (Terminal5TenSixLowFifth.u6 y a) b=10 := by
  have upper := low_middle_upper y a b ha hb gate5
  rcases scope with rfl | rfl
  · unfold v7 at gate7
    omega
  · have possibilities : v7 6 (Terminal5TenSixLowFifth.u6 y a) b=9 ∨
        v7 6 (Terminal5TenSixLowFifth.u6 y a) b=10 ∨
        v7 6 (Terminal5TenSixLowFifth.u6 y a) b=11 ∨
        v7 6 (Terminal5TenSixLowFifth.u6 y a) b=12 := by
      unfold v7 at gate7 ⊢
      omega
    rcases possibilities with h9 | h10 | h11 | h12
    · have c1 : c=1 := by rw [h9] at gate7; omega
      have xeq : w8 (v7 6 (Terminal5TenSixLowFifth.u6 y a) b) c=9 := by
        simp only [w8,h9,c1]
      have small : z9 6 (w8 (v7 6 (Terminal5TenSixLowFifth.u6 y a) b) c) d≤6 := by
        unfold z9 Terminal5TenSixLowFifth.z9
        rw [xeq]
        omega
      omega
    · have xeq : w8 (v7 6 (Terminal5TenSixLowFifth.u6 y a) b) c=c := by
        unfold w8
        rw [h10]
        omega
      have small : z9 6 (w8 (v7 6 (Terminal5TenSixLowFifth.u6 y a) b) c) d≤7 := by
        unfold z9 Terminal5TenSixLowFifth.z9
        rw [xeq]
        omega
      omega
    · exact Or.inl (by unfold v7 at h11; omega)
    · exact Or.inr (by unfold v7 at h12; omega)

private theorem source_inverse (y a b : Nat) (ha : a≤1) (hb : b≤1)
    (gate5 : (y+a)/10=0)
    (middle : Terminal5TenSixLowFifth.v7 (Terminal5TenSixLowFifth.u6 y a) b=9 ∨
      Terminal5TenSixLowFifth.v7 (Terminal5TenSixLowFifth.u6 y a) b=10) :
    (Terminal5TenSixLowFifth.v7 (Terminal5TenSixLowFifth.u6 y a) b=9 ∧
      Terminal5TenSixLowFifth.SourcePort y a) ∨
    (Terminal5TenSixLowFifth.v7 (Terminal5TenSixLowFifth.u6 y a) b=10 ∧ y=9 ∧ a=0) := by
  have upper : 2*y+a≤18 := by omega
  have qCases : (2*y+a+b)/10=0 ∨ (2*y+a+b)/10=1 := by omega
  have rCases : (2*y+a+1)/10=0 ∨ (2*y+a+1)/10=1 := by omega
  rcases middle with h9 | h10
  · refine Or.inl ⟨h9,?_⟩
    unfold Terminal5TenSixLowFifth.v7 Terminal5TenSixLowFifth.u6 at h9
    unfold Terminal5TenSixLowFifth.SourcePort
    rcases qCases with q0 | q1 <;> rcases rCases with r0 | r1 <;> omega
  · refine Or.inr ⟨h10,?_⟩
    unfold Terminal5TenSixLowFifth.v7 Terminal5TenSixLowFifth.u6 at h10
    rcases qCases with q0 | q1 <;> rcases rCases with r0 | r1 <;> omega

def Selection (w y a c d e r : Nat) : Prop :=
  (w=5 ∧
    ((Terminal5TenSixLowFifth.SourcePort y a ∧ c=1 ∧ r=4+2*d+e) ∨
      (y=9 ∧ a=0 ∧ c=0 ∧ r=6+e))) ∨
  (w=6 ∧
    ((Terminal5TenSixLowFifth.SourcePort y a ∧ c=1 ∧ e=1 ∧ r=1) ∨
      (y=9 ∧ a=0 ∧ r=2+2*c+e)))

def output (w y a b c d e f : Nat) : Nat :=
  r11 w (Terminal5TenSixLowFifth.t10
    (z9 w (w8 (v7 w (Terminal5TenSixLowFifth.u6 y a) b) c) d) e) f

theorem selected (w y a b c d e f : Nat)
    (scope : w=5 ∨ w=6)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (gate5 : (y+a)/10=0)
    (gate7 : (v7 w (Terminal5TenSixLowFifth.u6 y a) b+c)/10=1)
    (gate9 : (z9 w (w8 (v7 w (Terminal5TenSixLowFifth.u6 y a) b) c) d+e)/10=w-5)
    (terminal : output w y a b c d e f≤7) :
    Selection w y a c d e (output w y a b c d e f) ∧
    (Terminal5TenSixLowFifth.t10
      (z9 w (w8 (v7 w (Terminal5TenSixLowFifth.u6 y a) b) c) d) e+f)/10=0 := by
  have middle := middle_values w y a b c d e scope ha hb hc hd he gate5 gate7 gate9
  have source := source_inverse y a b ha hb gate5 middle
  let u := Terminal5TenSixLowFifth.u6 y a
  let v := v7 w u b
  let x := w8 v c
  let z := z9 w x d
  let t := Terminal5TenSixLowFifth.t10 z e
  let r := r11 w t f
  have vdef : v=Terminal5TenSixLowFifth.v7 u b+2*(w-5) := rfl
  have xdef : x=v%10+(v+c)%10 := rfl
  have zdef : z=(x+1)%10+(x+d)/10+1+4*(w-5) := rfl
  have tdef : t=(z+1)%10+(z+e)%10 := rfl
  have rdef : r=(t+(w-5))%10+(if w=5 then 1 else 0)+(t+f)/10 := rfl
  change (v+c)/10=1 at gate7
  change (z+e)/10=w-5 at gate9
  change r≤7 at terminal
  change Selection w y a c d e r ∧ (t+f)/10=0
  rcases scope with rfl | rfl
  · change r=t%10+1+(t+f)/10 at rdef
    rcases source with ⟨h9,sp⟩ | ⟨h10,y9,a0⟩
    · change Terminal5TenSixLowFifth.v7 u b=9 at h9
      have veq : v=9 := by omega
      have c1 : c=1 := by omega
      have xeq : x=9 := by omega
      have zeq : z=1+d := by omega
      have teq : t=3+2*d+e := by omega
      have req : r=4+2*d+e := by omega
      exact ⟨Or.inl ⟨rfl,Or.inl ⟨sp,c1,req⟩⟩,by omega⟩
    · change Terminal5TenSixLowFifth.v7 u b=10 at h10
      have veq : v=10 := by omega
      have xeq : x=c := by omega
      have zeq : z=2+c := by
        calc
          z = (x+1)%10+(x+d)/10+1+4*(5-5) := zdef
          _ = 2+c := by
            rw [xeq]
            rcases (show c=0 ∨ c=1 from by omega) with rfl | rfl <;>
              rcases (show d=0 ∨ d=1 from by omega) with rfl | rfl <;> rfl
      have teq : t=5+2*c+e := by omega
      have req : r=6+2*c+e := by omega
      have c0 : c=0 := by omega
      exact ⟨Or.inl ⟨rfl,Or.inr ⟨y9,a0,c0,by omega⟩⟩,by omega⟩
  · change r=(t+1)%10+(t+f)/10 at rdef
    rcases source with ⟨h9,sp⟩ | ⟨h10,y9,a0⟩
    · change Terminal5TenSixLowFifth.v7 u b=9 at h9
      have veq : v=11 := by omega
      have xeq : x=2+c := by omega
      have zeq : z=8+c := by
        calc
          z = (x+1)%10+(x+d)/10+1+4*(6-5) := zdef
          _ = 8+c := by
            rw [xeq]
            rcases (show c=0 ∨ c=1 from by omega) with rfl | rfl <;>
              rcases (show d=0 ∨ d=1 from by omega) with rfl | rfl <;> rfl
      have ce : c=1 ∧ e=1 := by omega
      have teq : t=0 := by omega
      have req : r=1 := by omega
      exact ⟨Or.inr ⟨rfl,Or.inl ⟨sp,ce.1,ce.2,req⟩⟩,by omega⟩
    · change Terminal5TenSixLowFifth.v7 u b=10 at h10
      have veq : v=12 := by omega
      have xeq : x=4+c := by omega
      have zeq : z=10+c := by
        calc
          z = (x+1)%10+(x+d)/10+1+4*(6-5) := zdef
          _ = 10+c := by
            rw [xeq]
            rcases (show c=0 ∨ c=1 from by omega) with rfl | rfl <;>
              rcases (show d=0 ∨ d=1 from by omega) with rfl | rfl <;> rfl
      have teq : t=1+2*c+e := by omega
      have req : r=2+2*c+e := by
        calc
          r = (t+1)%10+(t+f)/10 := rdef
          _ = 2+2*c+e := by
            rw [teq]
            rcases (show c=0 ∨ c=1 from by omega) with rfl | rfl <;>
              rcases (show e=0 ∨ e=1 from by omega) with rfl | rfl <;>
              rcases (show f=0 ∨ f=1 from by omega) with rfl | rfl <;> rfl
      exact ⟨Or.inr ⟨rfl,Or.inr ⟨y9,a0,req⟩⟩,by omega⟩

theorem selected_values (w y a c d e r : Nat) (h : Selection w y a c d e r) :
    y=4 ∨ y=8 ∨ y=9 := by
  unfold Selection Terminal5TenSixLowFifth.SourcePort at h
  omega

theorem selected_source_cuts (w y a b c d e r old6 : Nat)
    (hb : b≤1) (h : Selection w y a c d e r)
    (link6 : (Terminal5TenSixLowFifth.u6 y a+b)/10=old6) :
    (y=4 → old6=0) ∧ (y=8 ∨ y=9 → old6=1) := by
  unfold Selection Terminal5TenSixLowFifth.SourcePort at h
  unfold Terminal5TenSixLowFifth.u6 at link6
  omega

#print axioms image5
#print axioms image6
#print axioms image7
#print axioms image8
#print axioms image9
#print axioms image10
#print axioms selected
#print axioms selected_values
#print axioms selected_source_cuts
end W20ScalarT240.Terminal5TenSixHighFifth
