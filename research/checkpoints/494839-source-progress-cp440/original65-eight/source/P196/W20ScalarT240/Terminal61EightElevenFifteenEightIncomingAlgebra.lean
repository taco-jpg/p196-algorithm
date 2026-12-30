import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeElevenRefinedAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenEightIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem row62_eleven :
    Terminal61EightElevenFifteen.row62 11 ⟨0,by decide⟩=[15,17,3,12,3] := by
  decide +kernel
private theorem row62_fifteen :
    Terminal61EightElevenFifteen.row62 15 ⟨1,by decide⟩=[15,17,3,12,12] := by
  decide +kernel
private theorem row62_fourteen :
    Terminal61EightElevenFifteen.row62 14 ⟨0,by decide⟩=[15,17,3,12,9] := by
  decide +kernel
private theorem row63_eleven : ∀ b : Fin 2,
    Terminal61EightElevenFifteen.row63 11 ⟨0,by decide⟩ b=[7,14,11,6,6] := by
  decide +kernel
private theorem row63_fifteen : ∀ b : Fin 2,
    Terminal61EightElevenFifteen.row63 15 ⟨1,by decide⟩ b=[7,14,11,6,6] := by
  decide +kernel
private theorem row64_fourteen_high :
    Terminal61EightElevenFifteen.row64 14 ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨0,by decide⟩=
      [15,9,3,13,6] := by
  decide +kernel

def GoodSource (x : Nat) (a b c : Fin 2) : Prop :=
  ((x=11 ∧ a.val=0) ∨ (x=15 ∧ a.val=1)) ∧ c.val=1 ∧
  (Terminal61EightElevenFifteen.row62 x a=[15,17,3,12,3] ∨
   Terminal61EightElevenFifteen.row62 x a=[15,17,3,12,12]) ∧
  Terminal61EightElevenFifteen.row63 x a b=[7,14,11,6,6] ∧
  Terminal61EightElevenFifteen.row64 x a b c=[15,9,3,13,13]

def BadSource (x : Nat) (a b c : Fin 2) : Prop :=
  b.val=0 ∧ c.val=0 ∧
  Terminal61EightElevenFifteen.row62 x a=[15,17,3,12,9]

theorem source_ports (x : Nat) (a b c d e : Fin 2)
    (h : Terminal61EightElevenFifteen.Result x a b c d e)
    (q : Terminal61EightElevenFifteen.row65 x a b c d=[5,13,7,8]) :
    GoodSource x a b c ∨ BadSource x a b c := by
  unfold Terminal61EightElevenFifteen.Result at h
  rcases h with h | h | h | h | h | h
  · rcases h with ⟨_,_,_,_,p | p⟩ <;> simp_all
  · simp_all
  · simp_all
  · simp_all
  · rcases h with ⟨which,low | high⟩
    · simp_all
    · refine Or.inl ⟨which,high.1,?_,?_,high.2.2.1⟩
      · rcases which with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
        · have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext ha
          subst a
          exact Or.inl row62_eleven
        · have af : a=(⟨1,by decide⟩ : Fin 2) := Fin.ext ha
          subst a
          exact Or.inr row62_fifteen
      · rcases which with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
        · have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext ha
          subst a
          exact row63_eleven b
        · have af : a=(⟨1,by decide⟩ : Fin 2) := Fin.ext ha
          subst a
          exact row63_fifteen b
  · have af : a=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.1
    have cf : c=(⟨0,by decide⟩ : Fin 2) := Fin.ext h.2.2.1
    have bzero : b.val=0 := by
      have casesB : b.val=0 ∨ b.val=1 := by have bound := b.isLt; omega
      rcases casesB with zero | one
      · exact zero
      · have bf : b=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
        have impossible := h.2.2.2.2.1
        rw [h.1,af,bf,cf,row64_fourteen_high] at impossible
        simp at impossible
    refine Or.inr ⟨bzero,h.2.2.1,?_⟩
    rw [h.1,af]
    exact row62_fourteen

theorem low62_five (l : Nat) (hl : l≤1) :
    (norm [15,17,3,12,9] l).2=1 := by
  have casesL : l=0 ∨ l=1 := by omega
  rcases casesL with rfl | rfl <;> rfl

theorem shifted62_three_upper (r k : Nat) (hr : r≤18) (hk : k≤1) :
    ((step 62 [15,17,3,12,3,r] k).take 6).getD 5 0≤13 := by
  change r%10+(3+(r+k)/10)%10≤13
  have quotient : (r+k)/10≤1 := by omega
  have small : 3+(r+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem shifted62_twelve_upper (r k : Nat) (hr : r≤18) (hk : k≤1) :
    ((step 62 [15,17,3,12,12,r] k).take 6).getD 5 0≤12 := by
  change (r+1)%10+(12+(r+k)/10)%10≤12
  have quotient : (r+k)/10≤1 := by omega
  have remainder : (12+(r+k)/10)%10=2+(r+k)/10 := by omega
  rw [remainder]
  omega

theorem source64_upper (t k : Nat) (ht : t≤13) (hk : k≤1)
    (cut : (t+k)/10=1) :
    ((step 63 [7,14,11,6,6,t] k).take 6).getD 5 0≤9 := by
  change t%10+(t+k)%10≤9
  have lower : 9≤t := by omega
  by_cases nine : t=9
  · subst t
    have one : k=1 := by omega
    subst k
    decide
  · have quotient : t/10=1 := by omega
    omega

theorem moving64_thirteen_lower (u k : Nat) (hu : u≤18) (hk : k≤1) :
    3≤((step 64 [15,9,3,13,13,u] k).take 5).getD 4 0 := by
  change 3≤(u+1)%10+(13+(u+k)/10)%10
  have quotient : (u+k)/10≤1 := by omega
  have remainder : (13+(u+k)/10)%10=3+(u+k)/10 := by omega
  rw [remainder]
  omega

theorem moving64_five_preimage (u k : Nat) (hu : u≤9) (hk : k≤1)
    (image : ((step 64 [15,9,3,13,13,u] k).take 5).getD 4 0=5) :
    u=1 := by
  change (u+1)%10+(13+(u+k)/10)%10=5 at image
  have quotient : (u+k)/10≤1 := by omega
  have remainder : (13+(u+k)/10)%10=3+(u+k)/10 := by omega
  rw [remainder] at image
  by_cases nine : u=9
  · subst u
    change 0+(3+(9+k)/10)=5 at image
    omega
  · have lowSmall : u+1<10 := by omega
    have highSmall : u+k<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall,Nat.div_eq_of_lt highSmall] at image
    omega

theorem moving64_one_upper (s k : Nat) (hs : s≤18) (hk : k≤1) :
    ((step 64 [15,9,3,13,13,1,s] k).take 6).getD 5 0≤11 := by
  change s%10+(1+(s+k)/10)%10≤11
  exact Terminal61EightElevenFifteenThreeElevenRefined.moving64_one_upper s k hs hk

theorem five66_port (y e : Nat) (hy : y≤11) (he : e≤1)
    (source : (y+e)/10=1) :
    ((step 65 [5,13,7,8,5,y] e).take 6).getD 5 0≤3 ∨
    ((step 65 [5,13,7,8,5,y] e).take 6).getD 5 0=9 := by
  change y%10+(y+e)%10≤3 ∨ y%10+(y+e)%10=9
  have lower : 9≤y := by omega
  by_cases nine : y=9
  · subst y
    have one : e=1 := by omega
    subst e
    exact Or.inr rfl
  · have quotient : y/10=1 := by omega
    exact Or.inl (by omega)

theorem five67_upper (r f : Nat) (hr : r≤3 ∨ r=9) (hf : f≤1) :
    ((step 66 [11,6,15,16,11,r] f).take 6).getD 5 0≤5 := by
  change (r+1)%10+(11+(r+f)/10)%10≤5
  rcases hr with small | rfl
  · have lowSmall : r+1<10 := by omega
    have highSmall : r+f<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall,Nat.div_eq_of_lt highSmall]
    change r+1+1≤5
    omega
  · have quotient : (9+f)/10≤1 := by omega
    have remainder : (11+(9+f)/10)%10=1+(9+f)/10 := by omega
    rw [remainder]
    omega

def row66five (p : Fin 7) (a : Fin 2) : List Nat :=
  (step 65 [5,13,7,8,3+p.val] a.val).take 5
def row67five (p : Fin 7) (a b : Fin 2) : List Nat :=
  (step 66 (row66five p a) b.val).take 5
def row68five (p : Fin 7) (a b c : Fin 2) : List Nat :=
  (step 67 (row67five p a b) c.val).take 5
def row69four (p : Fin 7) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68five p a b c) d.val).take 4

def FifthGate (p : Fin 7) (a b c d : Fin 2) : Prop :=
  (3+p.val+a.val)/10=0 ∧
  ((row67five p a b).getD 4 0+c.val)/10=1 ∧
  (row69four p a b c d=[12,14,13,8] ∨ row69four p a b c d=[12,14,13,9])

def ThreePort (p : Fin 7) (a b c d : Fin 2) : Prop :=
  3+p.val=3 ∧ a.val=1 ∧ c.val=1 ∧
  row66five p a=[11,6,15,16,7] ∧ row67five p a b=[11,8,12,13,14] ∧
  row68five p a b c=[3,18,5,8,10] ∧ row69four p a b c d=[12,14,13,9]
def FivePort (p : Fin 7) (a b c d : Fin 2) : Prop :=
  3+p.val=5 ∧ a.val=1 ∧ c.val=1 ∧
  row66five p a=[11,6,15,16,11] ∧ row67five p a b=[11,8,12,13,9] ∧
  row68five p a b c=[3,18,5,8,0] ∧ row69four p a b c d=[12,14,13,8]
def SixPort (p : Fin 7) (a b c d : Fin 2) : Prop :=
  3+p.val=6 ∧ a.val=0 ∧ c.val=0 ∧
  row66five p a=[11,6,15,16,12] ∧ row67five p a b=[11,8,12,13,10] ∧
  row68five p a b c=[3,18,5,8,1] ∧ row69four p a b c d=[12,14,13,9]
def EightPort (p : Fin 7) (a b c d : Fin 2) : Prop :=
  3+p.val=8 ∧ a.val=0 ∧ c.val=1 ∧
  row66five p a=[11,6,15,16,16] ∧ row67five p a b=[11,8,12,13,14] ∧
  row68five p a b c=[3,18,5,8,10] ∧ row69four p a b c d=[12,14,13,9]
def FifthPort (p : Fin 7) (a b c d : Fin 2) : Prop :=
  ThreePort p a b c d ∨ FivePort p a b c d ∨ SixPort p a b c d ∨ EightPort p a b c d

private noncomputable instance (p : Fin 7) (a b c d : Fin 2) :
    Decidable (FifthGate p a b c d → FifthPort p a b c d) := by
  unfold FifthGate FifthPort ThreePort FivePort SixPort EightPort
  infer_instance

private theorem fifth_cells : ∀ p : Fin 7, ∀ a b c d : Fin 2,
    FifthGate p a b c d → FifthPort p a b c d := by
  decide +kernel

theorem fifth_certificate (p : Fin 7) (a b c d : Fin 2)
    (gate : FifthGate p a b c d) : FifthPort p a b c d :=
  fifth_cells p a b c d gate

#print axioms source_ports
#print axioms low62_five
#print axioms shifted62_three_upper
#print axioms shifted62_twelve_upper
#print axioms source64_upper
#print axioms moving64_thirteen_lower
#print axioms moving64_five_preimage
#print axioms moving64_one_upper
#print axioms five66_port
#print axioms five67_upper
#print axioms fifth_certificate
end W20ScalarT240.Terminal61EightElevenFifteenEightIncoming
