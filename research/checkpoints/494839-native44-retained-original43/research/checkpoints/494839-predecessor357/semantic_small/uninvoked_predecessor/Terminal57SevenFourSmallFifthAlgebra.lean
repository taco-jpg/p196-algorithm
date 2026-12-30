import P196.W20ScalarT240.Terminal57SevenFourLargeFifthAlgebra

namespace W20ScalarT240.Terminal57SevenFourSmallFifth
open Terminal76Boundary Terminal56SixTwelveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Port (third carry : Nat) : Prop :=
  (third=8 ∧ carry=1) ∨ (third=9 ∧ carry=0)

/-- Only the existing two selected57/61 cases are projected. -/
theorem selected_ports (a y z e v t : Nat)
    (p : Terminal57SixtyFive.Selection57 9 4 a y z e v t) :
    a=0 ∧ Port z e := by
  have casesP :
      (a=0 ∧ y=6 ∧ z=8 ∧ e=1 ∧ v=13 ∧ t=0) ∨
      (a=0 ∧ y=6 ∧ z=9 ∧ e=0 ∧ v=15 ∧ t=1) := by
    simpa [Terminal57SixtyFive.Selection57,List.mem_cons,Prod.mk.injEq] using p
  rcases casesP with ⟨ha,_,hz,he,_,_⟩ | ⟨ha,_,hz,he,_,_⟩
  · exact ⟨ha,Or.inl ⟨hz,he⟩⟩
  · exact ⟨ha,Or.inr ⟨hz,he⟩⟩

def source57 (z : Nat) : List Nat := [8,9,7,4,z]
def row58 (z : Nat) (a : Fin 2) : List Nat :=
  (step 57 (source57 z) a.val).take 5
def row59 (z : Nat) (a b : Fin 2) : List Nat :=
  (step 58 (row58 z a) b.val).take 5
def row60 (z : Nat) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 z a b) c.val).take 5
def row61 (z : Nat) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 z a b c) d.val).take 4

def Rows (u v r w t y : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  q58=[16,18,14,8,u] ∧ q59=[15,16,14,13,v] ∧
  q60=[11,14,10,r,w] ∧ q61=[7,6,t,y]

private noncomputable instance (u v r w t y : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (Rows u v r w t y q58 q59 q60 q61) := by
  unfold Rows
  infer_instance

def Profile (z a c d e : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  (z=3 ∧ a=0 ∧ c=1 ∧ e=0 ∧ Rows 6 14 8 10 9 9 q58 q59 q60 q61) ∨
  (z=5 ∧ a=0 ∧ c=0 ∧ Rows 10 9 7 9 8 (16+d) q58 q59 q60 q61) ∨
  (z=5 ∧ a=0 ∧ c=1 ∧ Rows 10 9 8 0 9 8 q58 q59 q60 q61) ∨
  (z=5 ∧ a=1 ∧ c=0 ∧ e=0 ∧ Rows 11 10 8 1 9 9 q58 q59 q60 q61) ∨
  (z=7 ∧ a=1 ∧ c=1 ∧ e=0 ∧ Rows 15 14 8 10 9 9 q58 q59 q60 q61)

private noncomputable instance (z a c d e : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (Profile z a c d e q58 q59 q60 q61) := by
  unfold Profile
  infer_instance

private def Gate (i : Fin 6) (a b c d e : Fin 2) : Prop :=
  Port ((row61 (2+i.val) a b c d).getD 2 0)
    (((row61 (2+i.val) a b c d).getD 3 0+e.val)/10) →
  Profile (2+i.val) a.val c.val d.val e.val
    (row58 (2+i.val) a) (row59 (2+i.val) a b)
    (row60 (2+i.val) a b c) (row61 (2+i.val) a b c d)

private noncomputable instance (i : Fin 6) (a b c d e : Fin 2) :
    Decidable (Gate i a b c d e) := by
  unfold Gate Port
  infer_instance

private theorem checked : ∀ i : Fin 6, ∀ a b c d e : Fin 2,
    Gate i a b c d e := by
  decide +kernel

/-- The192 new depth5 cells are disjoint from the existing source8/9
certificate. Every arm retains all four future rows and the actual61 cut4. -/
theorem certificate (i : Fin 6) (a b c d e : Fin 2)
    (port : Port ((row61 (2+i.val) a b c d).getD 2 0)
      (((row61 (2+i.val) a b c d).getD 3 0+e.val)/10)) :
    Profile (2+i.val) a.val c.val d.val e.val
      (row58 (2+i.val) a) (row59 (2+i.val) a b)
      (row60 (2+i.val) a b c) (row61 (2+i.val) a b c d) :=
  checked i a b c d e port

theorem profile_odd (z a c d e : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Profile z a c d e q58 q59 q60 q61) : z∈[3,5,7] := by
  rcases p with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

private theorem delayed_eight (d : Nat) (hd : d≤1) : delayed 8 d=11 := by
  have q : (8+d)/10=0 := by omega
  unfold delayed
  rw [q]
  rfl

private theorem delayed_nine (d : Nat) (hd : d≤1) : delayed 9 d=2+d := by
  have q : (9+d)/10=d := by omega
  unfold delayed
  rw [q]
  omega

private theorem delayed_ten_add (k d : Nat) (hk : k≤8) (hd : d≤1) :
    delayed (10+k) d=4+k := by
  have r : (10+k+1)%10=1+k := by omega
  have q : (10+k+d)/10=1 := by omega
  unfold delayed
  rw [r,q]
  omega

private theorem eleven_not_zero (e : Nat) : (11+e)/10≠0 := by
  omega

def Candidates (x a c d Z : Nat) : Prop :=
  (x=5 ∧ a=0 ∧ c=1 ∧ Z=2+d) ∨
  (x=5 ∧ a=1 ∧ Z=4+c) ∨
  (x=6 ∧ a=0 ∧ Z=6+c)

/-- This uses the already retained source53/55/57 equations, with no
new finite source classification. The three inlet bits b/c/d stay distinct. -/
theorem original_candidates (x a b c d e Z : Nat)
    (hx : x=5 ∨ x=6) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (hsix : x=6 → a=0)
    (image : Z=delayed (2*delayed (2*x+a) b+c) d)
    (gate : (Z+e)/10=0) : Candidates x a c d Z := by
  rcases hx with rfl | rfl
  · have acases : a=0 ∨ a=1 := by omega
    rcases acases with rfl | rfl
    · have inner : delayed (2*5+0) b=4 :=
        delayed_ten_add 0 b (by decide) hb
      have hZ : Z=delayed (8+c) d := by
        simpa only [inner] using image
      have ccases : c=0 ∨ c=1 := by omega
      rcases ccases with rfl | rfl
      · have h11 : Z=11 := hZ.trans (delayed_eight d hd)
        exact False.elim ((eleven_not_zero e) (by simpa only [h11] using gate))
      · exact Or.inl ⟨rfl,rfl,rfl,hZ.trans (delayed_nine d hd)⟩
    · have inner : delayed (2*5+1) b=5 :=
        delayed_ten_add 1 b (by decide) hb
      have hZ : Z=delayed (10+c) d := by
        simpa only [inner] using image
      exact Or.inr (Or.inl ⟨rfl,rfl,
        hZ.trans (delayed_ten_add c d (by omega) hd)⟩)
  · have azero : a=0 := hsix rfl
    subst a
    have inner : delayed (2*6+0) b=6 :=
      delayed_ten_add 2 b (by decide) hb
    have hZ : Z=delayed (12+c) d := by
      simpa only [inner] using image
    have output : delayed (12+c) d=6+c := by
      have shifted : 12+c=10+(2+c) := by omega
      rw [shifted,delayed_ten_add (2+c) d (by omega) hd]
      omega
    exact Or.inr (Or.inr ⟨rfl,rfl,hZ.trans output⟩)

theorem candidate_bounds (x a c d Z : Nat) (hc : c≤1) (hd : d≤1)
    (p : Candidates x a c d Z) : 2≤Z ∧ Z≤7 := by
  rcases p with ⟨_,_,_,hZ⟩ | ⟨_,_,hZ⟩ | ⟨_,_,hZ⟩ <;> omega

def SourceProfile (x a c d Z : Nat) : Prop :=
  (x=5 ∧ a=0 ∧ c=1 ∧ d=1 ∧ Z=3) ∨
  (x=5 ∧ a=1 ∧ c=1 ∧ Z=5) ∨
  (x=6 ∧ a=0 ∧ c=1 ∧ Z=7)

theorem original_selection (x a c d Z : Nat) (hc : c≤1) (hd : d≤1)
    (p : Candidates x a c d Z) (odd : Z∈[3,5,7]) :
    SourceProfile x a c d Z := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at odd
  rcases p with ⟨hx,ha,hc1,hZ⟩ | ⟨hx,ha,hZ⟩ | ⟨hx,ha,hZ⟩
  · exact Or.inl ⟨hx,ha,hc1,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨hx,ha,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨hx,ha,by omega,by omega⟩)

#print axioms selected_ports
#print axioms certificate
#print axioms profile_odd
#print axioms original_candidates
#print axioms original_selection

end W20ScalarT240.Terminal57SevenFourSmallFifth
