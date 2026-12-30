import P196.W20ScalarT240.Terminal56SixTwelveSixteenSourceAlgebra
import P196.W20ScalarT240.Terminal56SixProfileAlgebra

namespace W20ScalarT240.Terminal56SixTwelveSixth
open Terminal76Boundary Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem carry_bounds (u v d : Nat) (hu : u≤18) (hv : v≤18)
    (hd : d≤1) : (v+d)/10≤1 ∧ cut3 u v d≤1 := by
  have hC : (v+d)/10≤1 := by omega
  refine ⟨hC,?_⟩
  unfold cut3
  omega

private theorem five_source (u C : Nat) (hu : u≤18) (hC : C≤1)
    (h : u%10+2+(u+C)/10=5 ∨ (u+1)%10+1+(u+C)/10=5) :
    u=3 ∨ u=12 := by
  have hq : (u+C)/10=0 ∨ (u+C)/10=1 := by
    have hbound : (u+C)/10≤1 := by omega
    omega
  rcases h with h | h
  · have huq : u/10=0 ∨ u/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega
  · have huq : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem five_source_of_image (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,10,5]) :
    u=3 ∨ u=12 := by
  obtain ⟨hC,hB⟩ := carry_bounds u v d hu hv hd
  have h2 := take_value _ [12,10,5] 3 1 (by decide) hp
  have h3 := take_value _ [12,10,5] 3 2 (by decide) hp
  rw [(coordinate_image s t u v d).1] at h2
  rw [(coordinate_image s t u v d).2.1] at h3
  have selected : u=3 ∨ u=12 := by
    apply five_source u ((v+d)/10) hu hC
    rcases second_ten s t (cut3 u v d) hsrc hB h2 with ⟨ht,hL⟩ | ⟨ht,hL⟩
    · rw [third53,hL,ht] at h3
      have hm : (2+cut3 u v d)%10=2+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inl (by simpa only [cut3,Nat.add_zero,Nat.add_assoc] using h3)
    · rw [third53,hL,ht] at h3
      have hm : (11+cut3 u v d)%10=1+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inr (by simpa only [cut3,Nat.add_assoc] using h3)
  exact selected

private theorem low3_bound (s t : Nat) (hsrc : Source52 s t) : low3 s t≤1 := by
  rcases hsrc with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · rcases ht with rfl | rfl | rfl <;> decide
  · rcases ht with rfl | rfl | rfl | rfl <;> decide

private theorem five_fourth_source (u v d L : Nat)
    (hu : u=3 ∨ u=12) (hv : v≤18) (hd : d≤1) (hL : L≤1)
    (h : (v+(u+L)/10)%10+(u+(v+d)/10)%10=6) :
    v=3 ∨ v=12 := by
  have hq : (v+d)/10≤1 := by omega
  apply five_source v d hv hd
  rcases hu with rfl | rfl
  · have hlow : (3+L)/10=0 := by omega
    have hhigh : (3+(v+d)/10)%10=3+(v+d)/10 := by omega
    rw [hlow,Nat.add_zero,hhigh] at h
    exact Or.inl (by omega)
  · have hlow : (12+L)/10=1 := by omega
    have hhigh : (12+(v+d)/10)%10=2+(v+d)/10 := by omega
    rw [hlow,hhigh] at h
    exact Or.inr (by omega)

private theorem five_coordinates (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 4=[12,10,5,6]) :
    (u=3 ∨ u=12) ∧ (v=3 ∨ v=12) := by
  have hE : (z+f)/10≤1 := by omega
  have hD : cut5wide w z f≤1 := by unfold cut5wide; omega
  have small : row53 s t u v (cut5wide w z f)=[12,10,5,6] := by
    simpa only [wide_four] using hp
  have h3 : (row53 s t u v (cut5wide w z f)).take 3=[12,10,5] := by
    simpa only [] using congrArg (List.take 3) small
  have selectedU := five_source_of_image s t u v (cut5wide w z f)
    hsrc hu hv hD h3
  have h4 := congrArg (fun q : List Nat => q.getD 3 0) small
  change (row53 s t u v (cut5wide w z f)).getD 3 0=6 at h4
  rw [(coordinate_image s t u v (cut5wide w z f)).2.2] at h4
  exact ⟨selectedU,five_fourth_source u v (cut5wide w z f) (low3 s t)
    selectedU hv hD (low3_bound s t hsrc) h4⟩

private theorem twelve_remainder_zero (z f : Nat) (hz : z≤18) (hf : f≤1)
    (h : (z+1)%10+(2+(z+f)/10)=2) : z=9 ∧ f=0 := by
  have remainder : (z+1)%10=0 := by omega
  have carry : (z+f)/10=0 := by omega
  have decomp := Nat.mod_add_div (z+1) 10
  rw [remainder] at decomp
  have quotient : (z+1)/10≤1 := by omega
  have hz9 : z=9 := by omega
  refine ⟨hz9,?_⟩
  rw [hz9] at carry
  omega

/-- Reuse the accepted four-coordinate inverse, then retain the next
moving52 coefficient and its genuine cut7 inlet. -/
theorem incoming_sixth_ports (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (hp : (row53wide s t u v w z f).take 5=[12,10,5,6,6]) :
    (w=3 ∨ w=12) ∧
    2≤(row53wide s t u v w z f).getD 5 0 ∧
    ((row53wide s t u v w z f).getD 5 0=2 →
      w=12 ∧ z=9 ∧ f=0) := by
  have hp4 : (row53wide s t u v w z f).take 4=[12,10,5,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) hp
  obtain ⟨selectedU,selectedV⟩ :=
    five_coordinates s t u v w z f hsrc hu hv hw hz hf hp4
  have hL := low3_bound s t hsrc
  have hL4 : (u+low3 s t)/10≤1 := by omega
  have hE : (z+f)/10≤1 := by omega
  have fifth := take_value _ [12,10,5,6,6] 5 4 (by decide) hp
  change (row53wide s t u v w z f).getD 4 0=6 at fifth
  rw [wide_fifth] at fifth
  have image :
      (w+(v+(u+low3 s t)/10)/10)%10+
        (v+(w+(z+f)/10)/10)%10=6 := by
    simpa only [cut5wide] using fifth
  have selectedW := Terminal56SixTwelveSixteenSource.reflected_source
    0 v w ((u+low3 s t)/10) ((z+f)/10)
      selectedV hw hL4 hE image
  change w=3 ∨ w=12 at selectedW
  have hV10 : v/10≤1 := by omega
  have low5 : (v+(u+low3 s t)/10)/10=v/10 := by
    rcases selectedV with rfl | rfl <;> omega
  have low6 : (w+v/10)/10=w/10 := by
    rcases selectedW with rfl | rfl <;> omega
  have value : (row53wide s t u v w z f).getD 5 0=
      (z+w/10)%10+(w+(z+f)/10)%10 := by
    rw [wide_sixth,low5,low6]
  refine ⟨selectedW,?_,?_⟩
  · rw [value]
    rcases selectedW with rfl | rfl
    · have high : (3+(z+f)/10)%10=3+(z+f)/10 := by omega
      change 2≤z%10+(3+(z+f)/10)%10
      rw [high]
      omega
    · have high : (12+(z+f)/10)%10=2+(z+f)/10 := by omega
      change 2≤(z+1)%10+(12+(z+f)/10)%10
      rw [high]
      omega
  · intro heq
    rw [value] at heq
    rcases selectedW with hw3 | hw12
    · rw [hw3] at heq
      change z%10+(3+(z+f)/10)%10=2 at heq
      have high : (3+(z+f)/10)%10=3+(z+f)/10 := by omega
      rw [high] at heq
      omega
    · rw [hw12] at heq
      change (z+1)%10+(12+(z+f)/10)%10=2 at heq
      have high : (12+(z+f)/10)%10=2+(z+f)/10 := by omega
      rw [high] at heq
      obtain ⟨hz9,hf0⟩ := twelve_remainder_zero z f hz hf heq
      exact ⟨hw12,hz9,hf0⟩

/-- The delayed high digit at both even edges comes from the fixed
preceding coefficient12. -/
def delayed (u b : Nat) : Nat := (u+1)%10+2+(u+b)/10

theorem row54_literal : ∀ x : Fin 19, ∀ a : Fin 2,
    (x.val+a.val)/10=0 →
    (step 53 [12,10,5,6,6,x.val] a.val).take 6=
      [5,1,11,12,12,2*x.val+a.val] := by
  decide +kernel

theorem row55_literal : ∀ u : Fin 19, ∀ b : Fin 2,
    (step 54 [5,1,11,12,12,u.val] b.val).take 6=
      [7,6,3,5,6,delayed u.val b.val] := by
  decide +kernel

theorem row56_literal : ∀ v : Fin 19, ∀ c : Fin 2,
    (v.val+c.val)/10=0 →
    (step 55 [7,6,3,5,6,v.val] c.val).take 6=
      [14,12,6,10,12,2*v.val+c.val] := by
  decide +kernel

theorem row57_literal : ∀ w : Fin 19, ∀ d : Fin 2,
    (step 56 [14,12,6,10,12,w.val] d.val).take 5=
      [8,9,7,4,delayed w.val d.val] := by
  decide +kernel

private def Gate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  (delayed (2*x.val+a.val) b.val+c.val)/10=0 →
  (delayed (2*delayed (2*x.val+a.val) b.val+c.val) d.val+e.val)/10=0 →
  x.val∈[0,1,2,4,5,6] ∧ (x.val=2 → a.val=0) ∧ (x.val=4 → a.val=1)

private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate x a b c d e) := by
  unfold Gate
  infer_instance

private theorem gate_zero : ∀ x : Fin 19, ∀ b c d e : Fin 2,
    Gate x 0 b c d e := by
  decide +kernel

private theorem gate_one : ∀ x : Fin 19, ∀ b c d e : Fin 2,
    Gate x 1 b c d e := by
  decide +kernel

/-- Two new304-cell implications use only the three same-row cut links. -/
theorem scalar_selection (x : Fin 19) (a b c d e : Fin 2)
    (cut53 : (x.val+a.val)/10=0)
    (cut55 : (delayed (2*x.val+a.val) b.val+c.val)/10=0)
    (cut57 : (delayed (2*delayed (2*x.val+a.val) b.val+c.val) d.val+e.val)/10=0) :
    x.val∈[0,1,2,4,5,6] ∧ (x.val=2 → a.val=0) ∧ (x.val=4 → a.val=1) := by
  have acases : a=0 ∨ a=1 := by
    have h : a.val=0 ∨ a.val=1 := by omega
    exact h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  rcases acases with rfl | rfl
  · exact gate_zero x b c d e cut53 cut55 cut57
  · exact gate_one x b c d e cut53 cut55 cut57

/-- This is a structural projection of the accepted fifth profile. -/
theorem twelve_future (w d a : Nat) (q57 : List Nat)
    (h : Terminal56SixProfile.FifthProfile w 12 d a q57) :
    d=1 ∧ a=0 ∧ q57=[8,9,7,4] := by
  rcases h with ⟨_,hm⟩
  simpa [List.mem_cons,Prod.mk.injEq] using hm


def physical54 (base x : Nat) : List Nat :=
  (step 53 [12,10,5,6,6,x,scalar (base+53)] (scalarCarry (base+53))).take 7

def physical55 (base x : Nat) : List Nat :=
  (step 54 (physical54 base x) (scalarCarry (base+54))).take 7

private theorem physical_certificate : ∀ j : Fin 3, ∀ x : Fin 19,
    x.val∈[4,5,6] →
    (x.val=4 → (scalar (80*j.val+53)+scalarCarry (80*j.val+53))/10=1) →
    (physical54 (80*j.val) x.val).getD 6 0=scalar (80*j.val+54) →
    (physical55 (80*j.val) x.val).getD 6 0=scalar (80*j.val+55) → False := by
  decide +kernel

/-- The57 new width7 cells keep the same physical53,54,55 tails.
The x=4 corner also retains its actual source53 cut6-one consequence. -/
theorem physical_seven (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (hx : x.val∈[4,5,6])
    (hfour : x.val=4 → (scalar (base+53)+scalarCarry (base+53))/10=1)
    (tail54 : (physical54 base x.val).getD 6 0=scalar (base+54))
    (tail55 : (physical55 base x.val).getD 6 0=scalar (base+55)) : False := by
  rcases hb with rfl | rfl | rfl
  · exact physical_certificate 0 x hx hfour tail54 tail55
  · exact physical_certificate 1 x hx hfour tail54 tail55
  · exact physical_certificate 2 x hx hfour tail54 tail55

#print axioms incoming_sixth_ports
#print axioms row54_literal
#print axioms row55_literal
#print axioms row56_literal
#print axioms row57_literal
#print axioms scalar_selection
#print axioms twelve_future
#print axioms physical_seven

end W20ScalarT240.Terminal56SixTwelveSixth
