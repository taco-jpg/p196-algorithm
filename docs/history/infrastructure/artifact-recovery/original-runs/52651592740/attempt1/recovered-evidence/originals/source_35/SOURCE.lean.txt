import P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
import P196.W20ScalarT240.Terminal53SevenReturnAlgebra

namespace W20ScalarT240.Terminal53SevenIncoming
open Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem seven_source (u C : Nat) (hu : u≤18) (hC : C≤1)
    (h : u%10+2+(u+C)/10=7 ∨ (u+1)%10+1+(u+C)/10=7) :
    u=5 ∨ u=14 := by
  have hq : (u+C)/10=0 ∨ (u+C)/10=1 := by
    have hbound : (u+C)/10≤1 := by omega
    omega
  rcases h with h | h
  · have huq : u/10=0 ∨ u/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega
  · have huq : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega

/-- A new incoming52 consequence; the accepted second-coordinate inverse
and exact moving52 coordinates are reused as constants. -/
theorem incoming_ports (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,10,7]) :
    (u=5 ∨ u=14) ∧
    4≤(row53 s t u v d).getD 3 0 ∧
    ((row53 s t u v d).getD 3 0=4 → u=14 ∧ v=9 ∧ d=0) := by
  have hC : (v+d)/10≤1 := by omega
  have hB : cut3 u v d≤1 := by
    unfold cut3
    omega
  have h2 := take_value _ [12,10,7] 3 1 (by decide) hp
  have h3 := take_value _ [12,10,7] 3 2 (by decide) hp
  rw [(coordinate_image s t u v d).1] at h2
  rw [(coordinate_image s t u v d).2.1] at h3
  have old := second_ten s t (cut3 u v d) hsrc hB h2
  have hL : low3 s t≤1 := by
    rcases old with ⟨_,hL⟩ | ⟨_,hL⟩ <;> omega
  have selected : u=5 ∨ u=14 := by
    apply seven_source u ((v+d)/10) hu hC
    rcases old with ⟨ht,hL⟩ | ⟨ht,hL⟩
    · rw [third53,hL,ht] at h3
      have hm : (2+cut3 u v d)%10=2+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inl (by simpa only [cut3,Nat.add_zero,Nat.add_assoc] using h3)
    · rw [third53,hL,ht] at h3
      have hm : (11+cut3 u v d)%10=1+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inr (by simpa only [cut3,Nat.add_assoc] using h3)
  have lower : 4≤(row53 s t u v d).getD 3 0 := by
    have digit : 4≤(u+(v+d)/10)%10 := by
      rcases selected with rfl | rfl <;> omega
    rw [(coordinate_image s t u v d).2.2]
    unfold fourth53
    omega
  refine ⟨selected,lower,?_⟩
  intro four
  rw [(coordinate_image s t u v d).2.2] at four
  unfold fourth53 at four
  rcases selected with hu5 | hu14
  · have digit : 5≤(u+(v+d)/10)%10 := by
      rw [hu5]
      omega
    omega
  · have lowq : (u+low3 s t)/10=1 := by omega
    have highdigit : (u+(v+d)/10)%10=4+(v+d)/10 := by omega
    rw [lowq,highdigit] at four
    have Czero : (v+d)/10=0 := by omega
    have vmod : (v+1)%10=0 := by omega
    have vq : (v+1)/10≤1 := by omega
    have v9 : v=9 := by omega
    have d0 : d=0 := by omega
    exact ⟨hu14,v9,d0⟩

/-- A projection of the already accepted seven-return list, with no
re-evaluation of its finite certificate. -/
theorem four_cut_zero (x a c w z : Nat)
    (h : Terminal53SevenReturn.Selection x a c w z) (hx : x=4) : a=0 := by
  simp only [Terminal53SevenReturn.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals omega

/-- Exact source/carry projection for the separate source56-fourth-ten
attachment. The other two actual cut4 inlets remain unrestricted. -/
theorem ten_source (x a c w z : Nat)
    (h : Terminal53SevenReturn.Selection x a c w z) (hw : w=10) :
    x=9 ∧ a=0 ∧ c=0 ∧ z=7 := by
  simp only [Terminal53SevenReturn.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

#print axioms incoming_ports
#print axioms four_cut_zero
#print axioms ten_source
end W20ScalarT240.Terminal53SevenIncoming
