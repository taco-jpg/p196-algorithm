import P196.Certificates.Graphs.FiniteArithmetic.Linear
import P196.Certificates.Graphs.FiniteArithmetic.Search

/-! The complete source equality algorithm: arbitrary signed integer
matrices, exact finite arithmetic paths, and the stated witness bound. -/

namespace PaperFiniteArithmetic

def maxCoordinate : {d : Nat} → (Fin d → Nat) → Nat
  | 0,_ => 0
  | d+1,z => max (z 0) (maxCoordinate (fun j : Fin d => z j.succ))

theorem coordinate_le_max {d : Nat} (z : Fin d → Nat) (j : Fin d) :
    z j≤maxCoordinate z := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    refine Fin.cases (Nat.le_max_left _ _) (fun k => ?_) j
    exact Nat.le_trans (ih (fun j => z j.succ) k) (Nat.le_max_right _ _)

theorem lt_power_succ (n : Nat) : n<2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0<2^(n+1) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem solution_path {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int)
    (k : Nat) (z : Fin d → Nat) (hz : ∀ j, z j<2^k)
    (hp : image A z ∈ box (bounds A b)) :
    ∃ vs, Chain (fun p q => edge A p q=true) (image A z) vs (fun _ => 0) ∧
      image A z::vs ⊆ box (bounds A b) ∧ vs.length=k := by
  induction k generalizing z with
  | zero =>
    have he : z=fun _ => 0 := by
      funext j
      have hj:=hz j
      simpa using hj
    have hzero : image A z=fun _ => 0 := by
      subst z
      funext i
      exact dot_zero (A i)
    refine ⟨[],hzero,?_,rfl⟩
    intro x hx
    have hx' : x=image A z := by simpa using hx
    simpa only [hx'] using hp
  | succ k ih =>
    have hs := solution_split_step A z
    have hq := step_stays_in_box A b (image A z) (image A (half z)) hp hs
    have hhalf : ∀ j, half z j<2^k := by
      intro j
      have hj:=hz j
      simp only [Nat.pow_succ] at hj
      dsimp only [half]
      omega
    obtain ⟨vs,hc,hv,hl⟩ := ih (half z) hhalf hq
    refine ⟨image A (half z)::vs,⟨(edge_iff _ _ _).mpr hs,hc⟩,?_,by simp [hl]⟩
    intro x hx
    rcases List.mem_cons.mp hx with he | hx
    · simpa only [he] using hp
    · exact hv hx

theorem path_solution {m d : Nat} (A : Fin m → Fin d → Int)
    (p : Fin m → Int) (vs : List (Fin m → Int))
    (h : Chain (fun p q => edge A p q=true) p vs (fun _ => 0)) :
    ∃ z : Fin d → Nat, image A z=p ∧ ∀ j, z j<2^vs.length := by
  induction vs generalizing p with
  | nil =>
    refine ⟨fun _ => 0,?_,by intro j; simp⟩
    rw [show p=(fun _ => 0) from h]
    funext i
    exact dot_zero (A i)
  | cons q vs ih =>
    obtain ⟨z,hz,hbound⟩ := ih q h.2
    obtain ⟨u,hu,he⟩ := (edge_iff A p q).mp h.1
    refine ⟨combine u z,?_,?_⟩
    · funext i
      change dot (A i) (combine u z)=p i
      rw [dot_combine]
      have hz' := congrFun hz i
      have he' := he i
      dsimp only [image] at hz'
      rw [hz',← he']
    · intro j
      have huj:=hu j
      have hzj:=hbound j
      simp only [List.length_cons,Nat.pow_succ,combine]
      omega

theorem equation_iff_path {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) :
    (∃ z : Fin d → Nat, image A z=b) ↔
      ∃ vs, Chain (fun p q => edge A p q=true) b vs (fun _ => 0) ∧
        b::vs ⊆ box (bounds A b) := by
  constructor
  · rintro ⟨z,hz⟩
    have hb : image A z ∈ box (bounds A b) := by rw [hz]; exact initial_in_box A b
    have hlen : ∀ j, z j<2^(maxCoordinate z+1) := by
      intro j
      exact Nat.lt_of_le_of_lt (coordinate_le_max z j) (lt_power_succ (maxCoordinate z))
    obtain ⟨vs,hc,hv,_⟩ := solution_path A b (maxCoordinate z+1) z hlen hb
    exact ⟨vs,by simpa only [hz] using hc,by simpa only [hz] using hv⟩
  · rintro ⟨vs,hc,_⟩
    obtain ⟨z,hz,_⟩ := path_solution A b vs hc
    exact ⟨z,hz⟩

def solveEquations {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) : Bool :=
  search (box (bounds A b)) (edge A) (boxCount (bounds A b)) b (fun _ => 0)

theorem solveEquations_spec {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) :
    solveEquations A b=true ↔ ∃ z : Fin d → Nat, image A z=b := by
  unfold solveEquations
  rw [← box_length,search_exact _ _ _ _ (initial_in_box A b)]
  exact (equation_iff_path A b).symm

theorem bounded_solution {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int)
    (h : ∃ z : Fin d → Nat, image A z=b) :
    ∃ z : Fin d → Nat, image A z=b ∧ ∀ j, z j<2^boxCount (bounds A b) := by
  obtain ⟨vs,hc,hv⟩ := (equation_iff_path A b).mp h
  obtain ⟨ws,hw,_,hl⟩ := finite_path_bound (box (bounds A b)) hc hv
  obtain ⟨z,hz,hb⟩ := path_solution A b ws hw
  refine ⟨z,hz,?_⟩
  intro j
  have hp := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_lt hl)
  rw [box_length] at hp
  exact Nat.lt_of_lt_of_le (hb j) hp

end PaperFiniteArithmetic
