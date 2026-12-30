import P196.CarryArithmetic.PhysicalModulo101.Moments
import P196.CarryArithmetic.PhysicalModulo101.ScalarResidues

/-! Independent even and odd coefficient words give the complete
moment rectangle, with actual words in both directions. -/

namespace PaperPhysical101

private theorem two_step {P : List Nat→Prop} (nil : P [])
    (singleton : ∀ a,P [a]) (cons_cons : ∀ a b w,P w→P (a::b::w)) : ∀ w,P w
  | [] => nil
  | [a] => singleton a
  | a::b::w => cons_cons a b w (two_step nil singleton cons_cons w)

def splitWord : List Nat→List Nat×List Nat
  | [] => ([],[])
  | [a] => ([a],[])
  | a::b::w => (a::(splitWord w).1,b::(splitWord w).2)

def interleave : List Nat→List Nat→List Nat
  | [],v => v
  | u,[] => u
  | a::u,b::v => a::b::interleave u v

theorem splitWord_lengths (w : List Nat) :
    (splitWord w).1.length=(w.length+1)/2 ∧ (splitWord w).2.length=w.length/2 := by
  induction w using two_step with
  | nil => decide
  | singleton a => simp [splitWord]
  | cons_cons a b w ih =>
    simp only [splitWord,List.length_cons] at ih ⊢
    omega

theorem splitWord_coefficients (w : List Nat) (h : Coefficients w) :
    Coefficients (splitWord w).1 ∧ Coefficients (splitWord w).2 := by
  induction w using two_step with
  | nil => exact ⟨by intro a h; contradiction,by intro a h; contradiction⟩
  | singleton a =>
    exact ⟨by simpa [splitWord] using h,by intro b hb; contradiction⟩
  | cons_cons a b w ih =>
    have ht : Coefficients w := fun x hx=>h x (by simp [hx])
    have hh:=ih ht
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h x (by simp)
      · exact hh.1 x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h x (by simp)
      · exact hh.2 x hx

theorem moment_split (w : List Nat) :
    moment w=(altSum (splitWord w).1,altSum (splitWord w).2) := by
  induction w using two_step with
  | nil => rfl
  | singleton a => simp [moment,splitWord,altSum]
  | cons_cons a b w ih => simp only [moment,splitWord,altSum,ih]

theorem interleave_length (u v : List Nat) : (interleave u v).length=u.length+v.length := by
  induction u generalizing v with
  | nil => simp [interleave]
  | cons a u ih =>
    cases v with
    | nil => simp [interleave]
    | cons b v => simp only [interleave,List.length_cons,ih]; omega

theorem interleave_coefficients (u v : List Nat) (hu : Coefficients u) (hv : Coefficients v) :
    Coefficients (interleave u v) := by
  induction u generalizing v with
  | nil => simpa only [interleave] using hv
  | cons a u ih =>
    cases v with
    | nil => exact hu
    | cons b v =>
      have ht:=ih v (fun x hx=>hu x (by simp [hx])) (fun x hx=>hv x (by simp [hx]))
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hu x (by simp)
      · rcases List.mem_cons.mp hx with rfl|hx
        · exact hv x (by simp)
        · exact ht x hx

theorem interleave_moment (u v : List Nat)
    (hlen : u.length=v.length ∨ u.length=v.length+1) :
    moment (interleave u v)=(altSum u,altSum v) := by
  induction u generalizing v with
  | nil =>
    have hv : v=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_nil] at hlen; omega
    subst v
    rfl
  | cons a u ih =>
    cases v with
    | nil =>
      have hu : u=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons,List.length_nil] at hlen; omega
      subst u
      simp [interleave,moment,altSum]
    | cons b v =>
      have hl : u.length=v.length ∨ u.length=v.length+1 := by
        simp only [List.length_cons] at hlen
        omega
      simp only [interleave,moment,ih v hl,altSum]

theorem moment_integer_rectangle (j : Nat) (e o : Int) :
    (∃ w,w.length=j ∧ Coefficients w ∧ moment w=(e,o)) ↔
    (lower ((j+1)/2)≤e ∧ e≤lower ((j+1)/2)+18*(((j+1)/2:Nat):Int)) ∧
    (lower (j/2)≤o ∧ o≤lower (j/2)+18*((j/2:Nat):Int)) := by
  constructor
  · rintro ⟨w,hlen,hc,hm⟩
    have hs:=splitWord_lengths w
    have hp:=splitWord_coefficients w hc
    have he:=altSum_bounds (splitWord w).1 hp.1
    have ho:=altSum_bounds (splitWord w).2 hp.2
    rw [hs.1,hlen] at he
    rw [hs.2,hlen] at ho
    have hh:=moment_split w
    rw [hm] at hh
    have h1:=congrArg Prod.fst hh
    have h2:=congrArg Prod.snd hh
    dsimp only at h1 h2
    rw [h1,h2]
    exact ⟨he,ho⟩
  · rintro ⟨he,ho⟩
    obtain ⟨u,hu,hcu,heu⟩:=realize_interval ((j+1)/2) e he
    obtain ⟨v,hv,hcv,hov⟩:=realize_interval (j/2) o ho
    refine ⟨interleave u v,?_,interleave_coefficients u v hcu hcv,?_⟩
    · rw [interleave_length,hu,hv]
      omega
    · rw [interleave_moment u v (by rw [hu,hv]; omega),heu,hov]

theorem moment_residue_rectangle (j : Nat) (e o : Int) :
    (∃ w,w.length=j ∧ Coefficients w ∧
      (moment w).1%101=e ∧ (moment w).2%101=o) ↔
    e∈scalarResidues ((j+1)/2) ∧ o∈scalarResidues (j/2) := by
  constructor
  · rintro ⟨w,hlen,hc,he,ho⟩
    have hl:=splitWord_lengths w
    have hp:=splitWord_coefficients w hc
    have hm:=moment_split w
    refine ⟨(mem_scalarResidues _ _).mpr ⟨(splitWord w).1,by rw [hl.1,hlen],hp.1,?_⟩,
      (mem_scalarResidues _ _).mpr ⟨(splitWord w).2,by rw [hl.2,hlen],hp.2,?_⟩⟩
    · simpa only [hm] using he
    · simpa only [hm] using ho
  · rintro ⟨he,ho⟩
    obtain ⟨u,hu,hcu,heu⟩:=(mem_scalarResidues _ _).mp he
    obtain ⟨v,hv,hcv,hov⟩:=(mem_scalarResidues _ _).mp ho
    refine ⟨interleave u v,?_,interleave_coefficients u v hcu hcv,?_,?_⟩
    · rw [interleave_length,hu,hv]
      omega
    · rw [interleave_moment u v (by rw [hu,hv]; omega)]
      exact heu
    · rw [interleave_moment u v (by rw [hu,hv]; omega)]
      exact hov

end PaperPhysical101
