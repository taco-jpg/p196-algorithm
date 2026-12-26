import P196.Certificates.Graphs.BoundedTemplateGraph.Edges
import P196.Bands.MultiBand.IndependentPhases.Model

/-! The finite graph retains the actual original carry/fold transition
and exact normalized-word palindrome test, even for syntactic states
without an ordinary integer realization. -/

namespace PaperBoundedTemplateGraph

open Agent109 Agent109.Cert

def independent (s : State) : PaperIndependentPhases.State := ⟨s.c,18-s.c,s.B,s.A,s.C⟩

theorem independent_valid (b : Nat) (s : State) (hs : Vertex b s) : (independent s).Valid :=
  ⟨hs.1,complement_phase s.c hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩

theorem independent_word (s : State) (G H : Nat) :
    (independent s).word G H = template s.c s.B s.A s.C G H := by
  simp only [independent, PaperIndependentPhases.State.word, PaperMultiBand.wrap,
    template, List.append_assoc]

theorem independent_gamma (s : State) (hc : Phase s.c) :
    (independent s).gamma = gam s := by
  simp only [independent, PaperIndependentPhases.State.gamma, Agent2Exterior.overflow,
    gam, data, PaperMultiBand.norm_agrees,
    PaperMultiBand.kOf_eq_div s.c (by have hh := hc.2.1; omega)]

theorem independent_test (s : State) (hc : Phase s.c) :
    (independent s).StepPal ↔ StepPal s.c s.B s.A s.C := by
  unfold PaperIndependentPhases.State.StepPal
  rw [independent_gamma s hc]
  simp only [independent, PaperMultiBandSafety.outerRight, PaperMultiBandSafety.outerLeft,
    PaperMultiBandSafety.innerRight, PaperMultiBandSafety.innerLeft, PaperMultiBand.coreDigits,
    PaperMultiBand.entrance, StepPal, gam, data, u0, u1, u2, u3]
  by_cases hg : (norm s.B.reverse (kOf s.c)).2 = 0 <;>
    simp only [hg, if_true, if_false, List.nil_append]

/-- The original finite StepPal test is exact for every legal syntactic
state, independently of band lengths and without a realization premise. -/
theorem normalized_palindrome_iff (b : Nat) (s : State) (hs : Vertex b s)
    (G H : Nat) (hG : 2 ≤ G) (hH : 2 ≤ H) :
    (normalize (template s.c s.B s.A s.C G H) 0).reverse =
      normalize (template s.c s.B s.A s.C G H) 0 ↔ StepPal s.c s.B s.A s.C := by
  rw [←independent_word s G H,
    PaperIndependentPhases.State.normalized_palindrome (independent s)
      (independent_valid b s hs) G H hG hH, independent_test s hs.1]

theorem edge_normalized_nonpalindrome (b : Nat) (s t : State) (z : Trims)
    (he : Edge b s t z) (G H : Nat) (hG : 2 ≤ G) (hH : 2 ≤ H) :
    (normalize (template s.c s.B s.A s.C G H) 0).reverse ≠
      normalize (template s.c s.B s.A s.C G H) 0 := by
  intro hp
  exact he.2.2.2 ((normalized_palindrome_iff b s he.1 G H hG hH).mp hp)

theorem edge_word_step (b : Nat) (s t : State) (z : Trims)
    (he : Edge b s t z) (g h : Nat) :
    stepWord (template s.c s.B s.A s.C (g+2) (h+2)) =
      template t.c t.B t.A t.C (g+gam s+z.j+z.j1) (h+gam s+z.j2+z.k) := by
  rw [stepWord_template s.c s.B s.A s.C g h he.1.1 he.1.2.1 he.1.2.2.1 he.1.2.2.2.1]
  rw [he.2.2.1.1, he.2.2.1.2.1, he.2.2.1.2.2.1, he.2.2.1.2.2.2, template_trim]
  rfl

theorem edge_signed_update (s : State) (z : Trims) (g h : Nat) :
    ((g+gam s+z.j+z.j1 : Nat) : Int) = ((g+2 : Nat) : Int)+gainG s z ∧
    ((h+gam s+z.j2+z.k : Nat) : Int) = ((h+2 : Nat) : Int)+gainH s z := by
  simp only [gainG, gainH, Int.natCast_add]
  constructor <;> omega

theorem edge_ordinary_step (b : Nat) (s t : State) (z : Trims)
    (he : Edge b s t z) (n g h : Nat)
    (hn : pairWord n = template s.c s.B s.A s.C (g+2) (h+2)) :
    pairWord (Lychrel196.step n) =
      template t.c t.B t.A t.C (g+gam s+z.j+z.j1) (h+gam s+z.j2+z.k) := by
  rw [Compat.step_eq, pairWord_step, hn, edge_word_step b s t z he g h]

theorem edge_ordinary_nonpalindrome (b : Nat) (s t : State) (z : Trims)
    (he : Edge b s t z) (n G H : Nat) (hG : 2 ≤ G) (hH : 2 ≤ H)
    (hn : pairWord n = template s.c s.B s.A s.C G H) :
    ¬Lychrel196.Palindrome (Lychrel196.step n) := by
  rw [Compat.palindrome_eq, Compat.step_eq, step_palindrome_iff, hn]
  exact edge_normalized_nonpalindrome b s t z he G H hG hH

end PaperBoundedTemplateGraph
