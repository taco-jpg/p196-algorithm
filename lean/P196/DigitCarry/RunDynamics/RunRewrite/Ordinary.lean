import P196.DigitCarry.RunDynamics.RunRewrite.Interfaces
import P196.Dynamics.ProtectedFamilies.DigitSplit.Compatibility

/-! D1 for canonical ordinary integers. Every bound, symmetry fact and
overflow used by the rewrite is derived from the actual pair word. -/

namespace PaperRunRewrite

open Agent109

theorem good_of_bounded (rs : List Run) (h : Bounded (word rs)) : Good rs := by
  induction rs with
  | nil => simp [Good]
  | cons r rs ih =>
      have hr : r.symbol≤18:=h r.symbol (by simp [word,Run.word])
      have hs : Bounded (word rs):=fun s hs=>h s (by simp [word,hs])
      intro s hm
      rcases List.mem_cons.mp hm with he|he
      · simpa only [he] using hr
      · exact ih hs s he

/-- Any positive run decomposition of the complete ordinary pair word
obeys the paper's full rewrite, including the exact added digit. -/
theorem ordinary_run_rewrite (n : Nat) (rs : List Run) (hr : pairWord n=word rs) :
    pairWord (Lychrel196.step n)=rewrite rs := by
  have hb : Bounded (word rs):=hr ▸ bounded_pair_digits n
  have hs : (word rs).reverse=word rs := by
    rw [← hr,pairWord,pair,zipAdd_reverse _ _ (by simp),List.reverse_reverse,zipAdd_comm]
  rw [Agent109.Compat.step_eq,pairWord_step,hr,exact_run_rewrite rs (good_of_bounded rs hb) hs]

theorem ordinary_rewrite_width (n : Nat) (rs : List Run) (hr : pairWord n=word rs) :
    (pairWord (Lychrel196.step n)).length=
      (pairWord n).length+(norm (pairWord n) 0).2 := by
  rw [ordinary_run_rewrite n rs hr,hr]
  have hb : Bounded (word rs):=hr ▸ bounded_pair_digits n
  have hs : (word rs).reverse=word rs := by
    rw [← hr,pairWord,pair,zipAdd_reverse _ _ (by simp),List.reverse_reverse,zipAdd_comm]
  exact rewrite_length rs (good_of_bounded rs hb) hs

end PaperRunRewrite

#print axioms PaperRunRewrite.ordinary_run_rewrite
#print axioms PaperRunRewrite.ordinary_rewrite_width
