import P196.DigitCarry.Centres.ThreeRun.Normalize

/-! REPORT_205 D1: both directional carry bits and the exact contribution
of a positive run, including singleton and neutral runs. -/

namespace PaperRunRewrite

open Agent109

def f (s a : Nat) : Nat := (s+a)/10
def g (s a : Nat) : Nat := (s+a)%10

structure Run where
  symbol : Nat
  extra : Nat
  deriving DecidableEq, Repr

def Run.word (r : Run) : Word := List.replicate (r.extra+1) r.symbol

def word : List Run → Word
  | [] => []
  | r::rs => r.word ++ word rs

def Good (rs : List Run) : Prop := ∀ r∈rs, r.symbol≤18

theorem f_bit (s a : Nat) (hs : s≤18) (ha : a≤1) : f s a≤1 := by
  unfold f; omega

theorem f_reset (s a : Nat) (hs : s≤18) (hn : s≠9) (ha : a≤1) :
    f s a=kOf s := by
  unfold f kOf
  split <;> omega

theorem f_nine (a : Nat) (ha : a≤1) : f 9 a=a := by unfold f; omega

theorem g_nine (a : Nat) (ha : a≤1) : g 9 a=9*(1-a) := by
  unfold g
  omega

theorem neutral_sum (a b : Nat) (ha : a≤1) (hb : b≤1) :
    g 9 a+g 9 b=18-9*(a+b) := by
  rw [g_nine a ha,g_nine b hb]
  omega

theorem g_stable (s : Nat) (hs : s≤18) : g s (kOf s)=tOf s := by
  unfold g tOf kOf
  split <;> omega

theorem g_entrance (s a : Nat) (hs : s≤18) (hn : s≠9) (ha : a≤1) :
    g s a=s+a-10*kOf s := by
  unfold g kOf
  split <;> omega

def runDigits (r : Run) (a : Nat) : Word :=
  if r.symbol=9 then List.replicate (r.extra+1) (g 9 a)
  else g r.symbol a :: List.replicate r.extra (tOf r.symbol)

theorem norm_run (r : Run) (a : Nat) (hr : r.symbol≤18) (ha : a≤1) :
    norm r.word a=(runDigits r a,f r.symbol a) := by
  by_cases hn : r.symbol=9
  · simpa only [Run.word,runDigits,hn,if_pos rfl,f_nine a ha,g] using
      PaperThreeRun.norm_nine (r.extra+1) a ha
  · rw [Run.word,norm_band r.symbol r.extra a hr hn ha,
      runDigits,if_neg hn,f_reset r.symbol a hr hn ha,g_entrance r.symbol a hr hn ha]

theorem runDigits_length (r : Run) (a : Nat) :
    (runDigits r a).length=r.extra+1 := by
  unfold runDigits
  split <;> simp

theorem runDigits_head (r : Run) (a : Nat) :
    (runDigits r a).headD 0=g r.symbol a := by
  unfold runDigits
  split
  · rename_i h
    simp [List.replicate_succ,h]
  · rfl

theorem runDigits_ne_nil (r : Run) (a : Nat) : runDigits r a≠[] := by
  intro h
  have hh:=runDigits_length r a
  rw [h,List.length_nil] at hh
  omega

def runBulk (r : Run) (a b : Nat) : Nat :=
  if r.symbol=9 then 18-9*(a+b) else 2*tOf r.symbol

def runFold (r : Run) (a b : Nat) : Word :=
  if r.symbol=9 then List.replicate (r.extra+1) (18-9*(a+b))
  else if r.extra=0 then [g r.symbol a+g r.symbol b]
  else [g r.symbol a+tOf r.symbol] ++
    List.replicate (r.extra-1) (2*tOf r.symbol) ++ [tOf r.symbol+g r.symbol b]

theorem run_fold (r : Run) (a b : Nat) (ha : a≤1) (hb : b≤1) :
    zipAdd (runDigits r a) (runDigits r b).reverse=runFold r a b := by
  by_cases hn : r.symbol=9
  · simp only [runDigits,runFold,hn,ite_true,List.reverse_replicate,
      zipAdd_replicate,neutral_sum a b ha hb]
  · simp only [runDigits,runFold,hn,if_false]
    cases he : r.extra with
    | zero => simp [zipAdd]
    | succ m =>
      simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,if_false,
        Nat.add_sub_cancel,List.reverse_cons,List.reverse_replicate]
      have hz := zipAdd_append [g r.symbol a] (List.replicate m (tOf r.symbol)++[tOf r.symbol])
        [tOf r.symbol] (List.replicate m (tOf r.symbol)++[g r.symbol b]) (by rfl)
      rw [zipAdd_append (List.replicate m (tOf r.symbol)) [tOf r.symbol]
        (List.replicate m (tOf r.symbol)) [g r.symbol b] (by simp),zipAdd_replicate] at hz
      simp only [List.singleton_append,zipAdd,List.nil_append] at hz
      have ht : tOf r.symbol+tOf r.symbol=2*tOf r.symbol := by omega
      simpa only [← List.replicate_succ',List.replicate_succ,ht,
        List.singleton_append] using hz

def overlap (D E : Word) : Word := zipAdd D.tail E.dropLast

theorem run_bonds (r : Run) (a b : Nat) (ha : a≤1) (hb : b≤1) :
    overlap (runDigits r a) (runDigits r b).reverse=
      List.replicate r.extra (runBulk r a b) := by
  by_cases hn : r.symbol=9
  · simp only [runDigits,runBulk,hn,ite_true,List.reverse_replicate,overlap]
    rw [List.replicate_succ (a:=g 9 a),List.tail_cons,
      List.replicate_succ' (a:=g 9 b),List.dropLast_concat,
      zipAdd_replicate,neutral_sum a b ha hb]
  · simp only [runDigits,runBulk,hn,if_false,overlap,List.tail_cons,
      List.reverse_cons,List.reverse_replicate,List.dropLast_concat,zipAdd_replicate]
    congr 1
    omega

theorem word_bounded (rs : List Run) (h : Good rs) : Bounded (word rs) := by
  induction rs with
  | nil => simp [word,Bounded]
  | cons r rs ih =>
      intro s hs
      simp only [word,Run.word,List.mem_append,List.mem_replicate] at hs
      rcases hs with hs|hs
      · exact hs.2 ▸ h r (by simp)
      · exact ih (fun t ht=>h t (by simp [ht])) s hs

theorem word_ne_nil (r : Run) (rs : List Run) : word (r::rs)≠[] := by
  simp [word,Run.word,List.replicate_eq_nil_iff]

theorem word_length (rs : List Run) :
    (word rs).length=(rs.map (fun r=>r.extra+1)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [word,Run.word,ih]

end PaperRunRewrite

#print axioms PaperRunRewrite.norm_run
#print axioms PaperRunRewrite.run_fold
#print axioms PaperRunRewrite.run_bonds
