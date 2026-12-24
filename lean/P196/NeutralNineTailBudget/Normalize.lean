import P196.NeutralNineTailBudget.Basic

/-! Exact full-window tail formulae. Existing constant-block normalizations
are reused. This draft awaits compilation and official replay. -/
namespace NeutralNineTailBudget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem nine_exit (n c : Nat) (hc : c≤1) :
    exitCarry (List.replicate n 9) c=c :=
  exit_rep 9 c n (by omega)

theorem nine_digits (n c : Nat) (hc : c≤1) :
    digits (List.replicate n 9) c=List.replicate n (9*(1-c)) := by
  have hd : (9+c)%10=9*(1-c) := by omega
  simpa only [hd] using digits_rep 9 c n (by omega)

theorem nine_aligned (n c : Nat) (hc : c≤1) :
    aligned (List.replicate n 9) c (1-c)=List.replicate n 9 := by
  have hb : 1-c≤1 := by omega
  have hd : 9*(1-c)+9*(1-(1-c))=9 := by omega
  simp only [NeutralRunInverse.aligned,List.reverse_replicate,nine_digits n c hc,
    nine_digits n (1-c) hb,List.zipWith_replicate',hd]

/-- The odd complete window preserves an already neutral suffix; its final
synthetic output cell is retained in this equality. -/
theorem odd_suffix_window (A : List Nat) (l c n : Nat) (hc : c≤1)
    (hA : exitCarry A l=c) :
    window (A++List.replicate n 9) l (1-c)
      [9*(1-c)] [] [9*c] =
        aligned A l (1-c)++List.replicate (n+1) 9 := by
  have hb : 1-c≤1 := by omega
  have hd : 9*(1-c)+9*c=9 := by omega
  rw [odd_window,aligned_append,List.reverse_replicate,nine_exit n (1-c) hb,
    hA,nine_aligned n c hc]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left,hd,List.append_assoc]
  rw [← List.replicate_succ']

/-- This decomposition specializes the established even-window recursion;
the prefix output and its boundary digit are computed, not selected ports. -/
private theorem even_prefix_split (P T : List Nat) (l h L v : Nat) :
    ∃ B b, B.length=P.length ∧
      window (P++T) l h [L] [v] [] =
        B++window T (exitCarry P l) h [L] [b] [] := by
  induction P generalizing l v with
  | nil => exact ⟨[],v,rfl,rfl⟩
  | cons a P ih =>
      obtain ⟨B,b,hl,hw⟩ := ih ((a+l)/10) ((a+exitCarry (P++T).reverse h)%10)
      refine ⟨((a+l)%10+v)::B,b,by simp [hl],?_⟩
      rw [List.cons_append,NeutralEvenBarrier.window_cons,hw]
      rfl

/-- The high digit of the rightmost non-nine coefficient meets the low
digit of the following neutral cell because the actual even window shifts
the high normalization by one position. -/
theorem even_tail_window (x l c n b : Nat) (hc : c≤1)
    (hreset : (x+l)/10=c) :
    window (x::List.replicate n 9) l (1-c) [9*(1-c)] [b] [] =
      [(x+l)%10+b,9*(1-c)+(x+(1-c))%10]++List.replicate n 9 := by
  have hb : 1-c≤1 := by omega
  have hdouble : 1-(1-c)=c := by omega
  have hsum : 9*(1-c)+9*c=9 := by omega
  have hlo : digits (x::List.replicate n 9) l++[9*(1-c)] =
      (x+l)%10::(9*(1-c))::List.replicate n (9*(1-c)) := by
    simp only [digits,hreset,nine_digits n c hc,List.cons_append]
    rw [← List.replicate_succ',List.replicate_succ]
  have hhi : [b]++((digits (x::List.replicate n 9).reverse (1-c)).reverse++[]) =
      b::(x+(1-c))%10::List.replicate n (9*c) := by
    simp only [List.reverse_cons,List.reverse_replicate,digits_append,
      nine_digits n (1-c) hb,nine_exit n (1-c) hb,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.append_nil,
      List.singleton_append,List.reverse_replicate,hdouble]
  rw [window,hlo,hhi]
  simp only [List.zipWith_cons_cons,List.zipWith_replicate',hsum,List.cons_append,
    List.nil_append]

theorem even_nines_window (n c b : Nat) (hc : c≤1) :
    window (List.replicate n 9) c (1-c) [9*(1-c)] [b] [] =
      (9*(1-c)+b)::List.replicate n 9 := by
  have hb : 1-c≤1 := by omega
  have hdouble : 1-(1-c)=c := by omega
  have hsum : 9*(1-c)+9*c=9 := by omega
  unfold window
  simp only [nine_digits n c hc,List.reverse_replicate,
    nine_digits n (1-c) hb,hdouble,List.append_nil,List.singleton_append]
  rw [← List.replicate_succ',List.replicate_succ]
  simp only [List.zipWith_cons_cons,List.zipWith_replicate',hsum]

def oppositeBand (x : Nat) : Nat := if x<9 then x+10 else x-10

theorem oppositeBand_scalar (x l : Nat) (hx : x≤18) (hn : x≠9) (hl : l≤1) :
    let c := (x+l)/10
    c≤1 ∧ 9*(1-c)+(x+(1-c))%10=oppositeBand x ∧
      oppositeBand x≠9 ∧ oppositeBand x≤18 := by
  dsimp only
  unfold oppositeBand
  split <;> omega

/-- Full actual raw output around an arbitrary final non-nine coefficient.
The formula is uniform in the whole preceding source word. -/
theorem even_nonnine_window (A : List Nat) (x n l b : Nat)
    (hA : bounded A) (hx : x≤18) (hn : x≠9) (hl : l≤1) :
    let Q := A++x::List.replicate n 9
    let c := exitCarry Q l
    ∃ B, B.length=A.length+1 ∧
      window Q l (1-c) [9*(1-c)] [b] [] =
        B++[oppositeBand x]++List.replicate n 9 := by
  dsimp only
  have ha := exit_bound A l hl hA
  let c := (x+exitCarry A l)/10
  have hs := oppositeBand_scalar x (exitCarry A l) hx hn ha
  have hc : c≤1 := hs.1
  have he : exitCarry (A++x::List.replicate n 9) l=c := by
    rw [exit_append]
    change exitCarry (List.replicate n 9) c=c
    exact nine_exit n c hc
  rw [he]
  obtain ⟨B,v,hB,hw⟩ := even_prefix_split A (x::List.replicate n 9)
    l (1-c) (9*(1-c)) b
  rw [even_tail_window x (exitCarry A l) c n v hc rfl,hs.2.1] at hw
  refine ⟨B++[(x+exitCarry A l)%10+v],?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,hB]
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw

#print axioms odd_suffix_window
#print axioms even_nonnine_window
end NeutralNineTailBudget
