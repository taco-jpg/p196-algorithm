import UniversalProfiles
import PreimageClosure
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.FoldCompletion
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.BooleanAssignment

/-! Eliminate arbitrary dependence of the terminal mask on the exact pair
count. A finite layer records the set of joint prefix states realized at
that length, the legal final entries and whether the layer is empty-width.
A representative count per layer suffices, without a period estimate. -/
namespace Fusion196.CountLayers
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.NativeEncodingCompleteness Agent104.DFASafety.MonitorProof
open Fusion196.UniversalProfiles Fusion196.TerminalSaturation
open Fusion196.PrefixHorizon Fusion196.PreimageClosure
open Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

variable {N : Nat} (M : DFA N) (P : Nat → Cell N → Prop)

def Good (n : Nat) (q : Nat → Nat) : Prop :=
  (∀ i, i < n → q i ≤ 18) ∧ (0 < n → 0 < q 0)

abbrev tracks := (nodes (higher (reader M))).length

def Available (n : Nat) (a : Fin N) (b : Fin (tracks M)) : Prop :=
  ∃ q, Good n q ∧ M.run M.start (takeQ q n) = a ∧
    (pull M).run (pull M).start (takeQ q n) = b

abbrev Layer := Bool × (Fin N → Fin (tracks M) → Bool) × (Fin N → Fin 11 → Bool)

noncomputable def layer (n : Nat) : Layer M :=
  (decide (n = 0), fun a b => decide (Available M n a b),
    fun a c => decide (P n (a,decodeCenter c)))

theorem listed_pair {A B : Type} (ha : Listed A) (hb : Listed B) : Listed (A × B) := by
  obtain ⟨xs,hx⟩ := ha
  obtain ⟨ys,hy⟩ := hb
  exact ⟨cross xs ys, fun z => cross_in (hx z.1) (hy z.2)⟩

theorem listed_layer : Listed (Layer M) := by
  have h : Listed Bool := ⟨[false,true], by intro b; cases b <;> simp⟩
  have h1 := listed_functions (listed_fin (tracks M)) h false
  have h2 := listed_functions (listed_fin 11) h false
  exact listed_pair h (listed_pair
    (listed_functions (listed_fin N) h1 (fun _ => false))
    (listed_functions (listed_fin N) h2 (fun _ => false)))

theorem avail_eq {n m : Nat} (h : layer M P n = layer M P m)
    (a : Fin N) (b : Fin (tracks M)) : Available M n a b → Available M m a b := by
  intro ha
  have he : decide (Available M n a b) = decide (Available M m a b) :=
    congrArg (fun z : Layer M => z.2.1 a b) h
  exact of_decide_eq_true (he.symm.trans (decide_eq_true ha))

theorem mask_eq {n m : Nat} (h : layer M P n = layer M P m)
    (c : Cell N) (hc : Encoding.CenterValid c.2) : P n c → P m c := by
  let i : Fin 11 := ⟨Encoding.centerCode c.2, Encoding.centerCode_lt _ hc⟩
  have he : decide (P n (c.1,decodeCenter i)) = decide (P m (c.1,decodeCenter i)) :=
    congrArg (fun z : Layer M => z.2.2 c.1 i) h
  have hd : decodeCenter i = c.2 := decodeCenter_code _ hc
  rw [hd] at he
  intro ha
  exact of_decide_eq_true (he.symm.trans (decide_eq_true ha))

noncomputable def rep (z : Layer M) : Nat :=
  if h : ∃ n, layer M P n = z then Classical.choose h else 0

theorem rep_layer (n : Nat) : layer M P (rep M P (layer M P n)) = layer M P n := by
  have h : ∃ m, layer M P m = layer M P n := ⟨n,rfl⟩
  unfold rep
  rw [dif_pos h]
  exact Classical.choose_spec h

noncomputable def tick (z : Layer M) : Layer M := layer M P (rep M P z + 1)

noncomputable def clock : Nat → Layer M
  | 0 => layer M P 0
  | i+1 => tick M P (clock i)

noncomputable def count (i : Nat) := rep M P (clock M P i)

theorem count_zero : count M P 0 = 0 := by
  have he : decide (count M P 0 = 0) = decide ((0:Nat) = 0) :=
    congrArg Prod.fst (rep_layer M P 0)
  exact of_decide_eq_true he

theorem count_step (n : Nat) :
    layer M P (count M P (n+1)) = layer M P (count M P n + 1) :=
  rep_layer M P (count M P n + 1)

theorem count_ne {n : Nat} (hn : n ≠ 0) : count M P n ≠ 0 := by
  intro h0
  cases n with
  | zero => exact hn rfl
  | succ n =>
      have h := count_step M P n
      rw [h0] at h
      have e : decide ((0:Nat) = 0) = decide (count M P n + 1 = 0) := congrArg Prod.fst h
      simp at e

theorem realize_prefix (n : Nat) (q : Nat → Nat) (hq : Good n q) :
    Available M (count M P n) (M.run M.start (takeQ q n))
      ((pull M).run (pull M).start (takeQ q n)) := by
  induction n with
  | zero =>
      rw [count_zero]
      exact ⟨q,hq,rfl,rfl⟩
  | succ n ih =>
      have hp : Good n q := ⟨fun i hi => hq.1 i (by omega),fun _ => hq.2 (by omega)⟩
      obtain ⟨r,hr,hx,hy⟩ := ih hp
      let m := count M P n
      let f := fun i => if i < m then r i else q n
      have he : takeQ f m = takeQ r m := by
        unfold takeQ
        congr 1
        funext i
        exact if_pos i.isLt
      have hl : f m = q n := if_neg (Nat.lt_irrefl _)
      apply avail_eq M P (count_step M P n).symm
      refine ⟨f,?_,?_,?_⟩
      · change Good (m+1) f
        constructor
        · intro i hi
          by_cases h : i < m
          · simpa only [f,if_pos h] using hr.1 i h
          · rw [show i=m by omega,hl]
            exact hq.1 n (by omega)
        · intro _
          by_cases h : 0 < m
          · simpa only [f, if_pos h] using hr.2 h
          · have hn : n = 0 := by
              apply Classical.byContradiction
              intro hne
              exact h (Nat.pos_of_ne_zero (count_ne M P hne))
            simpa only [f,if_neg h,hn] using hq.2 (by omega)
      · change M.run M.start (takeQ f (m+1)) = M.run M.start (takeQ q (n+1))
        have hfa : takeQ f (m+1) = takeQ f m ++ [f m] := ofFn_append_last f m
        have hqa : takeQ q (n+1) = takeQ q n ++ [q n] := ofFn_append_last q n
        rw [hfa,hqa,he,hl,DFA.run_append,DFA.run_append]
        exact congrArg (fun z => M.run z [q n]) hx
      · let A := pull M
        change A.run A.start (takeQ f (m+1)) = A.run A.start (takeQ q (n+1))
        have hfa : takeQ f (m+1) = takeQ f m ++ [f m] := ofFn_append_last f m
        have hqa : takeQ q (n+1) = takeQ q n ++ [q n] := ofFn_append_last q n
        rw [hfa,hqa,he,hl,DFA.run_append,DFA.run_append]
        exact congrArg (fun z => A.run z [q n]) hy


def outputRow (L : Nat) (q : Nat → Nat) : Word :=
  foldPrefix (nextWidth q L) (nextColumns q L)

def extra (c d : Option Nat) : Nat := if c.isSome && d.isNone then 1 else 0

theorem output_count (L : Nat) (q : Nat → Nat) :
    nextWidth q L / 2 = L/2 + extra (inputCenter L q) (outputRow L q).center := by
  by_cases hg : carry q L = 0 <;> by_cases he : L % 2 = 0 <;>
    by_cases hp : (L+1) % 2 = 0 <;>
    simp [outputRow,extra,foldPrefix,inputCenter,nextWidth,hg,he,hp] <;> omega

/-- Each actual arithmetic row can be read at the representative count.
This preserves both terminal cells, the exact bad test and the extra pair. -/
theorem simulate (L : Nat) (q : Nat → Nat) (had : Admissible L q) :
    ∃ J r, Admissible J r ∧ J/2 = count M P (L/2) ∧
      cell M (foldPrefix J r) = cell M (foldPrefix L q) ∧
      (BadWord J r ↔ BadWord L q) ∧
      cell M (outputRow J r) = cell M (outputRow L q) ∧
      layer M P (nextWidth r J / 2) = layer M P (count M P (nextWidth q L / 2)) := by
  have hp : Good (L/2) q :=
    ⟨fun i hi => had.2.2.1 i (by omega),fun _ => had.2.1⟩
  obtain ⟨f,hf,hx,hy⟩ := realize_prefix M P _ q hp
  let m := count M P (L/2)
  have hz : m = 0 → 0 < (inputCenter L q).getD 0 := by
    intro hm
    have hk : L/2 = 0 := by
      apply Classical.byContradiction
      exact fun hn => count_ne M P hn hm
    have hl := had.1
    have h1 : L % 2 ≠ 0 := by omega
    simpa only [inputCenter,if_neg h1,hk,Option.getD_some] using had.2.1
  obtain ⟨J,r,hr,hw⟩ := bounded_prefix_completion m f (inputCenter L q) hf.1 hf.2
    (admissible_inputCenter_valid L q had) hz
  have hj : J/2 = m := by
    have hl := congrArg (fun w : Word => w.pairs.length) hw
    simpa only [foldPrefix,inputPairs,List.length_ofFn] using hl
  have hpair : takeQ r (J/2) = takeQ f m := congrArg Word.pairs hw
  have hc : inputCenter J r = inputCenter L q := congrArg Word.center hw
  have he : cell M (foldPrefix J r) = cell M (foldPrefix L q) :=
    Prod.ext ((congrArg (M.run M.start) hpair).trans hx) hc
  let d := reader M
  have hscan : (higher d).scan (takeQ r (J/2)) = (higher d).scan (takeQ q (L/2)) := by
    rw [hpair]
    have h := congrArg (decode (higher d)) hy
    unfold pull at h
    rw [run_decode,run_decode] at h
    exact h
  have hbad : BadWord J r ↔ BadWord L q := by
    have h1 := (scan_actual d J r hr (J/2) (Nat.le_refl _)).1
    have h2 := (scan_actual d L q had (L/2) (Nat.le_refl _)).1
    have hm := h1.symm.trans ((congrArg Prod.fst hscan).trans h2)
    rw [← monitor_badWord_correspondence J r hr, ← monitor_badWord_correspondence L q had]
    change badTerminal (runMonitor (takeQ r (J/2))) (inputCenter J r) = true ↔
      badTerminal (runMonitor (takeQ q (L/2))) (inputCenter L q) = true
    rw [hm,hc]
  have hout : cell M (outputRow J r) = cell M (outputRow L q) := by
    change observe d (outputRow J r) = observe d (outputRow L q)
    unfold outputRow
    rw [← finish_actual d J r hr, ← finish_actual d L q had,hscan,hc]
  refine ⟨J,r,hr,hj,he,hbad,hout,?_⟩
  have hc' : (outputRow J r).center = (outputRow L q).center := congrArg Prod.snd hout
  rw [output_count J r,output_count L q,hc,hc',hj]
  unfold extra
  split
  · exact (count_step M P (L/2)).symm
  · rfl

theorem finite_reader :
    ∃ n, ∃ A : DFA n, ∀ w : Word, A.accepts w ↔ P (count M P w.pairs.length) (cell M w) := by
  let δ := fun (z : Layer M × Fin N) (a : Nat) => (tick M P z.1,M.step z.2 a)
  let root := (clock M P 0,M.start)
  have ht : ∀ (xs : List Nat) (i : Nat) (q : Fin N),
      xs.foldl δ (clock M P i,q) = (clock M P (i+xs.length),M.run q xs) := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons a xs ih =>
        intro i q
        change xs.foldl δ (clock M P (i+1),M.step q a) = _
        rw [ih,DFA.run_cons,List.length_cons,
          show i+1+xs.length=i+(xs.length+1) by omega]
  obtain ⟨n,B,read,he⟩ := realize (listed_pair (listed_layer M) (listed_fin N)) root δ
  let mask : Fin n → Option Nat → Bool :=
    fun i c => decide (P (rep M P (read i).1) ((read i).2,c))
  refine ⟨n,setFinal B mask,?_⟩
  intro w
  have h : read (B.run B.start w.pairs) =
      (clock M P w.pairs.length, M.run M.start w.pairs) := by
    rw [he]
    unfold root
    rw [ht, Nat.zero_add]
  rw [accepts_setFinal]
  unfold mask cell
  simp only [h, decide_eq_true_eq]
  rfl

theorem regularize_count
    (h0 : P 1 (cell M TerminalSaturation.seed))
    (hc : ∀ L q, Admissible L q → P (L/2) (cell M (foldPrefix L q)) →
      P (nextWidth q L / 2) (cell M (foldPrefix (nextWidth q L) (nextColumns q L))))
    (hs : ∀ L q, Admissible L q → P (L/2) (cell M (foldPrefix L q)) → ¬ BadWord L q) :
    ∃ n, ∃ A : DFA n, Closed A ∧ Safe A ∧ A.accepts ⟨[7],some 18⟩ := by
  obtain ⟨n,A,acc⟩ := finite_reader M P
  have ha (L : Nat) (q : Nat → Nat) :
      A.accepts (foldPrefix L q) ↔ P (count M P (L/2)) (cell M (foldPrefix L q)) := by
    rw [acc]
    simp only [foldPrefix, List.length_ofFn]
  refine ⟨n,A,?_,?_,?_⟩
  · intro L q had hin
    obtain ⟨J,r,hr,hj,he,_,ho,hout⟩ := simulate M P L q had
    have hi := (ha L q).mp hin
    rw [← hj, ← he] at hi
    have hn := hc J r hr hi
    change P _ (cell M (outputRow J r)) at hn
    rw [ho] at hn
    apply (ha _ _).mpr
    exact mask_eq M P hout (cell M (outputRow L q))
      (admissible_inputCenter_valid _ _ (NormalizationBridge.admissible_next q L had)) hn
  · intro L q had hin hb
    obtain ⟨J,r,hr,hj,he,hbad,_,_⟩ := simulate M P L q had
    have hi := (ha L q).mp hin
    rw [← hj, ← he] at hi
    exact hs J r hr hi (hbad.mpr hb)
  · apply (acc _).mpr
    have h := count_step M P 0
    rw [count_zero] at h
    exact mask_eq M P h.symm (cell M TerminalSaturation.seed)
      (show Encoding.CenterValid (some 18) by decide) h0

#print axioms avail_eq
#print axioms mask_eq
#print axioms realize_prefix
#print axioms simulate
#print axioms finite_reader
#print axioms regularize_count
end Fusion196.CountLayers
