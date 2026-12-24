import P196.FoldedDFAMonitor.Native22CoreFacts.Assembly
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part00
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part01
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part02
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part03
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part04
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part05
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part06
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part07
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part08
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part09
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part10
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part11
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part12
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part13
import P196.FoldedDFAMonitor.Native22CoreFacts.Base.Part14
import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def reusedWords : List Word :=
  Base.Part00.words ++
  Base.Part01.words ++
  Base.Part02.words ++
  Base.Part03.words ++
  Base.Part04.words ++
  Base.Part05.words ++
  Base.Part06.words ++
  Base.Part07.words ++
  Base.Part08.words ++
  Base.Part09.words ++
  Base.Part10.words ++
  Base.Part11.words ++
  Base.Part12.words ++
  Base.Part13.words ++
  Base.Part14.words

private theorem append_all {α : Type} {P : α → Prop} {xs ys : List α}
    (hx : ∀ a ∈ xs, P a) (hy : ∀ a ∈ ys, P a) : ∀ a ∈ xs ++ ys, P a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hx a h
  · exact hy a h

theorem reused_words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ reusedWords, ¬ M.accepts w := by
  exact (append_all (append_all (append_all (append_all (append_all (append_all (append_all (append_all (append_all (append_all (append_all (append_all (append_all (append_all (Base.Part00.words_rejected M hc hs) (Base.Part01.words_rejected M hc hs)) (Base.Part02.words_rejected M hc hs)) (Base.Part03.words_rejected M hc hs)) (Base.Part04.words_rejected M hc hs)) (Base.Part05.words_rejected M hc hs)) (Base.Part06.words_rejected M hc hs)) (Base.Part07.words_rejected M hc hs)) (Base.Part08.words_rejected M hc hs)) (Base.Part09.words_rejected M hc hs)) (Base.Part10.words_rejected M hc hs)) (Base.Part11.words_rejected M hc hs)) (Base.Part12.words_rejected M hc hs)) (Base.Part13.words_rejected M hc hs)) (Base.Part14.words_rejected M hc hs))

theorem base_words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :
    ∀ i, i < baseCount → ¬ M.accepts (wordAt i) := by
  intro i hi
  change i < 935 at hi
  by_cases h0 : i < 64
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part00.words)
      0 64 Base.Part00.word_index_mem i (by omega) (by omega)
    exact Base.Part00.words_rejected M hc hs _ hm
  by_cases h1 : i < 128
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part01.words)
      64 64 Base.Part01.word_index_mem i (by omega) (by omega)
    exact Base.Part01.words_rejected M hc hs _ hm
  by_cases h2 : i < 192
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part02.words)
      128 64 Base.Part02.word_index_mem i (by omega) (by omega)
    exact Base.Part02.words_rejected M hc hs _ hm
  by_cases h3 : i < 256
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part03.words)
      192 64 Base.Part03.word_index_mem i (by omega) (by omega)
    exact Base.Part03.words_rejected M hc hs _ hm
  by_cases h4 : i < 320
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part04.words)
      256 64 Base.Part04.word_index_mem i (by omega) (by omega)
    exact Base.Part04.words_rejected M hc hs _ hm
  by_cases h5 : i < 384
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part05.words)
      320 64 Base.Part05.word_index_mem i (by omega) (by omega)
    exact Base.Part05.words_rejected M hc hs _ hm
  by_cases h6 : i < 448
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part06.words)
      384 64 Base.Part06.word_index_mem i (by omega) (by omega)
    exact Base.Part06.words_rejected M hc hs _ hm
  by_cases h7 : i < 512
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part07.words)
      448 64 Base.Part07.word_index_mem i (by omega) (by omega)
    exact Base.Part07.words_rejected M hc hs _ hm
  by_cases h8 : i < 576
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part08.words)
      512 64 Base.Part08.word_index_mem i (by omega) (by omega)
    exact Base.Part08.words_rejected M hc hs _ hm
  by_cases h9 : i < 640
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part09.words)
      576 64 Base.Part09.word_index_mem i (by omega) (by omega)
    exact Base.Part09.words_rejected M hc hs _ hm
  by_cases h10 : i < 704
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part10.words)
      640 64 Base.Part10.word_index_mem i (by omega) (by omega)
    exact Base.Part10.words_rejected M hc hs _ hm
  by_cases h11 : i < 768
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part11.words)
      704 64 Base.Part11.word_index_mem i (by omega) (by omega)
    exact Base.Part11.words_rejected M hc hs _ hm
  by_cases h12 : i < 832
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part12.words)
      768 64 Base.Part12.word_index_mem i (by omega) (by omega)
    exact Base.Part12.words_rejected M hc hs _ hm
  by_cases h13 : i < 896
  · have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part13.words)
      832 64 Base.Part13.word_index_mem i (by omega) (by omega)
    exact Base.Part13.words_rejected M hc hs _ hm
  have hm := finite_block_apply (fun n => wordAt n ∈ Base.Part14.words)
    896 39 Base.Part14.word_index_mem i (by omega) (by omega)
  exact Base.Part14.words_rejected M hc hs _ hm

#print axioms reused_words_rejected
#print axioms base_words_rejected
end Agent104.DFASafety.Native22CoreFacts
