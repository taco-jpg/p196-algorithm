import P196.FoldedDFAMonitor.ActualPositiveSamples.Collection
import P196.FoldedDFAMonitor.Native22CoreFacts.ReusedFacts
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NativeAnchorNormalFormN

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

open Agent104.DFASafety.TwentyOneStateLowerBound

theorem selected_required_prefixes_eq {N : Nat} (M : DFA N) (hlabels : NativeAnchorLabelsN M) :
    ∀ e ∈ selectedRequiredPrefixes, (M.run M.start e.1).val = e.2 := by
  intro e he
  change e ∈ [([], 0), ([2, 15, 3], 1), ([2, 15], 2), ([1, 7, 11], 3), ([1, 7], 4), ([10, 6], 5), ([10], 6), ([18], 7), ([9, 3], 8), ([9], 9), ([18, 7], 10), ([4], 11), ([6], 12), ([7], 13), ([15], 14), ([1], 15), ([10, 6, 14], 16), ([9, 16], 17), ([5], 18), ([2, 15, 3, 2], 19)] at he
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨7, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨0, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨1, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨2, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨3, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨4, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨5, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨6, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨8, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨9, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨10, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨11, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨12, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨13, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨14, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨15, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨16, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨17, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨18, by decide⟩
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact hlabels ⟨19, by decide⟩
  cases he

private theorem exclusion00 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [8]).val ≠ 9 := by
  have hp : M.accepts ⟨[9] ++ [3], some 10⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[8] ++ [3], some 10⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [9] [8] [3] (some 10) hp hn
  have ha : (M.run M.start [9]).val = 9 := hlabels ⟨9, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact ha.trans he.symm

private theorem exclusion01 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10]).val ≠ 14 := by
  have hp : M.accepts ⟨[15] ++ [], some 16⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[6, 10] ++ [], some 16⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [15] [6, 10] [] (some 16) hp hn
  have ha : (M.run M.start [15]).val = 14 := hlabels ⟨14, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact ha.trans he.symm

private theorem exclusion02 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 13]).val ≠ 17 := by
  have hp : M.accepts ⟨[6, 13] ++ [], none⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[9, 16] ++ [], none⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 13] [9, 16] [] (none) hp hn
  have ha : (M.run M.start [9, 16]).val = 17 := hlabels ⟨17, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion03 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [13, 7]).val ≠ 17 := by
  have hp : M.accepts ⟨[13, 7] ++ [], none⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[9, 16] ++ [], none⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [13, 7] [9, 16] [] (none) hp hn
  have ha : (M.run M.start [9, 16]).val = 17 := hlabels ⟨17, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion04 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [9, 16, 7]).val ≠ 17 := by
  have hp : M.accepts ⟨[9, 16, 7] ++ [], none⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[9, 16] ++ [], none⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [9, 16, 7] [9, 16] [] (none) hp hn
  have ha : (M.run M.start [9, 16]).val = 17 := hlabels ⟨17, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion05 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [1, 7, 11, 10]).val ≠ 17 := by
  have hp : M.accepts ⟨[1, 7, 11, 10] ++ [], none⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[9, 16] ++ [], none⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [1, 7, 11, 10] [9, 16] [] (none) hp hn
  have ha : (M.run M.start [9, 16]).val = 17 := hlabels ⟨17, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion06 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 4 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[1, 7] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [1, 7] [] (some 6) hp hn
  have ha : (M.run M.start [1, 7]).val = 4 := hlabels ⟨3, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion07 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 6 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[10] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [10] [] (some 6) hp hn
  have ha : (M.run M.start [10]).val = 6 := hlabels ⟨5, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion08 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 7 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[18] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [18] [] (some 6) hp hn
  have ha : (M.run M.start [18]).val = 7 := hlabels ⟨6, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion09 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 0 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [] [] (some 6) hp hn
  have ha : (M.run M.start []).val = 0 := hlabels ⟨7, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion10 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 8 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[9, 3] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [9, 3] [] (some 6) hp hn
  have ha : (M.run M.start [9, 3]).val = 8 := hlabels ⟨8, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion11 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 9 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[9] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [9] [] (some 6) hp hn
  have ha : (M.run M.start [9]).val = 9 := hlabels ⟨9, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion12 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 11 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[4] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [4] [] (some 6) hp hn
  have ha : (M.run M.start [4]).val = 11 := hlabels ⟨11, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion13 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 12 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[6] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [6] [] (some 6) hp hn
  have ha : (M.run M.start [6]).val = 12 := hlabels ⟨12, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion14 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 13 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[7] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [7] [] (some 6) hp hn
  have ha : (M.run M.start [7]).val = 13 := hlabels ⟨13, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion15 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 14 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[15] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [15] [] (some 6) hp hn
  have ha : (M.run M.start [15]).val = 14 := hlabels ⟨14, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion16 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 15 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[1] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [1] [] (some 6) hp hn
  have ha : (M.run M.start [1]).val = 15 := hlabels ⟨15, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion17 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7]).val ≠ 18 := by
  have hp : M.accepts ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] ++ [], some 6⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[5] ++ [], some 6⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7] [5] [] (some 6) hp hn
  have ha : (M.run M.start [5]).val = 18 := hlabels ⟨18, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion18 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 2 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[2, 15] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [2, 15] [] (some 12) hp hn
  have ha : (M.run M.start [2, 15]).val = 2 := hlabels ⟨1, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion19 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 4 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[1, 7] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [1, 7] [] (some 12) hp hn
  have ha : (M.run M.start [1, 7]).val = 4 := hlabels ⟨3, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion20 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 6 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[10] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [10] [] (some 12) hp hn
  have ha : (M.run M.start [10]).val = 6 := hlabels ⟨5, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion21 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 7 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[18] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [18] [] (some 12) hp hn
  have ha : (M.run M.start [18]).val = 7 := hlabels ⟨6, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion22 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 0 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [] [] (some 12) hp hn
  have ha : (M.run M.start []).val = 0 := hlabels ⟨7, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion23 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 9 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[9] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [9] [] (some 12) hp hn
  have ha : (M.run M.start [9]).val = 9 := hlabels ⟨9, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion24 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 11 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[4] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [4] [] (some 12) hp hn
  have ha : (M.run M.start [4]).val = 11 := hlabels ⟨11, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion25 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 12 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[6] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [6] [] (some 12) hp hn
  have ha : (M.run M.start [6]).val = 12 := hlabels ⟨12, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion26 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 13 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[7] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [7] [] (some 12) hp hn
  have ha : (M.run M.start [7]).val = 13 := hlabels ⟨13, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion27 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 14 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[15] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [15] [] (some 12) hp hn
  have ha : (M.run M.start [15]).val = 14 := hlabels ⟨14, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion28 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 15 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[1] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [1] [] (some 12) hp hn
  have ha : (M.run M.start [1]).val = 15 := hlabels ⟨15, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

private theorem exclusion29 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    (M.run M.start [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13]).val ≠ 18 := by
  have hp : M.accepts ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] ++ [], some 12⟩ :=
    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)
  have hn : ¬ M.accepts ⟨[5] ++ [], some 12⟩ :=
    reused_words_rejected M hc hs _ (by decide +kernel)
  have hd := common_suffix_distinguishes M [4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13] [5] [] (some 12) hp hn
  have ha : (M.run M.start [5]).val = 18 := hlabels ⟨18, by decide⟩
  intro he
  apply hd
  apply Fin.ext
  exact he.trans ha.symm

theorem selected_prefix_exclusions_valid {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :
    ∀ e ∈ selectedPrefixExclusions, (M.run M.start e.1).val ≠ e.2 := by
  intro e he
  change e ∈ [([8], 9), ([6, 10], 14), ([6, 13], 17), ([13, 7], 17), ([9, 16, 7], 17), ([1, 7, 11, 10], 17), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 4), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 6), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 7), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 0), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 8), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 9), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 11), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 12), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 13), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 14), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 15), ([6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], 18), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 2), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 4), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 6), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 7), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 0), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 9), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 11), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 12), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 13), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 14), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 15), ([4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], 18)] at he
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion00 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion01 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion02 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion03 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion04 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion05 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion06 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion07 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion08 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion09 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion10 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion11 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion12 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion13 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion14 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion15 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion16 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion17 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion18 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion19 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion20 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion21 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion22 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion23 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion24 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion25 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion26 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion27 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion28 M hc hs hseed hlabels
  rcases List.mem_cons.mp he with h | he
  · subst e
    exact exclusion29 M hc hs hseed hlabels
  cases he

#print axioms selected_required_prefixes_eq
#print axioms selected_prefix_exclusions_valid
end Agent104.DFASafety.Native22CoreFacts
