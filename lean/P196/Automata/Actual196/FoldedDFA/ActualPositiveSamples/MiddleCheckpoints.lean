import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.Soundness
import P196.Orbit196.Obstructions.ObservationSeparation.Orbit602Checkpoints.Part455

/-! Full folded-word acceptance at saved, already proved numerical checkpoints.
Only literal digits, their canonical value, and their fold are checked here.
No decimal trajectory is repeated; original Closed and actual seed acceptance are retained. -/
namespace Agent104.DFASafety.ActualPositiveSamples
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def digits305 : List Nat := [8, 5, 0, 6, 8, 6, 5, 1, 3, 4, 7, 8, 4, 0, 3, 6, 7, 6, 1, 7, 0, 4, 8, 9, 9, 1, 0, 7, 0, 0, 5, 9, 0, 0, 0, 8, 7, 1, 1, 3, 0, 9, 7, 8, 5, 0, 3, 9, 1, 1, 4, 6, 5, 3, 6, 0, 7, 9, 7, 8, 5, 9, 0, 8, 5, 7, 2, 7, 3, 8, 5, 7, 0, 0, 6, 8, 7, 8, 6, 1, 6, 3, 6, 6, 3, 0, 2, 9, 2, 1, 6, 8, 7, 8, 9, 2, 1, 1, 8, 8, 9, 9, 9, 8, 5, 0, 1, 8, 0, 1, 9, 9, 7, 3, 1, 7, 0, 6, 7, 6, 3, 0, 5, 8, 6, 4, 3, 2, 6, 6, 8, 5, 9, 5, 9]

def word305 : Word := ⟨[17, 10, 9, 11, 16, 12, 11, 3, 6, 8, 13, 16, 9, 0, 6, 12, 14, 12, 1, 14, 1, 7, 15, 18, 18, 2, 0, 15, 1, 0, 10, 17, 9, 9, 9, 16, 15, 2, 2, 5, 9, 17, 14, 16, 11, 1, 5, 18, 3, 1, 7, 12, 11, 6, 12, 1, 13, 17, 14, 16, 11, 9, 0, 15, 10, 15, 5], some 14⟩

theorem digits305_canonical : Agent101.canonicalDigits digits305 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits305_value : Agent101.natValue digits305 = 959586623468503676071379910810589998811298786129203663616878600758372758095879706356411930587903117800095007019984071676304874315686058 := by
  decide +kernel

theorem digits305_fold : literalWord digits305 = word305 := by
  decide +kernel

theorem word305_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word305 := by
  rw [← digits305_fold]
  exact accepted_literal_digits M hc hseed 305 digits305
    digits305_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint305_value.trans digits305_value.symm)

def digits355 : List Nat := [7, 2, 4, 8, 6, 7, 9, 3, 2, 7, 9, 6, 6, 5, 9, 1, 9, 5, 7, 6, 3, 9, 4, 9, 6, 5, 5, 6, 6, 5, 9, 8, 7, 4, 2, 6, 8, 2, 4, 1, 9, 6, 4, 5, 6, 2, 2, 4, 7, 9, 0, 6, 9, 7, 9, 3, 9, 8, 0, 0, 0, 4, 2, 2, 6, 5, 0, 3, 7, 6, 1, 9, 2, 3, 9, 3, 6, 5, 4, 6, 6, 3, 9, 3, 2, 9, 0, 5, 8, 3, 9, 5, 6, 2, 3, 3, 9, 9, 9, 8, 9, 2, 9, 8, 0, 6, 0, 0, 8, 3, 2, 3, 5, 4, 5, 7, 9, 1, 4, 2, 8, 6, 2, 3, 7, 9, 8, 4, 7, 7, 4, 5, 7, 9, 4, 9, 2, 5, 7, 6, 0, 2, 8, 4, 6, 7, 0, 7, 1, 4, 0, 8, 5, 8, 4, 1, 8, 1]

def word355 : Word := ⟨[8, 10, 5, 12, 14, 12, 17, 3, 6, 8, 16, 6, 13, 11, 13, 9, 11, 5, 13, 13, 8, 11, 13, 13, 15, 12, 10, 10, 13, 12, 13, 16, 16, 11, 5, 8, 14, 10, 6, 5, 10, 15, 11, 10, 10, 7, 5, 6, 10, 17, 0, 6, 15, 7, 17, 12, 11, 17, 8, 9, 9, 13, 5, 5, 8, 11, 5, 12, 10, 14, 6, 9, 11, 5, 12, 12, 9, 11, 10], none⟩

theorem digits355_canonical : Agent101.canonicalDigits digits355 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits355_value : Agent101.natValue digits355 = 18148580417076482067529497547748973268241975453238006089298999332659385092393664563932916730562240008939796097422654691428624789566556949367591956697239768427 := by
  decide +kernel

theorem digits355_fold : literalWord digits355 = word355 := by
  decide +kernel

theorem word355_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word355 := by
  rw [← digits355_fold]
  exact accepted_literal_digits M hc hseed 355 digits355
    digits355_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint355_value.trans digits355_value.symm)

def digits405 : List Nat := [9, 4, 7, 0, 0, 5, 1, 5, 5, 7, 5, 7, 3, 4, 5, 7, 3, 8, 2, 0, 9, 4, 1, 9, 5, 3, 1, 0, 0, 6, 5, 7, 1, 1, 1, 4, 8, 5, 3, 6, 7, 5, 2, 5, 6, 7, 9, 3, 5, 9, 1, 4, 6, 8, 3, 8, 2, 9, 0, 7, 4, 1, 1, 1, 6, 1, 3, 0, 3, 9, 8, 1, 2, 8, 7, 9, 2, 8, 7, 6, 1, 8, 5, 8, 4, 7, 5, 6, 7, 0, 8, 6, 5, 6, 3, 9, 6, 7, 0, 7, 8, 7, 2, 0, 8, 7, 1, 2, 9, 8, 2, 1, 4, 1, 5, 0, 1, 1, 4, 7, 1, 9, 2, 9, 3, 7, 6, 4, 1, 0, 6, 3, 8, 6, 6, 5, 3, 5, 6, 6, 4, 6, 7, 3, 1, 1, 2, 8, 5, 5, 9, 9, 0, 3, 5, 9, 2, 5, 8, 9, 1, 8, 4, 8, 5, 4, 3, 6, 5, 7, 4, 5, 2, 5, 9, 0, 7, 4, 0, 1]

def word405 : Word := ⟨[10, 4, 11, 7, 0, 14, 6, 7, 10, 11, 12, 12, 9, 7, 9, 12, 11, 12, 10, 1, 18, 12, 6, 11, 14, 8, 4, 0, 9, 15, 10, 12, 9, 3, 2, 5, 11, 12, 9, 10, 13, 11, 7, 8, 11, 13, 15, 11, 8, 15, 1, 5, 10, 14, 10, 11, 11, 11, 9, 8, 11, 5, 2, 2, 6, 6, 4, 4, 4, 11, 16, 10, 4, 9, 14, 17, 2, 10, 14, 14, 8, 8, 12, 14, 13, 10, 11, 11, 13, 8], none⟩

theorem digits405_canonical : Agent101.canonicalDigits digits405 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits405_value : Agent101.natValue digits405 = 104709525475634584819852953099558211376466535668360146739291741105141289217802787076936568076574858167829782189303161114709283864195397652576358411175600135914902837543757551500749 := by
  decide +kernel

theorem digits405_fold : literalWord digits405 = word405 := by
  decide +kernel

theorem word405_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word405 := by
  rw [← digits405_fold]
  exact accepted_literal_digits M hc hseed 405 digits405
    digits405_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint405_value.trans digits405_value.symm)

def digits455 : List Nat := [9, 9, 5, 4, 9, 5, 3, 3, 7, 1, 7, 3, 4, 7, 4, 6, 4, 8, 4, 0, 0, 2, 1, 5, 7, 1, 4, 9, 6, 0, 4, 8, 2, 0, 1, 3, 2, 4, 2, 0, 3, 0, 4, 6, 7, 5, 1, 3, 5, 0, 3, 7, 9, 6, 9, 1, 7, 3, 1, 3, 5, 1, 7, 3, 2, 1, 7, 5, 5, 3, 9, 8, 9, 1, 0, 0, 5, 7, 5, 7, 9, 9, 3, 2, 9, 1, 7, 9, 9, 6, 4, 6, 0, 3, 7, 5, 5, 6, 9, 0, 9, 5, 4, 5, 7, 3, 1, 7, 3, 5, 9, 9, 8, 1, 8, 3, 4, 8, 8, 7, 5, 8, 5, 9, 9, 0, 9, 9, 9, 2, 5, 5, 7, 2, 3, 3, 7, 0, 5, 4, 1, 3, 7, 1, 8, 5, 9, 7, 3, 1, 5, 2, 1, 6, 7, 5, 4, 0, 3, 1, 2, 4, 2, 2, 1, 1, 2, 8, 4, 9, 6, 0, 4, 1, 7, 5, 2, 2, 0, 0, 4, 8, 4, 6, 4, 6, 4, 4, 7, 0, 7, 3, 3, 6, 9, 4, 5, 9, 9]

def word455 : Word := ⟨[18, 18, 10, 8, 18, 11, 6, 6, 14, 1, 14, 7, 8, 13, 8, 12, 8, 16, 8, 0, 0, 4, 3, 10, 14, 2, 8, 9, 12, 9, 8, 16, 4, 1, 2, 5, 4, 8, 4, 1, 6, 0, 8, 11, 14, 11, 2, 5, 10, 1, 6, 14, 18, 11, 17, 2, 14, 6, 2, 7, 10, 1, 14, 6, 5, 3, 14, 10, 10, 5, 18, 17, 18, 1, 9, 9, 10, 15, 10, 14, 17, 17, 7, 5, 17, 2, 15, 18, 18, 11, 7, 13, 1, 6, 14, 10, 9, 11, 18], some 0⟩

theorem digits455_canonical : Agent101.canonicalDigits digits455 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits455_value : Agent101.natValue digits455 = 9954963370744646484002257140694821122421304576125137958173145073327552999099585788438189953713754590965573064699719239975750019893557123715313719697305315764030242310284069417512004846474371733594599 := by
  decide +kernel

theorem digits455_fold : literalWord digits455 = word455 := by
  decide +kernel

theorem word455_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word455 := by
  rw [← digits455_fold]
  exact accepted_literal_digits M hc hseed 455 digits455
    digits455_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint455_value.trans digits455_value.symm)

#print axioms digits305_canonical
#print axioms digits305_value
#print axioms digits305_fold
#print axioms word305_accepted
#print axioms digits355_canonical
#print axioms digits355_value
#print axioms digits355_fold
#print axioms word355_accepted
#print axioms digits405_canonical
#print axioms digits405_value
#print axioms digits405_fold
#print axioms word405_accepted
#print axioms digits455_canonical
#print axioms digits455_value
#print axioms digits455_fold
#print axioms word455_accepted
end Agent104.DFASafety.ActualPositiveSamples
