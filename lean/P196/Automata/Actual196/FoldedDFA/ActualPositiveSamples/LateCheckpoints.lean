import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.Soundness
import P196.Orbit196.Obstructions.ObservationSeparation.Orbit602Checkpoints.Part602

/-! Full folded-word acceptance at saved, already proved numerical checkpoints.
Only literal digits, their canonical value, and their fold are checked here.
No decimal trajectory is repeated; original Closed and actual seed acceptance are retained. -/
namespace Agent104.DFASafety.ActualPositiveSamples
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def digits505 : List Nat := [7, 0, 8, 7, 5, 7, 5, 0, 7, 4, 0, 6, 6, 2, 0, 6, 5, 9, 5, 2, 4, 3, 7, 9, 5, 9, 7, 1, 4, 1, 3, 8, 2, 0, 8, 6, 6, 0, 7, 0, 4, 6, 4, 0, 1, 6, 5, 4, 6, 2, 2, 1, 8, 9, 9, 9, 1, 8, 7, 6, 6, 8, 4, 0, 5, 3, 1, 1, 8, 3, 9, 9, 8, 2, 0, 7, 5, 2, 4, 7, 5, 9, 3, 3, 1, 3, 9, 9, 2, 8, 9, 7, 5, 3, 1, 9, 7, 4, 4, 1, 7, 2, 7, 2, 4, 4, 5, 9, 7, 7, 9, 5, 4, 3, 1, 7, 3, 7, 1, 4, 3, 8, 9, 0, 3, 5, 8, 0, 8, 1, 9, 9, 3, 1, 4, 4, 8, 4, 7, 5, 3, 4, 6, 1, 2, 8, 0, 0, 3, 7, 1, 1, 4, 6, 0, 4, 8, 5, 5, 8, 8, 1, 0, 0, 0, 8, 1, 2, 2, 6, 3, 6, 6, 0, 1, 5, 6, 4, 0, 6, 0, 6, 5, 8, 0, 2, 8, 4, 2, 4, 1, 7, 8, 4, 9, 7, 4, 4, 2, 6, 8, 5, 7, 0, 2, 6, 6, 0, 3, 7, 1, 4, 6, 5, 8, 8, 9, 7, 1]

def word505 : Word := ⟨[8, 7, 17, 15, 13, 12, 11, 4, 8, 11, 3, 6, 12, 8, 2, 6, 12, 14, 13, 8, 6, 7, 11, 16, 14, 13, 15, 8, 5, 5, 5, 12, 10, 2, 8, 14, 11, 6, 7, 6, 4, 10, 10, 5, 2, 6, 11, 10, 9, 8, 4, 3, 9, 17, 9, 9, 1, 9, 15, 14, 11, 13, 12, 4, 5, 9, 5, 2, 9, 10, 12, 9, 8, 10, 2, 8, 11, 6, 7, 12, 12, 13, 11, 7, 5, 4, 12, 18, 11, 9, 17, 7, 13, 8, 4, 9, 16, 12, 7, 5, 8, 9, 10, 9, 5, 7, 9, 14, 16], some 14⟩

theorem digits505_canonical : Agent101.canonicalDigits digits505 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits505_value : Agent101.natValue digits505 = 179885641730662075862447948714248208560604651066362218000188558406411730082164357484413991808530983417371345977954427271447913579829931339574257028993811350486678199981226456104640706680283141795973425956026604705757807 := by
  decide +kernel

theorem digits505_fold : literalWord digits505 = word505 := by
  decide +kernel

theorem word505_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word505 := by
  rw [← digits505_fold]
  exact accepted_literal_digits M hc hseed 505 digits505
    digits505_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint505_value.trans digits505_value.symm)

def digits555 : List Nat := [3, 3, 9, 7, 7, 9, 3, 1, 8, 5, 0, 5, 9, 8, 1, 7, 4, 5, 5, 0, 0, 6, 7, 7, 9, 9, 3, 0, 4, 1, 8, 2, 6, 5, 5, 8, 1, 4, 4, 4, 0, 3, 4, 0, 2, 0, 0, 4, 5, 9, 4, 1, 6, 2, 6, 6, 4, 4, 8, 3, 3, 7, 4, 5, 8, 0, 9, 7, 7, 2, 5, 3, 7, 2, 5, 7, 8, 8, 5, 1, 5, 5, 4, 8, 3, 5, 8, 8, 3, 5, 4, 2, 5, 4, 8, 7, 8, 1, 6, 6, 9, 0, 1, 2, 6, 0, 9, 7, 3, 7, 8, 0, 3, 6, 5, 0, 9, 9, 6, 6, 6, 7, 0, 9, 9, 4, 7, 4, 0, 8, 7, 3, 6, 8, 1, 7, 1, 0, 0, 9, 6, 7, 1, 7, 8, 8, 3, 5, 3, 4, 5, 3, 7, 8, 6, 4, 8, 3, 4, 5, 1, 5, 9, 9, 7, 4, 2, 8, 2, 5, 3, 7, 7, 9, 0, 8, 5, 3, 7, 3, 3, 9, 4, 3, 5, 6, 3, 6, 0, 5, 9, 4, 5, 1, 0, 1, 9, 3, 3, 0, 5, 5, 4, 0, 8, 6, 4, 6, 2, 8, 2, 4, 0, 3, 9, 8, 6, 7, 6, 0, 0, 5, 6, 4, 7, 1, 8, 0, 5, 9, 4, 9, 2, 3, 9, 7, 7, 9, 2, 3, 1]

def word555 : Word := ⟨[4, 6, 11, 16, 14, 16, 12, 4, 10, 14, 4, 14, 14, 8, 9, 8, 11, 9, 11, 5, 0, 6, 13, 14, 15, 17, 12, 3, 4, 5, 10, 10, 8, 11, 9, 14, 9, 4, 8, 9, 5, 3, 7, 3, 11, 1, 0, 5, 10, 13, 13, 6, 6, 8, 9, 12, 9, 7, 12, 12, 6, 10, 11, 8, 13, 8, 9, 16, 14, 9, 8, 8, 9, 10, 7, 11, 15, 17, 14, 6, 6, 10, 8, 11, 11, 9, 14, 16, 10, 8, 9, 6, 8, 9, 11, 15, 16, 8, 7, 13, 15, 9, 1, 2, 7, 7, 10, 15, 9, 10, 15, 8, 3, 10, 12, 4, 18, 18, 6, 13], some 12⟩

theorem digits555_canonical : Agent101.canonicalDigits digits555 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits555_value : Agent101.natValue digits555 = 1329779329495081746500676893042826468045503391015495063653493373580977352824799515438468735435388717690017186378047499076669905630873790621096618784524538853845515887527352779085473384466261495400204304441855628140399776005547189505813977933 := by
  decide +kernel

theorem digits555_fold : literalWord digits555 = word555 := by
  decide +kernel

theorem word555_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word555 := by
  rw [← digits555_fold]
  exact accepted_literal_digits M hc hseed 555 digits555
    digits555_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint555_value.trans digits555_value.symm)

def digits602 : List Nat := [5, 0, 4, 0, 3, 4, 0, 6, 1, 1, 7, 9, 0, 5, 0, 5, 4, 1, 0, 9, 9, 9, 4, 8, 4, 0, 0, 1, 4, 8, 0, 0, 8, 1, 2, 5, 2, 0, 1, 7, 6, 3, 1, 7, 5, 0, 1, 5, 2, 9, 6, 9, 0, 0, 6, 0, 4, 9, 9, 2, 8, 4, 2, 5, 2, 7, 4, 4, 8, 4, 2, 4, 9, 1, 4, 6, 0, 6, 2, 7, 6, 2, 3, 7, 3, 3, 7, 4, 4, 5, 2, 1, 4, 3, 9, 2, 2, 4, 7, 7, 9, 9, 2, 2, 3, 7, 8, 8, 0, 1, 4, 8, 3, 4, 7, 4, 9, 2, 9, 9, 7, 2, 1, 7, 7, 8, 2, 2, 7, 8, 8, 7, 1, 1, 8, 7, 7, 1, 3, 8, 9, 9, 2, 8, 3, 7, 4, 3, 9, 5, 0, 0, 8, 7, 8, 4, 1, 1, 9, 9, 8, 8, 4, 1, 2, 0, 3, 4, 2, 2, 4, 4, 5, 6, 2, 3, 7, 3, 3, 7, 6, 2, 7, 0, 6, 3, 1, 0, 4, 2, 4, 8, 4, 3, 8, 3, 5, 2, 3, 7, 2, 9, 9, 5, 1, 5, 9, 9, 8, 7, 0, 2, 5, 1, 9, 5, 7, 1, 4, 6, 6, 0, 1, 3, 5, 1, 1, 8, 9, 9, 8, 4, 0, 1, 1, 4, 7, 4, 0, 9, 8, 0, 2, 4, 4, 0, 5, 0, 9, 7, 1, 2, 6, 0, 4, 2, 0, 4, 0, 6, 1]

def word602 : Word := ⟨[6, 6, 4, 4, 3, 6, 4, 6, 7, 3, 8, 16, 9, 5, 5, 5, 8, 5, 2, 9, 17, 18, 4, 12, 11, 4, 1, 2, 4, 12, 8, 9, 17, 9, 3, 6, 7, 3, 2, 7, 12, 9, 5, 8, 12, 5, 10, 6, 7, 11, 6, 16, 8, 9, 15, 5, 5, 14, 18, 11, 10, 11, 5, 7, 7, 10, 12, 7, 12, 12, 6, 6, 13, 1, 5, 9, 6, 6, 9, 9, 12, 9, 6, 10, 10, 6, 9, 10, 9, 9, 6, 3, 6, 7, 12, 2, 4, 5, 11, 15, 17, 18, 11, 3, 4, 11, 16, 15, 8, 1, 4, 13, 12, 7, 11, 11, 12, 10, 11, 18, 16, 10, 4, 8, 14, 15, 10, 3, 8, 15], some 16⟩

theorem digits602_canonical : Agent101.canonicalDigits digits602 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits602_value : Agent101.natValue digits602 = 160402406217905044208904741104899811531066417591520789951599273253834842401360726733732654422430214889911487800593473829983177811788722877127992947438410887322997742293412544733732672606419424844725248299406009692510571367102521800841004849990145050971160430405 := by
  decide +kernel

theorem digits602_fold : literalWord digits602 = word602 := by
  decide +kernel

theorem word602_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word602 := by
  rw [← digits602_fold]
  exact accepted_literal_digits M hc hseed 602 digits602
    digits602_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint602_value.trans digits602_value.symm)

#print axioms digits505_canonical
#print axioms digits505_value
#print axioms digits505_fold
#print axioms word505_accepted
#print axioms digits555_canonical
#print axioms digits555_value
#print axioms digits555_fold
#print axioms word555_accepted
#print axioms digits602_canonical
#print axioms digits602_value
#print axioms digits602_fold
#print axioms word602_accepted
end Agent104.DFASafety.ActualPositiveSamples
