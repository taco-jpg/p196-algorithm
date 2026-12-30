from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
old=(ROOT.parent/'checkpoint257/source/P196/W20ScalarT240/Terminal5ThirteenSmallSixthActual.lean').read_text()
helpers=old[old.index('private theorem take_getD'):old.index('theorem caps_phase5_7103913_small_sixth_excluded')]
forward=old[old.index('  let N : Fin 19 := 13'):old.index('  have val5_0')].replace('let M : Fin 19 := ⟨m,by omega⟩','let M : Fin 19 := 9')
gate=old[old.index('  have val9_0'):old.index('  have bridge :=')]
source='''import P196.W20ScalarT240.Terminal5ThirteenNineCarryAlgebra
import P196.W20ScalarT240.Terminal9FourTenProfileActual
import P196.W20ScalarT240.Terminal5ThreeNineForcedProfile

namespace W20ScalarT240.Terminal5ThirteenNineCarry
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

'''+helpers+'''theorem caps_phase5_71039139_actual_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,9]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 6=1 ∧
    highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 6=1 ∧
    highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=0 ∧
    (rows.getD (base+8) []).take 6=[1,13,17,15,13,16] ∧
    (rows.getD (base+9) []).take 5=[5,12,14,10,11] := by
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have entry4 : (rows.getD (base+5) []).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  obtain ⟨_cut5,_cut6,_cut7,cut9,_rest⟩ :=
    Terminal5ThreeNineForcedProfile.caps_phase5_71039_forced_profile
      width rows hc base hb hw4 entry4
'''+forward+gate+'''  have image := image_certificate a b c d e gate9
  have actual_profile := Terminal9FourTenProfile.caps_phase9_5121410_fifth_profile
    width rows hc base hb hw5 ((row9 N M a b c d).getD 4 0) (q9.trans image)
  have finite_profile : Terminal9FourTenProfile.TenResult
      ((row9 N M a b c d).getD 4 0) e.val := by
    rw [ea]
    exact actual_profile
  obtain ⟨h5,h7,h9,forced8,forced9⟩ := after_certificate a b c d e gate9 finite_profile
  exact ⟨aa.symm.trans h5,ca.symm.trans h7,ea.symm.trans h9,
    q8.trans forced8,q9.trans forced9⟩

#print axioms caps_phase5_71039139_actual_profile
end W20ScalarT240.Terminal5ThirteenNineCarry
'''
p=ROOT/'source/P196/W20ScalarT240/Terminal5ThirteenNineCarryActual.lean';p.write_text(source)
b=p.read_bytes();print(json.dumps({'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))
