from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
old=(ROOT.parent/'checkpoint256/source/P196/W20ScalarT240/Terminal0FiveSeventhReturn.lean').read_text()
head=old[:old.index('theorem caps_phase76_12043_next_five_seventh')]
head=head.replace('import P196.W20ScalarT240.Terminal0FiveSeventhActual',
                  'import P196.W20ScalarT240.Terminal0FiveEighthActual\nimport P196.W20ScalarT240.Terminal0FiveSeventhReturn')
head=head.replace('namespace W20ScalarT240.Terminal0FiveSeventh','namespace W20ScalarT240.Terminal0FiveEighth')
head=head.replace('(hl : 7≤q.length)', '(hl : 8≤q.length)').replace('q.take 7=[a,b,c,d,e,f,q.getD 6 0]',
                  'q.take 8=[a,b,c,d,e,f,q.getD 6 0,q.getD 7 0]')
head=head.replace('  simp_all\n','  rcases q with _ | ⟨x7,q⟩\n  · simp at hl\n  simp_all\n')
proof=old[old.index('  have selected :='):old.index('\n#print axioms')]
proof=proof.replace('  have selected := (Terminal0FiveTail.caps_phase76_12043_next_five_selected\n    width rows hc base hb hw w z hentry hfive).1',
 '''  have hw7 : 7≤width := by omega
  have selected := (Terminal0FiveSeventh.caps_phase76_12043_next_five_seventh
    width rows hc base hb hw7 w z hentry hfive).1''')
proof=proof.replace('caps_phase76_12043_seventh_profile width rows hc base hb hw w z hentry',
                    'caps_phase76_12043_seventh_profile width rows hc base hb hw7 w z hentry')
proof=proof.replace('have entry7 := extend_six','have entry8 := extend_six')
proof=proof.replace('have result := caps_base_1736105_seventh_profile width rows hc (nextBase base)\n    nextAllowed hw y ((rows.getD (nextBase base) []).getD 6 0) yc entry7',
 '''have result := caps_base_1736105_eighth_profile width rows hc (nextBase base)
    nextAllowed hw y ((rows.getD (nextBase base) []).getD 6 0)
      ((rows.getD (nextBase base) []).getD 7 0) yc entry8''')
statement='''theorem caps_phase76_12043_next_five_eighth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hfive : (rows.getD (nextBase base) []).getD 4 0=5) :
    ((rows.getD (nextBase base) []).getD 5 0=9 ∨
     (rows.getD (nextBase base) []).getD 5 0=16 ∨
     (rows.getD (nextBase base) []).getD 5 0=18) ∧
    (rows.getD (nextBase base) []).getD 7 0 ∈
      eighthChoices ((rows.getD (nextBase base) []).getD 5 0)
        ((rows.getD (nextBase base) []).getD 6 0) := by
'''
tail='''

theorem caps_phase76_12043_next_five_sixteen_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hfive : (rows.getD (nextBase base) []).getD 4 0=5)
    (hsix : (rows.getD (nextBase base) []).getD 5 0=16) :
    (rows.getD (nextBase base) []).getD 6 0=0 ∨
    (rows.getD (nextBase base) []).getD 6 0=1 ∨
    (rows.getD (nextBase base) []).getD 6 0=9 ∨
    (rows.getD (nextBase base) []).getD 6 0=10 := by
  have hw7 : 7≤width := by omega
  have profile := (caps_phase76_12043_next_five_eighth width rows hc base hb hw w z hentry hfive).2
  have old := Terminal0FiveSeventh.caps_phase76_12043_next_five_seventh
    width rows hc base hb hw7 w z hentry hfive
  have ne2 : (rows.getD (nextBase base) []).getD 6 0≠2 := by
    intro h
    simp only [hsix,h,eighthChoices,List.not_mem_nil] at profile
  have ne11 : (rows.getD (nextBase base) []).getD 6 0≠11 := by
    intro h
    simp only [hsix,h,eighthChoices,List.not_mem_nil] at profile
  have cover := old.2.2.1 hsix
  omega

#print axioms caps_phase76_12043_next_five_eighth
#print axioms caps_phase76_12043_next_five_sixteen_seventh
end W20ScalarT240.Terminal0FiveEighth
'''
p=ROOT/'source/P196/W20ScalarT240/Terminal0FiveEighthReturn.lean';p.write_text(head+statement+proof+tail);b=p.read_bytes()
print(json.dumps({'source':str(p),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}))
