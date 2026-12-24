"""Emit a literal original-capsB certificate using the published Assembly API.

Requires an actual candidate JSON. It emits no theorem claim or Lean source
without that input. The generated accepted theorem must compile and replay.
"""
from pathlib import Path
import argparse, hashlib, json

ASSEMBLY_COMMIT='4901050eb671f0c420a08b306067d17a4a545f8f'
def main():
    p=argparse.ArgumentParser()
    p.add_argument('candidate',type=Path)
    p.add_argument('output_directory',type=Path)
    args=p.parse_args()
    raw=args.candidate.read_bytes(); candidate=json.loads(raw)
    assert candidate['status']=='SAT'
    assert candidate['base']==10 and candidate['period']==240 and candidate['width']==23
    assert candidate['clock']==[1,0] and candidate['mask']==[1,0,0,0]
    assert candidate['right_word']==[8] and candidate['initial_scalar_length']==2
    rows=candidate['junction']
    assert type(rows) is list and len(rows)==240
    assert all(type(row) is list and len(row)==23 for row in rows)
    assert all(type(x) is int and 0<=x<=18 for row in rows for x in row)
    out=args.output_directory
    assert not out.exists(),'Refusing to replace a prior candidate verification directory.'
    out.mkdir(parents=True)
    literal='[\n'+',\n'.join('  '+json.dumps(row,separators=(',',',')) for row in rows)+'\n]'
    source='''import P196.W20ScalarT240.AssemblySafety

namespace W20ScalarT240.Candidate4363
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def rows : List (List Nat) := '''+literal+'''

/-- Kernel evaluation of the complete original240-row checker. -/
theorem accepted : capsB 23 rows = true := by
  decide +kernel

/-- Direct application of the published complete ordinary-orbit theorem. -/
theorem positive_lychrel :
    0 < val 10 (template 0 1
      (rows.getD 0 [] ++ [8, 8] ++ (rows.getD 0 []).reverse)) ∧
    Lychrel 10 (val 10 (template 0 1
      (rows.getD 0 [] ++ [8, 8] ++ (rows.getD 0 []).reverse))) :=
  Assembly.caps_lychrel_min_reserve 23 rows accepted

#print axioms accepted
#print axioms positive_lychrel
end W20ScalarT240.Candidate4363
'''
    (out/'Candidate4363.lean').write_text(source)
    (out/'ExportSeed.lean.txt').write_text('''import Candidate4363
open Agent120.Neutral LatticeBand P8UniversalPump
open W20ScalarT240.Candidate4363
#eval val 10 (template 0 1 (rows.getD 0 [] ++ [8,8] ++ (rows.getD 0 []).reverse))
''')
    receipt={'status':'EMITTED_PENDING_COMPILATION_AND_OFFICIAL_REPLAY',
        'candidate_sha256':hashlib.sha256(raw).hexdigest(),
        'lean_source_sha256':hashlib.sha256(source.encode()).hexdigest(),
        'emitter_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'existing_assembly_commit':ASSEMBLY_COMMIT,
        'acceptance':'W20ScalarT240.Candidate4363.accepted',
        'endpoint':'W20ScalarT240.Candidate4363.positive_lychrel',
        'source_rows':240,'source_width':23,'exterior_reserve':1}
    (out/'candidate-source.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()
