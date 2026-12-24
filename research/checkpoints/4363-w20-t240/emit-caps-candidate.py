"""Emit a literal original-capsB certificate using the published Assembly API.

Requires an actual candidate JSON. It emits no theorem claim or Lean source
without that input. The generated accepted theorem must compile and replay.
"""
from pathlib import Path
import argparse, hashlib, json

ASSEMBLY_COMMIT='4901050eb671f0c420a08b306067d17a4a545f8f'
ACCEPTANCE_COMMIT='6cca38612291d8f5efe97f81e18256e9c7e668c3'
ACCEPTANCE_RECEIPT_COMMIT='884c0d1deb61714df4c3d0179a36243568b24f49'
def main():
    p=argparse.ArgumentParser()
    p.add_argument('candidate',type=Path)
    p.add_argument('output_directory',type=Path)
    p.add_argument('--block-certificates',action='store_true',
        help='Emit twelve separate twenty-edge certificates using the verified Acceptance API.')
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
    extra_sources={}
    compile_order=['Candidate4363']
    if args.block_certificates:
        header='''namespace W20ScalarT240.Candidate4363
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
'''
        extra_sources['Candidate4363Rows.lean']=(
            'import P196.W20ScalarT240.Acceptance\n\n'+header+
            '\ndef rows : List (List Nat) := '+literal+'\n\n'+
            'theorem rows_length : rows.length = 240 := by decide +kernel\n\n'+
            '#print axioms rows_length\nend W20ScalarT240.Candidate4363\n')
        block_modules=[]
        for b in range(12):
            module=f'Candidate4363Block{b:02d}'
            block_modules.append(module)
            extra_sources[module+'.lean']=(
                'import Candidate4363Rows\n\n'+header+
                f'\n/-- Original physical edges {20*b} through {20*b+19}. -/\n'+
                f'theorem edge_block_{b:02d} : edgeBlockB 23 rows {20*b} 20 = true := by\n'+
                '  decide +kernel\n\n'+
                f'#print axioms edge_block_{b:02d}\n'+
                'end W20ScalarT240.Candidate4363\n')
        cases=' ∨ '.join(f'b.val = {b}' for b in range(12))
        names=' | '.join(f'h{b}' for b in range(12))
        dispatch='\n'.join(
            f'  · simpa only [h{b}] using edge_block_{b:02d}' for b in range(12))
        source=(
            'import P196.W20ScalarT240.AssemblySafety\n'+
            'import P196.W20ScalarT240.Acceptance\n'+
            ''.join('import '+module+'\n' for module in block_modules)+'\n'+
            header+'\nopen Agent120.Neutral LatticeBand P8UniversalPump\n\n'+
            '/-- Compose twelve separately checked blocks; the last retains edge239-to-0. -/\n'+
            'theorem accepted : capsB 23 rows = true := by\n'+
            '  apply capsB_of_twenty_edge_blocks 23 rows rows_length\n'+
            '  intro b\n  have hb := b.isLt\n'+
            f'  have hcases : {cases} := by omega\n'+
            f'  rcases hcases with {names}\n'+dispatch+'\n\n'+
            '''/-- Direct application of the published complete ordinary-orbit theorem. -/
theorem positive_lychrel :
    0 < val 10 (template 0 1
      (rows.getD 0 [] ++ [8, 8] ++ (rows.getD 0 []).reverse)) ∧
    Lychrel 10 (val 10 (template 0 1
      (rows.getD 0 [] ++ [8, 8] ++ (rows.getD 0 []).reverse))) :=
  Assembly.caps_lychrel_min_reserve 23 rows accepted

#print axioms accepted
#print axioms positive_lychrel
end W20ScalarT240.Candidate4363
''')
        compile_order=['Candidate4363Rows']+block_modules+['Candidate4363']
    for name,body in extra_sources.items():
        (out/name).write_text(body)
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
        'source_rows':240,'source_width':23,'exterior_reserve':1,
        'acceptance_mode':'TWELVE_TWENTY_EDGE_BLOCKS' if args.block_certificates else 'MONOLITHIC',
        'existing_acceptance_commit':ACCEPTANCE_COMMIT if args.block_certificates else None,
        'existing_acceptance_receipt_commit':ACCEPTANCE_RECEIPT_COMMIT if args.block_certificates else None,
        'compile_order':compile_order,
        'lean_sources':{name:hashlib.sha256(body.encode()).hexdigest()
            for name,body in {**extra_sources,'Candidate4363.lean':source}.items()}}
    (out/'candidate-source.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()

