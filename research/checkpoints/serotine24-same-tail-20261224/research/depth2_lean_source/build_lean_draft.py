#!/usr/bin/env python3
"""Transcribe saved domain IDs. No CSR read, query, or native process."""
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/scratch/ee28969dc423/completewidth/depth2_saved_filter')
HERE = Path(__file__).resolve().parent
DOMAINS = ROOT / 'forward001/domains.json'
BODY = HERE / 'ProofBody.lean.txt'
OUT = HERE / 'P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean'
EXPECTED = '9268081fdc9aa1e87caf977719bb7210640639a1a48167e1e873911a0e9907a7'
COUNTS = [361,108,103,54,53,31,29,19,114,73,55,48,35,33,26,25,133,75,44,40,18,17,6,0]

def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}

assert pin(DOMAINS)['sha256'] == EXPECTED, 'Saved domain bytes changed.'
rows = json.loads(DOMAINS.read_text())
assert [len(r['ids']) for r in rows] == COUNTS
assert [r['phase'] for r in rows] == list(range(24))
assert [r['time'] for r in rows] == list(range(24))

header = '''import P196.NeutralNineCap.EightBulkBaseDomainCache

/-! SOURCE-ONLY DRAFT. No compilation, official replay, or axiom audit has run.
The literal domains are transcribed from saved forward001/domains.json.
Their graph provenance is not a premise: each transition is checked against
the accepted exact cache and complete successor API in Lean itself.
The final statement concerns 23 consecutive original Steps at phases0..22,
using one shared sequence of complete width-two free rows and actual inlets.
It has no Accept, terminal-equality, or physical-guard premise. It makes no
claim about arbitrary widths or P196. Prior accepted modules are reused.
-/
namespace NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiniteCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def domainRows : List (List Nat) := [
'''
literal_rows = []
for row in rows:
    ids = row['ids']
    chunks = [', '.join(map(str, ids[n:n+16])) for n in range(0,len(ids),16)]
    literal_rows.append('  [' + ',\n   '.join(chunks) + ']')
table = ',\n'.join(literal_rows) + '\n]\n\n'

phase_checks = []
for phase in range(23):
    phase_checks.append(f'''theorem phase{phase:02d}_checked :
    rowCheck EightBulkBaseDomain.domain EightBulkBaseDomainCache.cache
      (rowIDs {phase}) (rowIDs {phase+1}) = true := by
  decide +kernel
''')
dispatch = '''theorem all_transitions_checked (t : Fin 23) :
    rowCheck EightBulkBaseDomain.domain EightBulkBaseDomainCache.cache
      (rowIDs t.val) (rowIDs (t.val + 1)) = true := by
  have ht := t.isLt
  have hcases : ''' + ' ∨ '.join(f't.val = {n}' for n in range(23)) + ''' := by omega
  rcases hcases with ''' + ' | '.join('h' for _ in range(23)) + '\n'
for phase in range(23):
    dispatch += f'  · simpa only [h] using phase{phase:02d}_checked\n'

body = BODY.read_text()
assert body.count('-- INSERT_PHASE_CHECKS') == 1
body = body.replace('-- INSERT_PHASE_CHECKS', '\n'.join(phase_checks) + '\n' + dispatch)
source = (header + table + body).encode()
OUT.parent.mkdir(parents=True, exist_ok=True)
if OUT.exists() and OUT.read_bytes() != source:
    raise RuntimeError('Existing draft differs: preserve its snapshot before regeneration.')
OUT.write_bytes(source)

checkpoint = {
    'status': 'SOURCE_ONLY_NOT_COMPILED',
    'source': pin(OUT), 'generator': pin(Path(__file__)), 'proof_body': pin(BODY),
    'saved_domains': pin(DOMAINS), 'counts': COUNTS,
    'prior_accepted_sources': [pin(ROOT / ('dependencies/sources/P196/NeutralNineCap/' + n + '.lean'))
        for n in ['EightBulkBaseDomain','EightBulkBaseDomainCache']],
    'prior_acceptance_manifest': {
        'commit': '0cb578fc551176d8f5e54d9d34ce8559644a886c',
        'path': 'reports/research/EightPrefixCertificateNative/e8-native-0004/completed/intake169/modules.json',
        'accepted_closure': '/tmp/p196-r24-depth2-accepted',
        'intake_sha256': 'a7272b72b83aee76b1cfe912ddcae6243c6524dac86c5c6378e6471a06b19f07',
        'old_rebuilds': 0,
    },
    'intended_scope': 'No 23-edge complete-free-width2 original Step path from phase0 with actual highIn and bounded shared rows. No Accept, guard, terminal, arbitrary-width, or P196 conclusion.',
    'pending': ['Independent source/API review.', 'Actual authorized strict compilation; preserve and repair any errors.',
                'Official same-object replay and imported axiom audits.'],
    'workspace_storage_obstruction': 'Workspace has zero free bytes; the failed workspace patch left only a zero-byte generator. Actual work is staged in this temporary directory for remote publication.',
    'graph_queries': 0, 'native_processes_launched': 0, 'proof_credit': 0,
}
(HERE / 'checkpoint.json').write_text(json.dumps(checkpoint,indent=2) + '\n')
print(json.dumps({'source': checkpoint['source'], 'status': checkpoint['status'], 'native_processes_launched': 0}))
