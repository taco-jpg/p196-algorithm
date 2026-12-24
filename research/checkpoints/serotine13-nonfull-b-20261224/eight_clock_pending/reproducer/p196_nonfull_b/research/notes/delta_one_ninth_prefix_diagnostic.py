"""Unverified fixed predecessor queries for the remaining eighth-row prefixes.

Reuses the saved original-inverse transcription and exact old W3 tree
reader, without rerunning its earlier queries or replacing its receipt.
No Lean proof, orbit membership, or graph census is claimed here.
"""
from pathlib import Path
import json, hashlib

here = Path(__file__).resolve().parent
old = here / 'BDeltaOneIncomingProfiles_static_check.py'
namespace = {'__file__': str(old), '__name__': 'reused_prefix_functions'}
exec(compile(old.read_text().split('\nfixed =', 1)[0], str(old), 'exec'), namespace)
queries = []
for target in [[1,4,12], [1,4,13]]:
    predecessors = namespace['pred'](target)
    queries.append({'target': target, 'predecessors': predecessors,
                    'old_guard': [namespace['old_guard'](x) for x in predecessors]})
report = {'status': 'UNVERIFIED_FIXED_PREFIX_DIAGNOSTIC',
          'queries': queries,
          'reused_script_sha256': hashlib.sha256(old.read_bytes()).hexdigest(),
          'no_lean_process': True, 'no_new_guard': True,
          'actual196_membership_claimed': False}
destination = here / 'delta_one_ninth_prefix_diagnostic.json'
destination.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
