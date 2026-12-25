#!/usr/bin/env python3
"""Source-only syntax checks; never import the diagnostic producer."""
import ast
import hashlib
import json
from pathlib import Path
import subprocess
import yaml

ROOT = Path("/workspace/scratch/76779bbf1a69/prior11-research/padded-cache-export/fixed-ten-pair-diagnostic")
PINS = json.loads("{\"packet/research/ci/serotine5_rank_certificate/padded_pair_diagnostic/observe_pairs.py\":{\"bytes\":26864,\"sha256\":\"9e3b59b6ed1271322702867fdbd6f2274f0baa56bce21f328dd5f33cb7fa60ed\"},\"packet/research/ci/serotine5_rank_certificate/padded_pair_diagnostic/inputs.json\":{\"bytes\":10123,\"sha256\":\"ba4fa6a3fb1fc4f27a9f9d494da7c998cd507116602f488c33c99b4780071f7c\"},\"packet/research/ci/serotine5_rank_certificate/padded_pair_diagnostic/output_schema.json\":{\"bytes\":12503,\"sha256\":\"fdf22594ca683363ec2d5f2fd90ba6adfea17a8140f6efdef9a03bdd25fdf7a6\"},\"packet/.github/workflows/research-serotine5-rank-certificate.yml\":{\"bytes\":10236,\"sha256\":\"b46aa17adad3291b45863e33b55029ef0d3a093daef3a9f7a34b3cf5e2c65fad\"},\"artifact_layout.json\":{\"bytes\":11272,\"sha256\":\"54c0e53795f6e3132f92c4482a3a121ef27da6c58c3d285adf2b222bfff91906\"}}")
records = []
for name, pin in PINS.items():
    raw = (ROOT / name).read_bytes()
    assert len(raw) == pin['bytes'] and hashlib.sha256(raw).hexdigest() == pin['sha256']
    records.append({'path':name, **pin})
packet = ROOT / 'packet/research/ci/serotine5_rank_certificate/padded_pair_diagnostic'
ast.parse((packet / 'observe_pairs.py').read_text(), filename='observe_pairs.py')
for name in ('inputs.json','output_schema.json'):
    json.loads((packet / name).read_bytes())
json.loads((ROOT / 'artifact_layout.json').read_bytes())
workflow = yaml.load((ROOT / 'packet/.github/workflows/research-serotine5-rank-certificate.yml').read_text(), Loader=yaml.BaseLoader)
assert workflow['on']['push']['branches'] == ['research/serotine5-rank-certificate']
steps = workflow['jobs']['observe-fixed-pairs']['steps']
shell_records, python_fragments = [], 1
for step in steps:
    if 'run' not in step:
        continue
    run = step['run']
    checked = subprocess.run(['bash','-n'], input=run, text=True, capture_output=True, timeout=10)
    shell_records.append({'step':step['name'],'exit_code':checked.returncode,
                          'stdout':checked.stdout,'stderr':checked.stderr})
    assert checked.returncode == 0
    lines = run.splitlines()
    starts = [i for i,line in enumerate(lines) if line == "python3 -I -B - <<'PY'"]
    for start in starts:
        end = lines.index('PY',start+1)
        ast.parse('\n'.join(lines[start+1:end])+'\n', filename='workflow:'+step['name'])
        python_fragments += 1
receipt = {
    'schema':1,'status':'SOURCE_SYNTAX_ONLY_PASS','files':records,
    'python_ast_parses':python_fragments,'bash_n_checks':len(shell_records),
    'shell_results':shell_records,'json_parses':3,'yaml_parse':True,
    'producer_imports':0,'old_check_packet_invocations':0,
    'producer_invocations':0,'diagnostic_invocations':0,'cache_operations':0,
    'native_proof_calls':0,'remote_mutations':0,'new_proof_acceptance':False,
}
(ROOT/'syntax_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':receipt['status'],'python_ast_parses':python_fragments,
                  'bash_n_checks':len(shell_records),'diagnostic_invocations':0}))
