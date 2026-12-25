"""Check actual AST codepoints without interpreting escaped display strings."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json
root=Path(__file__).resolve().parent.parent
path=root/'ci/serotine13-backward-boundary-repair-v2.yml';raw=path.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='66c114a36f98aa50bbb864275f9bd72397e8f5b8cd6f7d717afc6eb2660c04ee'
lines=raw.decode().splitlines();start=next(i for i,x in enumerate(lines) if "python3 - <<'PY_PACKET'" in x)+1
end=next(i for i in range(start,len(lines)) if lines[i].strip()=='PY_PACKET')
assert all(x.startswith('          ') for x in lines[start:end]);tree=ast.parse('\n'.join(x[10:] for x in lines[start:end])+'\n')
save=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='save');suffix=save.body[0].value.args[0].right.value
checks=[n for n in ast.walk(tree) if isinstance(n,ast.Compare) and isinstance(n.left,ast.Constant) and isinstance(n.left.value,str) and chr(92) in n.left.value]
assert len(checks)==1;guard=checks[0].left.value
assert list(map(ord,suffix))==[10] and list(map(ord,guard))==[92]
assert (root/'ci/workflow_wrapper_original/serotine13-backward-boundary-repair-v2.yml.txt').read_bytes()==raw
old=(root.parent/'nonfull_b_backward_run51712209722/evidence/packet_intake.json').read_bytes();assert json.loads(old)['status']=='EXACT_REVIEWED_PACKET_MATERIALIZED' and old[-1]==10
r={'status':'ORIGINAL_WRAPPER_ALREADY_CORRECT_NO_CHANGE','checked_at_utc':datetime.now(timezone.utc).isoformat(),'workflow_sha256':hashlib.sha256(raw).hexdigest(),'actual_suffix_codepoints':[10],'actual_guard_codepoints':[92],'original_actual_v1_intake_json_parse_passed':True,'original_actual_intake_sha256':hashlib.sha256(old).hexdigest(),'workflow_mutations':0,'packet_mutations':0,'native_processes':0,'network_requests':0,'finding':'The doubled-escape allegation arose from interpreting a nested escaped display. Direct source AST ordinals and the actual original intake JSON establish the correct literals.'}
(root/'ci/workflow_literal_review.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
