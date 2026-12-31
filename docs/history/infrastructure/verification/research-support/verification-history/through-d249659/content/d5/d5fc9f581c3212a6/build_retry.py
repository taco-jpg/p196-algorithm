#!/usr/bin/env python3
"""Prepare an isolated219 proof-term retry; no native invocation."""
from pathlib import Path
import json,hashlib,ast
W=Path(__file__).resolve().parent;B=W.parent;O=B/'root95-two-one-nine-native-recovery-v1';S=B/'root95-two-one-nine-carry-reduction-v2'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def write(p,b):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b.encode() if isinstance(b,str) else b)
assert not (W/'controls/manifest.json').exists() and not (W/'stage/attempts').exists()
for n,dest in [('root_delta_review.json','review.json'),('root_delta_review.py','review.py')]:write(W/'peers/carry_delta'/dest,(S/n).read_bytes())
assert dig((W/'peers/carry_delta/review.json').read_bytes())['git_blob']=='be6c1e1ddfd1fb44c3239a1543b81fd045a3a8f0'
selection=dict(schema='p196.219.independent-carry-delta-selection.v1',files=[rec(W/'peers/carry_delta'/n) for n in ['review.json','review.py']],reviewer='/root',passed=31,failed=0,assessments=4)
write(W/'input/carry_delta_selection.json',json.dumps(selection,indent=2)+'\n')
s=(O/'controls/source_peer.py').read_text();before='    exact(src,pm["candidate_source"]);exact(aud,pm["candidate_audit"])';after='    from carry_retry import verify_carry_retry\n    verify_carry_retry(C,W,src,aud,pm,exact,need)';assert s.count(before)==1;s=s.replace(before,after);write(W/'controls/source_peer.py',s)
p=(O/'prepare_recovery.py').read_text();ed=[]
def edit(a,b):
 global p
 assert p.count(a)==1,a;ed.append(dict(before=a,after=b));p=p.replace(a,b,1)
edit('    q=next(x for x in sm["payloads"] if x["path"]==origin);cp(W/"input/source_packet"/origin,dest,q)','    q=next(x for x in sm["payloads"] if x["path"]==origin)\n    if dest==source:\n        rr=json.loads((W/"input/carry_repair/repair.json").read_bytes());cp(W/"input/carry_repair/source/P196/Direct196Overflow/BTwoOneNineReturn.lean",dest,rr["source_after"])\n    else:cp(W/"input/source_packet"/origin,dest,q)')
edit('=="c852a7c3ee6c56a6fddd0ef7e69ce74c8debdfbf"','=="0d695a4353028c4529a425d878ad9c0ecbe56b0b"')
edit('schema="p196.two-one-nine-portable-contract.v1"','schema="p196.two-one-nine-carry-retry-contract.v2"')
edit('additional_scope_notes=dict(source_audit="UNCHANGED"','additional_scope_notes=dict(source_audit="PRIVATE_EIGHT_BYTE_PROOF_REPAIR_AUDIT_UNCHANGED"')
edit('C["authority_inputs"]=[rec(p) for p in sorted((W/"input").glob("*.json"))]','C["source_delta_peer_author"]="/root"\nC["source_delta_peer_record"]=rec(W/"peers/carry_delta/review.json")\nC["exact_source_repair"]=rec(W/"input/carry_repair/repair.json")\nC["authority_inputs"]=[rec(p) for p in sorted((W/"input").glob("*.json"))]')
edit('original_source_audit_unchanged=True','original_source_audit_unchanged=False,complete_audit_unchanged=True,public_types_unchanged=True,source_repair=pin(W/"input/carry_repair/repair.json"),source_delta_peer=pin(W/"peers/carry_delta/review.json")')
write(W/'prepare_recovery.py',p)
write(W/'input/retry_controller_derivation.json',json.dumps(dict(schema='p196.219.fixed-source-retry-adaptation.v2',old_preparer=dig((O/'prepare_recovery.py').read_bytes()),preparer_edits=ed,old_source_peer_helper=dig((O/'controls/source_peer.py').read_bytes()),source_peer_helper_edit=dict(before=before,after=after),runner_unchanged=dig((O/'controls/run_two_one_nine.py').read_bytes()),common_template_unchanged=dig((O/'controls/common.template.py').read_bytes()),four_gates_unchanged=True,provider_replays=0),indent=2)+'\n')
d=json.loads((W/'input/control_derivation.json').read_text());d['schema']='p196.219.carry-retry-control-derivation.v2';d['source_audit_unchanged']=False;d['audit_unchanged']=True;d['public_api_unchanged']=True;d['source_repair']=dig((W/'input/carry_repair/repair.json').read_bytes());d['source_delta_peer']=dig((W/'peers/carry_delta/review.json').read_bytes());write(W/'input/control_derivation.json',json.dumps(d,indent=2)+'\n')
write(W/'input/prior_status.json',json.dumps(dict(status='NEW_SOURCE_RETRY_UNINVOKED',original_scope=str(O),original_outcome='e67560223eed1698d588e03f30bbad62876ac0b6',original_strict_log='bef9837d71e1f26e6943086f6c014a886cee3d07',original_status='FAILED_PRESERVED_ONE_STRICT_ACTION',new_selected_source='0d695a4353028c4529a425d878ad9c0ecbe56b0b',audit_unchanged='b4f46068c4a489c6037018eb354337effd2bae27',old_whole_peer='24a986dfd06c88733411c569255a9d3773ba0ca9',new_independent_delta='be6c1e1ddfd1fb44c3239a1543b81fd045a3a8f0',accepted_replays=0,native_actions=0),indent=2)+'\n')
write(W/'README.md','# Isolated219 concrete-carry retry\n\nThe original strict failure is preserved. Selected source adds only eight bytes ; decide in a private proof term. Every public declaration and the complete audit remain literal. Independent Root delta31/0+4 is bound alongside the unchanged Frontier141/0+16 whole review. Exact129 providers,130 nodes; four original gates and limits unchanged. Root alone launches native.\n\nPure preparation: taskset -c 6 python prepare_recovery.py; then preflight.py; then seal_controls.py. Use the exact Root CPU7 command emitted by the sealer after review. No prior failed action is relabeled accepted.\n')
for q in list((W/'controls').glob('*.py'))+[W/'prepare_recovery.py',W/'preflight.py',W/'seal_controls.py']:ast.parse(q.read_text())
assert (W/'controls/run_two_one_nine.py').read_bytes()==(O/'controls/run_two_one_nine.py').read_bytes()
files=sorted(q for q in W.rglob('*') if q.is_file() and q.name!='capsule_inputs.json');write(W/'capsule_inputs.json',json.dumps(dict(schema='p196.219.carry-retry-capsule-inputs.v2',files=[rec(q) for q in files]),indent=2)+'\n')
print(json.dumps(dict(status='CONSTRUCTED_UNINVOKED',files=len(files)+1,source='0d695a4353028c4529a425d878ad9c0ecbe56b0b',runner_unchanged=True,native_actions=0)))
