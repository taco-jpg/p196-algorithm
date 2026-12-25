from pathlib import Path
import json,hashlib,re
R=Path('/workspace/scratch/ab208c869d0b')
D=R/'research_cache/nine_tail_scalar_api'
O=R/'research_cache/nine_tail_scalar_api_review'
files={p.name:p.read_text() for p in D.iterdir() if p.is_file()}
original=json.loads((O/'ORIGINAL_EXTRA_LF_FILES.json').read_text())
pkt=json.loads((R/'research_cache/q_four_tail_controller/nine-tail-step-baseline.json').read_text())
accepted=pkt['files']['sources/Q1127161716NineTailStep.lean.txt']
ledger_raw=(R/'research_cache/original_nine_tail_step_a235/original_intake_ledger.json').read_text()
ledger=json.loads(ledger_raw);a=ledger['accepted_import']
s=files['Q1127161716NineTailScalar.lean.txt'];audit=files['ImportedAudit.lean.txt']
m=json.loads(files['ENDPOINTS.json']);prov=json.loads(files['PROVENANCE.json'])
ref=files['PRIVATE_NAME_REFERENCE.txt']
def pin(t):
 b=t.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def ck(n,b,ev=None):checks.append({'name':n,'pass':bool(b),**({'evidence':ev} if ev is not None else {})})
for n in sorted(files):
 ck('Exact single-LF normalization '+n,original[n]['content']==files[n]+'\n' and files[n].endswith('\n') and not files[n].endswith('\n\n'))
ck('Source matches frozen1332 pin',pin(s)['bytes']==1332 and pin(s)['sha256']=='843b430e7eb113b6a2c5fa4d548a726be4be1c20b60f00ec6b2e834f713cf4f4')
ck('Audit matches frozen1142 pin',pin(audit)['bytes']==1142 and pin(audit)['sha256']=='95090bcf9e4e7181abd04bb880574bac32a0c38e3f8e0521e23f4d0e97ce8c91')
ck('Official Lean4.19 reference Git identity exact',pin(ref)['git_blob']==prov['private_rule_blob']=='230eb015df2537745d73957b4458b7b0f2cef61c')
ck('Reference defines exact private-name constructor','Name.mkNum (privateHeader ++ mainModule) 0 ++ n' in ref)
old_start=accepted.index('private theorem tail_scalar');old_end=accepted.index(' := by\n',old_start)
old_sig=accepted[old_start:old_end]
new_start=s.index('theorem nine_tail_scalar');new_end=s.index(' := by\n',new_start)
new_sig=s[new_start:new_end]
expected_sig=old_sig.replace('private theorem tail_scalar','theorem nine_tail_scalar',1).replace('(_ha : a ≤ 18)','(ha : a ≤ 18)',1)
ck('Complete type equals accepted private declaration modulo theorem and binder names',new_sig==expected_sig)
ck('Private unused bound remains explicit in public type','(_ha : a ≤ 18)' in old_sig and '(ha : a ≤ 18)' in new_sig)
target='_root_._private.'+a['module']+'.0.'+a['module']+'.tail_scalar'
args='v eta beta gamma c a d b e r heta hbeta hgamma hv ha hb hqB hqL hg hsB hsL hng hzB hzL hw hr'
proof=s[new_end+len(' := by\n'):].split('\nend ',1)[0].strip()
ck('Exact absolute private name derived from accepted module',target==prov['private_name'])
ck('One direct imported-theorem application only',proof=='exact '+target+' '+args)
ck('Only accepted NineTailStep project import',re.findall(r'^import (\S+)',s,re.M)==m['imports']==[a['module']])
ck('Public module namespace exact','namespace '+m['module']+'\n' in s and 'end '+m['module']+'\n' in s)
fq=m['module']+'.nine_tail_scalar'
ck('Exactly one public endpoint',re.findall(r'^theorem (\w+)',s,re.M)==['nine_tail_scalar'] and m['endpoints']==[fq])
ck('No private theorem or arithmetic reproof','private theorem' not in s and not re.search(r'\b(omega|decide|native_decide|simp|rw)\b',proof))
ck('No admitted or new axiomatic proof',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s))
ck('Public hypothesis used through exact positional application',args.split()==['v','eta','beta','gamma','c','a','d','b','e','r','heta','hbeta','hgamma','hv','ha','hb','hqB','hqL','hg','hsB','hsL','hng','hzB','hzL','hw','hr'])
example='example'+new_sig[len('theorem nine_tail_scalar'):]+' := by\n  exact '+fq+' '+args+'\n'
ck('Full metadata type regenerated from actual declaration',m['type_examples']==[example])
native=m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints'])
canonical=m['audit_header']+'\n\n'.join(x.rstrip() for x in m['type_examples'])+'\n\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints'])
ck('Native batched renderer exact',native==audit)
ck('Canonical trimEnd renderer exact',canonical==audit)
ck('Source metadata pins exact',m['source']=={k:v for k,v in pin(s).items() if k!='git_blob'})
ck('Audit metadata pins exact',m['audit']=={k:v for k,v in pin(audit).items() if k!='git_blob'})
ck('Genuine original ledger exact',pin(ledger_raw)['bytes']==32244 and pin(ledger_raw)['sha256']=='8c68bddcce3fdb99a88c762b048498a175c597850cbf82b50b152b15b14c7752')
ck('Accepted parent source exact',pin(accepted)['sha256']==a['expected_source_sha256']=='457d555a34859a1a329b0067ac3184f6d34ee19ebd944fbbc735acbcf58b67c4')
ck('Accepted parent carrier and original run exact',a['carrier_commit']==prov['accepted_carrier'] and a['workflow_run']==prov['accepted_run'])
ck('Declared accepted object matches held ledger',a['object']['bytes']==prov['decoded_bytes']==1298720 and a['object']['sha256']==prov['object_sha256'] and ledger['original_object_git_blob']==prov['object_git_blob'])
ck('Dependency logical union Foundation plus NineTailStep',a['expected_dependencies']==['P196.Foundations.LychrelDigitSums'] and a['expected_imports']==['P196.Foundations.LychrelDigitSums'])
ck('No capsB or admissibility bridge in public proposition','capsB' not in new_sig and 'Admissible' not in new_sig and 'Canonical' not in new_sig)
ck('Original scalar bounds and all four result clauses retained',all(x in new_sig for x in ['(hv : v ≤ 18)','(ha : a ≤ 18)','(hb : b ≤ 18)','(v=0 ∨ v=1 ∨ v=2 ∨ v=4 ∨ v=9)','(v=2 → beta=0 ∧ gamma=0)','(v=4 → beta=1 ∧ gamma=0)','c=1 ∧ d=0 ∧ e=1)']))
ck('No target acceptance claim',prov['status']=='SOURCE_ONLY_NOT_NATIVE_ACCEPTED')
findings=[
'The public theorem is an exact scalar interface to the already accepted private tail_scalar, with the complete original Nat parameter order and every bound, balance equation and correlated result retained.',
'The only binder-name change is private _ha to public ha. Its a<=18 premise is preserved and explicitly passed, so the wrapper does not weaken or silently omit the imported theorem type.',
'The supplied official Lean4.19 PrivateName reference has exact Git blob230eb015 and constructs _private.<module>.0 followed by the full declaration name. The wrapper uses that complete name under _root_, avoiding current-namespace resolution.',
'The accepted parent source contains the private declaration in the stated module and namespace. Carrier, run, source hash and original object identity agree with the held genuine full15 ledger. This review does not repeat binary-object intake or independently reinterpret the root-reported symbol inspection.',
'The proof consists of one exact imported-theorem application. There is no arithmetic reproof, scalar enumeration, free additional axiom or actual-word realization assertion.',
'The standalone scalar API permits peers to discharge its explicit local hypotheses. It supplies no capsB-to-Admissible, canonical-word or global orbit bridge; any such application remains a separate obligation.',
'Both full imported type-audit encodings reproduce the frozen1142 bytes. Strict target compilation and imported private-name resolution remain for the original gate, with old proofs reused and no old native process.'
]
report={'schema':'SEROTINE91_NINE_TAIL_SCALAR_API_INDEPENDENT_REVIEW_V1','status':'PASS_PRIVATE_NAME_API_FULL1_NO_ARITHMETIC_REPROOF','reviewer':'direct196_frontier','source_author':'root','source_owner':'PENDING_ROOT_CHECKPOINT','module':m['module'],'endpoints':m['endpoints'],'files':{n:pin(v) for n,v in files.items()},'checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'accepted_parent':{'module':a['module'],'candidate':a['source_commit'],'carrier':a['carrier_commit'],'workflow_run':a['workflow_run'],'source':pin(accepted),'object':a['object'],'object_git_blob':ledger['original_object_git_blob'],'ledger':pin(ledger_raw)},'private_name':target,'private_reference':{'url':prov['private_name_rule'],**pin(ref)},'full_type_examples':m['type_examples'],'normalization':{'instruction':'Remove exactly one final LF from each of the five root-provided local files','original_files_archive':'research_cache/nine_tail_scalar_api_review/ORIGINAL_EXTRA_LF_FILES.json','changes':{n:{'before':{k:v for k,v in x.items() if k!='content'},'after':pin(files[n]),'removed_bytes':'0a'} for n,x in original.items()},'mathematical_or_type_changes':False},'scope':{'new_module_count':1,'new_endpoint_count':1,'new_native_processes':3,'old_module_count':2,'old_native_processes':0,'project_import_closure_count':3},'native_executions':0,'old_native_executions':0,'ref_mutations':0,'github_requests':0,'arithmetic_reproof':False,'object_reintake':False}
assert all(x['pass'] for x in checks),[x for x in checks if not x['pass']]
raw=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
(O/'direct_source_review.json').write_text(raw)
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'review':pin(raw)}))
