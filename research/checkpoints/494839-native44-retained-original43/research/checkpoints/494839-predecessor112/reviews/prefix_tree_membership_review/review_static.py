import ast,base64,hashlib,json,re
from pathlib import Path
R=Path('/workspace/scratch/494839441414')
P=R/'frontier_prefix_tree_membership/packet'
O=R/'semantic_recovery/prefix_tree_membership_review'
O.mkdir(parents=True,exist_ok=True)
def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
checks=[]
def ck(name,ok):
 checks.append(dict(name=name,passed=bool(ok)))
 if not ok:raise AssertionError(name)
def raw(name):return (P/name).read_bytes()
def js(name):return json.loads(raw(name))
m,i,h=js('MANIFEST.json'),js('PACKAGE_INDEX.json'),js('HELPER_IDENTITY.json')
ck('assigned manifest',pin(raw('MANIFEST.json'))['git_blob']=='aeee9824baec76144615cc0ced9189624fe68146')
ck('assigned index',pin(raw('PACKAGE_INDEX.json'))['git_blob']=='a88b16676788e2c9f05a0fbde065131b496a4d45')
ck('index exact manifest mapping',i['files']==dict(m['files'],**{'MANIFEST.json':pin(raw('MANIFEST.json'))}))
for path,p in i['files'].items():ck('full packet file '+path,pin(raw(path))==p)
ck('exact18 files',len(i['files'])+1==18 and {str(x.relative_to(P)) for x in P.rglob('*') if x.is_file()}==set(i['files'])|{'PACKAGE_INDEX.json'})
s=raw('SOURCE.lean.txt').decode()
ck('complete source identity',pin(s)==m['source']==h['source'])
rx=re.compile(r'^(inductive|def|theorem) ([A-Za-z0-9_]+)\b',re.M)
decls=[]
for match in rx.finditer(s):
 ends=[x.start() for x in re.finditer(r'^(?:inductive|def|theorem) |^#print |^end ',s[match.end():],re.M)]
 end=match.end()+min(ends) if ends else len(s)
 b=s[match.start():end].strip()
 if match.group(1)=='inductive':t=b.split(' where',1)[0]
 elif ':=' in b:t=b.split(':=',1)[0].strip()
 else:t=b.split('\n',1)[0].strip()
 d=next(x for x in h['declarations'] if x['name']==match.group(2))
 ck('complete body/type '+d['name'],b==d['complete_declaration'] and t==d['statement'] and pin(b)==d['complete_declaration_pin'] and pin(t)==d['statement_pin'] and d['kind']==match.group(1))
 decls.append(d)
ck('seven complete declarations',len(decls)==7)
reg=js('REGISTRY.preview.json')['modules'][0]
expected=[dict(name='W20ScalarT240.PrefixTreeMembership.'+x['name'],statement=x['statement'],statement_sha256=x['statement_pin']['sha256']) for x in decls if x['kind']=='theorem']
ck('two exact public registry types',reg['public_endpoints']==expected and reg['source']==m['source'])
dep=raw('dependencies/ActualPrefixGuardedForward.lean.txt').decode()
d=h['dependencies'][0]
dtype=dep.split('theorem caps_guarded_forward_mem',1)[1].split(':= by',1)[0].strip()
dtype='theorem caps_guarded_forward_mem'+dtype
# Preserve the original newline following the name.
dtype=dep[dep.index('theorem caps_guarded_forward_mem'):dep.index(':= by',dep.index('theorem caps_guarded_forward_mem'))].strip()
ck('full called actual transport API',pin(dep)==d['source'] and dtype==d['full_called_type'] and pin(dtype)==d['type_pin'])
ck('single exact source import',re.findall(r'^import (.+)$',s,re.M)==['P196.W20ScalarT240.ActualPrefixGuardedForward'])
delta=js('RUNNER_DELTA.json')
ck('runner full before/after pins',pin(delta['before_text'])==delta['before'] and pin(delta['after_text'])==delta['after']==pin(raw('RUNNER.py')))
normalize=lambda text:re.sub(r'^ALLOWED = .+$','ALLOWED = <owned module>',re.sub(r'^ROOT = .+$','ROOT = <owned directory>',text,flags=re.M),flags=re.M)
ck('runner only directory and target allowlist',normalize(delta['before_text'])==normalize(delta['after_text']))
ast.parse(delta['after_text'])
run=js('diagnostics/attempt-01/RUN.json'); started=js('diagnostics/attempt-01/STARTED.json')
ck('one original qualified pass',run['exit_code']==0 and run['source_before']==run['source_after']==m['source']==pin(raw('diagnostics/attempt-01/SOURCE.lean.txt')) and run['source_unchanged'])
ck('run identity and complete streams',pin(raw('diagnostics/attempt-01/RUN.json'))==m['qualified_execution'] and pin(raw('diagnostics/attempt-01/STDOUT.txt'))==run['stdout'] and pin(raw('diagnostics/attempt-01/STDERR.txt'))==run['stderr'] and run['full_capture'] and not run['capture_truncated'])
ck('started command/source exact',started['argv']==run['argv'] and started['source_before']==run['source_before'] and started['runner']==run['runner'])
ck('limits and no old rebuild',run['limits']==dict(address_space_bytes=6442450944,seconds=1200,threads=1) and run['dependency_compiles']==run['old_foundation_replays']==0 and run['official_acceptance'] is False and run['ledger_adoption'] is False)
en=js('objects/PrefixTreeMembership.olean.base64.json'); obj=base64.b64decode(en['content'],validate=True)
ck('original object complete envelope',pin(obj)==en['object']==run['object']==m['original_object'] and obj==raw('objects/PrefixTreeMembership.olean') and en['source']==m['source'] and en['original_run_record']==m['qualified_execution'])
stdout=raw('diagnostics/attempt-01/STDOUT.txt').decode()
ck('exact original axioms',stdout=="'W20ScalarT240.PrefixTreeMembership.contains_mem' depends on axioms: [propext]\n'W20ScalarT240.PrefixTreeMembership.caps_tree_forward_mem' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
record=dict(schema='p196-independent-prefix-tree-full-comparison-v1',status='PASS_SOURCE_MATH_API_METADATA_ONLY',manifest=pin(raw('MANIFEST.json')),index=pin(raw('PACKAGE_INDEX.json')),source=pin(s),checks=checks,check_count=len(checks),complete_declarations=decls,called_dependency=d,original_execution=pin(raw('diagnostics/attempt-01/RUN.json')),elapsed_seconds=run['elapsed_seconds'],original_object=m['original_object'],object_envelope=m['object_envelope'],reviewer_subject_execution=False,reviewer_state_enumeration=False)
txt=json.dumps(record,sort_keys=True,indent=2)+'\n';(O/'COMPARISON.json').write_text(txt)
print(json.dumps({'comparison':pin(txt),'checks':len(checks),'path':str(O/'COMPARISON.json')}))
