from pathlib import Path
import json,re,hashlib
P=Path('/tmp/p196-root95-generic1091-full-review');C=Path('/tmp/p196-serotine651-generic1091-reuse-89d5cf3e');O=Path('/tmp/p196-serotine651-generic1091-full-f1f64cee');X=Path('/tmp/p196-root95-unrun-four-run-1/p196-root95-durable/context')
S=(C/'sources/TenNineOneUniformIncoming.lean.txt').read_text();A=(C/'sources/ImportedAudit.lean.txt').read_text();old=(O/'sources/TenNineOneUniformIncoming.lean.txt').read_text()
api=json.loads((C/'API_BINDINGS.json').read_text());delta=json.loads((C/'REUSE_DELTA.json').read_text());dep=json.loads((P/'DEPENDENCY_BINDINGS.json').read_text());ps=json.loads(Path('/tmp/p196-accepted173-reuse-618/PROVIDERS173.json').read_text())['providers'];providers={p['module']:p for p in ps};checks=[]
def ck(n,v):checks.append(dict(name=n,passed=bool(v)));assert v,n
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return {k:p.get(k,p.get('blob') if k=='git_blob' else None) for k in ['bytes','sha256','git_blob']}
def dtype(s,n):return re.search(r'^theorem '+re.escape(n)+r'([\s\S]*?)\s*:=',s,re.M).group(1).rstrip()
ck('whole current source',pin(S.encode())==api['source']==delta['source']);ck('whole audit',pin(A.encode())==api['audit']==delta['audit']);ck('whole old source',pin(old.encode())==delta['old_source'])
x=old
for f in delta['frames']:ck('single frame '+f['label'],x.count(f['old'])==1);x=x.replace(f['old'],f['new'],1)
ck('exact complete four-frame reconstruction',x==S)
ck('no proof escape',not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b',re.sub(r'^#print axioms.*$','',S+'\n'+A,flags=re.M)))
for ep in api['endpoints']:
 n=ep['name'];short=n.rsplit('.',1)[1];raw=dtype(S,short)
 ck('whole public type '+short,raw==ep['raw_type']==api['raw_public_types'][n]==dtype(old,short));ck('whole imported example '+short,'example'+raw+' :=' in A);ck('six explicit callers '+short,ep['callers']==['k','W','d','hW','hcanon','hprefix'] and n+' '+' '.join(ep['callers']) in A);ck('whole public proof literal '+short,S[S.index('theorem '+short):]==old[old.index('theorem '+short):]);ck('source and imported axiom selectors '+short,S.count('#print axioms '+n)==1 and A.count('#print axioms '+n)==1)
sources={}
for k in ['CP154','CP159','CP160','CP161']:
 d=dep[k];m=d['module'];b=(P/(k+'.source.lean.txt')).read_bytes() if k in ['CP160','CP161'] else (X/(m.replace('.','/')+'.lean')).read_bytes();sources[k]=b.decode();ck(k+' actual source identity',pin(b)==norm(d['source']))
 if k in ['CP154','CP159']:ck(k+' accepted pair',norm(providers[m]['source'])==norm(d['source']) and norm(providers[m]['object'])==norm(d.get('logical_object',d.get('object'))))
 for i,decl in enumerate(d['used_interfaces']):ck(k+' full used declaration '+str(i),decl in sources[k])
for n,b in api['complete_predicate_bodies'].items():ck('whole inherited predicate '+n,b in sources['CP161'])
d=dep['classifier'];b=(X/(d['module'].replace('.','/')+'.lean')).read_bytes();ck('Root93 actual source',pin(b)==norm(d['source']))
for n,v in dep['root93_private_utilities'].items():ck('Root93 full generic '+n,v in b.decode())
for k,d in dep['transitive_used'].items():
 b=(X/(d['module'].replace('.','/')+'.lean')).read_bytes();ck(k+' actual source',pin(b)==norm(d['source']))
 for n,v in d.get('complete_declarations',{}).items():ck(k+' full actual declaration '+n,v in b.decode())
 if 'complete_declaration' in d:ck(k+' full actual declaration',d['complete_declaration'] in b.decode())
u=delta['reused_supplier'];b=(X/(u['module'].replace('.','/')+'.lean')).read_bytes();ck('accepted312-small exact pair',pin(b)==norm(u['source']) and norm(providers[u['module']]['object'])==norm(u['object']));ck('accepted312-small whole type',dtype(b.decode(),'actual_three_twelve_small_impossible')==u['full_type'])
for macro,module in dep['private_name_macros']['defining_modules'].items():
 block=re.search(r'macro "'+macro+r'\["[\s\S]*?(?=\n\n)',S).group(0);ck('private defining module '+macro,'let supplier := `'+module in block and 'Lean.mkPrivateNameCore supplier (space ++ n.getId)' in block)
known=set(providers)|{dep[k]['module'] for k in ['CP160','CP161']}|{'Lean','Init','Std'}
for k,s in [('current',S),('CP160',sources['CP160']),('CP161',sources['CP161'])]:ck(k+' accepted import closure',all(m in known for m in re.findall(r'^import (\S+)',s,re.M)))
out={k:api[k] for k in ['module','source','audit','endpoints','raw_public_types','full_public_types','argument_order','explicit_argument_counts','source_axiom_commands','audit_axiom_commands','complete_predicate_bodies','full_endpoint_count','explicit_caller_argument_count']}
out.update(schema='p196-independent-full-source-api-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING',reviewer='root95',source_author='receiver651',reviewed_commit='45f6f4505e6421b910625956d9b7dcebf574c949',full_source_read=True,full_audit_read=True,checks=checks,checks_passed=len(checks),checks_failed=0,source_changed_by_reviewer=False,audit_changed=False,native_acceptance=False,permitted_native_axioms=['propext','Classical.choice','Quot.sound'],dependency_bindings=dep,source_reuse_delta=delta,findings=['Arbitrary-fourth actual5410 exclusion keeps both growth modes. Fixed-fourth CP160 endpoints are not substituted.','Same G9911 predecessor and same older NG4915/41415 preserve both clocks, widths, all carry vectors and eight physical cuts.','Symmetry and odd-center parity exclude K4/5. J6 contradicts accepted large4915 exclusion; K/J>=7 and W>=8 are conclusions.','b0 gives older-fourth9..12; b1 gives older-fourth-plus-p<10. Physical b/p identities remain.','Three duplicate private3124 declarations removed in favor of accepted Slice02 v4.','Native compilation, same-object replay and imported audit remain required. CP160/161 accepted original pairs are restored without replay.'],operations=dict(native_invocations=0,accepted_provider_replays=0,new_branches=0),p196_status='UNRESOLVED')
(P/'COMBINED_REVIEW.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':out['status'],'checks_passed':len(checks),'checks_failed':0,'review':pin((P/'COMBINED_REVIEW.json').read_bytes())}))
