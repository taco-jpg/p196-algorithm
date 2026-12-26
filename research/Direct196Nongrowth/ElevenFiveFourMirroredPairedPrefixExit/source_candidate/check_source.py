from pathlib import Path
import json,re,hashlib,importlib.util,contextlib,io
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def check(n,t):
 checks.append({'label':n,'pass':bool(t)})
 if not t:raise AssertionError(n)
def eq(n,a,b):check(n,a==b)
m=json.loads(read('ENDPOINTS.json'));source_name=m['module'].split('.')[-1]+'.lean.txt'
generated=[source_name,'ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','PROVENANCE.json','CONTEXT_MANIFEST.json','PROOF.md','Header.lean.inc','PublicPoint.lean.inc','CopiedHelpers.lean.inc','COPIED_HELPERS.json','EXPORT_DELTA.json']
before={n:read(n) for n in generated}
spec=importlib.util.spec_from_file_location('build',P/'build_source.py');B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
with contextlib.redirect_stdout(io.StringIO()):B.main()
for n,s in before.items():eq('exact regeneration '+n,read(n),s)
U=B.U;s=read(source_name);a=read('ImportedAudit.lean.txt');c=json.loads(read('CONSTRUCTION.json'));m=json.loads(read('ENDPOINTS.json'));p=json.loads(read('PROVENANCE.json'));d=json.loads(read('EXPORT_DELTA.json'));origin=read('context/PairedFirstExit.lean.txt')
eq('source pin',m['source'],pin(s));eq('audit pin',m['audit'],pin(a));eq('source provenance',p['source'],pin(s));eq('audit provenance',p['audit'],pin(a))
eq('accepted origin exact',p['accepted_origin']['source']['sha256'],pin(origin)['sha256']);eq('accepted origin Git',p['accepted_origin']['source']['git_blob'],pin(origin)['git_blob'])
eq('accepted admission retained',p['accepted_origin']['admission'],'196ca5ea8c3d57516b86449293795b2a29535df8')
eq('one endpoint20',[e['argument_count'] for e in m['endpoints']],[20]);eq('literal import',m['imports'],['P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit'])
eq('unchanged options',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',origin))
eq('ten literal helpers',len(c['copied_helpers']),10)
for n,v in json.loads(read('COPIED_HELPERS.json')).items():
 orig=B.declaration(origin,n);eq('complete helper origin '+n,v['declaration'],orig);eq('complete helper output '+n,B.declaration(s,n),orig);eq('helper pin '+n,v['pin'],pin(orig))
old=B.declaration(origin,'mirrored_paired_first_non_nine');new=B.declaration(s,'mirrored_paired_first_non_nine_from_prefix')
eq('original full declaration retained',d['original_declaration'],old);eq('new full declaration retained',d['new_declaration'],new)
inverse=new
for i,x in reversed(list(enumerate(d['exact_replacements']))):
 eq('inverse count '+str(i),inverse.count(x['after']),x['count']);inverse=inverse.replace(x['after'],x['before'])
eq('entire source inverse',inverse,old)
eq('literal entire finite proof',new[new.index('  have hgo :'):new.index('  exact ⟨hSelected,')],d['unchanged_finite_body'])
eq('finite proof is original bytes',d['unchanged_finite_body'],old[old.index('  have hgo :'):old.index('  exact ⟨hSelected,')])
for needle in ['mirrored_pair_frontier_room','physical_eight_seventeen_nine_pair','induction d using Nat.strongRecOn','hEarlierPairs','hEarlierPoints','MirroredPairRecord e u E L selected','MirroredPairedStop e u E L k selected n']:
 check('retained complete finite feature '+needle,needle in new)
eq('single physical pair call',new.count('physical_eight_seventeen_nine_pair'),1);eq('single accepted room call',new.count(':= mirrored_pair_frontier_room'),1)
eq('slim selected type references',new.count('MirroredSelectedPrefix'),2);eq('old certificate not asserted',new.count('MirroredSelectedExit'),0)
for key in ['native','provider_original','ref_main','new_scalar_table']:eq('no operation '+key,p['actions'][key],0)
eq('no admission claim',p['actions']['acceptance_claim'],False)
for name,v in json.loads(read('CONTEXT_MANIFEST.json')).items():eq('exact context '+name,pin(read('context/'+name)),v)
for n,definition in {**c['external_definitions'],**c['own_definitions']}.items():
 mapping=c['audit_local_binder_renamings'][n];inv={v:k for k,v in mapping.items()};body=c['audit_definitions'][n]['body'];restored=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda x:inv.get(x[0],x[0]),body)
 eq('alpha inverse '+n,restored,definition['body']);check('alpha no parameter collision '+n,not set(mapping)&set(definition['parameters']))
for e in m['endpoints']:
 typ=U.theorem(s,e['name']);eq('complete public type',typ,e['source_type']);args,result=U.split_type(typ);eq('all argument order',U.binders(args),e['argument_names'])
 ea,ua=U.expand(args,c['audit_definitions']);er,ur=U.expand(result,c['audit_definitions']);eq('full expanded audit type',e['expanded_type'],ea+' :\n    '+er);check('full literal example in audit',e['complete_audit_example'] in a)
 for n in {**c['external_definitions'],**c['own_definitions']}:check('no opaque audit predicate '+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
eq('one complete example',len(re.findall(r'(?m)^example\b',a)),1);eq('one axiom query',len(re.findall(r'(?m)^#print axioms',a)),1)
for n,b in [('source',s),('audit',a)]:
 check(n+' final LF',b.endswith('\n'));check(n+' no hole/custom axiom',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b',b))
findings=['The full accepted selected certificate contains fields not retained by the original25/32 caller.','The new four-field record asserts only the actually available prefix information.','All20 argument positions are preserved apart from that explicitly weaker record type.','The original accepted module remains unchanged.','Ten private helpers are copied literally with complete provenance.','The entire finite induction is byte-identical.','The accepted frontier-room theorem still excludes both actual boundary collisions.','The same23-argument physical pair supplier is called exactly once per successful pair in the copied induction.','The selected-distance rank, ordered prior pairs and prior points are unchanged.','The final strict/equality alternatives and stronger stop+1<E room are retained.','The full imported audit expands both the input record and every output history field.','This new export is source-only; no new native result or admission is claimed.']
report={'schema':'p196-selected-prefix-export-author-v1','module':m['module'],'status':'PASS_SOURCE_DATA_NATIVE_PENDING','source':pin(s),'audit':pin(a),'checks_passed':len(checks),'findings_count':len(findings),'checks':checks,'findings':findings,'native':0,'provider_original':0,'ref_main':0,'acceptance_claim':False}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(a),'report':pin(read('AUTHOR_CHECKS.json'))}))
