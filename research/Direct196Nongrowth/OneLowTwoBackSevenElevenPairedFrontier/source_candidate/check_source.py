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
generated=[source_name,'ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','PROVENANCE.json','CONTEXT_MANIFEST.json','PROOF.md','Header.lean.inc','CopiedHelpers.lean.inc','COPIED_HELPERS.json','PublicSelected.lean.inc']
saved={n:read(n) for n in generated};spec=importlib.util.spec_from_file_location('build',P/'build_source.py');B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
with contextlib.redirect_stdout(io.StringIO()):B.main()
for n,t in saved.items():eq('exact regeneration '+n,read(n),t)
U=B.U;s=read(source_name);a=read('ImportedAudit.lean.txt');m=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'));p=json.loads(read('PROVENANCE.json'));parent=read('context/Parent.lean.txt');generic=read('context/Generic.lean.txt')
eq('source pin',m['source'],pin(s));eq('audit pin',m['audit'],pin(a));eq('source provenance',p['source'],pin(s));eq('audit provenance',p['audit'],pin(a));eq('one full32 endpoint',[e['argument_count'] for e in m['endpoints']],[32])
pt=U.theorem(parent,B.PARENT_NAME);pa,pr=U.split_type(pt);typ=U.theorem(s,B.NAME);args,result=U.split_type(typ)
eq('exact original32 argument bytes',args,pa);eq('all original32 argument order',U.binders(args),U.binders(pa));eq('complete old parent type record',c['parent_result'],pr)
check('original hFirst is only u0','(hFirst : u 0=1)' in args);check('no u1 domain premise','u 1=7' not in args);check('no selected<E domain premise','selected<E' not in args);check('no T2 domain premise','carry (nextColumns u L) 2=1' not in args)
eq('unchanged proof settings',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',parent))
profile=c['own_definitions']['SevenElevenPairedFrontierProgress']['body'];proof=read('SelectedProof.lean.inc')
check('entire c31a parent first',profile.startswith('SevenElevenBaseOneFrontierProgress e u E L start i selected ∧'))
for text in ['∀ currentStop','i+10≤currentStop','currentStop≤selected','currentStop<E','Frame e u E L currentStop 1','u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8','currentStop=selected → u currentStop=8','u 1=7 → u currentStop=4','u (currentStop+1)=7 → u (currentStop+2)=7','currentStop+3<selected → u (currentStop+3)=4','BaseOnePairedPrefixReturn e u E L i currentStop selected']:check('same-stop new result '+text,text in profile)
check('u0 is discharged not added as guard','u 0=1' not in profile);check('selected<E removed from new branch','selected<E' not in profile)
eq('one entire original32 call',proof.count(B.PARENT_NAME),1);eq('one exact new25 call',proof.count('selected_base_one_paired_frontier'),1)
check('complete original32 call arguments','e u E L start i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0\n    hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst\n    hStart hBetween hSelectedL hExit hPrefix' in proof)
check('exact new25 arguments','selected_base_one_paired_frontier e u E L i currentStop selected\n    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0\n    hOrigin hLe hSelectedL hFrame hCases hEqual hCurrentPrefix hExit' in proof)
check('only leading digit discharged','exact hPaired.2 hFirst' in proof)
check('same prefix restriction','prefix_start_before_later_stop start i currentStop v hStart hLater hCurrent' in proof)
eq('no finite witness selected in caller',proof.count('obtain'),0);eq('no new scalar tactic in public caller',proof.count('omega'),0)
copied=json.loads(read('COPIED_HELPERS.json'));eq('three literal geometric helpers',len(copied),3)
for n,v in copied.items():
 origin=B.declaration(parent,n);eq('copied full helper '+n,B.declaration(s,n),origin);eq('saved full helper '+n,v['declaration'],origin);eq('helper pin '+n,v['pin'],pin(origin))
gc=json.loads(read('context/GenericConstruction.json'));pc=json.loads(read('context/ParentConstruction.json'))
for n,v in {**pc['external_definitions'],**pc['own_definitions']}.items():eq('entire previous definition '+n,c['external_definitions'][n],v)
for n,v in {**gc['external_definitions'],**gc['own_definitions']}.items():eq('exact new generic definition '+n,c['external_definitions'][n],v)
gm=json.loads(read('context/GenericEndpoints.json'));eq('generic full25 bound',[x['argument_count'] for x in gm['endpoints']],[25]);eq('generic exact source',gm['source'],pin(generic))
eq('genuine generic packet',p['generic_packet'],'0e491691dac6c6ddb4cfc124c65c9ffc7a955e98');gpub=json.loads(read('context/GenericPublication.json'));eq('generic actual create',gpub['packet']['created'],True);eq('generic direct full readback',gpub['packet']['full_readback'],True);eq('generic packet receipt',gpub['packet']['sha'],p['generic_packet'])
eq('parent whole packet',p['parent_packet'],'c31a4636c3f5d2c936df54e4484a91dd52477542');eq('parent connected transfer',p['parent_transfer_manifest'],'91afeb2b6aa779e909804d429dfe9eedad3a9707')
for n,v in json.loads(read('CONTEXT_MANIFEST.json')).items():eq('exact input '+n,pin(read('context/'+n)),v)
defs={**c['external_definitions'],**c['own_definitions']}
for n,v in defs.items():
 ren=c['audit_local_binder_renamings'][n];inv={v:k for k,v in ren.items()};restored=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda x:inv.get(x[0],x[0]),c['audit_definitions'][n]['body']);eq('audit full alpha inverse '+n,restored,v['body']);check('audit no parameter capture '+n,not set(ren)&set(v['parameters']))
for e in m['endpoints']:
 eq('complete public type',typ,e['source_type']);ea,ua=U.expand(args,c['audit_definitions']);er,ur=U.expand(result,c['audit_definitions']);eq('entire full expanded audit',e['expanded_type'],ea+' :\n    '+er);eq('complete expansion map',e['unfolded_definitions'],list(dict.fromkeys(ua+ur)));check('entire example retained',e['complete_audit_example'] in a)
 for n in defs:check('no opaque predicate in full audit '+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
eq('one complete example',len(re.findall(r'(?m)^example\b',a)),1);eq('one axiom query',len(re.findall(r'(?m)^#print axioms',a)),1)
for n,t in [('source',s),('audit',a)]:check(n+' no holes/custom axioms',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b',t));check(n+' final LF',t.endswith('\n'))
for key in ['native','provider_original','ref_main','new_scalar_table']:eq('no action '+key,p['actions'][key],0)
eq('no acceptance claim',p['actions']['acceptance_claim'],False)
findings=['All32 original domain arguments and their order are unchanged.','The entire c31a conclusion is retained first.','All older equality exits and unhandled arms remain.','The same currentStop comes from the existing universal position/frame fields.','The original first-digit premise is only u0=1.','The u1=7 condition stays conclusion-side; no assumption is promoted.','One exact25-argument call supplies the new controlled return.','Original positivity and prefix restrictions are copied with unchanged bodies.','The same origin/currentStop/selected indices pass through the call.','No new finite witness is selected in the caller.','The generic result retains one pairedN, every ordered pair, every earlier point and both final-position alternatives.','Both distance decreases refer to the same returned stop.','selected=E now makes that returned stop strict without an added room premise.','No full Q/S/Z certificate is fabricated; the precise prefix export remains a new dependency.','The full imported audit expands the complete old parent and new result with alpha-renaming inverses.','No native, provider-original, ref action or admission is claimed.']
report={'schema':'p196-original32-paired-frontier-author-v1','module':m['module'],'status':'PASS_SOURCE_DATA_NATIVE_PENDING','source':pin(s),'audit':pin(a),'checks_passed':len(checks),'findings_count':len(findings),'checks':checks,'findings':findings,'native':0,'provider_original':0,'ref_main':0,'acceptance_claim':False}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(a),'report':pin(read('AUTHOR_CHECKS.json'))}))
