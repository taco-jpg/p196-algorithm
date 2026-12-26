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
def top_and(s):
 while s.startswith('let '):s=s.split('\n',1)[1].strip()
 out=[];start=0;depth=0
 for i,ch in enumerate(s):
  if depth==0 and s[start:].lstrip().startswith(('∃','∀')):out.append(s[start:].strip());return out
  if ch in '([{':depth+=1
  if ch in ')]}':depth-=1
  if ch=='∧' and depth==0:out.append(s[start:i].strip());start=i+1
 out.append(s[start:].strip());return out
m=json.loads(read('ENDPOINTS.json'));source_name=m['module'].split('.')[-1]+'.lean.txt'
generated=[source_name,'ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','PROVENANCE.json','CONTEXT_MANIFEST.json','PROOF.md','Header.lean.inc','CopiedHelpers.lean.inc','COPIED_HELPERS.json','PrivateBridge.lean.inc','CopiedReentryTail.lean.inc','PublicPoint.lean.inc','PublicProof.lean.inc']
saved={n:read(n) for n in generated};spec=importlib.util.spec_from_file_location('build',P/'build_source.py');B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
with contextlib.redirect_stdout(io.StringIO()):B.main()
for n,t in saved.items():eq('exact regeneration '+n,read(n),t)
U=B.U;s=read(source_name);a=read('ImportedAudit.lean.txt');m=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'));p=json.loads(read('PROVENANCE.json'))
eq('source pin',m['source'],pin(s));eq('audit pin',m['audit'],pin(a));eq('source provenance',p['source'],pin(s));eq('audit provenance',p['audit'],pin(a));eq('full endpoint25',[e['argument_count'] for e in m['endpoints']],[25])
eq('whole parent packet',p['whole_parent_packet'],'8237758a7666accce5770ba2868871bb210f195f');eq('export packet',p['prefix_export_packet'],'88baefb04a7df65b19bb73b0446ac1610184cc3f')
eq('source options unchanged',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',read('context/Frontier.lean.txt')))
typ=U.theorem(s,'selected_base_one_paired_frontier');args,result=U.split_type(typ);pargs,_=U.split_type(U.theorem(read('context/Frontier.lean.txt'),'selected_base_one_stop_frontier'))
eq('exact unchanged25 argument bytes',args,pargs);eq('parent type retained',c['parent_type'],U.theorem(read('context/Frontier.lean.txt'),'selected_base_one_stop_frontier'))
for text in ['u 0=1','u 1=7','selected<E','hFirst','hSecond']:check('no new domain '+text,text not in args)
defs={**c['external_definitions'],**c['own_definitions']};profile=c['own_definitions']['BaseOnePairedFrontier']['body'];progress=c['own_definitions']['BaseOnePairedPrefixReturn']['body']
eq('whole previous parent first',top_and(profile)[0],'BaseOneStopFrontier e u E L origin currentStop selected')
for text in ['u 0=1 → u 1=7 → u currentStop=4','u (currentStop+1)=7 → u (currentStop+2)=7','currentStop+3<selected → u (currentStop+3)=4']:check('exact conclusion guard '+text,text in profile)
check('new branch has no selected<E guard','selected<E' not in profile)
eq('older return retained first',top_and(progress)[0],'BaseOnePairedReturn e u E L origin currentStop selected')
for text in ['∃ pairedN','MirroredSelectedPrefix u L (currentStop+5) selected','MirroredPairedStop e u E L (currentStop+4) selected pairedN','BelowAncestorPairedStop e u E L (currentStop+4) selected pairedN','selected-(currentStop+4+2*pairedN+1)<selected-currentStop','selected-(currentStop+4+2*pairedN+1)<selected-origin','selected=E → currentStop+4+2*pairedN+1<selected']:check('same-witness result '+text,text in progress)
copied=json.loads(read('COPIED_HELPERS.json'));eq('thirteen exact helper copies',len(copied),13)
for n,v in copied.items():
 origin=B.declaration(read(v['origin']),n);eq('helper exact origin '+n,v['declaration'],origin);eq('helper actual source '+n,B.declaration(s,n),origin);eq('helper pin '+n,v['pin'],pin(origin))
oldtail=c['reentry_original_slice'];newtail=read('CopiedReentryTail.lean.inc');inverse=re.sub(r'\bcurrentStop\b','i',newtail).replace('hAdvanced.2.1 hFirstSeven','hParent.2.1 hFirstSeven')
eq('literal reentry slice inverse',inverse,oldtail)
orig=B.declaration(read('context/OddSevenCorridor.lean.txt'),'selected_odd_seven_four_corridor');eq('full reentry origin saved',c['reentry_original_declaration'],orig)
eq('original slice exact',oldtail,orig.split('  intro hFirstSeven hSecondSeven\n',1)[1].split('  exact physical_seven_four_paired_bridge',1)[0])
proof=read('PublicProof.lean.inc');bridge=read('PairedBridgeProof.lean.inc');geo=read('Geometry.lean.inc')
eq('one whole25 parent call',proof.count('selected_base_one_stop_frontier'),1);eq('one copied prefix7 call',proof.count('prefix_one_seven_t_carry_two u L hu hLTwo hU0 hFirst hSecond'),1)
eq('one finite supplier invocation',bridge.count('mirrored_paired_first_non_nine_from_prefix'),1)
for name,context,count in [('physical_mirrored_low_zero_one_rows','FourSmallFollowing.lean.txt',15),('physical_mirrored_four_incoming_rows','FourSmallFollowing.lean.txt',24),('physical_one_ten_incoming_nine','FourNineInlet.lean.txt',23),('mirrored_paired_first_non_nine_from_prefix','PairedPrefixExit.lean.txt',20)]:
 supplier=U.theorem(read('context/'+context),name);eq('literal supplier argument count '+name,len(U.binders(U.split_type(supplier)[0])),count);eq('one exact supplier call '+name,bridge.count(name),1)
for text in ['hU0 hFirst (Nat.le_trans hQLe hSelectedLe) (Or.inl hNextUB)','hP0 hQE hPrevious hLowPrevious','hQ0 hQE hPreviousQ hLowQ','he hu hLE heg heu hU0 hT0 hR0 hTTwo hFrame (Nat.le_refl (q+1))','hNextLe hSelectedPrefix','same_stop_below_ancestor e u E L q selected pairedN hStrongStop','pairedN,hStop,hReturnedRank','pairedN,hSameSelected,hStrongStop,hStop,hReturnedRank']:check('actual room or exact reuse '+text,text in bridge)
check('weak certificate explicitly constructed','⟨hNextLe,hSelectedL,hExit,hFuturePrefix⟩' in bridge);check('no strong selected certificate invented','MirroredSelectedExit' not in bridge)
for text in ['intro hFirst hSecond hFour hFirstSeven hSecondSeven hLaterStrict hLaterFour','width_at_least_two E L currentStop hEL hCurrent0 hCurrentE','hKStrict hSelectedRoom hTailPrefix hExitAt hFirst hTTwo hLaterStrict hLaterFour','hStrongAt : MirroredPairedStop','hStopAt : BelowAncestorPairedStop','stop_rank_below_origin origin currentStop selected pairedN hOrigin hStopLe','pairedN,hPrefixAt,hStrongAt,hStopAt,hCurrentRank,hOriginRank','rw [hEndpoint]\n  exact hStopAt.2.2.1']:check('same-stop public composition '+text,text in proof)
stop=top_and(defs['MirroredPairedStop']['body']);below=top_and(defs['BelowAncestorPairedStop']['body'])
eq('strong stop full seven fields',len(stop),7);eq('below stop full seven fields',len(below),7)
for i in [0,1,3,4,5,6]:eq('unchanged stop field '+str(i),stop[i],below[i])
eq('strong room',stop[2],'stop+1<E');eq('weakened room',below[2],'stop<E')
check('all strong witnesses retained by weakening','hNonNine,hPairs,hPoints,hPosition' in geo)
fc=json.loads(read('context/FrontierConstruction.json'))
for n,v in {**fc['external_definitions'],**fc['own_definitions']}.items():eq('whole parent definition '+n,c['external_definitions'][n],v)
for n,v in json.loads(read('CONTEXT_MANIFEST.json')).items():eq('context exact '+n,pin(read('context/'+n)),v)
native=json.loads(read('context/CompiledPrefixParentNativeResult.json'));eq('helper original source binding',native['source_sha256'],pin(read('context/CompiledPrefixParent.lean.txt'))['sha256'])
eq('actual helper parent stage statuses',[(x['stage'],x['exit_code']) for x in native['stages']],[('compile',0),('replay',0),('audit',124)]);eq('parent acceptance not promoted',native['acceptance_credit'],0)
for n,v in defs.items():
 ren=c['audit_local_binder_renamings'][n];inv={v:k for k,v in ren.items()};restored=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda x:inv.get(x[0],x[0]),c['audit_definitions'][n]['body']);eq('audit binder inverse '+n,restored,v['body'])
for e in m['endpoints']:
 eq('complete public type',U.theorem(s,e['name']),e['source_type']);ea,ua=U.expand(args,c['audit_definitions']);er,ur=U.expand(result,c['audit_definitions']);eq('full literal expanded audit',e['expanded_type'],ea+' :\n    '+er);check('complete example in audit',e['complete_audit_example'] in a)
 for n in defs:check('audit fully expands '+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
eq('one example',len(re.findall(r'(?m)^example\b',a)),1);eq('one axiom query',len(re.findall(r'(?m)^#print axioms',a)),1)
for n,t in [('source',s),('audit',a)]:check(n+' no holes/custom axiom',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b',t));check(n+' final LF',t.endswith('\n'))
for key in ['native','provider_original','ref_main','new_scalar_table']:eq('no operation '+key,p['actions'][key],0)
eq('no admission claim',p['actions']['acceptance_claim'],False)
findings=['The exact original25 domain is unchanged.','The complete8237 parent and all earlier alternatives remain the first result field.','u0=1 and u1=7 remain conclusion-side guards.','The two U7 and strict-U4 guards are unchanged; no future U9 premise is added.','The prefix carry derivation and its emission helper are literal db06 bytes.','The complete prefix source compiled/replayed but its audit timed out; no admission is inferred.','Actual next U-back1 with u0=1 gives the strict inlet room even when selected=E.','The existing physical15/24/23 suppliers retain their complete correlated outputs.','The exact U7 reentry slice reverses to the old supplier with only index/parent-name changes.','No Q/S/Z selected-certificate fields are manufactured.','The source-only prefix export supplies the full finite result with the same selected.','One pairedN is reused for every stronger and weaker stop record.','Every previous pair and every previous point is unchanged.','Both strict and selected-equality final alternatives remain.','The stronger stop+1<E room implies strictness when selected=E.','Both selected-distance decreases use the same stop and original origin.','The entire previous BaseOnePairedReturn is retained.','The full25 audit expands all old and new profiles with binder hygiene.','No scalar enumeration, native process, provider acquisition or ref action occurred.','New source and dependent export still require independent/native verification.']
report={'schema':'p196-base-one-paired-frontier-author-v1','module':m['module'],'status':'PASS_SOURCE_DATA_NATIVE_PENDING','source':pin(s),'audit':pin(a),'checks_passed':len(checks),'findings_count':len(findings),'checks':checks,'findings':findings,'native':0,'provider_original':0,'ref_main':0,'acceptance_claim':False}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(a),'report':pin(read('AUTHOR_CHECKS.json'))}))
