from pathlib import Path
import json,re,hashlib,importlib.util,contextlib,io,runpy
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def summary(v):
 if isinstance(v,str):return pin(v)
 s=json.dumps(v,sort_keys=True,ensure_ascii=False,separators=(',',':'))
 return v if len(s)<600 else {'canonical_json':pin(s),'complete_input_retained':True}
def check(n,test,evidence=None):
 checks.append({'label':n,'pass':bool(test),'evidence':evidence})
 if not test:raise AssertionError(n)
def eq(n,a,b):check(n,a==b,{'actual':summary(a),'expected':summary(b)})
def balanced(s):
 st=[];pairs={')':'(',']':'[','}':'{'}
 for ch in s:
  if ch in '([{':st.append(ch)
  if ch in ')]}':
   if not st or st.pop()!=pairs[ch]:return False
 return not st
def top_and(s):
 while s.startswith('let '):s=s.split('\n',1)[1].strip()
 out=[];start=0;depth=0
 for i,ch in enumerate(s):
  if depth==0 and s[start:].lstrip().startswith(('∃','∀')):out.append(s[start:].strip());return out
  if ch in '([{':depth+=1
  if ch in ')]}':depth-=1
  if ch=='∧' and depth==0:out.append(s[start:i].strip());start=i+1
 out.append(s[start:].strip());return out
def declaration(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end)\b)',tail)
 return tail[:end.start()+1] if end else tail

m0=json.loads(read('ENDPOINTS.json'));generic=m0['module'].endswith('BaseOneStopFrontier')
source_name='OneLowTwoBackBaseOneStopFrontier.lean.txt' if generic else 'OneLowTwoBackSevenElevenBaseOneFrontier.lean.txt'
generated=[source_name,'ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','PROVENANCE.json','FRONTIER.json','PROOF.md','Header.lean.inc','PublicPoint.lean.inc' if generic else 'PublicSelected.lean.inc']
if generic:generated+=['CopiedHelpers.lean.inc','COPIED_HELPERS.json','GeneralizedFour.lean.inc','GeneralizedSevenEight.lean.inc','ROOM_DELTA.json','InheritedDefinitions.lean.inc']
old={n:read(n) for n in generated}
spec=importlib.util.spec_from_file_location('source_builder',P/'build_source.py');B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
with contextlib.redirect_stdout(io.StringIO()):B.main();runpy.run_path(str(P/'write_metadata.py'))
for n,s in old.items():eq('exact regeneration '+n,read(n),s)
U=B.U;s=read(source_name);a=read('ImportedAudit.lean.txt');m=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'));p=json.loads(read('PROVENANCE.json'))
eq('public endpoint counts',[e['argument_count'] for e in m['endpoints']],[10,25] if generic else [32])
eq('all public endpoint names',re.findall(r'(?m)^theorem (\w+)',s),[e['name'] for e in m['endpoints']])
eq('full example count',len(re.findall(r'(?m)^example\b',a)),len(m['endpoints']));eq('axioms query count',len(re.findall(r'(?m)^#print axioms',a)),len(m['endpoints']))
eq('unchanged proof settings',re.findall(r'(?m)^set_option .+$',s),['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000'])
eq('source pin',m['source'],pin(s));eq('audit pin',m['audit'],pin(a));eq('source provenance',p['source'],pin(s));eq('audit provenance',p['audit'],pin(a))
defs={**c['external_definitions'],**c['own_definitions']}
for n,d in defs.items():
 ren=c['audit_local_binder_renamings'][n];inverse={v:k for k,v in ren.items()};ad=c['audit_definitions'][n]
 restored=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda z:inverse.get(z[0],z[0]),ad['body'])
 eq('exact alpha inverse '+n,restored,d['body']);check('alpha avoids parameters '+n,not set(ren)&set(d['parameters']))
for e in m['endpoints']:
 typ=U.theorem(s,e['name']);eq('actual public type '+e['name'],typ,e['source_type']);args,result=U.split_type(typ)
 eq('full argument order '+e['name'],U.binders(args),e['argument_names'])
 ea,ua=U.expand(args,c['audit_definitions']);er,ur=U.expand(result,c['audit_definitions'])
 eq('full expanded type '+e['name'],e['expanded_type'],ea+' :\n    '+er)
 eq('complete unfolding map '+e['name'],e['unfolded_definitions'],list(dict.fromkeys(ua+ur)))
 check('full audit example '+e['name'],e['complete_audit_example'] in a)
 for n in defs:check('predicate expanded '+e['name']+'/'+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
for name,v in json.loads(read('CONTEXT_MANIFEST.json')).items():eq('context exact '+name,pin(read('context/'+name)),{k:v[k] for k in ['bytes','sha256','git_blob']})
for name,body in [('source',s),('audit',a)]:
 check(name+' delimiters',balanced(body));check(name+' final LF',body.endswith('\n'));check(name+' no holes/custom axioms',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b',body))
for key in ['native','provider_original','ref_main','new_scalar_table']:eq('action '+key,p['actions'][key],0)
eq('no admission claim',p['actions']['acceptance_claim'],False)

if generic:
 parent=read('context/BaseOneStop.lean.txt');parenttype=U.theorem(parent,'selected_base_one_stop_return')
 args,result=U.split_type(m['endpoints'][1]['source_type']);oldargs,_=U.split_type(parenttype)
 eq('public25 exact original argument bytes',args,oldargs);check('first-digit remains conclusion-side','hFirst' not in args and 'u 0=1' not in args)
 check('selected<E not added','selected<E' not in args)
 copied=json.loads(read('COPIED_HELPERS.json'));eq('twenty exact existing helpers',len(copied),20)
 for n,d in copied.items():
  original=declaration(read(d['origin']),n);eq('helper origin '+n,d['declaration'],original);eq('helper source span '+n,declaration(s,n),original);eq('helper full pin '+n,d['pin'],pin(original))
 delta=json.loads(read('ROOM_DELTA.json'))
 for name,v in [('four',delta['four']),('seven_eight',delta['seven_eight'])]:
  origin=read('context/OddFourFourNine.lean.txt' if name=='four' else 'context/OddSevenEight.lean.txt')
  eq('original full declaration '+name,v['original_declaration'],declaration(origin,v['original_name']))
  eq('original full type '+name,v['original_type'],U.theorem(origin,v['original_name']))
  eq('unchanged full supplier result '+name,v['unchanged_result'],U.split_type(v['original_type'])[1])
  eq('only private selected room/first header '+name,v['new_arguments'],v['original_arguments'].replace('(hSelectedRoom : selected<E)','(hSelectedRoom : selected<L)')+'\n    (hFirst : u 0=1)')
  t=v['new_body']
  for index,edit in reversed(list(enumerate(v['body_replacements']))):
   eq('inverse edit unique '+name+'/'+str(index),t.count(edit['after']),1);t=t.replace(edit['after'],edit['before'],1)
  eq('entire original body inverse '+name,t,v['original_body'])
  check('complete private successor source '+name,v['new_declaration'] in s)
  own_type=declaration(s,v['new_name']).split(v['new_name'],1)[1].split(':= by',1)[0]
  eq('private result unchanged in actual source '+name,U.split_type(own_type)[1],v['unchanged_result'])
 eq('six body replacement spans',sum(len(delta[k]['body_replacements']) for k in ['four','seven_eight']),6)
 room=read('Room.lean.inc');proof=read('FrontierProof.lean.inc');public=read('PublicProof.lean.inc')
 for text in ['(hLe : cursor≤E)','carry u (L-cursor)=1 ∨','carry (nextColumns u L) (L-cursor)=1','change (u 0+0)/10=0','first_digit_successor_low_one','u L hu (by omega) hU0 hFirst','have hIndex : L-cursor=1','hULow.symm.trans hUBack','hTLow.symm.trans hTBack']:check('actual endpoint room '+text,text in room)
 eq('public6 exact room supplier arguments',len(U.binders(U.split_type(U.theorem(read('context/EndpointFrame.lean.txt'),'first_digit_successor_low_one'))[0])),6)
 eq('three actual room calls',s.count(':= one_or_successor_back_is_interior u E L k hu hEL'),3)
 eq('U-back room sites',s.count('hU0 hFirst (by omega) (Or.inl hUBK)'),2);eq('T-back room site',s.count('hU0 hFirst (by omega) (Or.inr hTBK)'),1)
 advanced=c['own_definitions']['BaseOneAdvancedComplete']['body'];old_advanced=U.split_type(U.theorem(read('context/OddSevenEight.lean.txt'),'selected_odd_seven_eight_following'))[1]
 eq('whole advanced supplier result exact alpha',advanced,re.sub(r'\bi\b','currentStop',old_advanced))
 profile=c['own_definitions']['BaseOneStopFrontier']['body'];eq('whole previous profile first field',top_and(profile)[0],'BaseOneStopProfile e u E L origin currentStop selected')
 for field in ['u 0=1 → u currentStop=4','BaseOneAdvancedComplete','BaseOneSurvivingDeparture','selected=E → BaseOneEndpointDeparture']:check('retained new profile field '+field,field in profile)
 frontier=c['own_definitions']['BaseOneSurvivingDeparture']['body'];end=c['own_definitions']['BaseOneEndpointDeparture']['body']
 for field in ['u nextStop=4','u nextStop=7','u nextStop=8','nextStop=selected','FourNextExitRows']:check('all successor alternatives '+field,field in frontier)
 for field in ['u followingStop=7 ∨ u followingStop=8','u followingStop=13','MirroredThirdRow u L followingStop=9','OddFourFourNineProgress','OddSevenFollowing','OddEightFollowing']:check('exact endpoint departures '+field,field in end)
 seven_fields=top_and(c['external_definitions']['OddSevenFollowing']['body']);eight_fields=top_and(c['external_definitions']['OddEightFollowing']['body'])
 eq('Seven profile22 fields',len(seven_fields),22);eq('Eight profile22 fields',len(eight_fields),22)
 eq('Seven room position3',seven_fields[2],'k<E');eq('Eight room position3',eight_fields[2],'k<E');eq('Eight U13 position17',eight_fields[16],'u k=13')
 check('Seven final selected alternatives',seven_fields[21].startswith('((k<selected'))
 check('Eight final selected alternatives',eight_fields[21].startswith('((k<selected'))
 for text in ['hAdvanced.1.1.2.2','hAdvanced.1.2 hFour.1','hAdvanced.2.1 hSeven.1','hAdvanced.2.2 hBefore hEight.1','hAdvanced.1.1.2.1.2.2.1','hEqual.1.trans hEndpoint','rw [hEndpoint]','Nat.ne_of_lt hStrict']:check('exact existing profile projection '+text,text in proof)
 check('original25 parent call kept','selected_base_one_stop_return e u E L origin currentStop selected' in public)
 check('first-digit only introduced after full parent','refine ⟨hParent,?_⟩\n  intro hFirst hFour' in public)
 check('leading digit supplies private adapter','hFour hBefore hSelectedRoom hPrefix hExit hFirst' in public)
 check('no re-table proof names',not re.search(r'(?m)^private theorem (?:odd_seven_rows|odd_eight_rows|zero_two_back_rows)\b',s))
 for result_name,source_file in [('OddFourNativeResult.json','OddFourFourNine.lean.txt'),('OddSevenEightNativeResult.json','OddSevenEight.lean.txt'),('EndpointFrameNativeResult.json','EndpointFrame.lean.txt')]:
  j=json.loads(read('context/'+result_name));eq('existing three saved stages '+result_name,sorted(x['stage'] for x in j['stages']),['audit','compile','replay'])
  for x in j['stages']:eq('saved source binding '+result_name+'/'+x['stage'],x['source_sha256'],pin(read('context/'+source_file))['sha256']);eq('saved exit '+result_name+'/'+x['stage'],x['exit_code'],0)
 findings=['The same origin/currentStop/selected indices remain explicit.','The public25 domain is literal22fb bytes; u0=1 is conclusion-side.','Actual leading-digit U-low1=0 and the existing public T-low1 endpoint exclude reflected index1 back carries equal to1.','All three following-room sites derive cursor<=E from selected<L and the grown width.','U4/U4 uses U-back1; U4/U7 uses T-back1; strict U4/U8 uses U-back1.','Room is established before the E-growth interior formula.','Twenty existing private helper bodies are literal copies with exact pins.','Six body edits invert to the complete original supplier bodies.','Both complete private supplier result types are unchanged.','All original successor rows, E aliases and carry correlations remain.','The complete previous BaseOneStopProfile is retained.','Strict first successors remain U4, U7 or U8, with all selected equality exits preserved.','At selected=E, inherited interior fields make the next and following positions strict.','Endpoint U7 retains following U7 or U8; endpoint U8 retains following U13/Q9.','U4 retains its full all-nine successor profile without claiming original-frame recurrence.','No scalar row or Support continuation is rederived.','The old guarded paired-return selected<E restriction remains untouched.','The full2 audit expands both10/25 public types with exact binder hygiene.','Existing native records are read-only provenance, not a new admission.','New source/native verification remains pending.']
else:
 parent=read('context/FiniteCorridor.lean.txt');ptype=U.theorem(parent,'selected_eight_three_seven_eleven_base_one_stop');args,result=U.split_type(m['endpoints'][0]['source_type'])
 eq('exact original32 argument bytes',args,U.split_type(ptype)[0]);eq('complete ed064 parent type record',c['parent_result'],U.split_type(ptype)[1])
 profile=c['own_definitions']['SevenElevenBaseOneFrontierProgress']['body'];proof=read('SelectedProof.lean.inc')
 check('whole ed064 parent retained',profile.startswith('SevenElevenBaseOneSelectedProgress e u E L start i selected ∧'))
 for field in ['∀ currentStop','i+10≤currentStop','currentStop≤selected','currentStop<E','Frame e u E L currentStop 1','u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8','currentStop=selected → u currentStop=8','BaseOneStopProfile e u E L i currentStop selected','BaseOneAdvancedComplete','BaseOneSurvivingDeparture','selected=E → BaseOneEndpointDeparture']:check('same-stop retained field '+field,field in profile)
 eq('one full parent call',proof.count('selected_eight_three_seven_eleven_base_one_stop'),1);eq('one new25 call',proof.count('selected_base_one_stop_frontier'),1)
 check('all original32 arguments supplied','e u E L start i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0\n    hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst\n    hStart hBetween hSelectedL hExit hPrefix' in proof)
 check('all25 new inputs supplied','selected_base_one_stop_frontier e u E L i currentStop selected\n    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0\n    hOrigin hLe hSelectedL hFrame hCases hEqual hCurrentPrefix hExit' in proof)
 check('original first digit discharged internally','exact ⟨hFrontier.1,hFrontier.2 hFirst⟩' in proof)
 check('first digit not an extra conclusion guard','u 0=1 →' not in profile)
 check('selected<E not added to public domain','selected<E' not in args)
 check('no new finite witness selection','first_non_nine' not in s)
 pc=json.loads(read('context/FiniteConstruction.json'))
 for n,d in {**pc['external_definitions'],**pc['own_definitions']}.items():eq('entire parent definition '+n,c['external_definitions'][n],d)
 gm=json.loads(read('context/BaseOneEndpoints.json'));eq('new generic full2', [x['argument_count'] for x in gm['endpoints']],[10,25]);eq('new generic source exact',gm['source'],pin(read('context/BaseOneStop.lean.txt')))
 eq('genuine old parent packet',p['parent_packet'],'ed0645756f042df94b413e17a3114a07f09440b7')
 if (P/'context/GenericPublicationReceipt.json').exists():
  receipt=json.loads(read('context/GenericPublicationReceipt.json'));eq('generic packet bound',p['generic_packet'],receipt['packet']['sha']);eq('generic created',receipt['packet']['created'],True);eq('generic complete readback',receipt['packet']['full_readback'],True)
 findings=['The complete ed064 parent is retained.','All32 original domain arguments are literal and unchanged.','Every original guard, equality, finite witness and ordered pair record remains.','The universal refinement uses the same exported currentStop.','Positivity and origin order follow from the existing i+10 bound.','The original Q9 prefix is restricted without a new premise.','One exact25-argument call supplies the new source result.','The original u0=1 argument discharges the new leading-digit guard internally.','The U4 successor profiles apply also at selected=E.','All strict U4/U7/U8 and selected equality rows remain.','Endpoint U7/U8 following departures are exposed without inventing return guards.','No existing scalar or step proof is duplicated in the consumer.','No stop is selected again.','The entire audit expands the retained parent and new profiles.','No new domain hypothesis or actual occurrence is asserted.','The new source/native gate remains pending.']
report={'schema':'p196-base-one-frontier-author-v1','module':m['module'],'status':'PASS_SOURCE_DATA_NATIVE_PENDING','source':pin(s),'audit':pin(a),'checks_passed':len(checks),'findings_count':len(findings),'checks':checks,'findings':findings,'native':0,'provider_original':0,'ref_main':0,'acceptance_claim':False}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'module':m['module'],'source':pin(s),'audit':pin(a),'checks':len(checks),'findings':len(findings),'report':pin(read('AUTHOR_CHECKS.json'))}))
