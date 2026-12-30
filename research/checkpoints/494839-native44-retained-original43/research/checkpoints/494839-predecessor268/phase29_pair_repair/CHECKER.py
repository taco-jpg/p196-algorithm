from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase25_forward';O=D/'pair_packet';P=D/'pair_repair';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
M='P196.W20ScalarT240.Terminal29PairFutureActual';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
before=(O/'source/P196/W20ScalarT240/Terminal29PairFutureActual.lean.txt').read_text()
ck('failed source exact',pin(before)['git_blob']=='b1e9b5d8b1359c2bfa56b094f0d119ab3d1e2e9d')
after=before
for eq in ['v11','v16']:
 old='  · refine ⟨a,aa,ca.symm.trans c1,?_,?_,?_,?_⟩\n    · simpa only ['+eq
 new='  · rw ['+eq+'] at q30 q31 q32\n    refine ⟨a,aa,ca.symm.trans c1,?_,?_,?_,?_⟩\n    · simpa only ['+eq
 ck('unique '+eq+' branch',after.count(old)==1);after=after.replace(old,new)
old='    rw [take_three_from_pair _ (by rw [ports.1]; exact hw),pair28]\n'
ck('unique actual28 identity',after.count(old)==1);after=after.replace(old,old+'    rfl\n')
source=D/'source/P196/W20ScalarT240/Terminal29PairFutureActual.lean';source.write_text(after)
oldapi=json.loads((O/'COMPLETE_API.json').read_text());api=copy.deepcopy(oldapi)
current_source=next(s for s in api['whole_sources'] if s['module']==M);current_source['source_text']=after;current_source['pin']=pin(after)
oldown=[r for r in oldapi['own_declarations'] if r['module']==M];newown=parse(after,M,current_source['path'])[1]
ck('declaration count unchanged',len(oldown)==len(newown))
for a,b in zip(oldown,newown):
 ck(a['name']+' name unchanged',a['name']==b['name']);ck(a['name']+' type unchanged',a['type']==b['type'])
 if a['name'] not in ['caps_phase29_selected_profile','caps_phase29_second_le_seventeen']:ck(a['name']+' complete unchanged',a['full']==b['full'])
ck('imports options audits unchanged',re.findall(r'^(?:import|set_option|#print).*$',before,re.M)==re.findall(r'^(?:import|set_option|#print).*$',after,re.M))
api['own_declarations']=[r for r in api['own_declarations'] if r['module']!=M]+newown
api['status']='STATEMENT_PRESERVING_REPAIR_NATIVE_PENDING'
for r in newown:
 sp=r['span'];ck(r['name']+' complete span',after[sp['char_start']:sp['char_end']]==r['full']);ck(r['name']+' split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(r['name']+' '+f+' pin',pin(r[f])==r[f+'_pin'])
ck('no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',after,re.M))
sourcepin=txt('source/P196/W20ScalarT240/Terminal29PairFutureActual.lean.txt',after)
inverse=save('INVERSE.json',{'schema':'P196_PHASE29_PAIR_ACTUAL_REPAIR_INVERSE_V1','before':pin(before),'after':sourcepin,'before_text':before,'after_text':after,'changes':['Rewrite v11 in q30/q31/q32 before simplification.','Rewrite v16 in q30/q31/q32 before simplification.','Close the remaining concrete Q28 appended-list identity by rfl.'],'statements_imports_options_audits_unchanged':True,'native_calls':0})
failure=R/'root_pending/checkpoint268/native/phase29_pair_actual_first';accepted=R/'root_pending/checkpoint268/native/phase29_pair_algebra_first'
receipt=json.loads((failure/'RECEIPT.json').read_text());ck('original failure preserved',receipt['source_git_blob']==pin(before)['git_blob'] and receipt['exit_code']==1 and receipt['object_bytes'] is None)
for name,d in [('original_actual_failure',failure),('accepted_algebra_original',accepted)]:
 for f in ['SOURCE.lean.txt','RECEIPT.json','STDOUT.txt','STDERR.txt']:txt('prior/'+name+'/'+f,(d/f).read_text())
j=json.loads((accepted/'RECEIPT.json').read_text());raw=pin(Path(j['object']).read_bytes());alg=next(s for s in api['whole_sources'] if s['module'].endswith('Terminal29PairFutureAlgebra'))
ck('accepted Algebra exact',j['status']=='PASS' and j['source_git_blob']==alg['pin']['git_blob'] and j['exit_code']==0)
ck('accepted Algebra raw exact',raw['sha256']==j['object_sha256'] and raw['bytes']==j['object_bytes'])
out=(accepted/'STDOUT.txt').read_text();audits=re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out)
ck('four actual Algebra audits',len(audits)==4 and 'sorryAx' not in out)
projection=json.loads((O/'NATIVE_PROJECTION.json').read_text());subject=next(s for s in projection['subjects'] if s['module']==M);subject['source']=sourcepin;subject['path']=str(source)
projection['subjects']=[subject];projection['accepted_rows'].append({'module':alg['module'],'source':alg['pin'],'object':raw,'path':j['object'],'original_result':pin((accepted/'RECEIPT.json').read_bytes()),'qualification':'ROOT_ACCEPTED_FIRST_ORIGINAL','restoration_only':True,'audit_selectors':4,'historical_driver_audit_count':j['axiom_prints'],'empty_axiom_format_preserved':True})
by={r['module']:r for r in projection['accepted_rows']};projection['accepted_rows']=[by[m] for m in projection['dependency_order'] if m in by]
projection['prints']=[p for p in projection['prints'] if p['module']==M];projection['scope']={'subjects':1,'pending_imports':0,'accepted_originals':63,'modules':64,'audits':6};projection['schema']='P196_PHASE29_PAIR_ACTUAL_REPAIR_NATIVE_PROJECTION_V1';projection['status']='CHANGED_SOURCE_NOT_INVOKED'
ck('one exact subject63 restoreonly',len(projection['subjects'])==1 and len(projection['accepted_rows'])==63 and len(projection['prints'])==6)
for r in projection['accepted_rows']:ck(r['module']+' raw reuse identity',pin(Path(r['path']).read_bytes())==r['object'])
np=save('NATIVE_PROJECTION.json',projection);ap=save('COMPLETE_API.json',api)
si=json.loads((O/'SOURCE_INDEX.json').read_text())
for s in si['sources']:
 if s['module']==M:s['pin']=sourcepin
sip=save('SOURCE_INDEX.json',si)
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0,'native_calls':0})
txt('CHECKER.py',Path(__file__).read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',{'schema':'P196_PHASE29_PAIR_ACTUAL_REPAIR_INDEX_V1','files':files,'whole_reference_packet':'2ad5897e8d80d54aa7f7e82162355b4f7d1aaac7'})
h=save('HANDOFF.json',{'schema':'P196_PHASE29_PAIR_ACTUAL_REPAIR_HANDOFF_V1','status':'STATEMENT_PRESERVING_REPAIR_NATIVE_PENDING','source':sourcepin,'path':str(source),'api':ap,'source_index':sip,'inverse':inverse,'comparison':comp,'native_projection':np,'index':idx,'checks':{'passed':len(checks),'failed':0},'native_scope':projection['scope'],'native_owner':'Root','author_native_calls':0,'accepted_algebra_replays':0})
print(json.dumps({'source':sourcepin,'handoff':h,'index':idx,'api':ap,'inverse':inverse,'projection':np,'checks':len(checks)}))
