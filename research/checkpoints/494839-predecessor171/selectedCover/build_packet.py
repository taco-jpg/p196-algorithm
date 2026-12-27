"""Author-only exact source/API/saved-record assembly. No Lean or model evaluation."""
from pathlib import Path
import hashlib,json,re,copy

W=Path(__file__).parent
MODULE='P196.W20ScalarT240.Terminal22Selected220IncomingCover'
NS='W20ScalarT240.Terminal22Selected220IncomingCover'
def pin(t):
 b=t.encode() if isinstance(t,str) else t
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def load(n):return json.loads((W/n).read_text())
def save(n,d):
 p=W/n;p.parent.mkdir(parents=True,exist_ok=True);s=json.dumps(d,ensure_ascii=False,indent=2)+'\n';p.write_text(s);return pin(s)
checks=[]
def ck(n,v):
 checks.append({'id':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
def declarations(text,module,file):
 starts=list(re.finditer(r'(?m)^(?:(private) )?(theorem|lemma|def|abbrev|structure) ([A-Za-z0-9_]+)\b',text));out=[]
 for j,m in enumerate(starts):
  end=starts[j+1].start() if j+1<len(starts) else len(text)
  tail=text[m.start():end]
  stop=re.search(r'(?m)^(?:/--|/-!|#print axioms |end )',tail)
  if stop:tail=tail[:stop.start()]
  full=tail.rstrip()+'\n';kind=m[2];name=m[3]
  if name=='norm' and '\n  |' in full:
   k=full.index('\n');typ=full[:k];sep='\n';body=full[k+1:]
  elif kind=='structure':
   k=full.index(' where');typ=full[:k];sep=' where';body=full[k+len(sep):]
  else:
   if kind in ['theorem','lemma'] and ':= by\n' in full:k=full.index(':= by\n')
   else:k=full.index(':=')
   typ=full[:k];sep=':=';body=full[k+2:]
  ck('reconstruction.'+module+'.'+name,typ+sep+body==full)
  out.append({'name':name,'kind':kind,'private':bool(m[1]),'module':module,'source':pin(text),'source_file':file,'start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:m.start()+len(full)].encode()),'full':full,'type':typ,'separator':sep,'body':body,'full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)})
 return out

subject_file='source/Terminal22Selected220IncomingCover.lean.txt';subject=(W/subject_file).read_text()
ck('exact_frozen_source',pin(subject)=={'git_blob':'3c451fdef3163325aad6924fe50efe830b859669','bytes':11774,'sha256':'1ca645ad993f4baa2a160e2031b35d59d5853caabf0d2d95e8f2d5d104320fd4'})
own=declarations(subject,MODULE,subject_file);ck('own17',len(own)==17)
prints=re.findall(r'(?m)^#print axioms (\S+)',subject);ck('prints7',len(prints)==7)
ck('no_proof_escape',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',subject))
specs=[
 ('ThreeColumnFiveRowCarrySupport','ThreeColumnFiveRowCarrySupport',['projectedInlet','RowFacts','CorrelatedFiveRows','caps_three_column_row_facts','caps_phase20_low_twelve_three_column_correlated_carries']),
 ('Terminal21IncomingTwoColumnActual','Terminal21IncomingTwoColumnActual',['incoming_twelfth_output_formula']),
 ('Terminal20TwelveForwardPrefix','Terminal20TwelveForwardPrefix',['caps_phase20_low_twelve_forward_tenth']),
 ('ActualPrefixForward','ActualPrefixForward',['partial_edge_forward']),
 ('PrefixWindowCaps','PrefixWindowCaps',['caps_window_partial_edge']),
 ('LowCoreSupport','Terminal20ThreeFiveFourteenLowCoreSupport',['partial_bounds','take_succ_getD']),
 ('Terminal16To18LowProfiles','Terminal16To18LowProfiles',['partial_bounds','take_succ_getD']),
 ('OuterHead','OuterHead',['HeadData','caps_head_data']),
 ('Spec','Spec',['clock','advance','cut','leftRows','leftRow','norm','leftLow','scalarCarry','edgeB','capsB']),
 ('ExceptionalPrefix','ExceptionalPrefix',['partialRaw','partialEdgeB']),
 ('JointPhysical','JointPhysical',['lowCarry','highCarry']),
 ('ClockZeroFiveRowDeltaCellFinite','ClockZeroFiveRowDeltaCellFinite',['extendedCellB']),
]
called=[];sources=[]
for filename,mod,names in specs:
 f='reference/'+filename+'.lean.txt';t=(W/f).read_text();source=pin(t);rs=declarations(t,'P196.W20ScalarT240.'+mod,f)
 sources.append({'module':'P196.W20ScalarT240.'+mod,'source':source,'source_file':f,'imports':re.findall(r'(?m)^import (\S+)',t)})
 for name in names:
  hits=[r for r in rs if r['name']==name];ck('unique_called.'+mod+'.'+name,len(hits)==1);called.append(hits[0])
ck('called30',len(called)==30)
low=(W/'reference/LowCoreSupport.lean.txt').read_text();start=low.index('elab "retainedLowProfiles% ');stop=low.index('\ntheorem stationary_output',start)
macro=low[start:stop].rstrip()+'\n'
macro_record={'module':'P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport','source':pin(low),'source_file':'reference/LowCoreSupport.lean.txt','start_byte':len(low[:start].encode()),'full':macro,'full_pin':pin(macro),'qualification':'Exact existing environment-checked private-declaration accessor; no new exposure.'}
ck('macro_presence_check','unless (← Lean.getEnv).contains name do' in macro)
ck('macro_exact_private_root','_private.P196.W20ScalarT240.Terminal16To18LowProfiles 0' in macro)
bridge=next(r for r in called if r['name']=='caps_phase20_low_twelve_three_column_correlated_carries')
main=next(r for r in own if r['name']=='caps_original_selected220_same_context_cover')
def binders(t):return t[t.index('\n    (width : Nat)'):t.index(' :\n    15≤width')]
ck('exact_original15_binders',binders(main['type'])==binders(bridge['type']))
ck('explicit_width15',main['type'].count('15≤width →')==1)
ck('same_actual_code',all(x in main['type']for x in ['code.val=highCarry (b+22)','2*highCarry (b+23)','4*highCarry (b+24)']))
ck('correlated_same_rows','CorrelatedFiveRows rows b ClockZeroFiveRowCellFinite.extendedCellB' in main['type'])
api=save('COMPLETE_API.json',{'schema':'p196-selected220-incoming-cover-full-author-api-v1','status':'SOURCE_ONLY_INDEPENDENT_PEER_PENDING','subject':pin(subject),'module':MODULE,'namespace':NS,'own':own,'called':called,'retained_accessor':macro_record,'full_source_map':sources,'printed_declarations':[NS+'.'+p for p in prints],'standard_library':['Nat.le_of_lt_succ','List.getD_eq_getElem?_getD','List.getElem?_take_of_lt','List.cons_append','List.nil_append','congrArg','Eq.trans','Eq.symm'],'source_or_query_invocations':0})

original=load('ORIGINAL_FOUR_PREIMAGE_RECORDS.json');prior=load('reference/PRIOR_SAME_CONTEXT_RECORDS.json')
ids=[171,165,164,166];expected=[(9,2,0,0,9,5),(8,10,0,1,18,0),(8,9,1,0,18,9),(8,14,1,1,18,9)]
ck('four_original_records',[r['index']for r in original['records']]==ids)
contexts=[];unmatched=[];absent=[];selected=[]
for i,(entry,values) in enumerate(zip(original['records'],expected)):
 rid=entry['index'];r=entry['record'];a,d,c,l,x,y=values
 ck('case_record_values.'+str(i),(r['a'],r['d'],r['c21'],r['low21'],r['x'],r['y'])==values)
 ck('case_root_values.'+str(i),r['V']==15 and r['K']==0)
 q21=[9,5,13,6,8,7,9,13,12,15,a,d];q22=[18,11,6,13,16,15,9,7,6,11,x,y]
 ck('source_prefix.'+str(i),r['row21']==q21)
 records=[s for s in prior['records']if s['preimage_id']==rid]
 old=[]
 for fi,v in enumerate(r['witnesses']):
  bits=[v['c22'],v['c23'],v['c24']];code=bits[0]+2*bits[1]+4*bits[2]
  ck('binary_original_bits.'+str(rid)+'.'+str(fi),all(z in[0,1]for z in bits))
  hits=[s for s in records if s['future_identifier']==fi]
  ck('at_most_one_saved_context.'+str(rid)+'.'+str(fi),len(hits)<=1)
  row={'case_index':i,'preimage_id':rid,'future_identifier':fi,'packed_actual_code':code,'bits':bits,'old_witness':v,'selected220_record':hits[0] if hits else None}
  if hits:
   s=hits[0]
   ck('selected_source.'+str(rid)+'.'+str(fi),s['row21_take12']==q21 and s['row22_take12']==q22 and s['c21']==c and s['low21']==l)
   ck('selected_code.'+str(rid)+'.'+str(fi),s['forced_code']==code and s['forced_bits_c22_c23_c24']==bits)
   selected.append(row)
  else:unmatched.append(row)
  old.append(row)
 present={r['packed_actual_code']for r in old}
 for code in range(8):
  if code not in present:absent.append({'case_index':i,'preimage_id':rid,'packed_actual_code':code,'status':'FORMAL_EXCLUSION_OBLIGATION_NOT_PROVED_BY_ABSENCE'})
 contexts.append({'case_index':i,'preimage_id':rid,'row21_take12':q21,'row22_take12':q22,'c21':c,'low21':l,'original_record':entry,'old_future_choices':old,'selected_count':len(records)})
ck('old20_choices',sum(len(r['old_future_choices'])for r in contexts)==20)
ck('selected16_choices',len(selected)==16)
ck('earlier4_choices',len(unmatched)==4)
ck('absent12_codes',len(absent)==12)
ck('all32_cases_accounted',len(selected)+len(unmatched)+len(absent)==32)
join=save('EXACT_SAVED_CONTEXT_JOIN.json',{'schema':'p196-selected220-four-actual-context-saved-join-v1','mode':'SAVED_RECORD_PROJECTION_ONLY_NO_ENUMERATION','original_parent':original['parent'],'prior_record_projection':pin((W/'reference/PRIOR_SAME_CONTEXT_RECORDS.json').read_bytes()),'contexts':contexts,'selected_choices':selected,'earlier_negative_choices_require_existing_certificates':unmatched,'absent_codes_require_physical_proof':absent,'counts':{'actual_inverse_cases':4,'all_bit_codes':32,'old_saved_future_choices':20,'selected220_choices':16,'earlier_choices':4,'absent_codes':12},'qualification':'The Lean source proves the four actual source contexts and a same-row Fin8 code. It does not prove membership in the numerical saved list, any missing-code impossibility, or early22..53 coverage. All original record fields are retained; no incoming enumeration or transition was evaluated.'})

g=load('reference/INHERITED_IMPORT_CLOSURE.json');records=copy.deepcopy(g['records']);by={r['module']:r for r in records}
ck('inherited156',len(records)==156)
repairs={'five_cell':load('reference/FIVE_CELL_REPAIR_HANDOFF.json'),'arithmetic':load('reference/ARITHMETIC_REPAIR_HANDOFF.json')}
for filename,mod in [('Terminal21IncomingTwoColumnArithmetic','Terminal21IncomingTwoColumnArithmetic'),('Terminal21IncomingTwoColumnActual','Terminal21IncomingTwoColumnActual')]:
 f='reference/'+filename+'.lean.txt';t=(W/f).read_text();m='P196.W20ScalarT240.'+mod
 ck('new_dependency_not_in_old_graph.'+mod,m not in by)
 r={'module':m,'source':pin(t),'source_file':f,'imports':re.findall(r'(?m)^import (\S+)',t),'status':'CURRENT_SOURCE_ONLY_PENDING_NATIVE','qualification':'No acceptance inference. Arithmetic proof-only successor is bound separately; old failure history preserved.'}
 records.append(r);by[m]=r
root={'module':MODULE,'source':pin(subject),'source_file':subject_file,'imports':re.findall(r'(?m)^import (\S+)',subject),'status':'NOT_INVOKED_NEW_AUTHOR_SOURCE'};records.append(root);by[MODULE]=root
order=[];active=set();done=set();external=set()
def visit(m):
 if m in done:return
 ck('acyclic.'+m,m not in active);active.add(m)
 for d in by[m]['imports']:
  if d in by:visit(d)
  elif d.startswith('P196.'):raise AssertionError('unresolved '+d)
  else:external.add(d)
 active.remove(m);done.add(m);order.append(m)
visit(MODULE)
ck('all159_reachable',len(done)==159 and len(records)==159)
graph=save('IMPORTS_AND_QUALIFICATIONS.json',{'schema':'p196-selected220-incoming-cover-source-closure-v1','status':'SOURCE_ONLY_NO_ACTIVE_COHORT_CHANGE','root':MODULE,'source':pin(subject),'records':[by[m]for m in order],'counts':{'modules':len(order),'inherited_historical_records':156,'added_dependency_records':2,'new_cover':1},'topological_order':order,'external':sorted(external),'inherited_graph':pin((W/'reference/INHERITED_IMPORT_CLOSURE.json').read_bytes()),'current_proof_repair_requirements':repairs,'qualification':'All156 inherited records and their historical status fields are preserved exactly. Their historical unobserved labels are not new present-day claims. The failed old46e source must be replaced by the closed source-only de6d proof repair before future compilation; its public interface is identical. Arithmetic17f likewise remains a source-only repaired dependency. No installation, native acceptance, or active cohort mutation is claimed.'})
argument=save('ARGUMENT.json',{'schema':'p196-selected220-incoming-cover-argument-v1','result':'Four exact actual preimages under the unchanged original15 interface, explicit width15, and the three selected(V=15,K=0,x,y) roots.','steps':['The actual phase20 take12 window uses the same actual depth12 high inlet. The two output coordinates give V and a together.','For E=6 or15, V=15 forces the following actual coefficient a>=8. Nine is not a valid universal lower bound.','The existing actual phase21 formula with K=0 gives exactly(a,d,c)=(9,2,0),(8,10,0),(8,9,1),(8,14,1) for the three specified outputs.','The original low carry is computed from the full same-row source prefix; the high carry is identified through the existing three-column projection.','The returned Fin8 code uses the same actual H22(12),H23(12),H24(12), and the existing correlated five-row supplier is retained.'], 'closed_source_obligations':['moving_fifteen_following_ge_eight','moving_output_two_formulas','caps_fifteen_following_ge_eight','fifteen_zero_preimage_cover','source_case_output','source_case_low','caps_original_selected220_same_context_cover'],'remaining_formal_obligations':['Exclude the12 code combinations absent from the original saved future table using actual physical/correlated carry lemmas; absence alone is not proof.','Bind the4 earlier negative future choices for preimage171 to complete existing certificates.','For the16 selected same-context choices, prove exhaustive actual extra-coefficient coverage and transport through the selected early22..53 certificates.','Only after that membership can the already source-reviewed selected220 late exclusion be applied.'],'port_multiplicity':'The deduplicated original incoming map retains one source-extra witness per output triple. The separately source-reviewed ThreePorts relation retains all actual last-port alternatives; no canonical witness is identified with an arbitrary cap.','source_generation_calls':0,'Lean_invocations':0,'query_replays':0,'history':'A chat-only proposed lower bound9 was corrected to8 before this source was written. No subject source with the incorrect bound was published or invoked.'})
comparison=save('AUTHOR_COMPARISON.json',{'schema':'p196-selected220-incoming-cover-author-comparison-v1','status':'PASS_STATIC_AUTHOR_CHECKS_ONLY','count':len(checks),'checks':checks,'api':api,'join':join,'graph':graph,'original15_type':main['type'],'source_execution':0,'recurrence_evaluation':0})
manifest=save('MANIFEST.json',{'schema':'p196-selected220-incoming-cover-author-manifest-v1','status':'SOURCE_ONLY_INDEPENDENT_PEER_PENDING','module':MODULE,'namespace':NS,'source':pin(subject),'own_declarations':len(own),'print_count':len(prints),'printed_declarations':[NS+'.'+p for p in prints],'api':api,'saved_join':join,'graph':graph,'argument':argument,'comparison':comparison,'checks':len(checks),'subject_native_status':'NOT_INVOKED','prior_bridge_peer':pin((W/'reference/BRIDGE_PEER.json').read_bytes()),'limits':{'maxHeartbeats':4000000,'maxRecDepth':10000},'complete_upstream_membership_claimed':False})
files=[{'path':str(p.relative_to(W)),**pin(p.read_bytes())}for p in sorted(W.rglob('*'))if p.is_file()and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'schema':'p196-selected220-incoming-cover-author-index-v1','files':files})
handoff=save('HANDOFF.json',{'status':'FROZEN_SOURCE_ONLY_INDEPENDENT_PEER_REQUESTED','source':pin(subject),'manifest':manifest,'index':index,'api':api,'graph':graph,'saved_join':join,'argument':argument,'comparison':comparison,'checks':len(checks),'remaining_obligations_explicit':True,'subject_or_query_invocation':0})
print(json.dumps({'source':pin(subject),'manifest':manifest,'index':index,'handoff':handoff,'api':api,'checks':len(checks),'files':len(files),'own':len(own),'called':len(called)},indent=2))
