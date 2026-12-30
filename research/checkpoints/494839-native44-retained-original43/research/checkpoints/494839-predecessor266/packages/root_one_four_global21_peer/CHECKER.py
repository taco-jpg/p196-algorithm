from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_cp266_future_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.'
checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
base=json.loads((R/'semantic_pending/phase17_six_zero_future/coalesced_instance_repair/packet/COMPLETE_API.json').read_text())
remaining=json.loads((R/'semantic_pending/phase17_remaining_future/packet/COMPLETE_API.json').read_text())
whole=[]
for row in base['whole_sources']:
 row=copy.deepcopy(row);row['role']='reference';row['path']='reference/'+row['module'].replace('.','/')+'.lean.txt';whole.append(row)
for name in ['Terminal17ThreeFutureActual','ExceptionalHead']:
 row=copy.deepcopy(next(s for s in remaining['whole_sources'] if s['module']==PRE+name));whole.append(row)
subjects={
 'Terminal17OneFourFutureAlgebra':('81c9454f2da5b03067a12316fd6603e3c445c118','phase17_one_four_algebra_first',1),
 'Terminal17OneFourFutureActual':('ad6934f48356e9a722adf5fa0ff1ad6227df62e6','phase17_one_four_actual_first',3),
 'Terminal21PairFutureAlgebra':('5e8f934484a634e6b7ab1f3b441d7e38c3b1b945','phase21_pair_algebra_first',1),
 'Terminal21PairFutureActual':('fcdef9f478d03cec6eff14cf9f9770d56ae2f4b7','phase21_pair_actual_first',3)}
for name,(sha,native,nprints) in subjects.items():
 p=R/'root_pending/checkpoint266/source/P196/W20ScalarT240'/(name+'.lean');s=p.read_text();ck(name+' frozen source',pin(s)['git_blob']==sha)
 whole.append({'module':PRE+name,'namespace':re.search(r'^namespace (\S+)',s,re.M).group(1),'role':'review_subject','path':'source/'+(PRE+name).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)})
sources={s['module']:s for s in whole};own=[];prints=[]
for name in subjects:
 s=sources[PRE+name];own.extend(parse(s['source_text'],s['module'],s['path'])[1])
 prints.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
calls={
 'Spec':['capsB','edgeB','scalarCarry','clock','advance','cut','leftLow','norm'],
 'ExceptionalPrefix':['partialRaw'], 'OuterHead':['headDigit','HeadData','caps_head_data'],
 'HeadDomains':['headDomain','caps_head_domain'], 'Tail':['leftLow_le_one'],
 'ExceptionalHead':['caps_head_bulk_except45','caps_width_two'],
 'ActualPrefixForward':['caps_forward_prefix'],
 'ColumnNormalization':['highCarryAt','lowCarryAt','highDigitAt','highCarryAt_eq','highDigitAt_eq','edge_ports'],
 'Terminal76BoundaryAlgebra':['step'], 'Terminal17PairProfileAlgebra':['PairProfile'],
 'Terminal17PairProfileActual':['caps_phase17_pair_profile'],
 'Terminal17ThreeFutureAlgebra':['row18','row19','row20','row21','row22','row23','row24','row25','SevenProfile'],
 'Terminal17ThreeFutureActual':['caps_phase17_seven_third_profile'],
 'Terminal17SixZeroFutureAlgebra':['CoalescedProfile','coalesced_future'],
 'Terminal17SixZeroFutureActual':['caps_phase17_1076_zero_head25','caps_phase17_1078_one_head25'],
 'MovingColumnDualTrap':['moving_no_dual_trap']}
called=[]
for name,names in calls.items():
 s=sources[PRE+name];ordinary=[n for n in names if not(name=='Spec' and n=='norm')]
 called.extend(parse(s['source_text'],s['module'],s['path'],ordinary)[1])
 if name=='Spec':
  norm=copy.deepcopy(next(r for r in base['called_declarations'] if r['module']==PRE+'Spec' and r['name']=='norm'));norm['source_file']=s['path'];called.append(norm)
for s in whole:
 txt(s['path'],s['source_text']);ck(s['module']+' full source pin',pin(s['source_text'])==s['pin'])
 if s['role']=='review_subject':
  ck(s['module']+' complete direct imports',all(i in sources for i in s['imports']))
  ck(s['module']+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M))
  ck(s['module']+' no evaluator',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
for r in own+called:
 s=sources[r['module']]['source_text'];sp=r['span'];key=r['source_scoped_id']
 ck(key+' char span',s[sp['char_start']:sp['char_end']]==r['full'])
 ck(key+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
 ck(key+' full split',r['type']+r['separator']+r['body']==r['full'])
 for field in ['full','type','body']:ck(key+' '+field+' identity',pin(r[field])==r[field+'_pin'])
A=sources[PRE+'Terminal17OneFourFutureAlgebra']['source_text'];B=sources[PRE+'Terminal17OneFourFutureActual']['source_text']
C=sources[PRE+'Terminal21PairFutureAlgebra']['source_text'];E=sources[PRE+'Terminal21PairFutureActual']['source_text']
main17=next(r for r in own if r['name']=='caps_phase17_one_four_future')
main21=next(r for r in own if r['name']=='caps_phase21_pair_profile')
for name,r in [('OneFour',main17),('Global21',main21)]:
 ck(name+' same caps rows base',all(x in r['type'] for x in ['(rows : List (List Nat))','(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']))
 ck(name+' no Selection caller',not any(x in r['type'] for x in ['Selection','PairProfile','FutureGate']))
ck('OneFour exact width3','(hw : 3≤width)' in main17['type'])
ck('OneFour no caller inlet', '(hcases : r=1 ∨ r=4)' in main17['type'] and 'highCarryAt' not in main17['type'])
ck('OneFour derives inlet from existing SevenProfile','have prior := Terminal17ThreeFuture.caps_phase17_seven_third_profile' in B)
ck('only tiny row19 bridge proofs',A.count('by decide +kernel')==2)
ck('two identical-future coalescence calls',A.count('coalesced_future ')==2)
ck('r1/r4 abstract row19 identities',all(x in A for x in ['row19 7 1 1 b=row19 7 6 0 b','row19 7 4 0 b=row19 7 8 1 b']))
ck('eight exact actual forward edges',B.count('caps_forward_prefix width rows hc base hb')==8)
for phase,sd,td,bit in [(17,3,3,'a'),(18,3,3,'b'),(19,3,3,'c'),(20,3,2,'d'),(21,2,2,'e'),(22,2,2,'f'),(23,2,2,'g'),(24,2,1,'h')]:
 ck('OneFour separate suffix '+str(phase),'obtain ⟨'+bit+','+bit+'a,e'+str(phase)+'⟩' in B)
 ck('OneFour crop '+str(phase),re.search(r'\b'+str(phase)+r' \(by decide\) '+str(sd)+r' \(by decide\) \w+ '+str(td)+r' \(by decide\)',B) is not None)
ck('actual pair cuts typed and bound','rw [value17,a_cut] at rec17' in B and 'rw [value19,c_cut] at rec19' in B)
ck('same Q20 full-word dual','width (base+20) (rows.getD (base+19) []) (rows.getD (base+20) [])' in B)
ck('moving20 delayed C index2','(scalarCarry ((base+20+1)%240)) (3-1)=0' in B)
ck('dual low and prev from actual Q20','exact low_prefix_12159 _ (leftLow_le_one _ _)' in B and 'rw [value20,cut20] at hd' in B)
ck('no substitute actual earlier word','caps_phase17_coalesced_future' not in B)
ck('global21 no entry or width caller','(hw' not in main21['type'] and '(hentry' not in main21['type'])
ck('global21 width2 derived from caps','have hw : 2≤width := caps_width_two width rows hc' in E)
ck('four true global heads',E.count('caps_head_bulk_except45 width rows hc')==4)
ck('four same-row actual prefix edges',E.count('caps_forward_prefix width rows hc base hb')==4)
for phase,td in [(21,2),(22,2),(23,2),(24,1)]:
 ck('global21 crop '+str(phase),re.search(r'\b'+str(phase)+r' \(by decide\) 2 \(by decide\) hw '+str(td)+r' \(by decide\)',E) is not None)
ck('a and c name actual cuts',all(x in main21['type'] for x in ['a.val=highCarryAt (rows.getD (base+21) [])','c.val=highCarryAt (rows.getD (base+23) [])']))
ck('coefficient bound from same edge','have vb : v≤18 := ports.2.2.1' in E)
ck('global21 computes finite certificate once','have result := certificate V a b c d' in E)
ck('global21 exact actual identities',all(x in main21['type'] for x in ['[9,1+4*a.val+2*c.val]','[18,2+9*a.val+4*c.val]','[16,11+4*c.val]','[14,3+9*c.val]']))
ck('no other-base row identification',not any(x in B+E for x in ['base+80','base + 80','rows =']))
ck('eight source audits',len(prints)==8)
native=[]
for name,(sha,folder,nprints) in subjects.items():
 nd=R/'root_pending/checkpoint266/native'/folder
 receipt=json.loads((nd/'RECEIPT.json').read_text())
 ck(name+' exact original PASS',receipt['status']=='PASS' and receipt['exit_code']==0 and receipt['source_git_blob']==sha)
 out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 selectors=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
 ck(name+' exact retained-output audit count',len(selectors)==nprints)
 if name=='Terminal21PairFutureAlgebra':
  ck(name+' exact empty-axiom observer difference',receipt['axiom_prints']==0 and out=="'W20ScalarT240.Terminal21PairFuture.certificate' does not depend on any axioms\n")
 else:ck(name+' exact original audit count',receipt['axiom_prints']==nprints)
 sourcepin=sources[PRE+name]['pin']
 ck(name+' original source bytes/hash',receipt['source_bytes']==sourcepin['bytes'] and receipt['source_sha256']==sourcepin['sha256'])
 raw=pin(Path(receipt['object']).read_bytes())
 ck(name+' accepted exact raw',raw['bytes']==receipt['object_bytes'] and raw['sha256']==receipt['object_sha256'])
 ck(name+' no rejected axiom output','sorryAx' not in out and 'ofReduceBool' not in out)
 ck(name+' stderr empty',err=='')
 for pr in [p for p in prints if p['module']==PRE+name]:ck(pr['qualified_name']+' exact audit present',pr['qualified_name'] in out)
 for f in ['RECEIPT.json','STDOUT.txt','STDERR.txt']:txt('native/'+folder+'/'+f,(nd/f).read_text())
 native.append({'module':PRE+name,'source':sourcepin,'receipt':pin((nd/'RECEIPT.json').read_bytes()),'status':'ROOT_FIRST_ORIGINAL_PASS','elapsed_seconds':receipt['elapsed_seconds'],'axiom_prints':nprints,'receipt_axiom_prints':receipt['axiom_prints'],'audit_interpretation':'Exact empty-axiom stdout contributes one audit; original receipt count0 is retained.' if name=='Terminal21PairFutureAlgebra' else 'Receipt and exact stdout counts agree.','raw':raw,'path':receipt['object'],'peer_native_calls':0})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_CP266_FUTURE_INDEPENDENT_API_V1','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'The peer reviews the four Root subjects and their exact direct calls. Semantic-authored accepted suppliers are reused as bound premises and are not mislabeled as independently re-reviewed here.'})
source_index=save('SOURCE_INDEX.json',{'schema':'P196_CP266_FUTURE_PEER_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
native_pin=save('NATIVE_BINDINGS.json',{'schema':'P196_CP266_FUTURE_PEER_NATIVE_BINDINGS_V1','subjects':native,'scope':'Existing Root first-original receipts and exact installed raw identities only. No compiler or predicate replay.','peer_native_calls':0})
review=save('REVIEW.json',{'schema':'P196_CP266_FUTURE_INDEPENDENT_REVIEW_V1','status':'CLOSED_NO_SOURCE_DEFECT_AUDIT_COUNT_QUALIFIED','checks':{'passed':len(checks),'failed':0},'counts':counts,'subject_sources':{n:sources[PRE+n]['pin'] for n in subjects},'one_four':{'scope':'SAME caps, rows, allowed base and width>=3, Q17.take3=[10,7,r], r=1 or4. No inlet is supplied by the caller.','finite_reuse':'Two two-case row19 identities identify only computed finite prefixes. The already accepted coalesced_future is reused with the identical later inlet variables; the proof never replaces one actual Q17 history with another.','actual_ports':'Eight distinct suffix carries are supplied by caps_forward_prefix. Source depths 3,3,3,3,2,2,2,2 and target depths 3,3,3,2,2,2,2,1 retain the moving20 and moving24 crops.','pair_discharge':'Actual H17cut2 and H19cut2 become the finite quotients by the pointwise normalization recurrence. PairProfile is derived from the SAME caps.','moving_dual':'Q19->Q20->Q21 at moving20, index3, has low20=1, high20=0, previous reverse digit9; H21cut2=0 is impossible by the shared Q20 scalar exit. The C index is i-1=2.','result':'r1/r4 share H19cut3=1,H20cut3=0,H21cut2=1,H23cut2=0,Q20[12,15,9],Q21[9,5],Q24[14,3],Q25[8].','research_qualification':'The conditional head25-six residual theorem is logically valid but its actual premise is globally impossible by the older accepted ExceptionalHead supplier. It supplies no live research branch. The r1/r4 prefix and carry refinements remain substantive.'},'global21':{'scope':'SAME caps and allowed base only; width>=2 and the initial head are derived internally. No Q17 history, entry prefix, Selection or free port premise.','heads':'Accepted caps_head_bulk_except45 supplies actual heads21=9,22=18,24=14,25=8 at each allowed base.','ports':'a=H21cut2 and c=H23cut2 are existential Fin2 witnesses attached to the actual omitted suffixes. b and d remain separate true suffixes and are not identified or discarded before transport.','four_equations':'Q21=[9,1+4a+2c],Q22=[18,2+9a+4c],Q23=[16,11+4c],Q24=[14,3+9c].','logical_limit':'These are necessary correlated identities; they do not assert existence of an actual caps witness for every bit pair.','width_and_crop':'caps_width_two supplies width>=2; moving24 takes a depth2 prefix to depth1, sufficient for head25. All phase indices stay below240 for the allowed bases.'},'native':native,'independence':'Four Root source subjects reviewed independently; accepted Semantic suppliers retain their separate author/native provenance.','source_changes':0,'query_replays':0,'peer_native_calls':0})
comparison=save('COMPARISON.json',{'schema':'P196_CP266_FUTURE_INDEPENDENT_COMPARISON_V1','checks':checks,'passed':len(checks),'failed':0,'source_changes':0,'native_calls':0,'query_calls':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_CP266_FUTURE_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_CP266_FUTURE_PEER_HANDOFF_V1','status':'CLOSED_NO_SOURCE_DEFECT_AUDIT_COUNT_QUALIFIED','subjects':{n:sources[PRE+n]['pin'] for n in subjects},'review':review,'comparison':comparison,'api':api,'source_index':source_index,'native_bindings':native_pin,'index':index,'checks':{'passed':len(checks),'failed':0},'counts':dict(counts,files=len(files)),'source_changes':0,'peer_native_calls':0,'query_calls':0})
print(json.dumps({'review':review,'handoff':handoff,'index':index,'api':api,'checks':len(checks),'failures':0,'counts':dict(counts,files=len(files))}))
