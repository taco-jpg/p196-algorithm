from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_low_zero_five_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,j):return txt(n,json.dumps(j,ensure_ascii=False,indent=2)+'\n')
catalog={}
for p in [R/'semantic_pending/phase29_triple/packet/COMPLETE_API.json',R/'frontier_pending/phase11_six_four_fifth_cases_repair/packet/API.json']:
 for s in json.loads(p.read_text())['whole_sources']:catalog[s['module']]=copy.deepcopy(s)
extra={'ShiftedColumnDualTrap':R/'frontier_pending/phase5_six_four_dual/source/P196/W20ScalarT240/ShiftedColumnDualTrap.lean','Terminal15TripleFutureActual':R/'root_pending/checkpoint269/source/P196/W20ScalarT240/Terminal15TripleFutureActual.lean','Terminal15TripleFutureAlgebra':R/'root_pending/checkpoint269/source/P196/W20ScalarT240/Terminal15TripleFutureAlgebra.lean'}
for n,p in extra.items():
 s=p.read_text();catalog[pre+n]={'module':pre+n,'pin':pin(s),'source_text':s}
primary=[('Terminal15LowClosed','81f17dd73b10e094c7742fb84f17c2e3ad1b1e8b',269,'phase15_low_closed_repair_first',5),('Terminal11ZeroFiveFourthAlgebra','89991dddec2e94fa593c1acd2c50a5a9eedc927a',270,'zero_five_fourth_algebra_instance_first',3),('Terminal11ZeroFiveFourthActual','25c350157ead847e5d10e53d73a62440f98fb883',270,'zero_five_fourth_actual_first',3)]
calls={'Spec':['capsB','edgeB','norm','leftLow','scalarCarry','cut'],'ThirdGraph':['caps_width_three'],'ExceptionalHead':['caps_head_bulk_except45'],'ColumnNormalization':['highCarryAt','lowCarryAt','highDigitAt','highDigitAt_eq','highCarryAt_eq','edge_ports'],'Tail':['leftLow_le_one'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'ShiftedColumnDualTrap':['shifted_no_dual_trap'],'Terminal15TripleFutureActual':['caps_phase15_triple_profile','caps_phase15_eleven_future','caps_phase15_third_cover'],'Terminal15TripleFutureAlgebra':['TripleProfile'],'Terminal11SevenFutureActual':['caps_phase11_17_future_profile'],'Terminal11SevenFutureAlgebra':['FutureProfile']}
whole={};own=[];called=[];subjects=[];prints=[]
for n in calls:
 s=copy.deepcopy(catalog[pre+n]);s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt';s['role']='reference';whole[s['module']]=s
for n,sha,cp,attempt,audits in primary:
 p=R/f'root_pending/checkpoint{cp}/source/P196/W20ScalarT240/{n}.lean';s=p.read_text();ck(n+' source pin',pin(s)['git_blob']==sha);m=pre+n;path='source/'+m.replace('.','/')+'.lean.txt';whole[m]={'module':m,'source_text':s,'pin':pin(s),'path':path,'role':'primary'}
 own+=parse(s,m,path)[1];selectors=re.findall(r'^#print axioms (\S+)$',s,re.M);ck(n+' complete audit inventory',len(selectors)==audits);prints += [{'module':m,'selector':v} for v in selectors]
 nd=R/f'root_pending/checkpoint{cp}/native/{attempt}';j=json.loads((nd/'RECEIPT.json').read_text());out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text();ck(n+' accepted original',j['status']=='PASS' and j['exit_code']==0 and j['source_git_blob']==sha and j['original_invocations']==1)
 ck(n+' stdout identity',pin(out)['sha256']==j['stdout_sha256']);ck(n+' stderr identity',pin(err)['sha256']==j['stderr_sha256']);lines=[x for x in out.splitlines() if 'depends on axioms:' in x or 'does not depend on any axioms' in x];ck(n+' all clean original audits',len(lines)==audits and 'sorryAx' not in out and 'Lean.ofReduceBool' not in out)
 ob=pin(Path(j['object']).read_bytes());ck(n+' accepted raw unchanged',ob['bytes']==j['object_bytes'] and ob['sha256']==j['object_sha256'])
 receipt=txt('native/'+n+'/RECEIPT.json',(nd/'RECEIPT.json').read_text());stdout=txt('native/'+n+'/STDOUT.txt',out);txt('native/'+n+'/STDERR.txt',err)
 subjects.append({'module':m,'source':pin(s),'existing_original_receipt':receipt,'existing_original_stdout':stdout,'accepted_raw':ob,'all_audits':audits,'driver_audit_count':j['axiom_prints'],'native_calls_by_reviewer':0})
for n,names in calls.items():
 s=whole[pre+n];normal=[v for v in names if not(n=='Spec' and v=='norm')];called+=parse(s['source_text'],s['module'],s['path'],normal)[1]
 if n=='Spec':
  old=json.loads((R/'semantic_pending/phase29_triple/packet/COMPLETE_API.json').read_text());r=copy.deepcopy(next(x for x in old['called_declarations'] if x['module']==pre+n and x['name']=='norm'));r['source_file']=s['path'];called.append(r)
for m,s in whole.items():
 txt(s['path'],s['source_text']);ck(m+' whole source',pin(s['source_text'])==s['pin'])
 if s['role']=='primary':ck(m+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M))
for r in own+called:
 s=whole[r['module']]['source_text'];sp=r['span'];k=r['module']+':'+r['name'];ck(k+' span',s[sp['char_start']:sp['char_end']]==r['full']);ck(k+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(k+' split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(k+' '+f,pin(r[f])==r[f+'_pin'])
def rec(n):return next(x for x in own if x['name']==n)
L=whole[pre+'Terminal15LowClosed']['source_text'];B=whole[pre+'Terminal11ZeroFiveFourthActual']['source_text']
ck('LowClosed width derived','have hw := caps_width_three width rows hc' in rec('caps_phase15_8112_excluded')['body'])
ck('actual14 finite inverse','∀ v w : Fin 19, ∀ d : Fin 2' in rec('predecessor_certificate')['type'] and 'v.val=12 ∧ w.val=9 ∧ d.val=0' in rec('predecessor_certificate')['type'])
ck('all three real shifted phases',all('ShiftedColumnDualTrap.shifted_no_dual_trap width '+str(t) in L for t in [14,94,174]))
ck('exact shifted cut3/end boundary',L.count('3 (by decide) hw lo14 hi14 hi15 prev')==3)
ck('actual reverse previous digit','highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 2=9' in L)
ck('actual low source prefix','(norm [17,12,9] c).2=1' in rec('low_fourteen')['type'])
ck('both14 inverse Fin equalities normalized','change v=12 at v12' in L and 'change w=9 at w9' in L)
ck('phase11 low exact existing profile','Terminal11SevenFuture.caps_phase11_17_future_profile width rows hc base hb hw (5*k.val) hentry' in B)
ck('low profile internally gives phase15pair','highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=1-k.val' in rec('low_pairs')['type'] and '(rows.getD (base+15) []).take 2=[8,11]' in rec('low_pairs')['type'])
ck('phase15 six supplier same rows','Terminal15LowClosed.caps_phase15_eleven_six width rows hc base hb pair15' in B)
ck('three-cell13/14 actual edges',all(f'{t} (by decide) 3 (by decide) hw 3 (by decide)' in B for t in [13,14]))
ck('fourth11/12 actual crop','11 (by decide) 4 (by decide) hw 4 (by decide)' in B and '12 (by decide) 4 (by decide) hw 3 (by decide)' in B)
ck('same actual13 constraint','rec13.symm.trans h13' in B and 'predecessor13 R c d gate (q15step.symm.trans q15)' in B)
ck('same actual11 constraint','rec11.symm.trans h11' in B and 'rw [←q13step]' in B)
for x in ['acut','bcut','ccut','dcut']:ck('typed actual suffix '+x,'have '+x+' :' in B)
ck('phase13 no extra width','(hw' not in rec('caps_phase13_low_profile')['type'])
for n in ['caps_phase11_zero_five_fourth_profile','caps_phase11_zero_five_fourth_cover']:
 ck(n+' width4 explicit','(hw : 4≤width)' in rec(n)['type']);ck(n+' same original caller',all(x in rec(n)['type'] for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','[1,7,5*k.val]']) and 'Selection' not in rec(n)['type'])
ck('only x4 forces b1',rec('FourthProfile')['body'].count('b=1')==1 and 'x=4 ∧ a=1 ∧ b=1 ∧ c=1' in rec('FourthProfile')['body'])
ck('no unrelated-base identification',all(x not in L+B for x in ['base+80','base + 80','rows =','Construction']))
history=[]
for cp,attempt in [(269,'phase15_low_closed_first'),(270,'zero_five_fourth_algebra_first'),(270,'zero_five_fourth_algebra_repair_first')]:
 nd=R/f'root_pending/checkpoint{cp}/native/{attempt}';j=json.loads((nd/'RECEIPT.json').read_text());s=(nd/'SOURCE.lean.txt').read_text();out=(nd/'STDOUT.txt').read_text();ck(attempt+' failed predecessor retained',j['status']!='PASS' and j['exit_code']==1 and j.get('object_bytes') is None);ck(attempt+' exact source',pin(s)['git_blob']==j['source_git_blob']);ck(attempt+' exact stdout',pin(out)['sha256']==j['stdout_sha256'])
 for name in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']:txt('history/'+attempt+'/'+name,(nd/name).read_text())
 history.append({'source':pin(s),'receipt':pin((nd/'RECEIPT.json').read_bytes()),'status':j['status'],'exit_code':j['exit_code'],'elapsed_seconds':j['elapsed_seconds'],'accepted':False})
old=(R/'root_pending/checkpoint269/native/phase15_low_closed_first/SOURCE.lean.txt').read_text();before=parse(old,pre+'Terminal15LowClosed','before')[1];after={r['name']:r for r in own if r['module']==pre+'Terminal15LowClosed'}
for r in before:ck('LowClosed repaired type '+r['name'],r['type']==after[r['name']]['type'])
ck('LowClosed exact two-line proof repair',old.replace('  have fixed14 :','  change v=12 at v12\n  change w=9 at w9\n  have fixed14 :',1)==L)
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_ROOT_LOW_ZERO_FIVE_PEER_COMPLETE_API_V1','own':own,'called':called,'whole_sources':list(whole.values()),'prints':prints,'counts':counts,'qualification':'Complete three primary source inventories and direct called contracts; accepted supplier proofs are reused.'})
rows=[[0,10,0,'any',1,[3,14,1,0],[8,6,1]],[0,12,1,'any',0,[3,14,1,5],[8,6,6]],[0,17,0,'any',0,[3,14,1,14],[8,6,6]],[1,0,0,'any',1,[3,14,10,0],[8,6,1]],[1,2,1,'any',0,[3,14,10,5],[8,6,6]],[1,4,1,1,1,[3,14,10,9],[8,6,1]],[1,7,0,'any',0,[3,14,10,14],[8,6,6]]]
report=save('REVIEW.json',{'schema':'P196_ROOT_LOW_ZERO_FIVE_INDEPENDENT_PEER_V1','status':'CLOSED_NO_CONCRETE_SOURCE_SPEC_OR_CARRY_DEFECT','reviewer':'semantic_review','subjects':subjects,'complete_api':api,'counts':counts,'checks':{'passed':len(checks),'failed':0},'scope':'Complete reading of LowClosed81f17, ZeroFiveFourthAlgebra89991 and Actual25c350; complete own/direct API binding, actual suffix alignment and retained Root originals. New 1754Closed is outside this review.','findings':[],'source_amendment_required':False,'mathematical_review':['The phase15 [8,11,2] prefix internally forces its own H15cut3=0 using the accepted global15 profile. The actual14 inverse, with genuine binary suffix d, forces Q14.take3=[17,12,9] and H14cut3=0.','The same Q14 prefix has lowCarryAt cut3=1 for either actual leftLow bit. Its preceding reverse digit at index2 is9. These are exactly the shifted dual entry fields at i=3 for identical Q13/Q14/Q15, and the generic theorem uses the identical Q14 scalar exit. The C cut is3, not the moving-case cut2.','All bases0/80/160 instantiate true phases14/94/174 with required clock/advance conditions. Width3 is derived internally, including the endpoint i=width case.','For Q11.take3=[1,7,5*k], the accepted same-word future profile gives H11cut3=1-k, H13cut2=0, Q13pair[8,6], and Q15pair[8,11]. No extra future selection is exposed to the caller.','The accepted phase15 exclusion then forces actual Q15third6/H15cut3one. Actual13/14 edges and the exact H13cut2 equation select(r13,H13cut3)=(1,1) or(6,0), with Q14third3 or12.','The actual11/12 steps use distinct H11cut4=a and H12cut4=b. Their identical Q13 output is joined to the preceding profile at the same H13cut3=c. The seven fourth cases follow; only k1/x4 additionally fixes b=1.','The global phase15 theorem has only original caps/base hypotheses. The phase13 restriction adds the actual phase11 triple; the fourth restriction also explicitly retains width>=4. None adds a free Selection, arbitrary carry, or equality between different-base words.'],'fourth_profile_columns':['k','Q11fourth','H11cut4','H12cut4','H13cut3','Q12take4','Q13take3'],'fourth_profile_rows':rows,'root_existing_native_acceptance':True,'all_current_audits':11,'empty_axiom_audits_counted':True,'historical_failed_sources':history,'native_calls':0,'query_calls':0,'finite_predicate_evaluations':0,'accepted_source_replays':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'schema':'P196_ROOT_LOW_ZERO_FIVE_PEER_INDEX_V1','files':files});handoff=save('HANDOFF.json',{'schema':'P196_ROOT_LOW_ZERO_FIVE_PEER_HANDOFF_V1','status':'CLOSED_NO_CONCRETE_DEFECT','review':report,'api':api,'comparison':comparison,'index':index,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_calls':0,'query_calls':0})
print(json.dumps({'review':report,'handoff':handoff,'index':index,'api':api,'counts':dict(counts,files=len(files)),'checks':len(checks)}))
