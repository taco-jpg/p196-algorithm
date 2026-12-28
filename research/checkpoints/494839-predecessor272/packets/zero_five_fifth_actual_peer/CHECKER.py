from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_low_fifth_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,j):return txt(n,json.dumps(j,ensure_ascii=False,indent=2)+'\n')
short='Terminal11ZeroFiveFifthActual';module=pre+short
source_path=R/'root_pending/checkpoint272/source/P196/W20ScalarT240'/f'{short}.lean';s=source_path.read_text();ck('current exact 6bef source',pin(s)['git_blob']=='6bef3c937d1ebfa22104316e0470322aee9c16b3')
oldroot=R/'root_pending/checkpoint272/native/zero_five_fifth_actual_first';newroot=R/'root_pending/checkpoint272/native/zero_five_fifth_actual_beta_first';before=(oldroot/'SOURCE.lean.txt').read_text();ck('exact rejected predecessor',pin(before)['git_blob']=='209a042cb58524fc82eaae91b3d805174cb27f0b')
anchor='  rw [take_getD _ 5 3 (by decide)] at fourth';replacement='  dsimp only at fourth\n'+anchor;ck('one exact beta reduction insertion',before.count(anchor)==1 and before.replace(anchor,replacement)==s)
sources={module:{'module':module,'role':'primary_independent_peer','path':'source/'+module.replace('.','/')+'.lean.txt','source_text':s,'pin':pin(s)}}
refs=R/'semantic_pending/root_low_zero_five_peer/packet/reference/P196/W20ScalarT240'
paths={
 'Spec':refs/'Spec.lean.txt','ColumnNormalization':refs/'ColumnNormalization.lean.txt',
 'ActualPrefixForward':refs/'ActualPrefixForward.lean.txt',
 'Terminal76BoundaryAlgebra':R/'semantic_pending/phase11_zero_five_fifth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',
 'Terminal11ZeroFiveFifthAlgebra':R/'semantic_pending/phase11_zero_five_fifth/source/P196/W20ScalarT240/Terminal11ZeroFiveFifthAlgebra.lean',
 'Terminal11ZeroFiveFourthAlgebra':R/'root_pending/checkpoint270/source/P196/W20ScalarT240/Terminal11ZeroFiveFourthAlgebra.lean',
 'Terminal11ZeroFiveFourthActual':R/'root_pending/checkpoint270/source/P196/W20ScalarT240/Terminal11ZeroFiveFourthActual.lean',
 'Terminal11ZeroFiveClosed':R/'root_pending/checkpoint270/source/P196/W20ScalarT240/Terminal11ZeroFiveClosed.lean',
 'Terminal13LowFourthActual':R/'root_pending/checkpoint271/source/P196/W20ScalarT240/Terminal13LowFourthActual.lean',
}
calls={'Spec':['edgeB','capsB','scalarCarry'],'ColumnNormalization':['highCarryAt','highCarryAt_eq','edge_ports'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'Terminal11ZeroFiveFifthAlgebra':['offset','row12','row13','row14','row15','Profile','certificate','profile_offset_nonzero'],'Terminal11ZeroFiveFourthAlgebra':['FourthProfile'],'Terminal11ZeroFiveFourthActual':['caps_phase11_zero_five_fourth_profile'],'Terminal11ZeroFiveClosed':['caps_phase11_1754_excluded'],'Terminal13LowFourthActual':['caps_phase15_low11_future']}
for n,p in paths.items():
 t=p.read_text();m=pre+n;sources[m]={'module':m,'role':'accepted_called_supplier_author_credit_separate' if n=='Terminal11ZeroFiveFifthAlgebra' else 'accepted_called_reference','path':'reference/'+m.replace('.','/')+'.lean.txt','source_text':t,'pin':pin(t)}
ck('accepted pure supplier exact7a483',sources[pre+'Terminal11ZeroFiveFifthAlgebra']['pin']['git_blob']=='7a483ec5bbf839d9ebc5078ad4404ac330d9d119')
own=parse(s,module,sources[module]['path'])[1];oldown={r['name']:r for r in parse(before,module,'history/209a042/SOURCE.lean.txt')[1]};called=[]
for n,ns in calls.items():
 q=sources[pre+n];called+=parse(q['source_text'],q['module'],q['path'],ns)[1]
for q in sources.values():txt(q['path'],q['source_text']);ck(q['module']+' whole exact',pin(q['source_text'])==q['pin'])
for r in own:
 ck(r['name']+' unchanged type',r['type']==oldown[r['name']]['type'])
 if r['name']!='caps_phase11_low_fourth_offset_nonzero':ck(r['name']+' unchanged full declaration',r['full']==oldown[r['name']]['full'])
for r in own+called:
 t=sources[r['module']]['source_text'];sp=r['span'];n=r['module']+':'+r['name'];ck(n+' character span',t[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',t.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' full reconstruction',r['type']+r['separator']+r['body']==r['full'])
 for f in ['type','body','full']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
ck('no holes in primary',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s,re.M));ck('same imports',re.findall(r'^import (\S+)$',s,re.M)==re.findall(r'^import (\S+)$',before,re.M));ck('same options',re.findall(r'^set_option .*$',s,re.M)==re.findall(r'^set_option .*$',before,re.M))
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);ck('two exact audits',prints==['caps_phase11_zero_five_fifth_profile','caps_phase11_low_fourth_offset_nonzero']);ck('same audit list',prints==re.findall(r'^#print axioms (\S+)$',before,re.M))
for r in own:
 if r['visibility']=='public':ck(r['name']+' original caps caller',all(x in r['type'] for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 5≤width)','(hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val])']) and 'Selection' not in r['type'])
for phase,depth,result in [(11,5,5),(12,5,4),(13,4,4),(14,4,4)]:
 needle=f'    {phase} (by decide) {depth} (by decide) '+('hw' if depth==5 else 'hw4')+f' {result} (by decide)';ck(f'physical edge{phase} crop{depth}->{result}',needle in s)
for bit,phase,depth in [('a',11,5),('b',12,5),('c',13,4),('d',14,4)]:
 ck(f'{bit} exact actual cut{phase}/{depth}',f'have {bit}cut : {bit}.val=highCarryAt (rows.getD (base+{phase}) []) (scalarCarry (base+{phase})) {depth}' in s)
ck('target15 internally discharged from same caller','Terminal13LowFourth.caps_phase15_low11_future width rows hc base hb hw4 k hentry' in s);ck('only accepted1754 arm removed','Terminal11ZeroFiveClosed.caps_phase11_1754_excluded' in s);ck('gate11 joins exact cut4','rec11.symm.trans h11' in s);ck('gate13 joins exact cut3','rec13.symm.trans h13' in s);ck('physical14cut3 retained', 'exact rec14' in s);ck('no actual BAD exclusion asserted','caps_phase11_zero_five_fifth_profile' in s and 'b=0' not in s)
native=[]
for label,p in [('rejected209a042',oldroot),('accepted6bef3c9',newroot)]:
 entry={'label':label,'files':{}}
 for name in ['SOURCE.lean.txt','RECEIPT.json','STDOUT.txt','STDERR.txt']:
  entry['files'][name]=txt('native/'+label+'/'+name,(p/name).read_text())
 receipt=json.loads((p/'RECEIPT.json').read_text());out=(p/'STDOUT.txt').read_text();entry['receipt']=receipt;native.append(entry)
 if label.startswith('rejected'):
  ck('original rejected exit1',receipt['exit_code']==1 and receipt['object_sha256'] is None);ck('retained exact beta rewrite failure',"tactic 'rewrite' failed" in out and 'sorryAx' in out)
 else:
  ck('successor original PASS',receipt['status']=='PASS' and receipt['exit_code']==0);ck('two clean current audits',out.count('depends on axioms:')==2 and 'sorryAx' not in out);ck('current exact source receipt',receipt['source_git_blob']==pin(s)['git_blob'])
  raw=pin(Path(receipt['object']).read_bytes());ck('current raw identity verified',raw['bytes']==receipt['object_bytes'] and raw['sha256']==receipt['object_sha256']);entry['raw_identity']=raw
counts={'primary_own':len(own),'called':len(called),'whole_sources':len(sources),'primary_prints':len(prints)}
api=save('COMPLETE_API.json',{'status':'INDEPENDENT_ACTUAL_CALLER_SOURCE_PEER','primary_module':module,'own':own,'called':called,'whole_sources':list(sources.values()),'prints':[{'module':module,'name':'W20ScalarT240.Terminal11ZeroFiveFifth.'+n,'command':'#print axioms '+n} for n in prints],'counts':counts,'credit':'Semantic authored the separate pure7a483 supplier. Independent peer credit applies only to Root Actual6bef and its caller/physical-row alignment.'})
inverse=save('PROOF_ONLY_INVERSE.json',{'before':pin(before),'after':pin(s),'before_text':before,'after_text':s,'replacement':{'before':anchor,'after':replacement},'all_seven_types_unchanged':True,'six_other_declarations_exact':True,'imports_options_prints_unchanged':True,'original_failure_retained':True})
good=[[0,1,11,0,3],[0,1,15,1,12],[1,1,11,1,3],[1,1,16,0,12],[0,2,1,0,3],[0,2,5,1,12],[1,2,1,1,3],[1,2,6,0,12]]
gp=save('GOOD_PROJECTION_NOTE.json',{'status':'DIRECT_PROJECTION_OF_STORED_PROFILE_NO_NEW_QUERY_OR_NATIVE','columns':['k','j','y','H11cut5','Q12fifth'],'tuples':good,'conditional_on':'One of the first four GOOD Profile arms; the Actual source also retains its fifth BAD arm.','common_rows':{'Q13':[8,6,6,8],'Q14':'[17,12,12,16+H13cut4]','Q15':'[8,11,6,10+H13cut4]'},'common_cut':'H14cut3=1','distinct_free_actual_bits':['H12cut5','H14cut4'],'additional_recurrence_consequence':'The accepted actual highCarryAt recurrence gives H12cut4=0 for Q12fifth3 and H12cut4=1 for Q12fifth12, independently of the binary H12cut5. Thus H11cut5=k in the first case and1-k in the second.','qualification':'This note does not independently eliminate the BAD arm or claim a new compiled theorem.'})
report=save('REVIEW.json',{'status':'CLOSED_NO_SOURCE_SPEC_CALLER_DEFECT_FOUND','primary':{'module':module,'source':pin(s)},'counts':counts,'checks':{'passed':len(checks),'failed':0},'scope':'Independent bounded full-source/complete-direct-contract review of Root FifthActual, with exact one-line observed proof repair. Accepted supplier proofs and Semantic pure certificate are not credited as new independent reviews.','findings':['The six surviving old fourth branches map to exactly j=0,1,2; only the accepted1754 branch is removed.','The physical suffix depths are11/12cut5 and13/14cut4, with result crops5,4,4,4. All use identical original width/rows/caps/base.','Gate11 and gate13 are discharged by actual same-row highCarryAt recurrences. Q15 membership is internally derived from the same original low11 entry.','Public width>=5, allowed base and original caps premises are unchanged; no new Selection or cross-base identification premise is introduced.','Actual Profile retains the BAD arm with its distinct b/c cuts; no unproved BAD exclusion is inserted.','The offset projection removes only j=0 using the accepted pure Profile.'], 'repair':inverse,'good_projection':gp,'native_evidence':native,'native_owner':'Root','peer_native_calls':0,'query_calls':0,'public_types_changed':False})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'files':files});h=save('HANDOFF.json',{'status':'INDEPENDENT_ROOT_ACTUAL_PEER_CLOSED','primary':{'module':module,'source':pin(s)},'api':api,'review':report,'inverse':inverse,'comparison':comp,'good_projection':gp,'index':idx,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','peer_native_calls':0,'query_calls':0});print(json.dumps({'handoff':h,'index':idx,'review':report,'api':api,'checks':len(checks)}))
