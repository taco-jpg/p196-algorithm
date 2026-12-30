from pathlib import Path
import json,re,sys,difflib
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/runtime_low11_width_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
items=[('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/source/P196/W20ScalarT240/Terminal11LowWidthBoundary.lean',None),('Terminal11ZeroFiveFourthActual','root_pending/checkpoint270/source/P196/W20ScalarT240/Terminal11ZeroFiveFourthActual.lean',['caps_phase13_low_profile']),('Terminal13LowFourthActual','root_pending/checkpoint271/source/P196/W20ScalarT240/Terminal13LowFourthActual.lean',['caps_phase15_low11_future']),('Terminal11ZeroFiveFifthClosed','root_pending/checkpoint272/source/P196/W20ScalarT240/Terminal11ZeroFiveFifthClosed.lean',['SourceCase','caps_phase11_zero_five_good_profile']),('Tail','runtime_pending/checkpoint266/accepted_third_graph/source/P196/W20ScalarT240/Tail.lean',['tailDigit','caps_scalar_tail']),('ThirdGraph','runtime_pending/checkpoint266/accepted_third_graph/source/P196/W20ScalarT240/ThirdGraph.lean',['caps_width_three']),('Spec','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['scalar','capsB'])]
own=[];called=[];whole=[]
for n,path,names in items:
 s=(R/path).read_text();m=pre+n;rel=('source/' if names is None else 'reference/')+m.replace('.','/')+'.lean.txt';txt(rel,s);whole.append({'module':m,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if names is None else 'reference'});rs=parse(s,m,rel,names)[1]
 if names is None:own+=rs
 else:called+=rs
 for r in rs:
  sp=r['span'];n=r['source_scoped_id'];ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
s=whole[0]['source_text'];before=(R/'runtime_pending/low11_width_boundary/source/P196/W20ScalarT240/Terminal11LowWidthBoundary.lean').read_text();ck('current pin',pin(s)['git_blob']=='338399767f1a04b115ff4c686cbb4239481da5eb');ck('predecessor pin',pin(before)['git_blob']=='4dd2914a03ef633400e8fb1ae22746e37d40abe4')
br={r['name']:r for r in parse(before,pre+'Terminal11LowWidthBoundary','before')[1]};cr={r['name']:r for r in own};ck('twelve names exact',set(br)==set(cr) and len(cr)==12)
for n,r in br.items():
 ck(n+' type exact',r['type']==cr[n]['type'])
 if n!='scalar_of_full_prefix':ck(n+' full block exact',r['full']==cr[n]['full'])
edits=[{'before_span':[a,b],'after_span':[c,d],'before':before[a:b],'after':s[c:d]} for op,a,b,c,d in difflib.SequenceMatcher(None,before,s,autojunk=False).get_opcodes() if op!='equal']
v=before
for e in reversed(edits):a,b=e['before_span'];v=v[:a]+e['after']+v[b:]
ck('forward inverse',v==s)
v=s
for e in reversed(edits):a,b=e['after_span'];v=v[:a]+e['before']+v[b:]
ck('backward inverse',v==before)
inverse=save('EXACT_INVERSE.json',{'before':pin(before),'current':pin(s),'before_source':before,'current_source':s,'edits':edits,'type_changes':0,'qualification':'Preventive explicit beta-reduced cell type; no native failure or outcome is inferred.'});txt('history/PREDECESSOR_SOURCE.lean.txt',before)
ck('single accepted import',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal11ZeroFiveFifthClosed'])
ck('typed cell before rewrite','have cell : ((rows.getD t []).take width).getD (width-1) 0=p.getD (width-1) 0 :=' in s)
ck('same original scalar tail','caps_scalar_tail width rows hc t ht' in s and 'exact tail.symm.trans cell' in s)
ck('width3 exact Q15 field','[8,11,6] q15' in s)
ck('width4 exact Q16 fields','[17,2,14,1] low.2.1' in s and '[17,2,14,3] high.2.1' in s)
ck('width5 all four SourceCase fields',s.count('p.2.2.2')==4)
ck('all smaller widths from original caps','have hw := caps_width_three width rows hc' in s)
ck('final no extra width premise','(hw :' not in cr['caps_low11_width_six']['type'])
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);ck('four audits unchanged',len(prints)==4 and prints==re.findall(r'^#print axioms (\S+)$',before,re.M))
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
findings=['Width3 consumes the exact Q15 three-prefix field from caps_phase13_low_profile. Its last coefficient6 conflicts with the same actual scalar tails10/4/16.','Width4 consumes the Q16 four-prefix fields in both accepted low15 future arms; last coefficients1/3 conflict with actual scalar tails2/8/14.','Width5 consumes the final Q12 prefix field from all four SourceCase arms; last coefficients3/12 conflict with same actual tails8/14/2.','The scalar helper uses the full original-width prefix and the identical caps_scalar_tail boundary. Positive width justifies width-1; no shortened trajectory or free boundary carry is introduced.','The final theorem obtains width>=3 from accepted caps_width_three and excludes exactly3/4/5. It preserves original caps/base/k11/prefix without an added width premise.','Current338399 changes only the private congrArg binder type. All12 declaration types,11 other full bodies,imports/options and4 prints remain exact. No native outcome is inferred.']
review=save('REVIEW.json',{'status':'INDEPENDENT_SOURCE_MATH_CALLER_PEER_CLOSED','source':pin(s),'predecessor':pin(before),'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':findings,'inverse':inverse,'reviewer_native_calls':0,'query_calls':0,'source_edits':0,'native_owner':'Root','native_outcome_reviewed':False})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_SOURCE_MATH_CALLER_PEER_CLOSED','source':pin(s),'index':index,'api':api,'review':review,'inverse':inverse,'comparison':comp,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','reviewer_native_calls':0,'query_calls':0});print(json.dumps({'handoff':handoff,'index':index,'api':api,'review':review,'inverse':inverse,'checks':len(checks),'counts':counts}))
