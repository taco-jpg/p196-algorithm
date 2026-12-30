from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/runtime_high13_conditional_peer';P=D/'packet'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
pre='P196.W20ScalarT240.';whole=[];own=[];called=[];native=[];prints={}
subjects={'Terminal13TwelveConditionalInverse':('80f085d1315dcf2e72047b9f0ebfe73e32526cee','high13_conditional_inverse_first'),'Terminal13TwelveConditionalActual':('2d2fe349e72349d02a827bcef9c17b5940c2c5e6','high13_conditional_actual_first')}
for name,(sha,folder) in subjects.items():
 s=(R/'runtime_pending/high13_conditional/source/P196/W20ScalarT240'/f'{name}.lean').read_text();ck(name+' identity',pin(s)['git_blob']==sha);path='source/'+name+'.lean';mod=pre+name
 whole.append({'module':mod,'path':path,'pin':pin(s),'source_text':s});own+=parse(s,mod,path)[1];prints[name]=re.findall(r'^#print axioms (\S+)$',s,re.M)
 nd=R/'root_pending/checkpoint277/native'/folder;rt=(nd/'RECEIPT.json').read_text();q=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(name+' sole PASS',q['status']=='PASS' and q['exit_code']==0 and q['original_invocations']==1);ck(name+' original source',(nd/'SOURCE.lean.txt').read_text()==s and q['source_git_blob']==sha);ck(name+' exact logs',q['stdout_sha256']==pin(out)['sha256'] and q['stderr_sha256']==pin(err)['sha256'])
 count=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M));ck(name+' all clean prints',count==len(prints[name]) and 'sorryAx' not in out)
 raw=pin(Path(q['object']).read_bytes());ck(name+' exact raw',raw['bytes']==q['object_bytes'] and raw['sha256']==q['object_sha256']);native.append({'module':mod,'source':pin(s),'receipt':save('native/'+name+'/RECEIPT.json',rt),'stdout':save('native/'+name+'/STDOUT.txt',out),'raw':raw,'observed_audits':count,'historical_driver_audits':q['axiom_prints']})
oldtext=(R/'semantic_pending/runtime_high13_twelve_peer/packet/COMPLETE_API.json').read_text();old=json.loads(oldtext);ck('supplier API',pin(oldtext)['git_blob']=='9dc457f6fdf34c72d980951211ba783926192ac5')
for name,names in {'Terminal13TwelveSixthAlgebra':['sixth14','sixth15','sixth16','fifth17'],'Terminal13TwelveSixthActual':['ActualProfile','caps_high13_sixth_seventh_profile'],'ColumnNormalization':['highCarryAt'],'Spec':['scalarCarry','capsB']}.items():
 mod=pre+name;whole.append(next(w for w in old['whole_sources'] if w['module']==mod));rr=[r for r in old['own']+old['called'] if r['module']==mod and r['name'] in names];ck(name+' complete called set',len(rr)==len(names));called+=rr
wm={w['module']:w for w in whole}
for w in whole:ck(w['module']+' whole source',pin(w['source_text'])==w['pin']);save(w['path'],w['source_text'])
for r in own+called:
 s=wm[r['module']]['source_text'];sp=r['span'];n=r['module']+':'+r['name'];ck(n+' spans',s[sp['char_start']:sp['char_end']]==r['full'] and s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
for r in own:
 if r['name'].startswith('caps_'):ck(r['name']+' explicit late premise','(late : FiveValues ((rows.getD (base+17) []).getD 4 0))' in r['type'])
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':sum(map(len,prints.values()))}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'accepted_supplier_api':pin(oldtext)})
findings=['Six separate closed four-bit certificates establish x14=>b1,x18=>a0,x12=>c=1-a,x17=>c=a,x16=>a=c=1,x13/a0=>c1 using the accepted scalar definitions and both actual quotient gates. No evaluation or classifier replay occurred.','The scalar theorem is a conditional conjunction, not a sixth-value cover. Both public actual statements explicitly retain FiveValues on the same actual phase17 fifth cell.','One accepted ActualProfile is extracted. Its q17five supplies the late cell equality; its gate13/gate15 discharge the pure gates. The full profile retains x/y, all six distinct suffixes, exact rows, seventh link and late-cut recurrence.','The final actual corollary substitutes only retained x/a/b/c aliases. No additional width, periodic-row, equal-bit or future-cover assumption is introduced.','Both exact Root originals have clean accepted source/log/raw bindings, three selectors total including the empty-axiom format. No reviewer native invocation or source change occurred.']
review=save('REVIEW.json',{'status':'INDEPENDENT_SOURCE_SPEC_CALLER_PEER_CLOSED','subjects':{n:wm[pre+n]['pin'] for n in subjects},'findings':findings,'checks':{'passed':len(checks),'failed':0},'counts':counts,'native_evidence':native,'reviewer_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_SOURCE_SPEC_CALLER_PEER_CLOSED','index':index,'api':api,'review':review,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','reviewer_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'review':review,'checks':len(checks),'counts':counts}))
