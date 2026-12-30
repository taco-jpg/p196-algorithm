from pathlib import Path
import json,re,sys,difflib
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_low13_selected_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
ref=R/'semantic_pending/root_low_fifth_peer/packet/reference/P196/W20ScalarT240'
items=[
 ('Terminal13LowFifthFuture',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal13LowFifthFuture.lean',None,'7f662a9f9d01b677754c828ad22c02bca7bef002'),
 ('Terminal13LowFifthClosed',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal13LowFifthClosed.lean',['caps_phase17_low_eight_fourth_refined'],'277fe9d0f066db14d5cd29c067ed3b31a43d81cf'),
 ('Terminal17LowFourthActual',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal17LowFourthActual.lean',['caps_phase11_low_seventeen_fourth'],'e0f5ee5419f289cff21ae63db2f1e22a4f583706'),
 ('Terminal17LowFourthProjection',R/'semantic_pending/phase17_low_fourth_projection/source/P196/W20ScalarT240/Terminal17LowFourthProjection.lean',['SelectedHighProfile','profile_high_selected'],'7e1ea3cb0c1242bcaa88bff17b4b66fb0f018651'),
 ('Spec',ref/'Spec.lean.txt',['capsB','edgeB','scalarCarry'],'de7351243e4138128234e625253cd72c0a45e6e8'),
 ('ColumnNormalization',ref/'ColumnNormalization.lean.txt',['edge_ports','highCarryAt'],'cfdebe634cd209b4b2d14224c280c69b395cac4c')]
own=[];called=[];whole=[]
for n,p,names,sha in items:
 s=p.read_text();m=pre+n;ck(n+' exact source',pin(s)['git_blob']==sha);rel=('source/' if names is None else 'reference/')+m.replace('.','/')+'.lean.txt';txt(rel,s);whole.append({'module':m,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if names is None else 'reference'});rs=parse(s,m,rel,names)[1];ck(n+' complete selected records',names is None or set(names)=={r['name'] for r in rs})
 if names is None:own+=rs
 else:called+=rs
 for r in rs:
  sp=r['span'];label=m+':'+r['name'];ck(label+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(label+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(label+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(label+' '+f,pin(r[f])==r[f+'_pin'])
s=whole[0]['source_text'];before_dir=R/'root_pending/checkpoint273/native/low13_fifth_future_first';before=(before_dir/'SOURCE.lean.txt').read_text();bo={r['name']:r for r in parse(before,pre+'Terminal13LowFifthFuture','before')[1]};co={r['name']:r for r in own}
ck('only new private edge declaration',set(co)-set(bo)=={'actual_edge'} and not(set(bo)-set(co)))
for n,r in bo.items():ck(n+' full declaration unchanged',r['full']==co[n]['full'])
edits=[x for x in difflib.SequenceMatcher(None,before,s,autojunk=False).get_opcodes() if x[0]!='equal'];ck('one insertion only',len(edits)==1 and edits[0][0]=='insert');_,a,b,c,d=edits[0];insertion=s[c:d];ck('added helper exact inverse',before[:a]+insertion+before[a:]==s and s[:c]+s[d:]==before)
inv=save('EXACT_INVERSE.json',{'before':pin(before),'current':pin(s),'offset_before':a,'offset_current':[c,d],'insertion':insertion,'before_source':before,'current_source':s,'old_full_declarations_unchanged':True,'new_private_declaration':'actual_edge'})
for fn in ['SOURCE.lean.txt','RECEIPT.json','STDOUT.txt','STDERR.txt']:txt('history/rejected_missing_edge/'+fn,(before_dir/fn).read_text())
old=json.loads((before_dir/'RECEIPT.json').read_text());oldout=(before_dir/'STDOUT.txt').read_text();ck('original missing-helper failure retained',old['exit_code']==1 and 'actual_edge' in oldout and 'sorryAx' in oldout)
for r in own:
 if r['visibility']=='private':continue
 ck(r['name']+' exact original conditional caller',all(x in r['type'] for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 5≤width)','(hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])','(h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)']))
 ck(r['name']+' no new hidden selection premise','Selection' not in r['type'])
ck('same actual low11 profile supplier','caps_phase11_low_seventeen_fourth\n    width rows hc base hb (by omega) k11 hentry' in s)
ck('same actual high13 restriction','width rows hc base hb hw k11 hentry h13one' in s)
ck('both k and fourth selected by identical q17 equality',s.count('(q17.symm.trans eleven)')==2 and s.count('(q17.symm.trans twelve.1)')==2)
ck('correct actual e and c positions','(highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4)' in s and '(highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3)' in s)
ck('beta normalization before list projection rewrite','dsimp only at wa\n  rw [take_getD _ 4 3 (by decide)] at wa' in s)
ck('binary bound belongs to actual phase19 cut4','(actual_edge width rows hc (base+19) (by omega))' in s and 'have bound := ports.2.2.2.2.1 4' in s)
ck('ne15 does not consume bound or other row', 'caps_low11_high13_third_exact' in co['caps_low11_high13_third_ne_fifteen']['body'] and 'edge_ports' not in co['caps_low11_high13_third_ne_fifteen']['body'])
native=[]
for name,sha,audits in [('low17_fourth_projection_first','7e1ea3cb0c1242bcaa88bff17b4b66fb0f018651',4),('low13_fifth_future_edge_helper_first','7f662a9f9d01b677754c828ad22c02bca7bef002',4)]:
 p=R/'root_pending/checkpoint273/native'/name;d=json.loads((p/'RECEIPT.json').read_text());out=(p/'STDOUT.txt').read_text();ck(name+' sole accepted original',d['status']=='PASS' and d['exit_code']==0 and d['original_invocations']==1 and d['source_git_blob']==sha);ck(name+' clean audits',d['axiom_prints']==audits and 'sorryAx' not in out and out.count('depends on axioms:')+out.count('does not depend on any axioms')==audits);raw=pin(Path(d['object']).read_bytes());ck(name+' accepted exact raw',raw['bytes']==d['object_bytes'] and raw['sha256']==d['object_sha256']);rp=txt('native/'+name+'/RECEIPT.json',(p/'RECEIPT.json').read_text());txt('native/'+name+'/STDOUT.txt',out);txt('native/'+name+'/STDERR.txt',(p/'STDERR.txt').read_text());native.append({'source':sha,'receipt':rp,'object':raw,'audits':audits,'elapsed_seconds':d['elapsed_seconds'],'owner':'Root'})
prints=[{'module':pre+'Terminal13LowFifthFuture','command':'#print axioms '+n} for n in re.findall(r'^#print axioms (\S+)$',s,re.M)];counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_ROOT_LOW13_SELECTED_FUTURE_PEER_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Independent Root actual selection/carry caller review; the referenced pure7e1 projection is reviewer-authored and separately native-accepted.'})
review=save('REVIEW.json',{'status':'INDEPENDENT_ROOT_ACTUAL_SELECTED_FUTURE_PEER_CLOSED','source':whole[0]['pin'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['All four public statements retain original SAME rows/caps/base,width>=5,low11 triple and the explicit actual H13cut4=1 condition.','The low17 profile and high13 refinement are compared through the identical Q17 four-prefix, deriving k=1 and the exact w11 or(w12,H17cut4one) selection.','SelectedHighProfile uses actual H17cut4,H19cut4,H21cut3 in the correct parameter positions; no suffixes or different-base words are identified.','The four-value cover obtains H19cut4<=1 internally from the actual edge19 ports. The ne15 endpoint needs no binary-bound premise.','Current7f662 adds only the missing private actual_edge caps projection. Every older declaration body/type is byte-exact; rejected77 predecessor remains retained.'],'native':native,'inverse':inv,'reviewer_native_calls':0,'query_calls':0,'source_edits':0,'pure_author_credit_separate':True})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_ROOT_SELECTED_FUTURE_PEER_CLOSED','source':whole[0]['pin'],'index':idx,'api':api,'review':review,'inverse':inv,'comparison':comp,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_status':'Exact current Root Actual and pure supplier accepted;4+4 clean audits.','reviewer_native_calls':0,'query_calls':0});print(json.dumps({'handoff':handoff,'index':idx,'api':api,'review':review,'inverse':inv,'checks':len(checks),'counts':counts}))
