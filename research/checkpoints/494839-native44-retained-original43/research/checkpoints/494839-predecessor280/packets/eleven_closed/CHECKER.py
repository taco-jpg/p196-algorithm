from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_eleven_return_closed';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
items=[('Terminal17ElevenReturnClosed',str(D/'source/P196/W20ScalarT240/Terminal17ElevenReturnClosed.lean'),None),('Terminal17ElevenReturnProfile','semantic_pending/phase17_eleven_return/source/P196/W20ScalarT240/Terminal17ElevenReturnProfile.lean',['FollowingProfile','ActualFollowing','ActualProfile','caps_low11_high13_eleven_return_profile']),('Terminal25TwoValues','root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25TwoValues.lean',['caps_phase25_two_values']),('Terminal21ThirteenLowFourthActual','root_pending/checkpoint277/source/P196/W20ScalarT240/Terminal21ThirteenLowFourthActual.lean',['ActualProfile']),('Terminal25TripleFutureAlgebra','semantic_pending/phase25_forward/source/P196/W20ScalarT240/Terminal25TripleFutureAlgebra.lean',['Entry']),('ColumnNormalization','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt']),('Spec','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','scalarCarry'])]
own=[];called=[];whole=[]
for name,path,wanted in items:
 s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+name+'.lean.txt';save(rel,s);whole.append({'module':pre+name,'pin':pin(s),'path':rel,'original_path':str((R/path).resolve()),'source_text':s});rr=parse(s,pre+name,rel,wanted)[1]
 for r in rr:
  n=r['source_scoped_id'];sp=r['span'];ck(n+' spans',s[sp['char_start']:sp['char_end']]==r['full'] and s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
 (own if wanted is None else called).extend(rr)
src={w['module']:w for w in whole};s=whole[0]['source_text']
ck('accepted exact return supplier',whole[1]['pin']['git_blob']=='677c267b19c85f8d4b0b4aa1265b7666a24470f3');ck('accepted exact global two-value supplier',whole[2]['pin']['git_blob']=='cb2deb113f772b145745d22c5c71cb13ff4b66e4')
ck('no new numerical decision or edge','decide +kernel' not in s and 'caps_forward_prefix' not in s and 'step ' not in s)
ck('all full original profiles retained','prior : ActualProfile rows base' in s)
ck('actual global cover discharged internally','Terminal25TwoValues.caps_phase25_two_values width rows hc base hb' in s)
ck('same row25 Entry reused','prior.downstream.2.2.2' in s)
ck('two exact full row branches',all(t in s for t in ['c=0 ∧ e=0 ∧ k=1 ∧ q21=[9,5,13,7]','c=1 ∧ e=1 ∧ k=0 ∧ q21=[9,5,13,8]','q25=[8,12,14]','q25=[8,12,10]']))
ck('five linked return fields','e=c ∧ c+k=1 ∧ a=k ∧ v=11 ∧ u=1' in s)
ck('precise actual carry depths',all(t in s for t in ['(scalarCarry (base+19)) 5','(scalarCarry (base+21)) 4','(scalarCarry (base+23)) 4','(scalarCarry (base+25)) 3','(scalarCarry (base+29)) 2']))
for r in own:
 if r['name'].startswith('caps_'):
  ck(r['name']+' exact original caller',all(t in r['type'] for t in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','[1,7,5*k11.val]','(scalarCarry (base+13)) 4=1','(base+17) []).getD 4 0=11']))
  ck(r['name']+' no added caller gates',not any(t in r['type'] for t in ['(hw','(cover','(entry','(h25']))
ck('no proof bypass',not any(re.search(p,s) for p in [r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'native_decide']))
accepted=[]
for name in ['phase17_eleven_return_first','phase25_two_values_first']:
 nd=R/'root_pending/checkpoint279/native'/name;rt=(nd/'RECEIPT.json').read_text();q=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text();raw=pin(Path(q['object']).read_bytes());w=src[q['module']];selectors=re.findall(r'^#print axioms (\S+)$',w['source_text'],re.M);ns=re.search(r'^namespace (\S+)$',w['source_text'],re.M).group(1)
 ck(name+' first accepted source',q['status']=='PASS' and q['exit_code']==0 and q['original_invocations']==1 and q['source_git_blob']==w['pin']['git_blob']);ck(name+' exact raw/log',raw['sha256']==q['object_sha256'] and raw['bytes']==q['object_bytes'] and pin(out)['sha256']==q['stdout_sha256'] and err=='' and 'sorryAx' not in out);ck(name+' complete standard and empty audits',all("'"+ns+'.'+n+"'" in out for n in selectors))
 rp=save('accepted/'+name+'/RECEIPT.json',rt);op=save('accepted/'+name+'/STDOUT.txt',out);accepted.append({'module':q['module'],'source':w['pin'],'raw':raw,'raw_path':q['object'],'receipt':rp,'stdout':op,'actual_print_count':len(selectors),'original_driver_print_count':q['axiom_prints'],'empty_axiom_count':out.count('does not depend on any axioms')})
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)};api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
boundary=save('NATIVE_BOUNDARY.json',{'status':'ONE_NEW_SOURCE_TWO_ACCEPTED_DIRECT_IMPORTS','subject':{'module':whole[0]['module'],'source':whole[0]['pin'],'path':whole[0]['original_path'],'imports':re.findall(r'^import (\S+)$',s,re.M),'prints':prints,'status':'NOT_INVOKED'},'accepted_suppliers':accepted,'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'full_transitive_count_claimed':False,'native_owner':'Root','author_native_calls':0,'diagnostic_calls':0})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','findings':['The accepted global phase25 coefficient cover{10,14} removes the complete middle branch of accepted FollowingProfile, and forces H23cut4=0 in its last branch. The first branch is retained exactly.','The two full row21..25 branches remain correlated with the same actual H19cut5/H21cut4/H23cut4. Their tuples are(0,0,1,14) and(1,1,0,10).','The same downstream actual Entry25/29 fixes H25cut3=H23cut4, Q29second11 and H29cut2one. No row at another base or independently chosen carry is substituted.','Public original-caller endpoints derive the global cover internally and preserve the prior complete ActualProfile, including sixth17<=9, H17cut5zero and both accepted full upstream/downstream profiles. No new finite classifier, transport edge, diagnostic, or native invocation is performed.','The accepted return supplier original receipt counts only three nonempty audits. Its retained stdout contains all four source selectors including the empty-axiom following_links audit; no original receipt is altered.'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':whole[0]['pin'],'api':api,'review':review,'index':index,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','native_calls':0,'diagnostic_calls':0});print(json.dumps({'source':whole[0]['pin'],'handoff':handoff,'index':index,'api':api,'boundary':boundary,'checks':len(checks),'counts':counts,'files':len(files)+2}))
