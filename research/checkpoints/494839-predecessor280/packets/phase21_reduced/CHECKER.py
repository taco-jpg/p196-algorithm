from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase21_thirteen_low_reduced';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
items=[('Terminal21ThirteenLowFourthReduced',str(D/'source/P196/W20ScalarT240/Terminal21ThirteenLowFourthReduced.lean'),None),('Terminal21ThirteenLowFourthAlgebra','root_pending/checkpoint277/source/P196/W20ScalarT240/Terminal21ThirteenLowFourthAlgebra.lean',['Profile']),('Terminal21ThirteenLowFourthActual','root_pending/checkpoint277/source/P196/W20ScalarT240/Terminal21ThirteenLowFourthActual.lean',['ActualProfile','caps_low11_high13_fourth_profile']),('Terminal25TwoValues','root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25TwoValues.lean',['caps_phase25_two_values']),('ColumnNormalization','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt']),('Spec','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','scalarCarry'])]
own=[];called=[];whole=[]
for name,path,wanted in items:
 s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+name+'.lean.txt';save(rel,s);whole.append({'module':pre+name,'pin':pin(s),'path':rel,'original_path':str((R/path).resolve()),'source_text':s});rr=parse(s,pre+name,rel,wanted)[1]
 for r in rr:
  n=r['source_scoped_id'];sp=r['span'];ck(n+' spans',s[sp['char_start']:sp['char_end']]==r['full'] and s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
 (own if wanted is None else called).extend(rr)
src={w['module']:w for w in whole};s=whole[0]['source_text']
ck('exact original fourth supplier',whole[2]['pin']['git_blob']=='0d868a394a23f351289c9af1ae60d29aac849296');ck('exact global supplier',whole[3]['pin']['git_blob']=='cb2deb113f772b145745d22c5c71cb13ff4b66e4')
ck('no classifier or edge','decide +kernel' not in s and 'caps_forward_prefix' not in s and 'step ' not in s)
ck('prior whole actual profile retained','prior : ActualProfile rows base' in s)
ck('global result supplied internally','Terminal25TwoValues.caps_phase25_two_values width rows hc base hb' in s)
ck('free carry bounds retained','b≤1 ∧ c≤1 ∧ d≤1' in s)
ck('seven exact fourth/carry alternatives','(v=1 ∧ a=1) ∨ (v=2 ∧ a=1) ∨ (v=4 ∧ a=0) ∨\n  (v=6 ∧ a=0) ∨ (v=7 ∧ a=0) ∨ (v=8 ∧ a=1) ∨ (v=9 ∧ a=0)' in s)
ck('conditional phase22 zeros retained','v=4 ∧ a=0 ∧ b=0' in s and 'v=9 ∧ a=0 ∧ b=0' in s)
ck('final arm phase23 zero','(v=8 ∧ a=1 ∧ q22=[18,11,6,18])) ∧ c=0' in s)
ck('three full row families',all(t in s for t in ['q23=[16,11,8,10] ∧ q24=[14,3,18,1] ∧ q25=[8,12,10]','q23=[16,11,8,12] ∧ q24=[14,3,18,5] ∧ q25=[8,12,14]','q23=[16,11,8,15] ∧ q24=[14,3,18,10] ∧ q25=[8,12,10]']))
for r in own:
 if r['name'].startswith('caps_'):
  ck(r['name']+' original caller',all(t in r['type'] for t in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','[1,7,5*k11.val]','(scalarCarry (base+13)) 4=1']))
  ck(r['name']+' no extra gate',not any(t in r['type'] for t in ['(hw','(cover','(h25','(hv']))
ck('no bypass',not any(re.search(p,s) for p in [r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'native_decide']))
accepted=[]
for cp,name in [('checkpoint277','phase21_thirteen_low_actual_first'),('checkpoint279','phase25_two_values_first')]:
 nd=R/'root_pending'/cp/'native'/name;rt=(nd/'RECEIPT.json').read_text();q=json.loads(rt);out=(nd/'STDOUT.txt').read_text();raw=pin(Path(q['object']).read_bytes());w=src[q['module']];selectors=re.findall(r'^#print axioms (\S+)$',w['source_text'],re.M);ns=re.search(r'^namespace (\S+)$',w['source_text'],re.M).group(1)
 ck(name+' accepted source',q['status']=='PASS' and q['source_git_blob']==w['pin']['git_blob']);ck(name+' exact raw/log',raw['sha256']==q['object_sha256'] and raw['bytes']==q['object_bytes'] and pin(out)['sha256']==q['stdout_sha256'] and 'sorryAx' not in out);ck(name+' all audits',all("'"+ns+'.'+n+"'" in out for n in selectors))
 rp=save('accepted/'+name+'/RECEIPT.json',rt);op=save('accepted/'+name+'/STDOUT.txt',out);accepted.append({'module':q['module'],'source':w['pin'],'raw':raw,'raw_path':q['object'],'receipt':rp,'stdout':op})
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)};api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
boundary=save('NATIVE_BOUNDARY.json',{'status':'ONE_NEW_SOURCE_TWO_ACCEPTED_DIRECT_IMPORTS','subject':{'module':whole[0]['module'],'source':whole[0]['pin'],'path':whole[0]['original_path'],'imports':re.findall(r'^import (\S+)$',s,re.M),'prints':prints,'status':'NOT_INVOKED'},'accepted_suppliers':accepted,'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'full_transitive_count_claimed':False,'native_owner':'Root','author_native_calls':0,'diagnostic_calls':0})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','findings':['The accepted global Q25third cover{10,14} excludes old Profile arm2(third11) and arm4(third15+c). Arms1 and3 remain unchanged. Old arm5 has third10+c with c<=1, hence c=0.','Full actual rows22..25 and every phase21 branch remain correlated. H22cut4zero applies only to fourth4/9, not fourth8. H24cut4 stays free and bounded. The exact fourth/cut21 pairs are(1,1),(2,1),(4,0),(6,0),(7,0),(8,1),(9,0). The three full row families have H23cut4=1,1,0.','The public wrapper keeps the original low11/high13 caller and the complete accepted ActualProfile, including its actual H21cut3zero/H23cut3one and same-row Entry25/29. No width/fifth17/phase25 premise or new finite search is introduced. Root alone owns the first native.'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':whole[0]['pin'],'api':api,'review':review,'index':index,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','native_calls':0,'diagnostic_calls':0});print(json.dumps({'source':whole[0]['pin'],'handoff':handoff,'index':index,'api':api,'boundary':boundary,'checks':len(checks),'counts':counts,'files':len(files)+2}))
