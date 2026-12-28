from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_eleven_return';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
items=[
 ('Terminal17ElevenReturnProfile',str(D/'source/P196/W20ScalarT240/Terminal17ElevenReturnProfile.lean'),None),
 ('Terminal17ElevenSixthActual','semantic_pending/phase17_eleven_sixth/source/P196/W20ScalarT240/Terminal17ElevenSixthActual.lean',['caps_low11_high13_eleven_sixth_upper','caps_low11_high13_eleven_cut5_zero']),
 ('Terminal17ElevenHighFifthAlgebra','root_pending/checkpoint277/source/P196/W20ScalarT240/Terminal17ElevenHighFifthAlgebra.lean',['Profile']),
 ('Terminal17ElevenHighFifthActual','semantic_pending/phase17_eleven_high_fifth/source/P196/W20ScalarT240/Terminal17ElevenHighFifthActual.lean',['ActualProfile','caps_low11_high13_fifth_profile']),
 ('Terminal21ThirteenLowFourthAlgebra','root_pending/checkpoint277/source/P196/W20ScalarT240/Terminal21ThirteenLowFourthAlgebra.lean',['Profile']),
 ('Terminal21ThirteenLowFourthActual','root_pending/checkpoint277/source/P196/W20ScalarT240/Terminal21ThirteenLowFourthActual.lean',['ActualProfile','caps_low11_high13_fourth_profile']),
 ('ColumnNormalization','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt']),
 ('Spec','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','scalarCarry'])]
own=[];called=[];whole=[]
for name,path,wanted in items:
 s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+name+'.lean.txt';save(rel,s)
 whole.append({'module':pre+name,'pin':pin(s),'path':rel,'original_path':str((R/path).resolve()),'source_text':s})
 rr=parse(s,pre+name,rel,wanted)[1]
 for r in rr:
  n=r['source_scoped_id'];sp=r['span'];ck(n+' span',s[sp['char_start']:sp['char_end']]==r['full'] and s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
 (own if wanted is None else called).extend(rr)
src={w['module']:w for w in whole};s=whole[0]['source_text']
ck('two accepted direct imports',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal17ElevenSixthActual',pre+'Terminal21ThirteenLowFourthActual'])
ck('no new finite classifier or actual transport','decide +kernel' not in s and 'caps_forward_prefix' not in s and 'step ' not in s)
ck('three correlated full return arms',all(t in s for t in ['q21=[9,5,13,7] ∧ q22=[18,11,6,15]','q21=[9,5,13,7] ∧ q22=[18,11,6,16]','q21=[9,5,13,8] ∧ q22=[18,11,6,18]','q25=[8,12,14]','q25=[8,12,15+k]','q25=[8,12,10+k]']))
ck('both complete accepted actual profiles retained','upstream : Terminal17ElevenHighFifth.ActualProfile rows base' in s and 'downstream : Terminal21ThirteenLowFourth.ActualProfile rows base' in s)
ck('actual scalar carries kept distinct',all(t in s for t in ['(scalarCarry (base+19)) 5','(scalarCarry (base+21)) 4','(scalarCarry (base+23)) 4']))
ck('crop normalizations explicit','take_getD _ 4 3 (by decide)' in s and 'take_getD _ 3 2 (by decide)' in s)
for r in own:
 if r['name'].startswith('caps_'):
  ck(r['name']+' original caller',all(t in r['type'] for t in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','[1,7,5*k11.val]','(scalarCarry (base+13)) 4=1','(base+17) []).getD 4 0=11']))
  ck(r['name']+' no extra width/carry premise','(hw' not in r['type'] and '(h21' not in r['type'] and '(h23' not in r['type'])
ck('no proof bypass',not any(re.search(p,s) for p in [r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'native_decide']))
accepted=[]
for cp,name in [('checkpoint279','phase17_eleven_sixth_actual_first'),('checkpoint277','phase17_eleven_high_fifth_actual_first'),('checkpoint277','phase21_thirteen_low_actual_first')]:
 nd=R/'root_pending'/cp/'native'/name;rt=(nd/'RECEIPT.json').read_text();q=json.loads(rt);out=(nd/'STDOUT.txt').read_text();raw=pin(Path(q['object']).read_bytes());w=src[q['module']]
 ck(name+' accepted source',q['status']=='PASS' and q['source_git_blob']==w['pin']['git_blob']);ck(name+' exact raw/log',raw['sha256']==q['object_sha256'] and raw['bytes']==q['object_bytes'] and pin(out)['sha256']==q['stdout_sha256'] and 'sorryAx' not in out)
 rp=save('accepted/'+name+'/RECEIPT.json',rt);op=save('accepted/'+name+'/STDOUT.txt',out);accepted.append({'module':q['module'],'source':w['pin'],'raw':raw,'raw_path':q['object'],'receipt':rp,'stdout':op})
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
boundary=save('NATIVE_BOUNDARY.json',{'status':'ONE_NEW_SOURCE_ACCEPTED_DIRECT_SUPPLIERS_VERIFIED','subject':{'module':whole[0]['module'],'source':whole[0]['pin'],'path':whole[0]['original_path'],'imports':re.findall(r'^import (\S+)$',s,re.M),'prints':prints,'status':'NOT_INVOKED'},'accepted_suppliers':accepted,'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'full_transitive_count_claimed':False,'native_owner':'Root','author_native_calls':0,'diagnostic_calls':0})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','findings':['The accepted fifth11 small-sixth result fixes actual H17cut5=0. The accepted five-arm phase17 profile consequently retains only c19=0/Q21fourth7 or c19=1/H21cut4=1/Q21fourth8.','Joining the existing phase21 Profile gives exactly three full row21..25 arms. The common actual row21 fourth cell is normalized at take4/getD3. The actual H21cut4 appears identically in both suppliers.','The public ActualProfile retains both complete supplier profiles, so free phase18/20/22/24 suffix bits and the same-row phase25/29 Entry remain available. The new FollowingProfile does not claim an additional restriction on those free bits.','The direct phase25 links retain actual H19cut5, H21cut4 and H23cut4; take3/getD2 is normalized explicitly. No new finite decision, actual edge, numerical diagnostic, or accepted proof replay is performed.'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':whole[0]['pin'],'api':api,'review':review,'index':index,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','native_calls':0,'diagnostic_calls':0})
print(json.dumps({'source':whole[0]['pin'],'handoff':handoff,'index':index,'api':api,'native_boundary':boundary,'checks':len(checks),'counts':counts,'files':len(files)+2}))
