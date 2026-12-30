from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_eleven_sixth';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
items=[('Terminal17ElevenSixthAlgebra',str(D/'source/P196/W20ScalarT240/Terminal17ElevenSixthAlgebra.lean'),None),('Terminal17ElevenSixthActual',str(D/'source/P196/W20ScalarT240/Terminal17ElevenSixthActual.lean'),None),('Terminal17SixteenSixthFutureAlgebra','root_pending/checkpoint278/source/P196/W20ScalarT240/Terminal17SixteenSixthFutureAlgebra.lean',['xChoice','aChoice','Result','Gate','certificate']),('Terminal17SixteenSixthFutureActual','root_pending/checkpoint278/source/P196/W20ScalarT240/Terminal17SixteenSixthFutureActual.lean',['caps_phase22_1811699_zero_phase25']),('Terminal17HighSixthAlgebra','root_pending/checkpoint278/source/P196/W20ScalarT240/Terminal17HighSixthAlgebra.lean',['sourceFifth','row18','row19','row20','row21','row22','SixthCover']),('Terminal17HighSixthActual','runtime_pending/high17_sixth/source/P196/W20ScalarT240/Terminal17HighSixthActual.lean',['ActualProfile','caps_low11_high13_sixth_profile']),('Terminal25ElevenFourthActual','semantic_pending/phase25_eleven_fourth/source/P196/W20ScalarT240/Terminal25ElevenFourthActual.lean',['caps_phase25_81211_ten_add_excluded']),('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/source/P196/W20ScalarT240/Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),('Terminal21ThirteenLowFourthAlgebra','root_pending/checkpoint277/source/P196/W20ScalarT240/Terminal21ThirteenLowFourthAlgebra.lean',['FourthCover']),('Terminal76BoundaryAlgebra','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),('ColumnNormalization','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt']),('Spec','semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','scalarCarry'])]
own=[];called=[];whole=[]
for name,path,wanted in items:
 s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+name+'.lean.txt';save(rel,s);whole.append({'module':pre+name,'pin':pin(s),'path':rel,'original_path':str((R/path).resolve()),'source_text':s});rr=parse(s,pre+name,rel,wanted)[1]
 for r in rr:
  n=r['source_scoped_id'];sp=r['span'];ck(n+' spans',s[sp['char_start']:sp['char_end']]==r['full'] and s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
 (own if wanted is None else called).extend(rr)
src={w['module']:w for w in whole};a=whole[0]['source_text'];s=whole[1]['source_text']
ck('frozen Algebra',whole[0]['pin']['git_blob']=='b002786f619af6dcc07cbc387a1329d06d5843e1');ck('frozen Actual',whole[1]['pin']['git_blob']=='f76fab43874ac1f829318b214e8aefc327ed445a')
ck('only new small literal checks',a.count('decide +kernel')==2 and '∀ i b : Fin 2,' in a and '∀ j : Fin 5, sourceFifth j=11' in a)
ck('reuse accepted downstream certificate','Terminal17SixteenSixthFuture.certificate (0 : Fin 2) (0 : Fin 2) c d e f' in a)
ck('same remaining suffixes',all(f'row{t} 4 0 1 0' in a for t in [19,20,21,22]))
ck('no new actual edges','caps_forward_prefix' not in s)
ck('shared actual phase22 endpoint','p.q22.trans profile.2.2.2.2.2.2' in s and 'p.fcut.symm.trans profile.2.2.1' in s)
ck('accepted phase22 to25 reuse','Terminal17SixteenSixthFuture.caps_phase22_1811699_zero_phase25' in s)
ck('accepted generic25 reuse','Terminal25ElevenFourth.caps_phase25_81211_ten_add_excluded' in s)
for r in own:
 if r['name'].startswith('caps_'):
  ck(r['name']+' caller',all(x in r['type'] for x in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','[1,7,5*k11.val]','(scalarCarry (base+13)) 4=1','(base+17) []).getD 4 0=11']))
  ck(r['name']+' no public width gate','(hw' not in r['type'])
ck('no bypass',not any(re.search(p,a+'\n'+s) for p in [r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'native_decide']))
accepted=[]
for name in ['phase17_sixteen_sixth_future_algebra_first','phase17_sixteen_sixth_future_actual_first','phase17_high_sixth_actual_first','phase25_eleven_fourth_actual_first']:
 nd=R/'root_pending/checkpoint278/native'/name;rt=(nd/'RECEIPT.json').read_text();q=json.loads(rt);out=(nd/'STDOUT.txt').read_text();raw=pin(Path(q['object']).read_bytes());w=src[q['module']]
 ck(name+' accepted source',q['status']=='PASS' and q['source_git_blob']==w['pin']['git_blob']);ck(name+' exact raw/log',raw['sha256']==q['object_sha256'] and raw['bytes']==q['object_bytes'] and pin(out)['sha256']==q['stdout_sha256'] and 'sorryAx' not in out)
 rp=save('accepted/'+name+'/RECEIPT.json',rt);op=save('accepted/'+name+'/STDOUT.txt',out);accepted.append({'module':q['module'],'source':w['pin'],'raw':raw,'path':q['object'],'receipt':rp,'stdout':op})
prints={w['module']:re.findall(r'^#print axioms (\S+)$',w['source_text'],re.M) for w in whole[:2]};counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':sum(map(len,prints.values()))};api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
subjects=[{'module':w['module'],'source':w['pin'],'path':w['original_path'],'imports':re.findall(r'^import (\S+)$',w['source_text'],re.M),'prints':prints[w['module']],'status':'NOT_INVOKED'} for w in whole[:2]]
boundary=save('NATIVE_BOUNDARY.json',{'status':'TWO_NEW_SOURCES_ACCEPTED_SUPPLIERS_VERIFIED','ordered_subjects':subjects,'accepted_suppliers':accepted,'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'full_transitive_count_claimed':False,'native_owner':'Root','author_native_calls':0,'diagnostic_calls':0})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','findings':['The only new literal transport certificate checks two sixth/cut choices and two actual phase18 suffix bits. Both actual-side finite functions coalesce at row19 with the closed scalar representative already used by the accepted16 certificate. This does not identify actual rows at different bases.','Rows20,21,22 are transported by congruence, keeping actual c/d/e/f unchanged. The accepted FourthCover and conditional cut22 premises are those already retained by the same ActualProfile. No downstream finite classification is repeated.','The accepted53-triplet SixthCover leaves only(10,1) or(15,0) when fifth17=11 and sixth17>=10. The new adapter obtains actual Q22[18,11,6,9,9]/H22cut5zero and calls the accepted phase22->25 bridge and accepted generic25 obstruction.','Original-caller corollaries then give sixth17<=9 and H17cut5zero. Width6 is derived internally; the same actual p.inner17 supplies the final cut recurrence. No public width or late gate is introduced.'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','sources':[w['pin'] for w in whole[:2]],'api':api,'review':review,'index':index,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','native_calls':0,'diagnostic_calls':0});print(json.dumps({'handoff':handoff,'index':index,'api':api,'boundary':boundary,'checks':len(checks),'counts':counts,'files':len(files)+2}))
