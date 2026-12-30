from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase25_eleven_fourth';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
ref='semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/'
items=[
 ('Terminal25ElevenFourthAlgebra',str(D/'source/P196/W20ScalarT240/Terminal25ElevenFourthAlgebra.lean'),None),
 ('Terminal25ElevenFourthActual',str(D/'source/P196/W20ScalarT240/Terminal25ElevenFourthActual.lean'),None),
 ('Terminal76BoundaryAlgebra',ref+'Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('ExceptionalPrefix','semantic_pending/return_seven/current03_packet/reference/P196/W20ScalarT240/ExceptionalPrefix.lean.txt',['partialRaw']),
 ('Spec',ref+'Spec.lean.txt',['leftRows','leftRow','scalar','clock','advance','cut','norm','leftLow','leftHigh','leftHighDigit','scalarCarry','scalarDigit','rawWindow','edgeB','capsB']),
 ('ActualPrefixForward',ref+'ActualPrefixForward.lean.txt',['forwardPrefix','caps_forward_prefix']),
 ('ColumnNormalization',ref+'ColumnNormalization.lean.txt',['highCarryAt']),
 ('Terminal25TripleFutureAlgebra','semantic_pending/phase25_forward/source/P196/W20ScalarT240/Terminal25TripleFutureAlgebra.lean',['Entry']),
 ('Terminal25TripleFutureActual','semantic_pending/phase25_forward/source/P196/W20ScalarT240/Terminal25TripleFutureActual.lean',['caps_phase25_third_cut29_profile'])]
own=[];called=[];whole=[];records={}
for name,path,wanted in items:
 s=(R/path).read_text();mod=pre+name;rel=('source/' if wanted is None else 'reference/')+name+'.lean.txt';save(rel,s)
 whole.append({'module':mod,'path':rel,'original_path':str((R/path).resolve()),'pin':pin(s),'source_text':s});rr=parse(s,mod,rel,wanted)[1]
 for r in rr:
  if name=='Spec' and r['name']=='norm':
   r['type'],r['body']=r['full'].split('\n',1);r['separator']='\n'
   for f in ['full','type','body']:r[f+'_pin']=pin(r[f])
  sp=r['span'];n=r['source_scoped_id'];records[n]=r
  ck(n+' spans',s[sp['char_start']:sp['char_end']]==r['full'] and s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
  ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
 (own if wanted is None else called).extend(rr)
src={w['module']:w for w in whole};pure=whole[0]['source_text'];actual=whole[1]['source_text']
ck('pure frozen',whole[0]['pin']['git_blob']=='d73865e21fe72b97aec98ac4c119d3ba54ddd6dd');ck('actual frozen',whole[1]['pin']['git_blob']=='b2e599187a57ff6a583f1d98e1f086fd20d65748')
ck('32-case closed kernel statement','∀ j a b c d : Fin 2,' in pure and pure.count('decide +kernel')==1)
ck('no pure premise',' →' not in records[pre+'Terminal25ElevenFourthAlgebra:rows_certificate']['type'])
for bit,t in zip('abcd',range(25,29)):
 ck(f'suffix {t}/4',f'have {bit}cut : {bit}.val=highCarryAt (rows.getD (base+{t}) [])\n      (scalarCarry (base+{t})) 4 :=' in actual)
 ck(f'crop {t}',f'{t} (by decide) 4 (by decide) hw {3 if t==28 else 4} (by decide)' in actual)
typ=records[pre+'Terminal25ElevenFourthActual:caps_phase25_81211_ten_add_excluded']['type']
ck('generic caller',all(x in typ for x in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','(hw : 4≤width)','(j : Fin 2)','[8,12,11,10+j.val]','False']))
ck('no hidden low or late gate',not any(x in typ for x in ['k11','h13one','Entry','highCarryAt']))
ck('same base accepted Entry','caps_phase25_third_cut29_profile\n    width rows hc base hb' in actual)
ck('no bypass',not any(re.search(x,pure+'\n'+actual) for x in [r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'native_decide']))
imports=json.loads((R/'runtime_pending/actual_continuation/pair_pullback/IMPORTS.json').read_text());accepted=[]
for short in ['Terminal76BoundaryAlgebra','ActualPrefixForward']:
 old=next(x for x in imports['installed'] if x['module']==pre+short);rp=R/'root_pending/checkpoint235/native/objects/P196/W20ScalarT240'/f'{short}.olean';raw=pin(rp.read_bytes())
 ck(short+' accepted source',old['source']==src[pre+short]['pin']);ck(short+' accepted raw',raw==old['object'])
 record=save('accepted/'+short+'.json',old);accepted.append({'module':pre+short,'source':old['source'],'raw':raw,'path':str(rp),'retained_accepted_row':record})
nd=R/'root_pending/checkpoint269/native/phase25_triple_actual_first';rt=(nd/'RECEIPT.json').read_text();q=json.loads(rt);out=(nd/'STDOUT.txt').read_text();raw=pin(Path(q['object']).read_bytes())
ck('Triple Actual accepted source',q['status']=='PASS' and q['source_git_blob']==src[pre+'Terminal25TripleFutureActual']['pin']['git_blob']);ck('Triple Actual exact raw/log',pin(out)['sha256']==q['stdout_sha256'] and raw['sha256']==q['object_sha256'] and raw['bytes']==q['object_bytes'] and 'sorryAx' not in out)
rp=save('accepted/TripleActualReceipt.json',rt);op=save('accepted/TripleActualStdout.txt',out);accepted.append({'module':pre+'Terminal25TripleFutureActual','source':src[pre+'Terminal25TripleFutureActual']['pin'],'raw':raw,'path':q['object'],'receipt':rp,'stdout':op})
prints={w['module']:re.findall(r'^#print axioms (\S+)$',w['source_text'],re.M) for w in whole[:2]};counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':sum(map(len,prints.values()))}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
subjects=[{'module':w['module'],'source':w['pin'],'path':w['original_path'],'imports':re.findall(r'^import (\S+)$',w['source_text'],re.M),'prints':prints[w['module']],'status':'NOT_INVOKED'} for w in whole[:2]]
boundary=save('NATIVE_BOUNDARY.json',{'status':'TWO_NEW_SOURCES_DIRECT_IMPORTS_VERIFIED','ordered_subjects':subjects,'accepted_direct_imports':accepted,'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'new_sources':2,'new_prints':3,'full_transitive_native_count_claimed':False,'native_owner':'Root','author_native_calls':0,'new_diagnostic_calls':0})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','findings':['The closed kernel statement keeps j and four independent suffix bits, with no gate. Its32 cases are source-only until Root native. No Python diagnostic was executed.','The actual adapter uses the identical rows/base/caps on25..28, all source depths4 and output depths4,4,4,3. Typed suffix equalities name the actual scalar endpoint independently at each edge.','Accepted Entry at the SAME actual third25=11 requires second29=16; the new trace supplies second29=17. No public low11 or future premise is added.','The prior joined-profile draft stays preserved and uninvoked. Root retains its distinct sixth17 finite domain.'],'checks':{'passed':len(checks),'failed':0},'counts':counts})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files})
handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','sources':[w['pin'] for w in whole[:2]],'api':api,'index':index,'review':review,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'new_diagnostic_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'boundary':boundary,'checks':len(checks),'counts':counts,'files':len(files)+2}))
