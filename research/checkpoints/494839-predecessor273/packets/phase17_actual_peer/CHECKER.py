from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_low17_fourth_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
ref=R/'semantic_pending/root_low_fifth_peer/packet/reference/P196/W20ScalarT240'
specs=[
 ('Terminal17LowFourthActual',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal17LowFourthActual.lean',None,'e0f5ee5419f289cff21ae63db2f1e22a4f583706'),
 ('Terminal17LowFourthAlgebra',R/'semantic_pending/phase17_low_fourth_codegen_repair/source/P196/W20ScalarT240/Terminal17LowFourthAlgebra.lean',['row18','row19','row20','row21','Profile','FourthCover','certificate','profile_cover'],'9e86fb03c3976a4150349fad67a384d2f5ed3dc7'),
 ('Spec',ref/'Spec.lean.txt',['capsB','edgeB','scalarCarry'],'de7351243e4138128234e625253cd72c0a45e6e8'),
 ('ColumnNormalization',ref/'ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports'],'cfdebe634cd209b4b2d14224c280c69b395cac4c'),
 ('ActualPrefixForward',ref/'ActualPrefixForward.lean.txt',['caps_forward_prefix'],'833866648ac7576893da7d2960736e2f97e4bd41'),
 ('Terminal17BackwardActual',R/'semantic_pending/phase17_backward/source/P196/W20ScalarT240/Terminal17BackwardActual.lean',['CommonFuture','caps_phase19_common_future'],'da77014b30b87c702432050c8c9df226e897f928'),
 ('Terminal21RigidFutureActual',R/'root_pending/checkpoint268/source/P196/W20ScalarT240/Terminal21RigidFutureActual.lean',['caps_phase21_to24_rigid'],'d4da62f3fa7fc4cbcc7b10fcc24fafdc40a6daba'),
 ('Terminal21TripleFutureActual',R/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal21TripleFutureActual.lean',['ActualTripleProfile','caps_phase21_triple_profile'],'11e3c7f134ef8b045121ea6009caec57131fdf3c'),
 ('Terminal21TripleFutureAlgebra',R/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal21TripleFutureAlgebra.lean',['Entry','RowsProfile'],'c57f5767a76cd06e4c8b9b7337bf634e102bea85'),
 ('Terminal13LowFourthActual',R/'root_pending/checkpoint271/source/P196/W20ScalarT240/Terminal13LowFourthActual.lean',['caps_phase15_low11_future'],'8772da670dbcb01f2f906c12092eb22a4b46525d')]
own=[];called=[];whole=[]
for n,p,names,sha in specs:
 s=p.read_text();m=pre+n;ck(n+' source identity',pin(s)['git_blob']==sha)
 rel=('source/' if names is None else 'reference/')+m.replace('.','/')+'.lean.txt'
 txt(rel,s);whole.append({'module':m,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if names is None else 'reference'})
 rs=parse(s,m,rel,names)[1]
 if names is None:own+=rs
 else:called+=rs
 ck(n+' complete selected declarations',names is None or set(names)=={r['name'] for r in rs})
 for r in rs:
  sp=r['span'];label=m+':'+r['name']
  ck(label+' char span',s[sp['char_start']:sp['char_end']]==r['full'])
  ck(label+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
  ck(label+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(label+' '+f,pin(r[f])==r[f+'_pin'])
actual=whole[0]['source_text'];ownmap={r['name']:r for r in own}
ck('unchanged between CP272 and CP273',actual==(R/'root_pending/checkpoint272/source/P196/W20ScalarT240/Terminal17LowFourthActual.lean').read_text())
ck('no holes or new axioms',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',actual,re.M))
ck('four exact imports',re.findall(r'^import (\S+)$',actual,re.M)==[pre+n for n in ['Terminal17LowFourthAlgebra','Terminal17BackwardActual','Terminal21RigidFutureActual','Terminal13LowFourthActual']])
for n,r in ownmap.items():
 if r['visibility']=='private':continue
 ck(n+' original caps/base/width',all(x in r['type'] for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 4≤width)']))
 ck(n+' no added selection premise','Selection' not in r['type'])
for phase,letter in [(17,'a'),(18,'b'),(19,'c'),(20,'d')]:
 ck(str(phase)+' physical suffix cut4',f'have {letter}cut : {letter}.val=highCarryAt (rows.getD (base+{phase}) []) (scalarCarry (base+{phase})) 4' in actual)
 ck(str(phase)+' actual forward edge',f'{phase} (by decide) 4 (by decide) hw' in actual)
ck('phase20 moves crop4 to3','20 (by decide) 4 (by decide) hw 3 (by decide)' in actual)
ck('phase21 cut3 physical suffix','have ecut : E.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3 := rfl' in actual)
ck('phase17 cut3 supplied explicitly','have gate17 : (W.val+a.val)/10=k.val := rec17.symm.trans hcarry' in actual)
ck('actual global common future only','Terminal17Backward.caps_phase19_common_future width rows hc base hb' in actual)
ck('cut19 one and cut20 zero correct projections','rec19.symm.trans common.1' in actual and 'rec20.symm.trans common.2.1' in actual)
ck('phase21 pair from accepted same caps','Terminal21RigidFuture.caps_phase21_to24_rigid width rows hc base hb' in actual)
ck('phase21 Entry from accepted same caps','(Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb).2.1' in actual)
ck('all seven certificate premises in order','certificate k W a b c d E gate17 triple19 gate19 triple20 gate20 pair21 entry21' in actual)
ck('all actual cuts retained by existential','⟨W,a,b,c,d,E,rfl,acut,bcut,ccut,dcut,ecut,q17,?_⟩' in actual)
ck('low11 wrapper accepted same-row supplier','Terminal13LowFourth.caps_phase15_low11_future width rows hc base hb hw k11 hentry' in actual)
ck('low11 k alternatives retain actual inlet','⟨0,low.2.2.1,low.2.2.2⟩' in actual and '⟨1,high.2.2.1,high.2.2.2⟩' in actual)
native=[]
for name,source_sha,count in [('low17_fourth_algebra_codegen_first','9e86fb03c3976a4150349fad67a384d2f5ed3dc7',2),('low17_fourth_actual_first','e0f5ee5419f289cff21ae63db2f1e22a4f583706',3)]:
 p=R/'root_pending/checkpoint273/native'/name;d=json.loads((p/'RECEIPT.json').read_text());stdout=(p/'STDOUT.txt').read_text()
 ck(name+' source matches',d['source_git_blob']==source_sha)
 ck(name+' genuine one original pass',d['status']=='PASS' and d['exit_code']==0 and d['original_invocations']==1)
 ck(name+' exact clean audits',d['axiom_prints']==count and len(re.findall(r'depends on axioms:',stdout))==count and 'sorryAx' not in stdout)
 ob=Path(d['object']);op=pin(ob.read_bytes());ck(name+' accepted raw identity',op['bytes']==d['object_bytes'] and op['sha256']==d['object_sha256'])
 records={}
 for fn in ['RECEIPT.json','STDOUT.txt','STDERR.txt']:records[fn]=txt('native/'+name+'/'+fn,(p/fn).read_text())
 native.append({'source':source_sha,'receipt':records['RECEIPT.json'],'stdout':records['STDOUT.txt'],'object':op,'elapsed_seconds':d['elapsed_seconds'],'audits':count,'owner':'Root','reviewer_native_calls':0})
prints=[{'module':pre+'Terminal17LowFourthActual','name':'W20ScalarT240.Terminal17LowFourth.'+n,'command':'#print axioms '+n} for n in re.findall(r'^#print axioms (\S+)$',actual,re.M)]
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_LOW17_ACTUAL_INDEPENDENT_DIRECT_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Independent Root actual-source/caller review. The referenced pure9e86 algebra is reviewer-authored and separately author-checked/native-accepted; no independent authorship credit is claimed for it.'})
review=save('REVIEW.json',{'status':'CLOSED_NO_SOURCE_SPECIFICATION_OR_CALLER_DEFECT','subject':whole[0]['pin'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['The original caps, rows, allowed base and width>=4 are unchanged in all three public endpoints.','Actual phase17..20 depth4 inlets are distinct a,b,c,d; actual phase21 depth3 is e. The physical moving edge20 crops4 to3.','The cut17 premise is the stated actual H17cut3=k. Accepted CommonFuture discharges both row19/20 prefixes and the matching cut19-one/cut20-zero. Accepted Rigid and TripleFuture discharge Q21 pair and Entry on the same rows.','All seven finite premises are internally attached; the final low11 wrapper introduces k only through the accepted low15 future of the same caps/base. No selection, periodic-word identity, or stronger width premise is added.','The profile intentionally leaves b/d free while retaining their actual suffix equalities. The complete13 correlated arms and rows are unchanged.'],'native':native,'ownership_qualification':'Root actual adapter reviewed independently. Pure9e86 is reviewer-authored; its accepted kernel certificate is reused without reproof or native replay.','limitations':'This is a phase17 necessary profile and the low11 conditional consequence, not a contradiction or full caps verdict. The broader P196/entry/early-to-Q76 task remains open.','reviewer_native_calls':0,'query_calls':0,'source_edits':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',{'files':files});h=save('HANDOFF.json',{'status':'INDEPENDENT_ROOT_ACTUAL_SOURCE_SPECIFICATION_CALLER_PEER_CLOSED','source':whole[0]['pin'],'review':review,'api':api,'comparison':comp,'index':idx,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_status':'Root accepted both exact originals; 2+3 clean audits verified, no reviewer native action','pure_author_ownership_separate':True,'query_calls':0})
print(json.dumps({'handoff':h,'index':idx,'api':api,'review':review,'checks':len(checks),'counts':counts}))
