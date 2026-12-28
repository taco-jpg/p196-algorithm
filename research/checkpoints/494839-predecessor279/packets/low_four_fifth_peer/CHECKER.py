from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/frontier_low_four_fifth_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
Q=R/'frontier_pending/phase17_low_four_fifth/packet';text=(Q/'API.json').read_text();api=json.loads(text);ck('exact author API',pin(text)['git_blob']=='3cdcf4f80d147a7f7807c100b978db55a073e54f');ap=save('AUTHOR_API.json',text);save('AUTHOR_HANDOFF.json',(Q/'HANDOFF.json').read_text());sources={}
for w in api['whole_sources']:
 s=w['source_text'];sources[w['module']]=s;ck(w['module']+' whole identity',pin(s)==w['pin']);save('sources/'+w['module'].split('.')[-1]+'.lean.txt',s)
for r in api['own']+api['called']:
 s=sources[r['module']];sp=r['span'];n=r['module']+':'+r['name'];ck(n+' source',pin(s)==r['source']);ck(n+' spans',s[sp['char_start']:sp['char_end']]==r['full'] and s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
algebra=sources['P196.W20ScalarT240.Terminal17LowFourFifthAlgebra'];actual=sources['P196.W20ScalarT240.Terminal17LowFourFifthActual'];ck('frozen Algebra',pin(algebra)['git_blob']=='316cce56ab04a557ccc2201951eb3094a8904122');ck('frozen Actual',pin(actual)['git_blob']=='430c7367e940bc06846d69b30de3a951c3510e99')
for p in ['Terminal17LowFourFifthAlgebra','Terminal17LowFourFifthActual']:
 path=R/'frontier_pending/phase17_low_four_fifth/source/P196/W20ScalarT240'/f'{p}.lean';ck(p+' local equals API',path.read_text()==sources['P196.W20ScalarT240.'+p])
ck('moving16 depth6 to5','16 (by decide) 6 (by decide) hw 5 (by decide)' in actual)
ck('generic17 forward depths',all(f'{t} (by decide) 5 (by decide) hw {4 if t==20 else 5} (by decide)' in actual for t in range(17,21)))
ck('literal dual B prefix','[17,2,14,1,12,9]' in actual)
ck('moving C cut5','(scalarCarry (base+17)) 5=0' in actual)
ck('same moving B highcut6','(scalarCarry (base+16)) 6=0' in actual)
ck('same moving previous index5','highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5=9' in actual)
ck('dual positive index bounded by actual width','6 (by decide) hw low16 high16' in actual)
ck('same row edges15/16','(rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])' in actual)
ck('literal index4 recurrence','(scalarCarry (base+17)) 5)/10 at recurrence' in actual)
for r in api['own']:
 if r['name'].startswith('caps_low11_'):
  ck(r['name']+' original caller',all(x in r['type'] for x in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','[1,7,5*k11.val]','(base+17) []).getD 3 0=4']))
  ck(r['name']+' width derived internally','(hw :' not in r['type'])
counts={'own':len(api['own']),'called':len(api['called']),'whole_sources':len(api['whole_sources']),'prints':len(api['prints'])}
review=save('REVIEW.json',{'status':'INDEPENDENT_SOURCE_MATH_CALLER_REVIEW_CLOSED_NATIVE_UNCLAIMED','sources':[pin(algebra),pin(actual)],'api':ap,'findings':['No concrete source/specification defect found. The new scalar identities retain all separate17..20 suffixes and moving16 crop6->5; no saved query is a premise.','The accepted sixteen-arm phase13 Profile is projected at actual Q17 fourth4, giving actual Q16 first5=[17,2,14,1,3] or[...,12], Q17[10,7,6,4], and actual H17cut4zero. The original caller derives width6 internally.','The generic fifth2/high-inlet trace reaches Q21[9,5,13,10+c], c binary. The actual adjacent carry recurrence forces H21cut3one, contradicting the accepted generic thirteen-high theorem; hence the same actual H17cut5 is zero.','The moving16 fifth2 selection forces Q16sixth9 and H16cut6zero. The actual full six-prefix gives low16cut6one, and the actual previous high digit at index5 is9. The accepted moving dual uses A15/B16/C17 at i6 with C index5; both genuine edges and the same B scalar endpoint are retained.','The final range combines moving lower2, the new actual two exclusion and the original actual H17cut4zero recurrence. All public original-caller endpoints preserve only their displayed original assumptions; no extra Selection, late gate or periodic-row identification appears.'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_qualification':'Both new source identities are source-reviewed only in this snapshot. Root retains sole first-native ownership; no new approval gate is introduced.','source_changes':0,'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_SOURCE_MATH_CALLER_REVIEW_CLOSED_NATIVE_UNCLAIMED','review':review,'api':ap,'index':index,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'source_changes':0,'native_calls':0,'diagnostic_calls':0});print(json.dumps({'handoff':handoff,'index':index,'api':ap,'review':review,'checks':len(checks),'counts':counts,'files':len(files)+2}))
