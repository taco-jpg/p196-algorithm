from pathlib import Path
import json, re, sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/frontier_low_eight_nine_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
A=R/'frontier_pending/phase13_low_eight_nine/packet'
at=(A/'SOURCE_API.json').read_text();api=json.loads(at)
s=(R/'frontier_pending/phase13_low_eight_nine/source/P196/W20ScalarT240/Terminal13LowEightNineExcluded.lean').read_text()
ck('source exact',pin(s)['git_blob']=='49dba727365d1a478e699b2a409f7a47e5a14a79')
ck('author API exact',pin(at)['git_blob']=='aab6be7e61620ff52963c82081d4b9c6efac326f')
whole={w['module']:w for w in api['whole_sources']}
for w in whole.values():
 ck(w['module']+':whole source pin',pin(w['source_text'])==w['pin'])
for r in api['own']+api['called']:
 t=whole[r['module']]['source_text'];n=r['module']+'.'+r['name']
 ck(n+':source identity',r['source']==pin(t))
 ck(n+':full declaration',t[r['span']['char_start']:r['span']['char_end']]==r['full'])
 ck(n+':full pin',pin(r['full'])==r['full_pin'])
 ck(n+':header/body',r['type']+r['separator']+r['body']==r['full'])
ck('one direct accepted import',re.findall(r'^import (.+)$',s,re.M)==['P196.W20ScalarT240.Terminal13LowFourthThreeExcluded'])
ck('called exact6b73',whole['P196.W20ScalarT240.Terminal13LowFourthThreeExcluded']['pin']['git_blob']=='6b73aad7546032b056df17c06ba7d6441c9f079f')
ck('no fc50 dependency','Terminal13LowTwoSixSixth' not in s)
ck('original caller derives width6','Terminal11LowWidthBoundary.caps_low11_width_six\n    width rows hc base hb k11 hentry' in s)
ck('cut13 source is actual fifth8 cover','simpa only [hfifth] using seven' in s)
ck('cut15 source is same caller four-eight supplier','width rows hc base hb k11 hentry (Or.inr hfifth)).1' in s)
ck('independent actual13 and14 suffixes',all(t in s for t in ['13 (by decide) 6 (by decide) hw 6','14 (by decide) 6 (by decide) hw 6','have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa']))
ck('actual cut13 recurrence at index5','have gate13 : (9+a.val)/10=1 := rec13.symm.trans cut13' in s)
ck('fixed row15 trace', '[8,11,6,10,15,7+b.val]' in s and 'e14.trans (eight_nine_trace a b gate13)' in s)
ck('actual cut15 recurrence and independent true suffix bound',all(t in s for t in ['rec15.symm.trans cut15','(ports15.2.2.2.2.1 6)','(Nat.le_of_lt_succ b.isLt)']))
ck('closed two-bit certificate only',s.count('decide +kernel')==1)
ck('two audits',len(re.findall(r'^#print axioms .+$',s,re.M))==2)
ck('no proof bypass',not re.search(r'\bsorry\b|\badmit\b|^axiom\b|native_decide',s,re.M))
ap=save('SOURCE_API.json',at);save('SOURCE.lean',s)
review=save('REVIEW.json',{'status':'INDEPENDENT_BOUNDED_SOURCE_REVIEW_CLOSED_NO_AMENDMENT','subject':pin(s),'api':ap,'author_handoff':'55366b2f68a8d646263a5c678a66ded3c168bbde','findings':[
 'The public exclusion keeps original caps/rows/base/low11 plus actual Q13 fifth8 and sixth9 only. Width6 is derived internally; no low13 or Q17 fourth assumption is added.',
 'Accepted SevenCover at the SAME actual Q13 supplies H13cut5=1. Accepted four/eight-return at the same caller supplies H15cut5=1. The two facts are not transferred between bases or unrelated witnesses.',
 'The retained actual Q13 prefix is extended using its true sixth coefficient and length. Independent actual cut6 witnesses a at13 and b at14 feed the two forward steps with crops6/6.',
 'The source-cut recurrence at actual13 index5 yields (9+a)/10=1. The small two-bit certificate therefore supplies Q15[8,11,6,10,15,7+b]. The actual15 sixth coefficient is extracted at index5 from that exact prefix.',
 'The actual15 recurrence links H15cut5=1 to its own H15cut6. Both b and this distinct high suffix are bounded by1, so the quotient of7+b+H15cut6 is zero, giving the contradiction. Width equality6 is included.',
 'The source imports only accepted6b73; it has no dependency on the new fc50 context-repair chain. All8 own declarations,18 called interfaces,11 whole source identities and2 audits are bound exactly.',
 'No source/specification defect was identified. Root retains first-native ownership; this source-only peer adds no approval gate or accepted-native claim.'
 ],'checks':{'passed':len(checks),'failed':0},'native_status':'No outcome asserted in this review snapshot','reviewer_native_calls':0,'reviewer_query_calls':0,'source_edits':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'files':files})
handoff=save('HANDOFF.json',{'status':'INDEPENDENT_BOUNDED_SOURCE_PEER_CLOSED','subject':pin(s),'review':review,'api':ap,'index':index,'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'native_owner':'Root','reviewer_native_calls':0,'reviewer_query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'checks':len(checks),'files':len(files)+2}))
