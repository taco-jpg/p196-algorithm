from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');A=R/'frontier_pending/phase13_low_two_six_sixth/packet';D=R/'semantic_pending/frontier_low_six_nine_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
at=(D/'CURRENT_AUTHOR_API.json').read_text();api=json.loads(at);ck('exact author API',pin(at)['git_blob']=='b74afed06862e934fcc4ff616dd7e2c5d0918ed0')
texts={};sources={}
for w in api['whole_sources']:
 s=w['source_text'];ck(w['module']+' whole bytes',pin(s)==w['pin']);texts[w['path']]=s;sources[w['module']]=w;save(w['path'],s)
for kind in ['own','called','instances']:
 for r in api[kind]:
  s=texts[r['source_file']];sp=r['span'];n=kind+':'+r.get('qualified_name',r['name']);ck(n+' source pin',pin(s)==r['source']);ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' full pin',pin(r['full'])==r['full_pin'])
  if kind!='instances':
   ck(n+' partition',r['type']+r['separator']+r['body']==r['full']);ck(n+' type pin',pin(r['type'])==r['type_pin']);ck(n+' body pin',pin(r['body'])==r['body_pin'])
for p in api['prints']:ck('audit '+p['selector'],p['line'] in texts[p['source_file']])
norm=next(r for r in api['called'] if r['name']=='norm');ck('equation-style norm type exact',norm['type'].strip()=='def norm : List Nat → Nat → List Nat × Nat')
pre='P196.W20ScalarT240.';pure=sources[pre+'Terminal13LowTwoSixSixthAlgebra'];actual=sources[pre+'Terminal13LowTwoSixSixthActual'];a=pure['source_text'];s=actual['source_text']
ck('current pure pin',pure['pin']['git_blob']=='987f2da8259faa9b7a84c335399c26b583ca9abe');ck('current actual pin',actual['pin']['git_blob']=='042c37f2143574ebf53723564b773d06ef1c93a2')
for w in [pure,actual]:
 sub='current' if w is pure else 'projection_repair'
 q=R/'frontier_pending/phase13_low_two_six_sixth'/sub/'source/P196/W20ScalarT240'/((w['module'].split('.')[-1])+'.lean');ck(w['module']+' canonical current',q.read_text()==w['source_text'])
ck('current exact low-fourth supplier',sources[pre+'Terminal13LowFourthThreeExcluded']['pin']['git_blob']=='6b73aad7546032b056df17c06ba7d6441c9f079f')
ck('accepted dead-end supplier',sources[pre+'MovingColumnDeadEnds']['pin']['git_blob']=='1916a7f10d400c18816cf4be71c6e6ab73ffc8b4')
ck('three literal quotient gates',all(t in a for t in ['(x.val+a.val)/10=j.val','((row15 j x a b).getD 5 0+c.val)/10=0','((row17 j x a b c d).getD 4 0+e.val)/10=0']))
ck('dead-end only accepted scalar application','MovingColumnDeadEnds.column_no_high_dead_end s r x y z column' in a and 'let s : State := ⟨0,1,1,1,0,1,0⟩' in a)
ck('current explicit dead-end constructors','have boundedS : Bounded s :=' in a and '⟨rfl,rfl,rfl,rfl,rfl,rfl⟩' in a)
ck('four distinct actual inlets',all(t in s for t in ['(scalarCarry (base+13)) 6','(scalarCarry (base+14)) 6','(scalarCarry (base+15)) 6','(scalarCarry (base+16)) 6','(scalarCarry (base+17)) 5']))
ck('normalized sixth recurrence hypotheses',all(t in s for t in ['at rec13','at rec15','at rec17','have acut :','have ccut :','have ecut :']))
ck('endpoint and interior widths separate','by_cases hw6 : width=6' in s and 'have hw7 : 7≤width := by omega' in s)
ck('same row13 exits used','rw [hw6] at loExit hiExit' in s and 'have low13 : lowCarryAt (rows.getD (base+13) [])' in s)
ck('all three next suffix cuts actual',all(t in s for t in ['have Acut :','have Bcut :','have Ccut :','ga ab gb bc gc']))
ck('actual four premise discharged','retained_six_fourth' in s and 'Terminal13LowFourthThree.caps_low11_phase17_fourth_three_excluded' in s)
false=next(r for r in api['own'] if r['name']=='caps_low11_low13_six_nine_excluded')
ck('false endpoint original caller',all(t in false['type'] for t in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','[1,7,5*k11.val]','getD 4 0=6','getD 5 0=9']))
ck('false endpoint has no added width/fourth premise','(hw' not in false['type'] and '(four' not in false['type'])
ck('no proof bypass',not any(re.search(p,a+'\n'+s) for p in [r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'native_decide']))
ivtext=(D/'CURRENT_AUTHOR_INVERSE.json').read_text();iv=json.loads(ivtext);ck('exact inverse pin',pin(ivtext)['git_blob']=='aba23b82164cc017ceab512f229baf297b4ce5a6')
old=iv['old_source_text'];new=iv['current_source_text'];ck('inverse old source',pin(old)['git_blob']=='b009824afc12b7a976461a6d69e882ed89e72f3f');ck('inverse current source',new==s)
back=new
for ed in iv['edits']:
 ck(ed['name']+' exact replacement',back.count(ed['new_full'])==1);back=back.replace(ed['new_full'],ed['old_full'],1)
 ck(ed['name']+' unchanged type',ed['old_full'].startswith(ed['type']) and ed['new_full'].startswith(ed['type']))
ck('whole inverse exact',back==old)
oldapi=json.loads((A/'COMPLETE_API.json').read_text());oldrecords={(r['module'],r['name']):r for r in oldapi['own']};changed=[]
for r in api['own']:
 o=oldrecords[(r['module'],r['name'])];ck(r['name']+' preserved header',r['type']==o['type'])
 if r['full']!=o['full']:changed.append(r['name'])
ck('only two private proof bodies changed',set(changed)=={'retained_two_six','retained_six_fourth'})
for pattern in [r'^import .+$',r'^set_option .+$',r'^#print axioms .+$']:
 ck('preserved control '+pattern,re.findall(pattern,old,re.M)==re.findall(pattern,new,re.M))
inherited=next(r for r in api['called'] if r['qualified_name']=='W20ScalarT240.Terminal13LowFifth.Profile');ck('metadata boundary ends before anonymous instances','private instance' not in inherited['full'])
for key,record in api['native_adoption'].items():
 if isinstance(record,dict) and 'text' in record:
  data=record['text'];pp=pin(data);ck(key+' exact retained evidence',all(pp[k]==record[k] for k in ['git_blob','bytes','sha256']));save('native/'+key+'/'+record['name'],data)
save('CURRENT_AUTHOR_INVERSE.json',ivtext);save('historical/Actual_b009.lean.txt',old);save('historical/AUTHOR_API.json',(A/'COMPLETE_API.json').read_text())
api_pin=save('COMPLETE_API.json',at);counts={'own':len(api['own']),'instances':len(api['instances']),'called':len(api['called']),'whole_sources':len(api['whole_sources']),'prints':len(api['prints'])}
review=save('REVIEW.json',{'status':'INDEPENDENT_SOURCE_MATHEMATICS_REVIEW_CLOSED_NO_AMENDMENT','subjects':[pure['pin'],actual['pin']],'historical_author_handoff':'b03939588e91872be72f3d4e9cf41bf1ab9e442b','historical_author_index':'0ed4fbca2604655ecb78d58d30f7a8b672e6f6a5','current_inverse':pin(ivtext),'author_api':api_pin,'findings':['The selected low13 fifth2/6 family is extracted from the accepted sixteen-arm Profile with the actual phase17 fourth=4. It fixes H13cut5=j, H15cut5=0 and H17cut4=0, with phases13..16 cut6 and phase17 cut5 retained independently.','The actual inverse uses source crop6 through nonadvancing13/14/15, then moving16 crop6 to output5. Quotient gates are actual highCarryAt recurrences at13/15 index5 and17 index4; every rewrite has an explicit normalized carry type.','For actual fifth13=6/sixth13=9, the five-bit certificate fixes H13/H14/H15cut6=1 and literal rows13[8,6,6,8,6,9],14[17,12,12,16,13,9],15[8,11,6,10,11,4]. At width6, low13cut6=0 and high13cut6=1 contradict the SAME source edge scalar exit.','At width>=7 the proof extends the SAME rows13/14, captures actual cut7 bits, and derives y=x%10+(x+a)%10, z=(y+1)%10 with all three quotient carries one. These equations instantiate the already accepted immediate Column high dead end at state(0,1,1,1,0,1,0). It does not claim a moving alignment for nonadvancing14 or use a whole-Run prefix.','The public exclusion derives width6 internally and removes its helper fourth premise using the existing phase17 fourth3 exclusion. The refined sixth cover deletes only the now-excluded(9,1) arm; no hidden future-row gate is added.','The measured Actualb009 stack-overflow original is retained without declaration attribution. Successor042c changes only two private selection proofs to direct field projections; all28 own declaration types, imports, options and prints remain exact. The inherited Profile metadata now ends before its following private instances; supplier bytes and mathematical body are unchanged.'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_qualification':'Pure987f is accepted from its first original, with three standard and two empty-axiom prints. Actualb009 is rejected; Actual042c is pending its separately owned Root original in this peer snapshot. No compilation or finite evaluation was performed by the reviewer.','reviewer_native_calls':0,'reviewer_query_calls':0,'source_edits':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_SOURCE_PEER_CLOSED_NO_AMENDMENT','subjects':[pure['pin'],actual['pin']],'api':api_pin,'review':review,'index':index,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','reviewer_native_calls':0,'reviewer_query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'api':api_pin,'checks':len(checks),'counts':counts,'files':len(files)+2}))
