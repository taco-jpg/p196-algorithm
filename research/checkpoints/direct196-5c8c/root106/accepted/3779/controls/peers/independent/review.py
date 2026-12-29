#!/usr/bin/env python3
"""Independent source/API review; no Lean invocation or provider object reads."""
from pathlib import Path
import hashlib,json,re
from collections import Counter
H=Path(__file__).resolve().parent
S=Path('/workspace/library-files/p196-root104-three-seven-seven-nine-source-5c8c105226cc')
R=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root101-six-fourteen-fifteen-native-v1/stage/sources')
M='P196.Direct196Overflow.BThreeSevenSevenNineReturn'
D='P196.Direct196Overflow.BSixFourteenFourteenReturn'
N='Direct196Overflow.BThreeSevenSevenNineReturn.'
C=[]
def pin(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def ck(name,ok,evidence=None):
    C.append(dict(name=name,passed=bool(ok),evidence=evidence))
def exact(path,want,name):
    b=Path(path).read_bytes();p=pin(b)
    for k in ['bytes','sha256','git_blob']:
        v=want.get(k,want.get('blob') if k=='git_blob' else None)
        ck(name+': '+k,p[k]==v,dict(expected=v,actual=p[k]))
    return b
def clean(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s.startswith('/-',i): depth+=1;out.extend('  ');i+=2
        elif depth and s.startswith('-/',i): depth-=1;out.extend('  ');i+=2
        elif depth: out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i);j=len(s) if j<0 else j;out.extend(' '*(j-i));i=j
        else: out.append(s[i]);i+=1
    assert depth==0
    return ''.join(out)
def imports(s):
    out=[]
    for line in clean(s).splitlines():
        m=re.match(r'^\s*(?:public\s+)?import\s+(.+?)\s*$',line)
        if m: out.extend(m.group(1).split())
    return out
def decl(s,kind,name,end):
    return (kind+' '+name+s.split(kind+' '+name,1)[1]).split(end,1)[0].strip()

plan_b=(S/'dependency_plan.json').read_bytes();P=json.loads(plan_b);T=P['target'];V=P['providers']
sb=exact(S/'BThreeSevenSevenNineReturn.lean',T['source'],'target source')
ab=exact(S/'BThreeSevenSevenNineReturn.full2.audit.lean',T['audit'],'target audit')
src=sb.decode();aud=ab.decode();code=clean(src)
ck('assigned source',pin(sb)['git_blob']=='b53bf3621170f83132664d9710dba9513757270a')
ck('assigned audit',pin(ab)['git_blob']=='278fc2fb8a1275c72ee14a1fe36e03844dd8db3d')
ck('source-only',P['status']=='SOURCE_ONLY_UNCOMPILED')
ck('source imports exact accepted parent',imports(src)==T['imports']==[D])
ck('audit imports exact target',imports(aud)==[M])
ck('full2 and one predicate',tuple(T[x] for x in ['full_theorem_assertions','definition_signatures','definition_body_assertions'])==(2,1,1))
ck('no source-plan native or replay',P['native_actions']==P['provider_replays']==0)
ck('no admissions or new axioms',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',code))
ck('no by_contra',not re.search(r'\bby_contra\b',code))
ck('no private-name donor access','mkPrivateName' not in code and '_private.' not in code)
names=['refine_three_seven_seven_nine','previous_three_seven_seven_nine']
ends=[N+n for n in names+['ThreeSevenSevenNineEarlierAt']]
ck('two public theorems',re.findall(r'^theorem\s+(\w+)',code,re.M)==names)
ck('one public predicate',re.findall(r'^def\s+(\w+)',code,re.M)==['ThreeSevenSevenNineEarlierAt'])
ck('one new scalar lemma',re.findall(r'^private theorem\s+(\w+)',code,re.M)==['selected_nine_scalar'])
for label,text in [('source',src),('audit',aud)]:
    ck(label+' exact three axiom prints',re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M)==ends)
    ck(label+' namespace','namespace Direct196Overflow.BThreeSevenSevenNineReturn\n' in text)
    for opt in ['autoImplicit false','Elab.async false','maxHeartbeats 1000000']:
        ck(label+' option '+opt,'set_option '+opt in text)
ck('plan theorem endpoints',T['theorem_endpoints']==ends[:2])
ck('plan predicate endpoint',T['definition_endpoints']==ends[2:])

old99_b=exact(P['original_inventory']['path'],P['original_inventory'],'original99 inventory');old99=json.loads(old99_b)
ck('original99 count',len(old99['providers'])==99)
ck('selected98 count',len(V)==P['provider_count']==98)
omitted=sorted(set(old99['providers'])-set(V))
ck('only unused1518 excluded',omitted==['P196.Direct196Overflow.BFifteenEightFamilyReturn'],omitted)
G={};reads=[];texts={}
for m,row in V.items():
    ck(m+': entire original99 row',row==old99['providers'].get(m))
    sp=R/(m.replace('.','/')+'.lean');b=exact(sp,row['source'],m+' actual source')
    text=b.decode();im=imports(text);G[m]=im;texts[m]=text
    ck(m+': actual imports',im==row['imports'],im)
    ck(m+': original object tuple literal',row['object']==old99['providers'][m]['object'])
    reads.append(dict(module=m,path=str(sp),**pin(b),imports=im))
G[M]=imports(src)
ck('exact99 actual graph',len(G)==P['graph_count']==99 and G==P['graph'])
seen=set()
def visit(m):
    if not m.startswith('P196.') or m in seen:return
    seen.add(m)
    for n in G[m]:visit(n)
visit(M);ck('minimal transitive closure',seen==set(G))
ext=sorted({n for deps in G.values() for n in deps if not n.startswith('P196.')})
ck('Std-only external root',ext==['Std'],ext)
top=P['topological_order'];pos={m:i for i,m in enumerate(top)}
ck('topological99 unique',len(top)==len(set(top))==99 and set(top)==set(G))
for m,deps in G.items():
    for d in deps:
        if d.startswith('P196.'):ck('edge '+d+' -> '+m,pos[d]<pos[m])
ck('target last',top[-1]==M)
ck('no pending Fourth or Boundary targets',all('FourteenFifteenFourth' not in m and 'BoundaryReturn' not in m for m in G))
origins=dict(Counter(r['origin'] for r in V.values()))
ck('original qualification classes',origins=={'ORIGINAL128':84,'HISTORICAL_CANONICAL_RECORD_REUSE_RESTORE_ONLY':10,'HISTORICAL_RESEARCH_THREE_GATES_RESTORE_ONLY':3,'EXISTING_ROOT95_SCOPED_ACCEPTANCE':1},origins)
for m,row in V.items():
    if row['origin']=='HISTORICAL_RESEARCH_THREE_GATES_RESTORE_ONLY':
        r=row['evidence']['original_plan_record']['record']
        ck(m+': historical PASSED',r['status']=='PASSED')
        ck(m+': strict original evidence',bool(r.get('strict_result')) and bool(r.get('strict_log')))
        ck(m+': original two later stages and1210wall',len(r['stages'])==2 and all(a['exit_code']==0 and a['status']=='passed' and a['limits']['wall_seconds']==1210 for a in r['stages']))

parent=texts[D];row=V[D]
ck('reference parent whole literal',(S/'reference_parent.lean').read_bytes()==parent.encode())
evidence={};evidence_text={};logs=[]
for kind in ['outcome','registry','completion']:
    b=exact(row['evidence'][kind]['path'],row['evidence'][kind],'parent actual '+kind)
    evidence[kind]=json.loads(b);evidence_text[kind]=b.decode()
o=evidence['outcome'];reg=evidence['registry'];comp=evidence['completion']
ck('parent original registry record',reg[D]==row['original_accepted_record'])
ck('parent actual scoped acceptance',o['status']==comp['status']=='SCOPED_RESEARCH_ACCEPTANCE')
for kind in ['source','audit','object']:ck('parent same '+kind,o[kind]==reg[D][kind]==row[kind])
ck('parent actual module/imports',o['module']==D and o['imports']==row['imports'])
ck('parent exact four actions',[a['name'] for a in o['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit'])
for a in o['actions']:
    ck('parent '+a['name']+' success',a['exit_code']==0 and a['status']=='passed' and not a['wall_timeout'])
    b=Path(a['log']).read_bytes();ck('parent '+a['name']+' actual log',hashlib.sha256(b).hexdigest()==a['log_sha256'])
    ck('parent '+a['name']+' original caps',a['wall_limit_seconds']==a['cpu_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1')
    logs.append(dict(name=a['name'],**pin(b),text=b.decode()))
ck('parent complete original scope',comp['targets']==[D] and comp['successful_proof_actions']==4 and comp['full_theorem_assertions']==2 and comp['definition_signatures']==comp['definition_body_assertions']==2)
ck('parent original axiom map',o['axioms']==reg[D]['axioms'] and all(set(a)<=set(P['allowed_axioms']) for a in o['axioms'].values()))
old97_b=exact(o['input_closure']['path'],o['input_closure'],'parent original97 inventory');old97=json.loads(old97_b)
ck('all97 parent rows literal',set(old97['providers'])==set(V)-{D} and all(V[m]==r for m,r in old97['providers'].items()))
ck('same runtime pins',P['runtime']==old99['runtime']==o['runtime'])
ck('source plan fixed caps',P['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1))

parent_def=decl(parent,'def','ThreeSevenSevenEarlierAt','\ntheorem previous_three_seven_seven')
old_rhs=parent_def.split(':=',1)[1].strip()
new_def=decl(src,'def','ThreeSevenSevenNineEarlierAt','\ntheorem refine_three_seven_seven_nine')
new_rhs=new_def.split(':=',1)[1].strip()
anchor='    Canonical (orbit 196 (t-1)) r R'
prefix,body_tail=old_rhs.split(anchor,1);body=anchor.strip()+body_tail
suffix=') ∧\n    columnSum r R 3=6+9*f ∧ l=f ∧ 7≤R ∧ 8≤n ∧\n    (R=7 → f=0 ∧ c=j) ∧ (R=8 → c=f)'
ck('complete parent inverse',new_rhs==prefix+'    ('+body+suffix)
ck('one same existential block',new_rhs.count('∃ (r : Nat → Nat) (R a j f l c : Nat)')==1)
ck('whole selected body occurs once',new_rhs.count(body)==1)
ck('all current parent fields retained',new_rhs.startswith(prefix))
ck('literal old RHS recovered',new_rhs.replace('    ('+body+suffix,'    '+body,1)==old_rhs)
author=json.loads((S/'public_types_and_inverse.json').read_text())
ck('independently extracted original RHS',author['original_rhs']==old_rhs)
ck('independently extracted selected body',author['original_selected_body']==body)
ck('independently extracted new RHS',author['new_rhs']==new_rhs)
ck('predicate complete signature','#check (ThreeSevenSevenNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)' in aud)
audit_rhs=aud.split('ThreeSevenSevenNineEarlierAt t n d = (\n',1)[1].split(') := rfl',1)[0].strip()
ck('audit complete predicate RHS literal',audit_rhs==new_rhs)
ck('no captured following doc comment','/--' not in audit_rhs)
headers={}
for name in names:
    head=('theorem '+name+src.split('theorem '+name,1)[1]).split(' := by',1)[0];headers[name]=head
    ck(name+': full author type literal',author['theorems'][name]==head)
    ck(name+': full audit type literal',head.replace('theorem '+name,'example',1)+' :=' in aud)
ck('refiner has exactly supplied history and fourth',headers[names[0]]==
   'theorem refine_three_seven_seven_nine\n    (t n : Nat) (d : Nat → Nat)\n'
   '    (history : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d)\n'
   '    (fourth : columnSum d n 3=9) :\n    ThreeSevenSevenNineEarlierAt t n d')
ck('caller preserves original width5 guard',headers[names[1]]==
   'theorem previous_three_seven_seven_nine\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n'
   '    (can : Canonical (orbit 196 t) d n)\n'
   '    (head : wordPrefix (columnSum d n) 4=[3,7,7,9]) :\n    ThreeSevenSevenNineEarlierAt t n d')
parent_header=('theorem previous_three_seven_seven'+parent.split('theorem previous_three_seven_seven',1)[1]).split(' := by',1)[0]
ck('supplier exact full public contract',parent_header==
   'theorem previous_three_seven_seven\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n'
   '    (can : Canonical (orbit 196 t) d n)\n'
   '    (head : wordPrefix (columnSum d n) 3=[3,7,7]) :\n    ThreeSevenSevenEarlierAt t n d')
ck('one public supplier invocation',src.count('BSixFourteenFourteenReturn.previous_three_seven_seven t n d room can head3')==1)
ck('no additional predecessor selection','previous_columns' not in code and 'Classical.choose' not in code)
checks={
 'whole old body saved':'have kept := body\n  rcases body with',
 'same witnesses returned':'exact ⟨can,head,room,clock,r,R,a,j,f,l,c,kept,',
 'same-row coefficient bound':'have bound := adR.2.2.1 3 (by omega)',
 'current fourth emission substitution':'rw [fourth] at emission\n    exact emission',
 'actual low/far scalar transitions':'jbit fbit cbit forward reverse out',
 'both older short widths':'show R=5 ∨ R=6 by omega',
 'R5 reflection indices1/3':'show R-1-1=3 by omega,q1,olderFourth',
 'R6 reflection indices2/3':'show R-1-2=3 by omega,q2,olderFourth',
 'original R6 correlation':'have fj := six R6',
 'R7 same middle parity':'adR.2.2.2.2 3 (by omega) (by omega)',
 'R7 far carry overlap':'show R-4=3 by omega,low3',
 'R8 low/far carry overlap':'show R-4=4 by omega,low4',
 'R8 c=l=f equality chain':'exact reflectedCarry.symm.trans lowEq',
 'accepted prefix utility':'rw [prefix_three,h0,h1,h2]'}
for name,fragment in checks.items():ck(name,fragment in src)
ck('all four actual prefix coefficients projected',all(f'congrArg (fun xs : List Nat => xs.getD {i} 0) head' in src for i in range(4)))

f=texts['P196.Foundations.LychrelDigitSums']
ad='def Admissible (L : Nat)'+f.split('def Admissible (L : Nat)',1)[1].split('\n\n',1)[0]
ck('Admissible exact projections',ad==
   'def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n'
   '  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n'
   '  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n'
   '  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)')
scalar_carry='def carry (a x : Nat) : Nat := (a + x) / 10'
ck('scalar carry exact accepted definition',scalar_carry in texts['P196.Agent104P620Witness.PrefixInverse'])
wp='def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k'
ck('wordPrefix exact accepted definition',wp in texts['P196.Agent104P620Witness.ActualPrefix'])
ck('segment reducible heads','| n + 1 => q start :: segment q (start + 1) n' in texts['P196.Agent104P620Witness.ActualPrefix'])
p3='theorem prefix_three (q : Nat → Nat) :\n    wordPrefix q 3 = [q 0,q 1,q 2] := by\n  rw [wordPrefix_eq_range_map]\n  rfl'
ck('prefix_three exact public contract',p3 in texts['P196.Actual196FourteenSourceNineReturnSlice01'])
used=dict(Admissible=ad,scalar_carry=scalar_carry,wordPrefix=wp,prefix_three=p3,
          ThreeSevenSevenEarlierAt=parent_def,previous_three_seven_seven=parent_header)
assessments=json.loads((H/'assessments.json').read_text())
for a in assessments:ck('assessment '+a['id'],a['result']=='PASS' and bool(a['assessment']))
fail=[c for c in C if not c['passed']]
report=dict(schema='p196.root104.3779.independent-source-api-review.v1',
 status='PASS_SOURCE_ONLY_NO_NATIVE' if not fail else 'SOURCE_REVIEW_FINDING',
 subject=dict(module=M,source=pin(sb),audit=pin(ab),plan=pin(plan_b)),
 reviewer_role='Env is an independent reviewer of the Root-authored candidate. Earlier accepted-provider control preparation is disclosed. No candidate edit or author self-review.',
 passed_checks=len(C)-len(fail),failed_checks=len(fail),checks=C,unresolved_findings=fail,
 semantic_assessment_count=len(assessments),semantic_assessments=assessments,
 public_theorem_assertions=2,predicate_signatures=1,predicate_body_assertions=1,axiom_endpoint_count=3,
 graph=dict(provider_count=98,graph_count=99,p196_edges=sum(sum(d.startswith('P196.') for d in ds) for ds in G.values()),
   imports=G,topological_order=top,actual_source_reads=reads,external_roots=ext,origins=origins,
   original_inventory=P['original_inventory'],omitted=omitted),
 complete_public_headers=headers,complete_predicate_rhs=new_rhs,complete_original_parent_rhs=old_rhs,
 complete_original_selected_body=body,used_api_contracts=used,parent_original_evidence=evidence,
 parent_log_identities=[{k:v for k,v in a.items() if k!='text'} for a in logs],
 complete_candidate_source=src,complete_candidate_audit=aud,
 native_actions=0,provider_replays=0,provider_rebuilds=0,object_bytes_read=0,scalar_queries=0,candidate_edits=0,
 qualification='Source/type/API and metadata review only. No new Lean acceptance. Original historical three-gate/1210-second qualifications remain exact; no full3779 exclusion is asserted.')
(H/'review.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
(H/'used_api_contracts.json').write_text(json.dumps(used,indent=2,ensure_ascii=False)+'\n')
inputs=dict(schema='p196.root104.3779.complete-review-input-custody.v1',subject_root=str(S),
 source=src,audit=aud,dependency_plan=plan_b.decode(),
 public_types_and_inverse=(S/'public_types_and_inverse.json').read_text(),
 build_source=(S/'build_source.py').read_text(),reference_parent=parent,
 original99_inventory=old99_b.decode(),original97_inventory=old97_b.decode(),
 parent_actual_evidence=evidence_text,parent_actual_logs=logs,
 qualification='Complete text inputs; no provider object copy or native action. Provider source identities/imports are separately recorded from their actual full local reads.')
(H/'review_input.json').write_text(json.dumps(inputs,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=report['status'],passed=report['passed_checks'],failed=len(fail),assessments=len(assessments),
 p196_edges=report['graph']['p196_edges'],report=pin((H/'review.json').read_bytes()),failures=fail)))
raise SystemExit(1 if fail else 0)
