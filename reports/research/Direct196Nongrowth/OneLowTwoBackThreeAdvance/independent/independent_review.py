#!/usr/bin/env python3
"""Independent data-only source/API review. Does not invoke Lean or a kernel checker."""
import argparse, hashlib, json, re
from pathlib import Path

PACKET_PIN={"bytes":802363,"sha256":"2565492a9c97724081fe185eb267ac25ee4b8798bbb460f57bdbb69a534f6e09","git_blob":"ab6a15244875f78cff770735dc30e305a4bcf085"}
MODULE="P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance"
PUBLIC=[
 ("actual_low_zero_zero_one_back_zero_one_zero",15),
 ("physical_three_advance",24),
 ("selected_eight_three_advance",32),
]
def pin(s):
    b=s.encode("utf-8") if isinstance(s,str) else s
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def canon(s): return re.sub(r"\s+","",s)
def balanced_end(s,pos):
    pairs={"(":")","[":"]","{":"}"}
    stack=[pairs[s[pos]]]
    k=pos+1
    while k<len(s):
        c=s[k]
        if c in pairs: stack.append(pairs[c])
        elif c in ")]}":
            if not stack or c!=stack[-1]: raise ValueError("unbalanced term")
            stack.pop()
            if not stack:return k+1
        k+=1
    raise ValueError("unterminated term")
def decls(s):
    starts=list(re.finditer(r"^(?:(private) )?(theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b",s,re.M))
    result={}
    for z,m in enumerate(starts):
        end=starts[z+1].start() if z+1<len(starts) else len(s)
        text=s[m.start():end]
        text=re.split(r"^end ",text,flags=re.M)[0].rstrip()+"\n"
        rest=s[m.end():end]
        depth=0; split=None
        for k in range(len(rest)-1):
            if rest[k] in "([{":depth+=1
            elif rest[k] in ")]}":depth-=1
            if depth==0 and rest[k:k+2]==":=":
                if m[2]=="def" or re.match(r":=\s*by\b",rest[k:]):
                    split=k;break
        if split is None: raise ValueError("no declaration boundary "+m[3])
        header=rest[:split].strip()
        body=rest[split+2:].strip()
        body=re.split(r"^end ",body,flags=re.M)[0].rstrip()
        result[m[3]]={"private":bool(m[1]),"kind":m[2],"header":header,"body":body,"text":text}
    return result
def binders(header):
    names=[];pos=0
    while True:
        while pos<len(header) and header[pos].isspace():pos+=1
        if pos>=len(header) or header[pos] not in "({[":break
        end=balanced_end(header,pos)
        inside=header[pos+1:end-1]
        left=inside.split(":",1)[0].strip()
        names+=left.split()
        pos=end
    while pos<len(header) and header[pos].isspace():pos+=1
    if header[pos:pos+1]!=":":raise ValueError("missing result colon")
    return names,header[:pos+1],header[pos+1:]
def read_term(s,pos):
    while pos<len(s) and s[pos].isspace():pos+=1
    if s[pos]=="(":
        end=balanced_end(s,pos)
        return s[pos:end],end
    m=re.match(r"[A-Za-z_][A-Za-z_0-9.]*|[0-9]+",s[pos:])
    if not m:raise ValueError("unsupported application term "+s[pos:pos+40])
    return m[0],pos+len(m[0])
def expand(s,definitions):
    order=[]
    pattern=re.compile(r"\b(?:"+"|".join(sorted(definitions,key=len,reverse=True))+r")\b")
    while True:
        m=pattern.search(s)
        if not m:break
        name=m[0]; params,body=definitions[name]; args=[];pos=m.end()
        for _ in params:
            a,pos=read_term(s,pos);args.append(a)
        substitutions={k:"("+v+")" for k,v in zip(params,args)}
        replaced=re.sub(r"\b(?:[A-Za-z_][A-Za-z_0-9]*)\b",lambda t:substitutions.get(t[0],t[0]),body)
        s=s[:m.start()]+"("+replaced+")"+s[pos:]
        if name not in order:order.append(name)
        if len(order)>25:raise ValueError("recursive expansion")
    return s,order

ORIGINAL_PIN={"bytes":641612,"sha256":"85df6160b56f9c7c18096ffb2d12089d008764d854b9ecf26e70c7453e43d566","git_blob":"cc5d58fda4de6c2d7f133ad614beb89b69268948"}
PARENT_REVIEW_PIN={"bytes":37448,"sha256":"a27f7efaa7bf9194d09b9a0ad62542c6aae3aef0845513551628a92faccaec1f","git_blob":"97e0010954d7e9434bcb8bc23cf2a64403027826"}

def main():
    ap=argparse.ArgumentParser()
    for name in ('packet','original','parent-review','output'):ap.add_argument('--'+name,required=True)
    args=ap.parse_args();checks=[]
    def ck(name,value,evidence=None):
        checks.append({'name':name,'passed':bool(value),**({'evidence':evidence} if evidence is not None else {})})
        if not value:raise AssertionError(name)
    raw=Path(args.packet).read_bytes();oldraw=Path(args.original).read_bytes();parentraw=Path(args.parent_review).read_bytes()
    ck('Complete current V2 packet',pin(raw)==PACKET_PIN,pin(raw))
    ck('Complete original cc5d packet',pin(oldraw)==ORIGINAL_PIN,pin(oldraw))
    ck('Prior independent parent206+19 review',pin(parentraw)==PARENT_REVIEW_PIN,pin(parentraw))
    p=json.loads(raw);old=json.loads(oldraw);prior=json.loads(parentraw)
    ck('Complete current37-file corpus',p['file_count']==37==len(p['files']))
    files={k:v['content'] for k,v in p['files'].items()};oldfiles={k:v['content'] for k,v in old['files'].items()}
    for label,packet in [('current',p),('original',old)]:
        for name,entry in packet['files'].items():
            ck(label+' full file '+name,pin(entry['content'])=={k:entry[k] for k in ('bytes','sha256','git_blob')})
    source=files[p['source_path']];audit=files[p['audit_path']];oldsource=oldfiles[old['source_path']]
    ds=decls(source);do=decls(oldsource)
    parent=files['context/OneLowTwoBackEightDeparture.lean.txt'];boundary=files['context/OneLowTwoBackBoundary.lean.txt']
    ancestry=files['context/OneTenZeroElevenAdvance.lean.txt'];odd=files['context/OneLowTwoBackOddDeparture.lean.txt'];foundation=files['context/LychrelDigitSums.lean.txt']
    dp=decls(parent);db=decls(boundary);da=decls(ancestry);dd=decls(odd)
    ep=json.loads(files['ENDPOINTS.json']);repair=json.loads(files['REPAIR.json']);prov=json.loads(files['PROVENANCE.json'])
    ck('Current full source pin',pin(source)==p['source']==ep['source']==repair['repaired_source'])
    ck('Whole unchanged full3 audit',audit==oldfiles[old['audit_path']] and pin(audit)==p['audit']==old['audit']==ep['audit']==repair['unchanged_audit'])
    ck('Same module',p['module']==old['module']==ep['module']==MODULE)
    ck('Sole literal EightDeparture import',re.findall(r'^import (.+)$',source,re.M)==['P196.Direct196Nongrowth.OneLowTwoBackEightDeparture'])
    ck('Full3 public declarations and counts',[(n,len(binders(v['header'])[0])) for n,v in ds.items() if v['kind']=='theorem' and not v['private']]==PUBLIC)
    ck('No unproved or unsafe primitive',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b',source))
    for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ck('Exact option '+option,source.count(option)==1)
    ck('Every original declaration retained',list(ds)==list(do))
    for name,d in ds.items():
        ck('Unchanged complete header '+name,d['header']==do[name]['header'])
        if name!='selected_eight_three_advance':ck('Unchanged complete body '+name,d['body']==do[name]['body'])
    pairs=[
      ('        have hULNext : carry u (j+1)=0 := by simpa only [hSix] using hOutU','        have hULNext : carry u (j+1)=0 := by\n          have hAtU : carry u (j+1)=u j/10 := hOutU\n          simpa only [hSix] using hAtU'),
      ('        have hTLNext : carry T (j+1)=1 := by simpa only [hT12] using hOutT','        have hTLNext : carry T (j+1)=1 := by\n          have hAtT : carry T (j+1)=T j/10 := hOutT\n          simpa only [hT12] using hAtT'),
      ('        have hRLNext : carry R (j+1)=0 := by simpa only [hR4] using hOutR','        have hRLNext : carry R (j+1)=0 := by\n          have hAtR : carry R (j+1)=(R j+1)/10 := hOutR\n          simpa only [hR4] using hAtR'),
      ('        have hEThree : e j=3+9*carry e (E-j) := by simpa only [hSix] using hEJ','        have hEThree : e j=3+9*carry e (E-j) := by\n          have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ\n          simpa only [hSix] using hAtE')]
    ck('Exactly four independently specified recipes',repair['exact_replacements']==[{'before':a,'after':b} for a,b in pairs])
    forward=oldsource;backward=source
    for i,(before,after) in enumerate(pairs,1):
        ck('Unique forward/inverse source span '+str(i),forward.count(before)==1 and backward.count(after)==1)
        forward=forward.replace(before,after,1);backward=backward.replace(after,before,1)
    ck('Full source forward and inverse exact',forward==source and backward==oldsource==files['history/ORIGINAL_SOURCE.lean.txt'])
    ck('Only255 added source bytes',len(source.encode())-len(oldsource.encode())==255)
    for name,history in [('PublicSelected.lean.inc','history/ORIGINAL_PUBLIC_SELECTED.lean.inc'),('SelectedProof.lean.inc','history/ORIGINAL_SELECTED_PROOF.lean.inc')]:
        current=files[name];previous=oldfiles[name]
        ck('Original fragment retained '+name,previous==files[history])
        for before,after in pairs:
            ck('Unique fragment inverse '+name+' '+before.split(':',1)[0].strip(),current.count(after)==1)
            current=current.replace(after,before,1)
        ck('Full constructor fragment inverse '+name,current==previous)
    for name in sorted(n for n in files if n.startswith('context/')):ck('Unchanged whole context '+name,files[name]==oldfiles[name])
    contexts={'parent':(parent,'fc67df55aa7810c044da0b6cf05e9e1cf552bc32'),'boundary':(boundary,'139d6701dc53c4101444fd641a96917c2d38aa4b'),'ancestry':(ancestry,'5b3fb39c6157860461d4780755f8e8a26abbd4a4'),'odd':(odd,'ebbb2314495a53296b8bade9416fe895653bec9b'),'foundation':(foundation,'8a865176625283648a8a20dd2411ed77670eb0a2')}
    for name,(body,git) in contexts.items():ck('Known exact supplier '+name,pin(body)['git_blob']==git,pin(body))
    ck('Prior parent review exact current parent source',prior['source']==pin(parent) and prior['verdict']=='PASS_SOURCE_REVIEW' and prior['check_count']==206 and prior['finding_count']==19)
    copied=json.loads(files['COPIED_HELPERS.json'])
    providers={'back_equation':db,'growth_identity':db,'matched_frame_balance':da,'incoming_a_base':da,'matched_e_step':da,'departure_strict':dp,'room_from_zero_low_one_back':dd}
    ck('Exactly seven copied helpers',set(copied)==set(providers))
    for name,provider in providers.items():ck('Exact entire private supplier '+name,ds[name]['text']==provider[name]['text']==copied[name].rstrip()+'\n',pin(ds[name]['text']))
    adapter=json.loads(files['POINT_ADAPTER.json'])
    ck('Source-bound original point template',adapter['original'].rstrip()+'\n'==db['actual_boundary_rows']['text'])
    ck('Source-bound new point',adapter['current'].rstrip()+'\n'==ds[PUBLIC[0][0]]['text'])
    ck('Twelve recorded point changes',len(adapter['edits'])==12)
    point=adapter['original']
    for before,after in adapter['edits']:
        ck('Unique point forward '+before,point.count(before)==1);point=point.replace(before,after,1)
    ck('Whole point forward exact',point==adapter['current'])
    for before,after in reversed(adapter['edits']):
        ck('Unique point inverse '+after,point.count(after)==1);point=point.replace(after,before,1)
    ck('Whole point inverse exact',point==adapter['original'])
    definitions={}
    for dictionary in (db,dp,ds):
        for name,d in dictionary.items():
            if d['kind']=='def':definitions[name]=(binders(d['header'])[0],d['body'])
    needed=['ThreeSelectedProgress','EightSelectedProgress','EightAncestor','BoundaryRows','CurrentSelectedRows','EightDepartureProfile','DepartureRows','DepartureSelectedRows','ThreeAdvanceProfile','ThreeNextRows','ThreeStrictRows','ThreeExitRows']
    definitions={n:definitions[n] for n in needed};public_types=[];examples=[]
    for (name,count),endpoint in zip(PUBLIC,ep['endpoints']):
        head=ds[name]['header'];names,premises,result=binders(head);expanded,order=expand(head,definitions)
        ck(name+' full source type',canon(head)==canon(endpoint['source_type']))
        ck(name+' exact explicit arguments',names==endpoint['argument_names'] and len(names)==count==endpoint['argument_count'])
        ck(name+' independent full expansion',canon(expanded)==canon(endpoint['expanded_type']))
        ck(name+' no remaining local predicate',not any(re.search(r'\b'+re.escape(n)+r'\b',expanded) for n in needed))
        ck(name+' exact qualified endpoint',endpoint['name']==name and endpoint['fully_qualified_name']==MODULE+'.'+name)
        ck(name+' recursive expansion order',order==endpoint['unfolded_definitions'])
        example=endpoint['complete_audit_example'];examplehead=example.removeprefix('example').split(':= by',1)[0]
        ck(name+' complete example type',canon(examplehead)==canon(expanded))
        expected='simpa only ['+','.join(order)+'] using ('+MODULE+'.'+name+' '+' '.join(names)+')'
        ck(name+' exact complete application',canon(example.split(':= by',1)[1])==canon(expected))
        ck(name+' literal example in raw audit',audit.count(example)==1)
        examples.append(example);public_types.append({'name':MODULE+'.'+name,'arguments':names,'argument_count':count,'complete_source_type':head,'complete_expanded_type':expanded,'audit_example':example})
    header='import '+MODULE+'\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.OneLowTwoBackBoundary\nopen P196.Direct196Nongrowth.OneLowTwoBackEightDeparture\nopen '+MODULE+'\nset_option autoImplicit false\n'
    ck('Exact raw audit header',audit.startswith(header));remainder=audit[len(header):]
    for example in examples:remainder=remainder.replace(example,'',1)
    queries=['#print axioms '+MODULE+'.'+name for name,_ in PUBLIC]
    ck('Exactly three full axiom queries',re.findall(r'^#print axioms (.+)$',audit,re.M)==[MODULE+'.'+name for name,_ in PUBLIC])
    for query in queries:remainder=remainder.replace(query,'',1)
    ck('Entire audit accounted for',not remainder.strip() and len(re.findall(r'^example\b',audit,re.M))==3)
    ck('Examples then queries',audit.index(queries[0])>max(audit.index(e) for e in examples))
    parent_names,parent_premises,_=binders(dp['selected_eight_departure']['header'])
    names,premises,_=binders(ds['selected_eight_three_advance']['header'])
    ck('All32 parent premises literally unchanged',names==parent_names and premises==parent_premises)
    ck('Whole parent result retained first',ds['ThreeSelectedProgress']['body'].startswith('EightSelectedProgress e u E L start i selected ∧\n'))
    ck('Whole parent applied in original argument order',canon('selected_eight_departure '+' '.join(names)) in canon(ds['selected_eight_three_advance']['body']))
    ck('Parent returned before new implication','refine ⟨hParent,?_⟩\n  intro hpBefore' in source)
    ck('No new second coefficient or strict-E premise','hSecond' not in premises and 'u1=7' not in canon(premises) and 'selected<E' not in canon(premises) and 'hNextRoom' not in premises)
    ck('No existential reselection',not re.search(r'\bExists\b|∃',source))
    def foundation_header(name):
        matches=list(re.finditer(r'^(?:theorem|def) '+re.escape(name)+r'\b',foundation,re.M))
        if len(matches)!=1:raise ValueError('Ambiguous Foundation API '+name)
        rest=foundation[matches[0].end():];depth=0
        for i in range(len(rest)-1):
            if rest[i] in '([{':depth+=1
            elif rest[i] in ')]}':depth-=1
            if depth==0 and rest[i:i+2]==':=':return rest[:i].strip()
        raise ValueError('No Foundation declaration assignment')
    api_names=['Admissible','column_equation','carry_bounded','folded_carry_transition','folded_emission_no_overflow','next_column_overflow_interior','admissible_next']
    foundation_headers={n:foundation_header(n) for n in api_names}
    expected_api={
      'Admissible':'(∀ i, i < L → q i = q (L - 1 - i))',
      'column_equation':'output q i + 10 * carry q (i + 1) = q i + carry q i',
      'carry_bounded':'∀ i, i ≤ L → carry q i ≤ 1',
      'folded_carry_transition':'carry q (L - i) = (q i + carry q (L - 1 - i)) / 10',
      'folded_emission_no_overflow':'(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10',
      'next_column_overflow_interior':'q i + q (i - 1) + carry q i + carry q (L - i)',
      'admissible_next':'Admissible (nextWidth q L) (nextColumns q L)'}
    for name,fragment in expected_api.items():ck('Exact Foundation API '+name,canon(fragment) in canon(foundation if name=='Admissible' else foundation_headers[name]),foundation_headers[name])
    rows=[(4,9,9,9,1,1,0),(6,12,4,9,0,0,0),(7,14,9,9,0,1,0),(6,12,4,10,0,0,1),(6,12,5,11,0,1,0),(6,13,6,14,1,0,1)]
    def literal_rows(name):return [tuple(map(int,re.findall(r'\b(?:x|y|z|q|eta|theta|phi)=(\d+)',r))) for r in ds[name]['body'].split('∨')]
    ck('Exact six literal rows',literal_rows('ThreeNextRows')==rows)
    ck('All three strict rows retained',literal_rows('ThreeStrictRows')==[r[:3]+r[4:] for r in rows[:3]])
    ck('All three selected-equality rows retained',literal_rows('ThreeExitRows')==rows[3:])
    evaluated=[]
    # Evaluate only the declared tuples, not a search over assignments.
    for i,(x,y,z,q,eta,theta,phi) in enumerate(rows,1):
        equations={'U reflected0':(x+eta)//10==0,'T reflected1':(y+theta)//10==1,'R reflected0':(z+phi)//10==0,'U emission':y==x%10+(x+eta)%10,'T emission':z==y%10+(y+theta)%10,'R emission':q==(z+1)%10+(z+phi)%10,'actual bits':all(b in (0,1) for b in (eta,theta,phi)),'original Q cover':q in (9,10,11,14)}
        for label,value in equations.items():ck('Supplied row '+str(i)+' '+label,value)
        evaluated.append({'row':list(rows[i-1]),'next_lows':[x//10,y//10,(z+1)//10],'ancestor_base':x-3,'ancestor_values':[x-3,x+6]})
    ck('Strict U4 outgoing001/back110',evaluated[0]['next_lows']==[0,0,1] and rows[0][4:]==(1,1,0))
    ck('Strict U6 outgoing010/back000',evaluated[1]['next_lows']==[0,1,0] and rows[1][4:]==(0,0,0))
    ck('Strict U7 outgoing011/back010',evaluated[2]['next_lows']==[0,1,1] and rows[2][4:]==(0,1,0))
    ck('Every selected row retains U6',all(r[0]==6 for r in rows[3:]))
    obligations={
      'Deductive U range':'have hXRange : x+eta≤9',
      'Deductive T balance':'have hYLinear : y=2*x+eta',
      'T9 wrap kept':'by_cases hYNine : y=9',
      'R9 wrap kept':'by_cases hZNine : z=9',
      'High T branch balance':'have hZLinear : z+20=2*y+theta',
      'Nonwrapped Q balance':'have hQLinear : q=2*z+1+phi',
      'Four existing Q cases':'rcases hCover with h9 | h10 | h11 | h14',
      'Zero-back upper1 conclusion':'(hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) : x≤1',
      'Zero-inner endpoint fixed':'x=1 ∧ y=2 ∧ z=5 ∧ q=10',
      'Growth lower2 from SAME E3/12':'(hGrowth : value+10*alpha=digit+(3+9*alpha)+beta) : 2≤value',
      'Parent physical call with exact actual ports':'hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover',
      'Internal room from SAME T low0/back1':'room_from_zero_low_one_back T L j hTAdm hjL hT0 hTLJ hTBJ',
      'Growing-index room derived internally':'have hjE : j<E := by omega',
      'Actual ancestor offset U minus3':'three_offset (u j) hRange.1 hRange.2',
      'SAME matched E transport':'matched_e_step e E j 3 (u j-3) he (Nat.zero_lt_succ p) hjE heg',
      'Q9 from SAME prefix':'have hNineP : Q p=9 := hPrefix p hpStart hpBefore',
      'New index bound from old strict condition':'have hjLe : j≤selected := Nat.succ_le_of_lt hpBefore',
      'Strict selected rank decrease':'have hRank : selected-j<selected-p := by omega',
      'New equality uses original exit cover':'have hAt : Q j=10 ∨ Q j=11 ∨ Q j=14 := by simpa only [hEqual] using hExit',
      'Following equality remains explicit':'by_cases hNextEqual : j+1=selected',
      'Generic terminal selected=E retained':'j+1=selected ∧ selected=E',
      'Interior uses actual E growth':'growth_identity e E (j+1) he heg (Nat.zero_lt_succ j) hInterior',
      'Actual next-row upper1 supplier':'actual_zero_back_small u L (j+1) hu hNextL',
      'Actual zero inner index at E boundary':'have hZeroIndex : L-((j+1)+1)=0',
      'Second-column exclusion remains conditional':'have hExclude : u 1=7 → u j≠6',
      'Reflection lands at original index1':'have hIndex : L-1-j=1',
      'Original selected equality retained':'rcases hCases with ⟨hEqual,_⟩ |'}
    for label,text in obligations.items():ck(label,text in source)
    ck('Both zero-back digit-nine wraps give Q18',ds['zero_back_small']['body'].count('have hQ18 : q=18')==2)
    ck('Whole parent current/next equality alternatives','i=selected' in dp['EightSelectedProgress']['body'] and 'k=selected' in dp['EightSelectedProgress']['body'])
    ck('New implication only after strict p<selected','(i+1<selected →' in ds['ThreeSelectedProgress']['body'])
    ck('Matched E and all outgoing carry correlation retained','e j=(u j-3)+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j)' in ds['ThreeAdvanceProfile']['body'])
    ck('Typed V2 facts use exact local definitions',all(x in ds['selected_eight_three_advance']['body'] for x in ('let p := i+1','let j := p+1','let T := nextColumns u L','let R := nextColumns T L')))
    log=files['history/compile.log'];receipt=json.loads(files['history/compile.json']);root=json.loads(files['history/ROOT_ORIGINAL_RESULT.json'])
    ck('Actual original compile-log identity',pin(log)==repair['compile_log'] and pin(log)['sha256']=='008fd961729ee93ba4307c8085e10ed3daffafc5d3d1dc5664ce17218ad89a64')
    ck('Exactly four original alias diagnostics',re.findall(r':(\d+):\d+: error:',log)==['636','637','638','639'] and log.count('error: type mismatch')==4)
    ck('All four actual original facts retained',all(n in log for n in ('hOutU','hOutT','hOutR','hEJ')))
    ck('Actual original compile receipt',pin(files['history/compile.json'])==repair['compile_receipt'] and receipt['exit_code']==1 and receipt['log_sha256']==pin(log)['sha256'])
    ck('Original failed aggregate and only new compile1',root['status']=='FAILED' and root['native_processes']==1 and root['old_native']==0 and root['stages']==[receipt])
    ck('Original no acceptance/replay/audit',root['acceptance_credit']==0 and root['axioms'] is None and [s['stage'] for s in root['stages']]==['compile'])
    ck('Original source and audit pins',root['source_sha256']==pin(oldsource)['sha256'] and root['audit_sha256']==pin(audit)['sha256'])
    ck('Current status remains source-only',p['native_status']=='NOT_RUN_BY_AUTHOR' and p['acceptance_status']=='NOT_CLAIMED' and not prov['native_execution_by_author'])
    ck('No provider-original or ref work disclosed',not prov['provider_original_acquisition'] and not prov['ref_or_main_mutation'])
    findings=[
      {'topic':'Scope','finding':'The complete V2 module exposes three endpoints with15,24,32 explicit arguments and imports only EightDeparture. It introduces no actual13 wrapper or replacement selected witness.'},
      {'topic':'Whole parent','finding':'The selected endpoint retains all32 parent premises literally and returns the complete EightSelectedProgress first. Original current and next equality arms survive unchanged.'},
      {'topic':'Actual rows','finding':'Low001/back010 and all inner carries refer to SAME u,T,R at j. Admissibility supplies bit bounds; explicit carry-zero widths support both derived rows.'},
      {'topic':'Constructive classification','finding':'U-back0 yields x+eta<=9 and T=2x+eta. T-back1 gives9<=T<=18. T9 and R9 wraps are explicit; otherwise R+20=2T+theta and Q=2R+1+phi give the six declared tuples from the existing Q cover.'},
      {'topic':'Arithmetic validation','finding':'Only the six supplied tuples were evaluated for carry and emission equations. No assignment search or new census was performed.'},
      {'topic':'Internal room','finding':'The strict U3 parent supplies T-low0/back1 at j=p+1. The copied room lemma excludes j+1=L by conflicting forward and reflected terminal carries. L=E+1 yields j<E without a new premise.'},
      {'topic':'SAME E ancestry','finding':'Matched E_p=3+9*back and its outgoing low are preserved. U_j in4,6,7 gives offset U_j-3 in1..4; matched_e_step yields E_j=offset+9*back and next-low=back, retaining E1/10,E3/12,E4/13.'},
      {'topic':'Strict rows','finding':'The three Q9 rows retain U4/T9/R9 with next001/back110, U6/T12/R4 with next010/back000, and U7/T14/R9 with next011/back010.'},
      {'topic':'Selected equality','finding':'Q10/11/14 retains three separate U6 rows with each exact T/R/inner tuple. Equality uses the original exit certificate, not the strict prefix.'},
      {'topic':'U6 successor bound','finding':'The U6/Q9 row gives actual next low010/back000. These equations with the original Q cover force nextU<=1; both digit-nine wraps are explicitly rejected because they give Q18.'},
      {'topic':'Interior obstruction','finding':'If the U6 successor were inside E, SAME E3/12 growth gives nextU+alpha=digit+3+beta, hence nextU>=2. This contradicts upper1 without adding room or a next-U assumption.'},
      {'topic':'Boundary retained','finding':'The generic conclusion keeps j+1=selected=E. Actual inner indices then equal0, forcing U1/T2/R5/Q10. selected<L is never silently strengthened to selected<E.'},
      {'topic':'Conditional original history','finding':'Only the conclusion-side condition u1=7 excludes strict U6: at j+1=E, admissibility reflects U_j to U1. No new second-coefficient premise is added.'},
      {'topic':'SAME witness and rank','finding':'The unchanged start,i,selected produce j<=selected and selected-j<selected-p. The next cover also handles j+1=selected explicitly; no existential reselection occurs.'},
      {'topic':'Copied helpers','finding':'Seven complete private declarations match exact Boundary,EightDeparture,OneTenZeroElevenAdvance and OddDeparture sources. This is explicit private-body copying, not an assumed public import.'},
      {'topic':'Foundation API','finding':'Exact Foundation reflection, coefficient bound, carry recurrence, nongrowing emission, growing interior equation and admissible_next headers support the index and width transports. No stronger center premise is introduced.'},
      {'topic':'Point adapter','finding':'The full original boundary point and current point reconstruct both ways through12 recorded changes. The modified ports/result are treated as a new theorem, without inherited native credit.'},
      {'topic':'Complete audits','finding':'All three full types were independently expanded through12 profile definitions. Every premise and retained alternative matches the unchanged14769-byte full3 audit, exact theorem applications and axiom queries.'},
      {'topic':'Observed failure','finding':'The original compile failed after31.799439622 seconds at exactly four alias mismatches636-639. Exact source/log/receipt/result remain retained; no object,replay,audit or acceptance is credited.'},
      {'topic':'V2 correction','finding':'Four typed hAtU/T/R/E intermediates establish definitionally equal j/T/R coordinates before existing value rewrites. Full source and fragment inverses recover cc5d. All headers/private bodies/first two public proofs/full audit are unchanged.'},
      {'topic':'Review authority','finding':'The prior206+19 review covers only the exact parent. This report independently inspects complete ThreeAdvance and its four repaired spans; author checks are not counted as independent evidence.'},
      {'topic':'Limitations','finding':'This data-only source/API/math review invokes no Lean, kernel checker, provider-original endpoint or ref action. Native acceptance remains separate. U4/U7 continuations and any actual orbit conclusion remain further obligations.'}
    ]
    report={'schema':'p196-independent-three-advance-v2-source-review-v1','reviewer':'support_witness_lean','verdict':'PASS_SOURCE_REVIEW','packet':PACKET_PIN,'original_packet':ORIGINAL_PIN,'module':MODULE,'source':pin(source),'audit':pin(audit),'full_endpoints':3,'endpoint_names':[MODULE+'.'+n for n,_ in PUBLIC],'argument_counts':[n for _,n in PUBLIC],'check_count':len(checks),'finding_count':len(findings),'checks':checks,'findings':findings,'complete_public_types':public_types,'foundation_interfaces':foundation_headers,'literal_rows':evaluated,'source_delta':{'exact_spans':4,'added_bytes':255,'full_inverse_exact':True,'all_headers_unchanged':True,'audit_unchanged':True},'original_failure':{'log':pin(log),'receipt':pin(files['history/compile.json']),'result':pin(files['history/ROOT_ORIGINAL_RESULT.json']),'diagnostic_lines':[636,637,638,639],'native_processes':1,'old_native':0,'acceptance_credit':0},'prior_parent_review':PARENT_REVIEW_PIN,'source_correction_by_reviewer':None,'author_report_is_not_independent_evidence':True,'execution':{'data_only_python':True,'lean':0,'kernel_checker':0,'provider_original_requests':0,'ref_actions':0},'native_status':'NOT_RUN_BY_REVIEWER','admission_status':'NOT_CLAIMED'}
    out=Path(args.output);out.mkdir(parents=True,exist_ok=True);report_raw=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(out/'REVIEW.json').write_text(report_raw)
    print(json.dumps({'verdict':report['verdict'],'checks':len(checks),'findings':len(findings),'report':pin(report_raw)},indent=2))

if __name__=='__main__':main()
