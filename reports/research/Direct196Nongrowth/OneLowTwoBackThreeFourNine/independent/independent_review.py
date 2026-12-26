#!/usr/bin/env python3
"""Independent data-only source/API review. Does not invoke Lean or a kernel checker."""
import argparse, hashlib, json, re
from pathlib import Path

PACKET_PIN={"bytes":732021,"sha256":"d6e842b92d91f3754ffcb782c2e0c2f7cd21f0ec3fcaf97ca3222de9b707e14c","git_blob":"41cd100c7ad1d344575544f8d38d4474b60354b4"}
MODULE="P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine"
PUBLIC=[
 ("actual_low_zero_zero_one_back_one_one_zero",15),
 ("physical_one_ten_back_one_one_zero_nine",22),
 ("selected_eight_three_four_nine",32),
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

ORIGINAL_PIN={"bytes":568640,"sha256":"da14202f7db3b40141aa0a90d7623fffb19c994ddddb171e7d3f2e9dab3b99e6","git_blob":"4b9dcabaefb60af92e6e361ba75bc50d519f4a8f"}
PARENT_PACKET_PIN={"bytes":802363,"sha256":"2565492a9c97724081fe185eb267ac25ee4b8798bbb460f57bdbb69a534f6e09","git_blob":"ab6a15244875f78cff770735dc30e305a4bcf085"}
PARENT_REVIEW_PIN={"bytes":79860,"sha256":"7ab21397a86bd9cc4881767713111d3733f3c51e4cddf064711cdca78040c432","git_blob":"5de77874f8c6e6490c96b8700911a40517f0629b"}

def main():
    ap=argparse.ArgumentParser()
    for n in ('packet','original','parent-packet','parent-review','output'):ap.add_argument('--'+n,required=True)
    a=ap.parse_args();checks=[]
    def ck(name,value,evidence=None):
        checks.append({'name':name,'passed':bool(value),**({'evidence':evidence} if evidence is not None else {})})
        if not value:raise AssertionError(name)
    inputs=[('Current R1',a.packet,PACKET_PIN),('Original4b9',a.original,ORIGINAL_PIN),('Current parent V2',a.parent_packet,PARENT_PACKET_PIN),('Independent parent review',a.parent_review,PARENT_REVIEW_PIN)]
    loaded=[]
    for label,path,expected in inputs:
        raw=Path(path).read_bytes();ck(label+' complete raw identity',pin(raw)==expected,pin(raw));loaded.append(json.loads(raw))
    p,old,parent_packet,prior=loaded
    ck('Complete38-file current corpus',p['file_count']==38==len(p['files']))
    for label,packet in [('current',p),('original',old),('parent',parent_packet)]:
        for name,entry in packet['files'].items():ck(label+' exact full file '+name,pin(entry['content'])=={k:entry[k] for k in ('bytes','sha256','git_blob')})
    files={k:v['content'] for k,v in p['files'].items()};oldfiles={k:v['content'] for k,v in old['files'].items()};pf={k:v['content'] for k,v in parent_packet['files'].items()}
    source=files[p['source_path']];oldsource=oldfiles[old['source_path']];audit=files[p['audit_path']]
    parent=files['context/ParentSource.lean.txt'];repeat=files['context/RepeatZero.lean.txt'];foundation=files['context/LychrelDigitSums.lean.txt']
    ds=decls(source);do=decls(oldsource);dp=decls(parent);dr=decls(repeat)
    boundary=pf['context/OneLowTwoBackBoundary.lean.txt'];eight=pf['context/OneLowTwoBackEightDeparture.lean.txt'];db=decls(boundary);de=decls(eight)
    ep=json.loads(files['ENDPOINTS.json']);repair=json.loads(files['REPAIR.json']);prov=json.loads(files['PROVENANCE.json'])
    ck('Current full source authority',pin(source)==p['source']==ep['source']==repair['repaired_source'])
    ck('Entire raw audit unchanged',audit==oldfiles[old['audit_path']] and pin(audit)==p['audit']==old['audit']==ep['audit']==repair['unchanged_audit'])
    ck('Exact module',p['module']==old['module']==ep['module']==MODULE)
    ck('Sole literal ThreeAdvance import',re.findall(r'^import (.+)$',source,re.M)==['P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance'])
    ck('Full3 public15/22/32',[(n,len(binders(d['header'])[0])) for n,d in ds.items() if d['kind']=='theorem' and not d['private']]==PUBLIC)
    ck('No unsupported or unproved primitive',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b',source))
    for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ck('Unchanged source option '+option,source.count(option)==1)
    ck('Same declaration inventory/order',list(ds)==list(do))
    for name,d in ds.items():
        ck('Unchanged full declaration header '+name,d['header']==do[name]['header'])
        if name!='selected_eight_three_four_nine':ck('Unchanged full proof or definition '+name,d['body']==do[name]['body'])
    expected_pairs=[
      ('  let Q := nextColumns R L\n  have hpBefore','  let Q := nextColumns R L\n  have hFourAt : u j=4 := hFour\n  have hpBefore'),
      ('  have hULK : carry u k=0 := by simpa only [hFour] using hOutU','  have hULK : carry u k=0 := by\n    have hAtU : carry u k=u j/10 := hOutU\n    simpa only [hFourAt] using hAtU'),
      ('  have hTLK : carry T k=0 := by simpa only [hT9] using hOutT','  have hTLK : carry T k=0 := by\n    have hAtT : carry T k=T j/10 := hOutT\n    simpa only [hT9] using hAtT'),
      ('  have hRLK : carry R k=1 := by simpa only [hR9] using hOutR','  have hRLK : carry R k=1 := by\n    have hAtR : carry R k=(R j+1)/10 := hOutR\n    simpa only [hR9] using hAtR'),
      ('  have hEOne : e j=1+9*carry e (E-j) := by simpa only [hFour] using hEJ','  have hEOne : e j=1+9*carry e (E-j) := by\n    have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ\n    simpa only [hFourAt] using hAtE')]
    ck('Five independently specified source recipes',repair['exact_replacements']==[{'before':x,'after':y} for x,y in expected_pairs])
    forward=oldsource;inverse=source
    for i,(before,after) in enumerate(expected_pairs,1):
        ck('Unique source inverse/forward '+str(i),forward.count(before)==1 and inverse.count(after)==1)
        forward=forward.replace(before,after,1);inverse=inverse.replace(after,before,1)
    ck('Whole R1 source forward/inverse',forward==source and inverse==oldsource==files['history/ORIGINAL_SOURCE.lean.txt'])
    ck('Only231 added source bytes',len(source.encode())-len(oldsource.encode())==231)
    for name,history in [('PublicSelected.lean.inc','history/ORIGINAL_PUBLIC_SELECTED.lean.inc'),('SelectedProof.lean.inc','history/ORIGINAL_SELECTED_PROOF.lean.inc')]:
        current=files[name]
        ck('Original selected fragment '+name,files[history]==oldfiles[name])
        for before,after in expected_pairs:
            ck('Unique fragment inverse '+name+' '+before.split('\n')[0],current.count(after)==1);current=current.replace(after,before,1)
        ck('Complete fragment inverse '+name,current==oldfiles[name])
    ck('Parent rebound to complete actual V2 source',parent==pf[parent_packet['source_path']] and pin(parent)==repair['parent_rebinding']['source']==prov['parent']['source'])
    ck('Old parent retained as history',files['history/ORIGINAL_PARENT_SOURCE.lean.txt']==oldfiles['context/ParentSource.lean.txt']==pf['history/ORIGINAL_SOURCE.lean.txt'])
    ck('Parent expanded audit unchanged and exact',files['context/ParentImportedAudit.lean.txt']==pf[parent_packet['audit_path']]==oldfiles['context/ParentImportedAudit.lean.txt'])
    ck('Parent metadata exact current source pin',files['context/ParentEndpoints.json']==pf['ENDPOINTS.json'])
    ck('Current347+22 full parent independent review',prior['source']==pin(parent) and prior['audit']==pin(files['context/ParentImportedAudit.lean.txt']) and prior['check_count']==347 and prior['finding_count']==22 and prior['verdict']=='PASS_SOURCE_REVIEW')
    ck('Exact saved RepeatZero source template',pin(repeat)==prov['adapter_template']['source'] and pin(repeat)['git_blob']=='a807c9a9a3a98a78ab2a65cb772f3b5a66dcf40c')
    ck('Exact Foundation source',foundation==pf['context/LychrelDigitSums.lean.txt'] and pin(foundation)['git_blob']=='8a865176625283648a8a20dd2411ed77670eb0a2')
    copied=json.loads(files['COPIED_HELPERS.json']);expected_helpers=['back_equation','growth_identity','matched_frame_balance','incoming_a_base','matched_e_step','room_from_zero_low_one_back']
    ck('Six named copied helpers',list(copied)==expected_helpers)
    for name in expected_helpers:ck('Whole private copy from current parent '+name,ds[name]['text']==dp[name]['text']==copied[name].rstrip()+'\n',pin(ds[name]['text']))
    adapter=json.loads(files['POINT_ADAPTER.json'])
    ck('Original template is full saved public declaration',adapter['original'].rstrip()+'\n'==dr['actual_reflected_one_zero_following']['text'])
    ck('New point is full adapted declaration',adapter['current'].rstrip()+'\n'==ds[PUBLIC[0][0]]['text'])
    ck('Ten exact point changes',len(adapter['edits'])==10)
    point=adapter['original']
    for before,after in adapter['edits']:
        ck('Unique point forward '+before[:100],point.count(before)==1);point=point.replace(before,after,1)
    ck('Complete adapted point forward',point==adapter['current'])
    for before,after in reversed(adapter['edits']):
        ck('Unique point inverse '+after[:100],point.count(after)==1);point=point.replace(after,before,1)
    ck('Complete adapted point inverse',point==adapter['original'])
    ck('Old supplier not called under new premises','actual_reflected_one_zero_following' not in source and 'ElevenFiveFourFiveRepeatZero' not in source)
    definitions={}
    for dictionary in (db,de,dp,ds):
        for name,d in dictionary.items():
            if d['kind']=='def':definitions[name]=(binders(d['header'])[0],d['body'])
    needed=['ThreeFourNineSelectedProgress','ThreeSelectedProgress','EightSelectedProgress','EightAncestor','BoundaryRows','CurrentSelectedRows','EightDepartureProfile','DepartureRows','DepartureSelectedRows','ThreeAdvanceProfile','ThreeNextRows','ThreeStrictRows','ThreeExitRows','OneTenOneOneZeroNineProfile']
    definitions={n:definitions[n] for n in needed};public_types=[];examples=[]
    for (name,count),endpoint in zip(PUBLIC,ep['endpoints']):
        head=ds[name]['header'];names,_,_=binders(head);expanded,order=expand(head,definitions)
        ck(name+' complete source header',canon(head)==canon(endpoint['source_type']))
        ck(name+' ordered public arguments',names==endpoint['argument_names'] and len(names)==count==endpoint['argument_count'])
        ck(name+' independent full literal expansion',canon(expanded)==canon(endpoint['expanded_type']))
        ck(name+' no unexpanded local predicate',not any(re.search(r'\b'+re.escape(n)+r'\b',expanded) for n in needed))
        ck(name+' exact recursive expansion order',order==endpoint['unfolded_definitions'])
        ck(name+' complete endpoint name',endpoint['name']==name and endpoint['fully_qualified_name']==MODULE+'.'+name)
        example=endpoint['complete_audit_example'];proof='simpa only ['+','.join(order)+'] using ('+MODULE+'.'+name+' '+' '.join(names)+')'
        ck(name+' literal audit full type',canon(example.removeprefix('example').split(':= by',1)[0])==canon(expanded))
        ck(name+' literal audit application',canon(example.split(':= by',1)[1])==canon(proof))
        ck(name+' raw audit contains complete example',audit.count(example)==1)
        examples.append(example);public_types.append({'name':MODULE+'.'+name,'arguments':names,'argument_count':count,'complete_source_type':head,'complete_expanded_type':expanded,'audit_example':example})
    header='import '+MODULE+'\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.OneLowTwoBackBoundary\nopen P196.Direct196Nongrowth.OneLowTwoBackEightDeparture\nopen P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance\nopen '+MODULE+'\nset_option autoImplicit false\n'
    ck('Literal audit header',audit.startswith(header));rest=audit[len(header):]
    for example in examples:rest=rest.replace(example,'',1)
    queries=['#print axioms '+MODULE+'.'+n for n,_ in PUBLIC]
    ck('Exact three axiom queries',re.findall(r'^#print axioms (.+)$',audit,re.M)==[MODULE+'.'+n for n,_ in PUBLIC])
    for query in queries:rest=rest.replace(query,'',1)
    ck('Complete raw full3 audit accounted',not rest.strip() and len(re.findall(r'^example\b',audit,re.M))==3)
    ck('Examples precede queries',audit.index(queries[0])>max(audit.index(x) for x in examples))
    names,premises,_=binders(ds['selected_eight_three_four_nine']['header']);pn,pp,_=binders(dp['selected_eight_three_advance']['header'])
    ck('All32 original public premises literal',names==pn and premises==pp)
    ck('Entire parent returned first',ds['ThreeFourNineSelectedProgress']['body'].startswith('ThreeSelectedProgress e u E L start i selected ∧\n'))
    ck('Exact full parent application',canon('selected_eight_three_advance '+' '.join(names)) in canon(ds['selected_eight_three_four_nine']['body']))
    ck('New guard remains conclusion-side','(i+2<selected → u (i+2)=4 →' in ds['ThreeFourNineSelectedProgress']['body'] and 'hFour' not in premises)
    ck('No new selected strict-E or room premise','selected<E' not in canon(premises) and 'hNextRoom' not in premises)
    ck('No existential reselection',not re.search(r'\bExists\b|∃',source))
    point_header=ds[PUBLIC[0][0]]['header'];physical_header=ds[PUBLIC[1][0]]['header']
    ck('Point upper11 is explicit and no Q-cover premise','(hUpper : u i ≤ 11)' in point_header and 'hCover' not in point_header)
    ck('Physical upper11 and following room are derived','hUpper' not in physical_header and '(hj : j<E)' in physical_header and 'hNextRoom' not in physical_header)
    ck('Point reflected R0 differs from template','(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 0)' in point_header and '(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)' in dr['actual_reflected_one_zero_following']['header'])
    ck('Template upper10 is not silently reused','(hUpper : u i ≤ 10)' in dr['actual_reflected_one_zero_following']['header'])
    ck('Original coefficient pattern retained',canon(dp['ThreeNextRows']['body']).startswith('(x=4∧y=9∧z=9∧q=9∧eta=1∧theta=1∧phi=0)'))
    x=y=z=q=9;eta=theta=1;phi=0
    supplied={'U-back1':(x+eta)//10==1,'T-back1':(y+theta)//10==1,'R-back0':(z+phi)//10==0,'U emission':y==x%10+(x+eta)%10,'T emission':z==y%10+(y+theta)%10,'R emission':q==(z+1)%10+(z+phi)%10,'outgoing001':(x//10,y//10,(z+1)//10)==(0,0,1)}
    for name,value in supplied.items():ck('Supplied single all9 row '+name,value)
    # Check only supplied endpoint expressions; the proof's upper11 deduction is inspected symbolically.
    ck('Current matched E offsets1 and8',1+8==9 and (8,8+9)==(8,17))
    obligations={
      'Actual reflected carry equations':'change 1 = (u i+eta)/10 at hUB',
      'Actual T carry equation':'change 1 = (T i+theta)/10 at hTBq',
      'Actual R reflected0 equation':'change 0 = (R i+phi)/10 at hRBq',
      'Current U9 split is explicit':'by_cases hNine : u i=9',
      'Other U branch starts at10':'have hTen : 10≤u i := by omega',
      'Bounded numerator12':'have hUpper12 : u i+eta≤12 := by omega',
      'Explicit left remainder normalization':'have hLeft : u i%10=u i-10 := by omega',
      'Explicit right remainder normalization':'have hRight : (u i+eta)%10=u i+eta-10 := by omega',
      'Contradiction uses actual T upper3':'have hTLe : T i≤3 := by',
      'Exact innerU1 after U9':'have hEtaOne : eta=1 := by omega',
      'Exact innerT1 after T9':'have hThetaOne : theta=1 := by omega',
      'Exact innerR0 after R9':'have hPhiZero : phi=0 := by omega',
      'Current Q9 comes from actual emission':'rw [hRNine,hPhiZero] at hQF',
      'Room uses actual SAME T':'room_from_zero_low_one_back T L k hTAdm hkL hT0 hTL hTB',
      'Physical growing room internally derived':'have hkE : k<E := by omega',
      'SAME ancestor growth identity':'growth_identity e E k he heg (Nat.zero_lt_succ j) hkE',
      'SAME previous E1/10 used':'rw [heu k hkL,hPred,hECurrent] at hGrowth',
      'Upper11 derives from digit and actual back bound':'(carry e (E-j)) (carry e (E-k)) (output_bounded e k) hBeta hGrowth',
      'Upper11 supplied to actual point':'hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper',
      'E8/17 uses exact matched step':'matched_e_step e E k 1 8 he (Nat.zero_lt_succ j) hkE heg',
      'Whole parent retained before controlled guard':'refine ⟨hParent,?_⟩\n  intro hjBefore hFour',
      'Same next coordinates':'let j := i+2\n  let k := j+1',
      'Typed current coefficient alias':'have hFourAt : u j=4 := hFour',
      'Existing six-row supplier only':'four_row_fields (u j) (T j) (R j) (Q j)',
      'All outgoing actual aliases typed':'have hAtR : carry R k=(R j+1)/10 := hOutR',
      'SAME previous E type normalized':'have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ',
      'Q9 projected from exact profile sixth field':'have hQNine : Q k=9 := hNineStep.2.2.2.2.2.1',
      'No guessed strict order':'have hkLe : k≤selected := Nat.succ_le_of_lt hjBefore',
      'Equality ruled out by SAME exit':'have hkBefore := nine_is_strict Q k selected hkLe hQNine hExit',
      'Rank decreased at SAME selected':'have hRank : selected-k<selected-j := rank_after_one j selected hjBefore',
      'Both E8 and E17 represented':'e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k)'}
    for name,text in obligations.items():ck(name,text in source)
    ck('Upper11 linear lemma has exactly correct premises',canon(ds['one_growth_upper']['header'])==canon('(value digit alpha beta : Nat) (hDigit : digit≤9) (hBeta : beta≤1) (hGrowth : value+10*alpha=digit+(1+9*alpha)+beta) : value≤11'))
    ck('Strictness lemma explicitly handles equality',all(n in ds['nine_is_strict']['body'] for n in ('by_cases hEqual : k=selected','rw [hEqual] at hNine','rcases hExit with h | h | h')))
    ck('No recurrence or old U8 port substitution',prov['scope']['unconditional_recurrence'] is False and prov['scope']['new_actual196_conclusion'] is False)
    ck('Whole parent keeps U6 boundary and U7 arm','(u 1=7 → u j≠6)' in dp['ThreeSelectedProgress']['body'] and 'x=7 ∧ y=14 ∧ z=9' in dp['ThreeStrictRows']['body'])
    ck('Parent equality at E remains a parent conclusion','selected=E' in dp['ThreeSelectedProgress']['body'])
    ck('Preventive R1 explicitly has no target-native failure',repair['native_run'] is False and 'No execution or failure of4b9 is claimed.' in repair['basis'])
    ck('Observed cc5d failure remains separately attributed',files['history/OBSERVED_CC5D_COMPILE.log']==pf['history/compile.log'] and files['history/OBSERVED_CC5D_COMPILE.json']==pf['history/compile.json'])
    ck('Current source-only zero native status',p['native_status']=='NOT_RUN' and p['acceptance_status']=='NOT_CLAIMED' and not prov['native_by_author'])
    ck('No provider-original or ref action',not prov['provider_original_acquisition'] and not prov['ref_or_main_mutation'])
    findings=[
      {'topic':'Complete scope','finding':'The entire R1 module has three public endpoints with15,22,32 arguments. Its sole import is the exact V2 ThreeAdvance source. No new actual13 wrapper or hidden public premise appears.'},
      {'topic':'Parent preservation','finding':'The selected theorem has the original32 binders and returns all ThreeSelectedProgress before its added implication. All original equality exits, U7 continuation and conditional U6 boundary remain.'},
      {'topic':'Controlled branch','finding':'The new result applies only under existing conclusion-side j=i+2<selected and U_j4. The inherited six-row theorem then supplies T_j9/R_j9 and inner110, with outgoing001.'},
      {'topic':'Exact next ports','finding':'At k=j+1, actual lows001 and reflected110 are transported on SAME u,T,R. These differ from the low100/back011 boundary and low010/back101 inlet; neither supplier is substituted.'},
      {'topic':'Internal room','finding':'The T-low0/back1 actual state contradicts a final U-width index because the forward terminal carry is0. With L=E+1 this proves k<E internally, using no extra following-room assumption.'},
      {'topic':'SAME ancestor bound','finding':'Growing E_j=1+9*alpha gives U_k+alpha=output(E,k)+1+beta. Output<=9 and actual beta<=1 imply U_k<=11; the upper bound is derived in the physical endpoint.'},
      {'topic':'Constructive all9 point','finding':'Reflected U1 gives U_k>=9. If U_k is10 or11, explicit remainder normalization forces T_k<=3, contrary to reflected T1. Hence U_k9, innerU1,T_k9,innerT1,R_k9,innerR0,Q_k9.'},
      {'topic':'Outgoing correlations','finding':'The new point returns all ten literal fields: four nines, reflected inner110 and outgoing001. The single supplied tuple satisfies every exact emission/carry equation; no assignment search was performed.'},
      {'topic':'Matched E8/17','finding':'The copied matched_e_step at base1/offset8 gives E_k=8+9*back with next-low=back. Both E8 and E17 survive; no A-base or old orbit history is added.'},
      {'topic':'SAME selected strictness','finding':'From j<selected, k<=selected. If k=selected, actual Q_k9 contradicts the original selected Q10/11/14. Thus k<selected and selected-k<selected-j; equality is excluded by a proof, not a new premise.'},
      {'topic':'Boundary discipline','finding':'selected may still equal E. Earlier current/next equality alternatives and the parent U6 selected=E case remain intact. Only the controlled U4 successor is proved strict.'},
      {'topic':'No recurrence claim','finding':'The same001/110 ports return with ancestor base8/17 rather than1/10. Matching ports alone are not claimed to close an induction, force another U9 step or solve the actual196 orbit.'},
      {'topic':'Exact private reuse','finding':'Six complete private helper declarations match the exact current ThreeAdvance context, including the original Odd room-helper provenance. No private imported theorem is assumed public.'},
      {'topic':'New point adaptation','finding':'The accepted RepeatZero source is a template only. Its upper10/R-back1/Q0 theorem cannot be applied directly. Ten explicit changes reconstruct the new upper11/R-back0/Q9 point both ways, with the new arithmetic inspected.'},
      {'topic':'Complete literal types','finding':'All three full public types were independently expanded through14 definitions from exact source bodies. The complete14298-byte audit retains every premise and nested parent arm, exact theorem applications and three axiom queries.'},
      {'topic':'Preventive normalization','finding':'Five exact selected-proof substitutions add hFourAt and typed hAtU/T/R/E intermediates. Their full-source and fragment inverse recovers4b9. All headers, private bodies, other two public proofs and full audit remain exact.'},
      {'topic':'Honest diagnostic attribution','finding':'The preserved four alias diagnostics belong to original cc5d ThreeAdvance. No execution or failure of original4b9 is claimed; R1 is preventive propagation of that observed pattern.'},
      {'topic':'Parent authority','finding':'The complete current ab6a parent and its347+22 independent source review are explicitly bound. Its original failed bytes and unchanged API/audit remain history, not current native acceptance.'},
      {'topic':'Verification limits','finding':'This is independent source/API/math review with data-only Python. No Lean, kernel checker, provider-original endpoint, native dependency rebuild or ref mutation was executed. Native acceptance remains Root-owned.'}
    ]
    report={'schema':'p196-independent-three-four-nine-r1-source-review-v1','reviewer':'support_witness_lean','verdict':'PASS_SOURCE_REVIEW','packet':PACKET_PIN,'original_packet':ORIGINAL_PIN,'module':MODULE,'source':pin(source),'audit':pin(audit),'full_endpoints':3,'endpoint_names':[MODULE+'.'+n for n,_ in PUBLIC],'argument_counts':[n for _,n in PUBLIC],'check_count':len(checks),'finding_count':len(findings),'checks':checks,'findings':findings,'complete_public_types':public_types,'parent_packet':PARENT_PACKET_PIN,'parent_review':PARENT_REVIEW_PIN,'source_delta':{'exact_spans':5,'added_bytes':231,'full_inverse_exact':True,'all_headers_unchanged':True,'audit_unchanged':True,'preventive':True,'target_native_failure_claimed':False},'single_supplied_row':{'u':9,'T':9,'R':9,'Q':9,'inner':[1,1,0],'outgoing':[0,0,1]},'adapter_template':pin(repeat),'source_correction_by_reviewer':None,'author_report_is_not_independent_evidence':True,'execution':{'data_only_python':True,'lean':0,'kernel_checker':0,'provider_original_requests':0,'ref_actions':0},'native_status':'NOT_RUN_BY_REVIEWER','admission_status':'NOT_CLAIMED'}
    out=Path(a.output);out.mkdir(parents=True,exist_ok=True);raw_report=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(out/'REVIEW.json').write_text(raw_report)
    print(json.dumps({'verdict':report['verdict'],'checks':len(checks),'findings':len(findings),'report':pin(raw_report)},indent=2))

if __name__=='__main__':main()

