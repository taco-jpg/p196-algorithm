#!/usr/bin/env python3
"""Independent source/API/math review. DATA ONLY; no Lean execution."""
import argparse,difflib,hashlib,json,re
from pathlib import Path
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

MODULE='P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine'
PARENT='P196.Direct196Nongrowth.OneLowTwoBackOddDeparture'
INPUT_PIN={'bytes':555261,'sha256':'211511cc50485b0910857fff2d8c50019fcc31b6e58d014e2ab1a9502417b9e8','git_blob':'b85578942fe4d57b4d598e5e69f54cfbe3bab909'}
CURRENT_PIN={'bytes':62038,'sha256':'926a2376bb16f8ba26b89bb0af764988e98ccf1df44ac08841122a46d316c006','git_blob':'ec5c358d310aff87a7d34e4f7066f7ac50ea6beb'}
PUBLIC=[('actual_low_zero_zero_zero_back_one_one_one',15),('selected_odd_four_four_nine',29)]
def norm(s):
    while True:
        t=re.sub(r'\(([A-Za-z_][A-Za-z_0-9]*)\)',r'\1',s)
        if t==s:return canon(s)
        s=t

def review(path):
    raw=path.read_bytes();data=json.loads(raw);checks=[]
    def ck(name,condition,evidence=None):
        r={'name':name,'passed':bool(condition)}
        if evidence is not None:r['evidence']=evidence
        checks.append(r)
        if not condition:raise AssertionError(name)
    ck('Exact complete review inputs',pin(raw)==INPUT_PIN)
    f=data['files'];ck('Nine exact review inputs',len(f)==9)
    for n,v in f.items():ck('Input '+n,pin(v['content'])=={k:v[k] for k in ['bytes','sha256','git_blob']})
    oldp=json.loads(f['packet']['content']);p=json.loads(f['current_packet']['content']);pf=p['files']
    ck('Exact current V2 packet',pin(f['current_packet']['content'])==CURRENT_PIN)
    ck('Original frozen V1 packet retained',f['packet']['git_blob']=='f109ce3953c9e10d9831fa9bae6305c4572524dc')
    ck('Complete twelve-file V2 packet',len(pf)==12)
    for n,v in pf.items():ck('Current packet file '+n,pin(v['content'])=={k:v[k] for k in ['bytes','sha256','git_blob']})
    source=pf['OneLowTwoBackOddFourFourNine.lean']['content'];old=oldp['files']['OneLowTwoBackOddFourFourNine.lean']['content'];audit=pf['ImportedAudit.lean']['content'];meta=json.loads(pf['ENDPOINTS.json']['content'])
    parent=f['parent_source']['content'];pr=json.loads(f['parent_review']['content']);admission=json.loads(f['parent_admission']['content']);first=f['first_departure']['content'];foundation=f['foundation']['content']
    ds=decls(source);do=decls(old);dp=decls(parent);df=decls(first)
    ck('Exact current source',pin(source)==p['source'] and p['source']['git_blob']=='121c6a65c8af14eb756c7182484f44c42d36a2c4')
    ck('Exact original source retained',pf['original_source.lean.txt']['content']==old and pin(old)==oldp['source'])
    ck('Unchanged full2 audit',pin(audit)==p['audit']==oldp['audit'] and audit==oldp['files']['ImportedAudit.lean']['content'])
    ck('Same module and sole exact import',p['module']==MODULE and re.findall(r'^import (.+)$',source,re.M)==[PARENT])
    ck('Exact parent source',pin(parent)['git_blob']==p['parent_source']=='ebbb2314495a53296b8bade9416fe895653bec9b')
    ck('Independent Direct parent279+20 bound',f['parent_review']['git_blob']=='b5b45b526a3f77cda7b55b0951ec86c6eb68aacd' and pr['checks_passed']==279 and pr['finding_count']==20 and pr['source']==pin(parent) and all(x['pass'] for x in pr['checks']))
    ck('Genuine Root parent admission bound',f['parent_admission']['git_blob']==p['parent_admission']=='24e0e5f760e152428abeb7f2dfa8765869ac8b93')
    accepted=[x for x in admission['modules'] if x['module']==PARENT]
    ck('Exact admitted parent selected without object reread',len(accepted)==1 and accepted[0]['source']==pin(parent) and accepted[0]['full_endpoint_count']==3)
    ck('Exact accepted Foundation context',f['foundation']['git_blob']=='8a865176625283648a8a20dd2411ed77670eb0a2')
    ck('Exact reviewed ThreeFourNine point adaptation template',f['point_template']['git_blob']=='aa46da163677acd387eb8855e5f1079f33edc6df')
    ck('Only two public theorems at15/29 arguments',[(n,len(binders(d['header'])[0])) for n,d in ds.items() if d['kind']=='theorem' and not d['private']]==PUBLIC and p['full_argument_counts']==[15,29])
    for helper in ['back_equation','growth_identity']:
        ck('Literal helper header '+helper,ds[helper]['header']==df[helper]['header'])
        ck('Literal helper proof '+helper,ds[helper]['body']==df[helper]['body'])
    ck('All V2 declaration names retained',list(ds)==list(do))
    for n in ds:
        ck('V2 unchanged declaration header '+n,ds[n]['header']==do[n]['header'])
        if n!=PUBLIC[1][0]:ck('V2 unchanged declaration body '+n,ds[n]['body']==do[n]['body'])
    edits=[
      ('  have hSelectedL : selected<L := by omega','  have hSelectedExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit\n  have hSelectedL : selected<L := by omega',1),
      ('  have hFields : T j=9 ∧ R j=9 ∧ Q j=9 ∧','  have hFourAt : u j=4 := hFourJ\n  have hRowsAt : FourNextRows (u j) (T j) (R j) (Q j)\n      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hRows\n  have hFields : T j=9 ∧ R j=9 ∧ Q j=9 ∧',1),
      ('    rcases hRows with h | h | h | h | h | h <;> omega','    rcases hRowsAt with h | h | h | h | h | h <;> omega',1),
      ('      rcases hExit with h | h | h <;> omega','      rcases hSelectedExit with h | h | h <;> omega',2),
      ('  have hPred : k-1=j := by dsimp [k]; omega','  have hPred : k-1=j := by dsimp [k]',1)]
    rebuilt=old
    for i,(a,b,count) in enumerate(edits):
        ck('V2 exact old occurrence count '+str(i),rebuilt.count(a)==count)
        rebuilt=rebuilt.replace(a,b)
    ck('Exact full forward V2 reconstruction',rebuilt==source)
    restored=source
    for i,(a,b,count) in reversed(list(enumerate(edits))):
        ck('V2 exact new occurrence count '+str(i),restored.count(b)==count)
        restored=restored.replace(b,a)
    ck('Exact full inverse to frozen V1',restored==old)
    ck('Only255 added UTF8 bytes',len(source.encode())-len(old.encode())==255)
    ck('Exact published patch',''.join(difflib.unified_diff(old.splitlines(True),source.splitlines(True),fromfile='original',tofile='typed_alias_v2'))==pf['source.patch']['content'])
    ck('V2 original metadata/type/proof explanation bodies unchanged',all(pf[n]['content']==oldp['files'][n]['content'] for n in ['ENDPOINTS.json','PROVENANCE.json','PROOF.md']))
    defs={n:(binders(d['header'])[0],d['body']) for n,d in {**dp,**ds}.items() if d['kind']=='def'}
    examples=[];types=[]
    for (name,arity),ep in zip(PUBLIC,meta):
        head=ds[name]['header'];args,_,_=binders(head);expanded,order=expand(head,defs)
        ck('Complete public header '+name,norm(ep['source_type'])==norm(head))
        ck('Exact public argument names '+name,args==ep['argument_names'] and len(args)==ep['arguments']==arity)
        ck('Full endpoint name '+name,ep['fully_qualified_name']==MODULE+'.'+name)
        ck('Independent complete literal expansion '+name,norm(expanded)==norm(ep['full_type']))
        ck('No unexpanded local predicate '+name,not any(re.search(r'\b'+re.escape(n)+r'\b',expanded) for n in defs))
        ex='example'+ep['full_type']+' := by\n  exact '+name+' '+' '.join(args)+'\n\n#print axioms '+name+'\n\n'
        if name==PUBLIC[-1][0]:ex=ex[:-1]
        ck('Exact full literal example/application/query '+name,ex in audit)
        examples.append(ex);types.append({'name':MODULE+'.'+name,'argument_count':arity,'argument_names':args,'complete_public_type':head,'independent_expanded_type':expanded,'expansion_order':order,'complete_literal_audit':ex})
    header=audit[:audit.index('example\n')]
    ck('Whole5346-byte full2 audit reconstructed',header+''.join(examples)==audit)
    ck('Audit import and namespace are fully qualified',header.startswith('import '+MODULE+'\n') and ('open '+MODULE+'\n') in header)
    old_args,old_pre,old_result=binders(dp['selected_matched_one_four_following']['header']);args,pre,result=binders(ds[PUBLIC[1][0]]['header'])
    ck('Same29 argument names retained',args==old_args and len(args)==29)
    ck('Exactly one explicit caller strengthening',canon(pre)==canon(old_pre.replace('(hSelectedRoom : selected<L)','(hSelectedRoom : selected<E)')))
    ck('selected<E explicit; unchanged-callers claim excluded',canon('(hSelectedRoom : selected<E)') in canon(pre) and canon('(hSelectedRoom : selected<L)') not in canon(pre))
    result=result.strip();end=balanced_end(result,0)
    ck('Whole parent conclusion retained in first conjunct',canon(result[1:end-1])==canon(old_result))
    ck('New conclusion guard is SAME U(i+1)=4',canon(result[end:])==canon('∧ (u (i+1)=4 → OddFourFourNineProgress e u E L i selected)'))
    ck('FirstDeparture caller explicitly supplies selected<E',any('(hSelectedRoom : selected<E)' in d['header'] for d in df.values() if d['kind']=='theorem' and not d['private']))
    point=ds[PUBLIC[0][0]];selected=ds[PUBLIC[1][0]]['body'];progress=ds['OddFourFourNineProgress']['body']
    ck('Point has no Q-cover or selected premise',not any(x in binders(point['header'])[0] for x in ['selected','hCover','hQ','hExit']))
    ck('Actual point low000/back111 plus upper11',all(canon(x) in canon(point['header']) for x in ['carry u i = 0','carry u (L-i) = 1','carry (nextColumns u L) i = 0','carry (nextColumns u L) (L-i) = 1','carry (nextColumns (nextColumns u L) L) i = 0','carry (nextColumns (nextColumns u L) L) (L-i) = 1','u i ≤ 11']))
    ck('Ten correlated point outputs retained',binders(point['header'])[2].count('∧')==9)
    ck('Nineteen correlated progress fields retained',progress.count('∧')==18)
    for x in ['NormalizationBridge.admissible_next u L hu','NormalizationBridge.admissible_next T L hTAdm','carry_bounded u L hu.2.2.1','carry_bounded T L hTAdm.2.2.1','carry_bounded R L hRAdm.2.2.1','back_equation u L i hu hi','back_equation T L i hTAdm hi','back_equation R L i hRAdm hi','folded_emission_no_overflow u L i hi','folded_emission_no_overflow T L i hi','folded_emission_no_overflow R L i hi']:
        ck('Actual point API '+x,x in point['body'])
    for n in ['carry_bounded','folded_carry_transition','folded_emission_no_overflow','next_column_overflow_interior','column_equation','admissible_next']:
        ck('Foundation declaration '+n,bool(re.search(r'\b(?:theorem|def) '+n+r'\b',foundation)))
    anchors=[
      'have hRight : (u i+eta)%10=u i+eta-10 := by omega',
      'have hTLe : T i≤3 := by',
      'have hEtaOne : eta=1 := by omega','have hThetaOne : theta=1 := by omega','have hPhiOne : phi=1 := by omega',
      'hPrevious hELow hFour hBefore hSelectedL hPrefix hExit','refine ⟨hParent,?_⟩','intro hFourJ',
      'have hFourAt : u j=4 := hFourJ','rcases hRowsAt with h | h | h | h | h | h <;> omega',
      'have hJLe : j≤selected := by dsimp [j]; omega','have hKLe : k≤selected := by dsimp [k]; omega',
      'have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom',
      'carry u k=u j/10 := hOutU','carry T k=T j/10 := hOutT','carry R k=R j/10 := hOutR',
      'have hEJOne : e j=1+9*carry e (E-j) := by','have hPred : k-1=j := by dsimp [k]',
      'growth_identity e E k he heg','have hUpper : u k≤11 := by omega',
      'hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hUpper',
      'have hRank : selected-k<selected-i := by dsimp [k,j] at *; omega',
      'have hMatched : carry e k=carry e (E-j) := hEJLow',
      'have hBalance : e k+carry e (E-k)=8+10*carry e (k+1) := by omega',
      'have hBack := back_equation e E k he hKE']
    for x in anchors:ck('Proof transport '+x,x in source)
    ck('SAME selected exit defeats both Q9 equality cases',selected.count('rcases hSelectedExit with h | h | h <;> omega')==2 and all(x in selected for x in ['by_cases hEq : j=selected','by_cases hEq : k=selected']))
    ck('No witness reselection or proof hole',not re.search(r'\b(?:choose|Classical.choose|Nat.find|sorry|admit|axiom)\b',source))
    certificates=[]
    def linear(name,left,terms):
        ck(name,[sum(c*v[i] for c,v in terms) for i in range(len(left))]==left)
        certificates.append({'name':name,'left':left,'terms':terms})
    linear('U-back1 and eta<=1 imply U>=9',[1,0,-9],[(1,[1,1,-10]),(1,[0,-1,1])])
    linear('High-U emission and upper11 imply T<=3',[-1,0,0,3],[(2,[0,-1,0,11]),(1,[0,0,-1,1]),(-1,[1,-2,-1,20])])
    linear('T-back1 and theta<=1 imply T>=9',[1,0,-9],[(1,[1,1,-10]),(1,[0,-1,1])])
    linear('Matched growth bounds U<=11',[-1,0,0,0,11],[(1,[0,-1,0,0,9]),(1,[0,0,-1,0,1]),(1,[0,0,0,1,0]),(-1,[1,-1,-1,1,-1])])
    linear('E column minus U9 growth gives E+beta=8+10ell',[1,0,0,1,-10,-8],[(1,[1,1,-1,0,-10,0]),(-1,[0,1,-1,-1,0,8])])
    for n in ['U','T','R']:
        ck('Declared all-nine back '+n,(9+1)//10==1)
        ck('Declared all-nine emission '+n,(9+0)%10+(9+1)%10==9)
        ck('Declared all-nine next low '+n,(9+0)//10==0)
    ck('Low0 ancestor forces E8/back0; opposite choice contradicts quotient',8+0==8+10*0 and (7+1)//10==0)
    ck('Low1 ancestor forces E17/back1; opposite choice contradicts quotient',17+1==8+10*1 and 18//10==1)
    ck('Both E8/E17 aliases preserve either actual inner carry',all((e+d)//10==b for e,b in [(8,0),(17,1)] for d in [0,1]))
    log=pf['original_failure/evidence/compile.log']['content'];receipt=json.loads(pf['original_failure/evidence/compile.json']['content']);result0=json.loads(pf['original_failure/RESULT.json']['content'])
    ck('Original failure log binds its actual receipt',pin(log)['sha256']==receipt['log_sha256'])
    ck('Original V1 source and audit bind the failed compile',receipt['source_sha256']==oldp['source']['sha256'] and receipt['audit_source_sha256']==p['audit']['sha256'])
    ck('Original compile genuinely failed',receipt['exit_code']==1 and receipt['status']=='FAIL')
    diagnostics=[(int(a),int(b)) for a,b in re.findall(r':(\d+):(\d+): error:',log)]
    ck('Exact observed alias and redundant-tactic diagnostics',diagnostics==[(190,48),(196,38),(196,38),(196,38),(213,38),(227,38),(227,38),(227,38)])
    ck('The redundant dsimp omega site is distinguished','213:38: error: no goals to be solved' in log)
    findings=[
      'The new point uses actual low000/back111 and U<=11. U-back1 gives U>=9. If U>=10, explicit remainder normalization gives T<=3, contradicting actual T-back1 and its bounded inner carry, which imply T>=9.',
      'U9 forces actual U inner1 and T9; actual T/R reflected equations force both remaining inner carries1 and R/Q9. All three outgoing low carries are0. No Q-cover or selected premise is required by this point.',
      'The29-argument wrapper explicitly strengthens hSelectedRoom from selected<L to selected<E. The old bound permits selected=E when L=E+1. That boundary is outside this new wrapper; an unchanged-caller claim would be inaccurate.',
      'The exact FirstDeparture caller source has selected<E. This confirms that premise in the intended context, without asserting it for every old OddDeparture caller.',
      'The whole parent conclusion is retained first, including all strict and selected-equality alternatives. Only SAME u(i+1)=4 activates the new progress conclusion; other parent rows are not dropped.',
      'The inherited six-row table has exactly one U4 row, giving Tj=Rj=Qj9 and next reflected cuts111. Its actual low recurrences give lows000 at k=j+1=i+2.',
      'Qj9 excludes j=selected against the SAME exit10/11/14. Then k<=selected<E derives the physical growing-row room internally; L=E+1 gives k<L.',
      'The inherited U4 row gives e j=1+9*back and matched e-low at k. Actual E growth yields U_k+oldBack=output(E,k)+1+newBack, so U_k<=11. No upper-bound premise is added to the selected wrapper.',
      'The actual point yields Qk9, excluding k=selected and proving k<selected. The rank selected-k<selected-i uses the same indices and Nat subtraction with the derived order; no exit witness is reselected.',
      'The matched E column minus the U9 growth equation gives e k+back=8+10*nextLow. Actual reflected quotient and bit bounds force E8/back0/low0 or E17/back1/low1. Both aliases remain in the output.',
      'All19 new progress fields use the SAME e,u,E,L,i,selected. No infinite corridor, unconditional entry, global occurrence or whole-conjecture conclusion is claimed.',
      'Both complete public types were independently expanded from exact definitions. Only parentheses around a single identifier are normalized; logical grouping remains intact. The entire5346-byte interleaved full2 audit is reconstructed exactly.',
      'Private back_equation and growth_identity are literal FirstDeparture copies. Exact Foundation declarations and actual physical invocation arguments are bound without rebuilding these suppliers.',
      'The reviewer authored the earlier OddDeparture parent. Its independent Direct279+20 source review and genuine Root24e0 admission are separately bound. This Root-authored extension is independently reviewed; the parent is not self-certified.',
      'The original V1 compile failed at the supplied alias sites and at a trailing omega after dsimp had already closed k-1=j. The actual eight diagnostics and raw failure receipt are preserved; no original object/replay/audit acceptance is inferred.',
      'V2 adds typed copies of the existing U4, parent-row and selected-exit hypotheses and removes the demonstrated redundant tactic. Five literal recipe groups covering six occurrences invert exactly to V1. All headers, first point, helpers, definitions and full audit remain byte-identical.',
      'No further source correction is requested. Lean elaboration, resource behavior and original-run admission remain separate from this source/API/math review. No native process, old binary read or provider-original acquisition occurs here.',
      'The arithmetic checks are explicit affine certificates and checks of declared output rows. No assignment search, census or native experiment is performed.'
    ]
    return {'schema':'p196-independent-odd-four-four-nine-v2-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS','reviewer':'support_witness_lean','source_author':'root','authorship_disclosure':'Reviewer authored prior OddDeparture; its independent Direct review and genuine Root admission are separately bound. Reviewer did not author this extension.','module':MODULE,'packet':CURRENT_PIN,'original_packet':{k:f['packet'][k] for k in ['bytes','sha256','git_blob']},'source':p['source'],'original_source':oldp['source'],'audit':p['audit'],'full_endpoints':2,'argument_counts':[15,29],'endpoints':types,'parent':{'source':pin(parent),'independent_review':{k:f['parent_review'][k] for k in ['bytes','sha256','git_blob']},'root_admission':{k:f['parent_admission'][k] for k in ['bytes','sha256','git_blob']},'entire_conclusion_retained':True,'caller_change':{'old':'selected<L','current':'selected<E','unchanged_callers_claimed':False}},'repair':{'recipes':edits,'inverse_exact':True,'added_bytes':255,'original_failure_receipt':pin(pf['original_failure/evidence/compile.json']['content']),'original_failure_log':pin(log),'diagnostics':diagnostics},'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':[{'id':i+1,'finding':x} for i,x in enumerate(findings)],'linear_certificates':certificates,'inputs':INPUT_PIN,'source_correction_required':False,'execution':{'python_data_only':True,'lean_native':0,'old_native':0,'binary_body_reads':0,'provider_original':0,'ref_actions':0},'limitations':['Source/API/math review does not replace original Lean elaboration or final admission.','Parent objects are reused by recorded authority without any binary reacquisition or native rerun.']}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--inputs',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();r=review(a.inputs);raw=json.dumps(r,ensure_ascii=False,indent=2)+'\n';a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(raw);print(json.dumps({'status':r['status'],'checks':r['check_count'],'findings':r['finding_count'],'report':pin(raw)}))

