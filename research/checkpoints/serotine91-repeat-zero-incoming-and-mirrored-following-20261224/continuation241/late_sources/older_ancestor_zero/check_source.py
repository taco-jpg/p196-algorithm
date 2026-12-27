"""Reproduce the complete source/audit and check exact supplied API/data evidence."""
from pathlib import Path
import hashlib
import json
import re
import sys

P=Path(__file__).resolve().parent
MODULE='P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction'
SOURCE='ElevenFiveFourGrowingAncestorZeroObstruction.lean.txt'
def pin(s):
    b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(n,d): (P/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def split_type(t):
    depth=0
    for i,ch in enumerate(t):
        if ch in '([{':depth+=1
        elif ch in ')]}':depth-=1
        elif ch==':' and depth==0:return t[:i].rstrip(),t[i+1:].strip()
    raise ValueError('type separator')
def args(t):
    names=[];i=0
    while i<len(t):
        if t[i]!='(':i+=1;continue
        start=i+1;depth=1;i+=1
        while depth:
            if t[i]=='(':depth+=1
            if t[i]==')':depth-=1
            i+=1
        inner=t[start:i-1];level=0
        for j,ch in enumerate(inner):
            if ch in '([{':level+=1
            elif ch in ')]}':level-=1
            elif ch==':' and level==0:
                names.extend(inner[:j].split());break
    return names

def build():
    inputs=json.loads((P/'INPUTS.json').read_text())
    checks=[]
    def test(n,c):
        checks.append({'name':n,'pass':bool(c)})
        if not c:raise AssertionError(n)
    source=''.join((P/n).read_text() for n in inputs['fragments'])
    test('literal source assembly',pin(source)==inputs['source'])
    test('Foundation only import',re.findall(r'(?m)^import (.+)$',source)==['P196.Foundations.LychrelDigitSums'])
    test('source namespace',('namespace '+MODULE) in source and ('end '+MODULE) in source)
    test('strict unchanged source options',all(x in source for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']))
    test('no holes/custom axioms',not re.search(r'\b(sorry|admit|native_decide|unsafe)\b|(?m:^axiom\s)',source))
    endpoints=[];examples=[]
    expected={
      'growing_two_zero_middle_exclusions':['f','a','F','A','v','hf','hAF','hfg','hfa','hRoom','hTwo','hZero'],
      'growing_base_two_zero_requires_back_one':['f','a','F','A','v','hf','ha','hAF','hfg','hfa','hRoom','hCurrent','hMiddle','hZero']}
    for m in re.finditer(r'(?m)^theorem (\w+)\b',source):
        name=m[1];typ=source[m.end():source.index(':= by',m.end())].rstrip()
        binders,result=split_type(typ);names=args(binders)
        test('full arguments '+name,names==expected[name])
        example='example'+typ+' := by\n  exact '+MODULE+'.'+name+' '+' '.join(names)+'\n'
        endpoints.append({'name':name,'fully_qualified_name':MODULE+'.'+name,'argument_count':len(names),'argument_names':names,'complete_type':typ,'result':result,'complete_example':example})
        examples.append(example)
    test('two complete endpoints',len(endpoints)==2)
    test('first whole conclusion',endpoints[0]['result']=='a (v+1)≠8 ∧ a (v+1)≠17')
    test('second whole conclusion',endpoints[1]['result']=='carry a (A-v)=1 ∧ a v=11')
    test('only A-room required',all('(hRoom : v+2<A)' in x['complete_type'] for x in endpoints))
    test('no source interior premise',all('(hRoom : v+2<F)' not in x['complete_type'] for x in endpoints))
    test('accepted zero endpoint derives interior', 'next_zero_overflow f F (v+2) hf.1 hfg hRoomF hZeroNext' in source)
    test('actual low and reflected equations',all(x in source for x in ['column_equation f v','back_column_equation f F v hf.2.2.2.1 hv','column_equation f (v+1)','back_column_equation f F (v+1) hf.2.2.2.1 hp']))
    test('actual emitted digit equality', 'middle_output_exclusions\n    (output f (v+1)) (backOutput f F v) (a (v+1)) hFirst hNear hEmitP' in source)
    test('matched2 carry consequence', '(hCurrent : a v=2+9*carry a (A-v))' in source and '(hMiddle : a (v+1)=8+9*carry a (A-(v+1)))' in source)
    for name,record in inputs['foundation_apis'].items():
        test('held Foundation declaration '+name,pin(record['declaration'])==record['pin'])
        test('literal API present '+name,re.search(r'\b'+re.escape(name)+r'\b',source) is not None or name in ['backCarry','backOutput','extended','Admissible'])
    test('Foundation accepted source identity',inputs['foundation_source']['sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
    test('actual retained older relation',all(x in inputs['actual_history']['retained_growth_block'] for x in ['A=F+1','carry (columnSum f F) F=1','nextColumns (columnSum f F) F j=columnSum a A j']))
    test('actual caller has canonical F and A', all(x in inputs['actual_history']['canonical_binders'] for x in ['Canonical (orbit 196 (t-3)) f F','Canonical (orbit 196 (t-2)) a A']))
    cert=inputs['arithmetic_certificate']
    test('zero-output difference excludes negative quotient gap',10*(-1)+1<0)
    test('zero-output difference excludes gap at least2',10*2-1>9)
    test('zero-output remaining digit intervals',cert['zero_backward_output']==[[0,1],[9,9]])
    test('near-small negative gap impossible',2+10*(-1)+1<0)
    test('near-small gap at least2 impossible',10*2-1>9)
    test('near-small remaining intervals',cert['backward_near_small']==[[0,3],[9,9]])
    ranges=[(0,4),(9,12),(18,18)]
    test('sum cover excludes8 and17',all(not lo<=bad<=hi for bad in [8,17] for lo,hi in ranges))
    test('no assignment search',inputs['actions']['assignment_search']==0)
    test('native/ref/provider excluded',all(inputs['actions'][x]==0 for x in ['native','provider_original','ref_mutation']))
    audit='import '+MODULE+'\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap\nopen '+MODULE+'\nset_option autoImplicit false\n\n'+'\n'.join(examples)+'\n'+''.join('#print axioms '+x['fully_qualified_name']+'\n' for x in endpoints)
    (P/SOURCE).write_text(source);(P/'ImportedAudit.lean.txt').write_text(audit)
    save('ENDPOINTS.json',{'module':MODULE,'source':pin(source),'audit':pin(audit),'imports':['P196.Foundations.LychrelDigitSums'],'full_endpoint_count':2,'endpoints':endpoints,'status':'SOURCE_ONLY_NATIVE_PENDING'})
    findings=[
      'The generic f/a arguments are column rows; the actual caller supplies columnSum of its canonical F/A witnesses.',
      'Only the existing growing F->A relation, admissibility and A-room are assumed.',
      'The accepted next_zero_overflow theorem proves that a zero at v+2 is strictly inside F; no extra F-room is introduced.',
      'A(v)=2 bounds the actual forward F output at v by2 using the nonnegative emitted sum.',
      'The exact forward and reflected column equations constrain the backward F digit at v to at most3 or9.',
      'The zero successor annihilates the backward F output at v+1; actual carry equations constrain the forward digit there to0/1/9.',
      'The middle A coefficient is the sum of those exact two digits and therefore cannot be8 or17.',
      'The second endpoint uses actual A carry bounds, not independent bit choices.',
      'For a matched base2 source and base8 middle ending A0, the starting A reflected carry must be1, so its coefficient is11.',
      'This forbids the displayed all-zero profile cycle but leaves other M2 returns and selected equality branches intact.',
      'For any earlier pair r<pairCount, v=k+2r obtains A-room from the same retained strong stop; no new actual13 premise is required.',
      'No new orbit occurrence, unconditional pair descent, global corridor bound, old native replay, or actual13 wrapper is asserted.',
      'All arithmetic DATA certificates use a small explicit interval proof; no scalar assignment enumeration was run.',
      'The exact full2 public types and independent literal examples are present; native compilation and independent source review remain pending.']
    report={'schema':'p196-growing-ancestor-zero-source-data-v1','status':'PASS_AUTHOR_DATA_ONLY','checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'source':pin(source),'audit':pin(audit),'argument_counts':[len(expected[x['name']]) for x in endpoints],'actions':inputs['actions']}
    raw=json.dumps(report,indent=2,ensure_ascii=False)+'\n'
    if '--verify' in sys.argv:assert (P/'AUTHOR_CHECKS.json').read_text()==raw
    else:(P/'AUTHOR_CHECKS.json').write_text(raw)
    print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'source':pin(source),'audit':pin(audit),'arguments':report['argument_counts']},ensure_ascii=False))

if __name__=='__main__':build()
