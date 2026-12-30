import hashlib,json,re
from pathlib import Path

B=Path(__file__).resolve().parent
def ident(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read(name):
    return (B/name).read_text()
old=read('original_source.lean'); new=read('selected_source.lean')
audit=read('unchanged_audit.lean'); inv=json.loads(read('exact_inverse.json'))
checks=[]
def check(name,value):
    checks.append({'name':name,'pass':bool(value)})
check('exact baseline identity',ident(old.encode())==inv['baseline'])
check('exact selected identity',ident(new.encode())==inv['selected'])
check('unchanged full audit identity',ident(audit.encode())==inv['unchanged_audit'])
fwd=old
for s in inv['spans']:
    check('unique forward '+s['label'],fwd.count(s['old'])==1)
    fwd=fwd.replace(s['old'],s['new'],1)
check('full forward equality',fwd==new)
back=new
for s in reversed(inv['spans']):
    check('unique inverse '+s['label'],back.count(s['new'])==1)
    back=back.replace(s['new'],s['old'],1)
check('full inverse equality',back==old)
names=['EarlierBandEquation','earlier_band_equation','first_source_reset_at_three']
def header(t,n):
    m=re.search(r'(?m)^(?:def|theorem) '+re.escape(n)+r'\b',t)
    return t[m.start():t.index(':=',m.start())]
for n in names: check('literal public type '+n,header(old,n)==header(new,n))
for label,pat in [('imports',r'(?m)^import .*$'),('options',r'(?m)^set_option .*$'),('axiom queries',r'(?m)^#print axioms .*$')]:
    check('literal '+label,re.findall(pat,old)==re.findall(pat,new))
check('full audit query order',re.findall(r'(?m)^#print axioms (\S+)',audit)==names)
check('full audit has three examples',len(re.findall(r'(?m)^example\b',audit))==3)
check('original band proof literal',old[old.index('theorem earlier_band_equation'):old.index('/-- The first forward-carry reset')].rstrip()==new[new.index('theorem earlier_band_equation'):new.index('/-- Derived column-3 ports')].rstrip())
for start,end,helper in [('    have p3 :=','    have hj4 :','pause_column_three'),('    have p4 :=','    have hj5 :','pause_column_four'),('    have p5 :=','  · have cb :=','pause_column_five_impossible')]:
    block=old[old.index(start):old.index(end,old.index(start))]
    block='\n'.join(line[2:] if line.startswith('  ') else line for line in block.rstrip().split('\n'))
    hstart=new.index('private theorem '+helper)
    hend=new.index('\n/--',hstart) if '\n/--' in new[hstart:] else len(new)
    check('literal arithmetic phase '+helper,block in new[hstart:hend])
positive_start='    have hStep4 := one_zero_preimage_low_step'
positive_end='    clear hStep4'
def positivity(t):
    st=t.index(positive_start);return t[st:t.index(positive_end,st)+len(positive_end)]
check('source-derived P4 positivity literal',positivity(old)==positivity(new))
check('surviving reset branch literal',old[old.index('  · have cb := carry_bounded S K'):]==new[new.index('  · have cb := carry_bounded S K'):])
check('exact three new private declarations',len(re.findall(r'(?m)^private theorem ',new))-len(re.findall(r'(?m)^private theorem ',old))==3)
check('no changed limits or unproved terms',not re.search(r'\b(sorry|admit|axiom|native_decide|maxHeartbeats|maxRecDepth)\b',new))
check('no new public declaration',re.findall(r'(?m)^(?:def|theorem) (\S+)',old)==re.findall(r'(?m)^(?:def|theorem) (\S+)',new))
failed=[c['name'] for c in checks if not c['pass']]
report={'schema':'P196_ROOT949_INDEPENDENT_FIRST_RESET_REPAIR_SOURCE_REVIEW_248','status':'PASS_SOURCE_API_ONLY_UNCOMPILED' if not failed else 'SOURCE_REVIEW_OBJECTION','source':ident(new.encode()),'baseline':ident(old.encode()),'audit':ident(audit.encode()),'inverse':ident(read('exact_inverse.json').encode()),'checks':checks,'passed':len(checks)-len(failed),'total':len(checks),'failed':failed,'mathematical_review':{'private_phase_three':'The existing source-nine branch and original Q/Z/Y carry ports imply A3=9, so the same departure j is at least4.','private_phase_four':'The source preimage theorem still proves P4>=1 internally. The old first-high and A-nine band yield P4<=9 and A4<=9; copied arithmetic derives A4=9 and the exact next carry ports.','private_phase_five':'The same derived P/Q/Z ports force Z5=0 and Y5<=2, contradicting the original reflected Y input1. No postdeparture band or extra caller premise is introduced.','reset_branch':'The original low reset conclusion, reflected carry bit and S3=4 implication remain literal.','qualification':'This verifies source/API preservation and the mathematical composition. Compilation cost improvement and kernel validity remain unverified.'},'unchanged_full_audit':{'examples':3,'arities':[8,16,28],'total_arguments':52},'original_failure':{'aggregate':'1aca3b7415c055666abbe1e2aebf8706ecc654ff','failed_prefix_peer':'40b3d4b92da730e01fef4d5fb9e11669afd77154','native_calls':1,'charged_active_seconds':56.64138061899939,'charged_cleanup_seconds':0.04197725299945887,'cause':'default maxHeartbeats200000','replay_or_audit_calls':0},'reviewer_native_calls':0,'provider_proof_calls':0,'original29':'UNCHANGED_UNBOUND','P196':'UNDECIDED'}
raw=json.dumps(report,indent=2,ensure_ascii=False)+'\n'
out=B/'ROOT_SOURCE_REVIEW.json'
with out.open('x') as f:f.write(raw)
print(json.dumps({'report':ident(raw.encode()),'script':ident(Path(__file__).read_bytes()),'status':report['status'],'passed':report['passed'],'total':report['total'],'failed':failed}))
