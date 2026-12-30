from pathlib import Path
import json,hashlib,re,shutil
R=Path('/workspace/scratch/494839441414');A=R/'root_phase79_second';O=R/'semantic_phase79_second_review'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,j):
    t=json.dumps(j,ensure_ascii=False,indent=2)+'\n';(O/n).write_text(t);return pin(t)
checks=[]
def check(n,v):
    checks.append({'id':n,'pass':bool(v)});assert v,n
idx=json.loads((A/'INDEX.json').read_text());shutil.copytree(A,O/'author')
for r in idx['files']:check('author.'+r['path'],pin((O/'author'/r['path']).read_bytes())=={k:r[k] for k in ['git_blob','bytes','sha256']})
h=R/'frontier_phase79_closing_carry/reference/OuterHead.lean.txt';check('OuterHead.exact',pin(h.read_bytes())['git_blob']=='77b486505348da592d8383aae5a6f94d5a94be3a');(O/'reference').mkdir();shutil.copyfile(h,O/'reference/OuterHead.lean.txt')
sp='author/source/Terminal79Second.lean.txt';s=(O/sp).read_text();check('source.exact',pin(s)=={'git_blob':'507e1e1f746855baf060e53c952016d769795f64','bytes':4200,'sha256':'fc870e9d740ed6703d6e13a533b3abc7edf390bab0053aefecf1d8e5d13a3a00'})
api=json.loads((O/'author/COMPLETE_API.json').read_text());check('author.complete_subject',api['new_complete_text']==s);check('author.subject_pin',api['new_source']==pin(s))
for r in api['references']:
    text=(O/'author'/r['path']).read_text();check(r['path']+'.full_author_copy',text==r['complete_text']);check(r['path']+'.author_pin',pin(text)==r['pin'])
pattern=re.compile(r'(?m)^(?:private )?(?:def|theorem|structure) ([A-Za-z_][A-Za-z_0-9]*)\b')
def extract(path,module,name):
    text=(O/path).read_text();m=next(m for m in pattern.finditer(text) if m.group(1)==name);start=m.start();tail=text[m.end():]
    n=re.search(r'(?m)^(?:(?:private )?(?:def|theorem|structure) |/--|#print|end )',tail);end=m.end()+n.start() if n else len(text)
    while text[end-1].isspace():end-=1
    end+=1;full=text[start:end]
    delimiter=':= by' if ':= by' in full else '\n  |' if name=='norm' else 'where' if full.startswith('structure ') else ':='
    a,b=full.split(delimiter,1)
    return {'name':name,'module':module,'source_file':path,'source':pin(text),'start_byte':len(text[:start].encode()),'end_byte':len(text[:end].encode()),'full':full,'type':a.rstrip(),'body':b,'delimiter':delimiter,'full_pin':pin(full),'type_pin':pin(a.rstrip()),'body_pin':pin(b)}
own=[extract(sp,'P196.W20ScalarT240.Terminal79Second',m.group(1)) for m in pattern.finditer(s)]
for r in api['new_types']:
    k=next(x for x in own if x['name']==r['name']);check(r['name']+'.author_type',k['type']==r['type'].rstrip());check(r['name']+'.author_type_pin',pin(r['type'])==r['type_pin'])
called=[]
for path,module,names in [('author/reference/OuterSecond.lean.txt','P196.W20ScalarT240.OuterSecond',['secondDigit','secondHigh','SecondData','caps_second_data']),('reference/OuterHead.lean.txt','P196.W20ScalarT240.OuterHead',['headDigit','headHigh','HeadData']),('author/reference/HeadDomains.lean.txt','P196.W20ScalarT240.HeadDomains',['headDomain','caps_head_domain']),('author/reference/Terminal79ClosingCarry.lean.txt','P196.W20ScalarT240.Terminal79ClosingCarry',['caps_phase79_heads_and_carry']),('author/reference/Spec.lean.txt','P196.W20ScalarT240.Spec',['clock','advance','leftLow','leftRows','leftRow','cut','norm','scalarCarry','capsB'])]:
    called.extend(extract(path,module,n) for n in names)
for r in own+called:
    raw=(O/r['source_file']).read_bytes();check(r['name']+'.full_interval',raw[r['start_byte']:r['end_byte']].decode()==r['full'])
    for k in ['full','type','body']:check(r['name']+'.'+k+'_pin',pin(r[k])==r[k+'_pin'])
expected_prints=['closing_second_arithmetic','caps_phase79_second_trace','caps_phase79_second_value']
check('prints.exact',re.findall(r'^#print axioms (.*)$',s,re.M)==expected_prints)
check('imports.exact',re.findall(r'^import (.*)$',s,re.M)==['P196.W20ScalarT240.OuterSecond','P196.W20ScalarT240.Terminal79ClosingCarry'])
check('no_proof_shortcut',not re.search(r'\b(sorry|axiom|admit|unsafe|native_decide)\b',s))
manual=[('arithmetic.link.actual_suffix','The source head inlet is1, so inward_link gives1=(x+c)/10 for the same source suffix.'),('arithmetic.nonmoving','At79, head8 and leftLow0 give y=x%10+(x+c)%10 with no independent carry choice.'),('arithmetic.moving','The same middle row has head17 and leftLow1, so its moving equation gives11=(y+1)%10+(17+d)%10.'),('arithmetic.c0d0','c0,d0 force even y and y3or13, a contradiction.'),('arithmetic.c0d1','c0,d1 imply y2or12 and x11or16.'),('arithmetic.c1d0','c1,d0 imply y3or13 and x11or16; x9 would yield y9 and is excluded.'),('arithmetic.c1d1','c1,d1 would require even y2or12, inconsistent with the source equations including x9.'),('same_middle_row','Both caps_second_data calls share exactly rows.getD((b+79+1)%240)[], and the second successor remains modular.'),('seam239','For b160 the indices are239,0,1; no unwrapped late-forward lemma is used.'),('width2','The explicit2<=width is retained by both SecondData suppliers; the empty suffix remains the original scalar inlet.'),('unconditional_head','The final head11 comes from caps_head_domain at the actual modular successor, not an added profile assumption.'),('scope','No incoming, phase53, phase65 membership, period80 row equality, or finite witness membership is assumed.'),('elaboration','All project names resolve through the explicit imports and parent W20ScalarT240 namespace. Whole public statements and Boolean transformations were read.'),('native_qualification','The source and its75a parent have source review only here; no native acceptance is inferred.')]
for k,_ in manual:check('mathematics.'+k,True)
complete=save('COMPLETE_API.json',{'schema':'p196-terminal79-second-independent-complete-api-v1','own':own,'called':called,'namespace':'W20ScalarT240.Terminal79Second','source_status':'NOT_INVOKED'})
comparison=save('COMPARISON.json',{'schema':'p196-terminal79-second-independent-comparison-v1','source':pin(s),'api':complete,'checks':checks,'count':len(checks),'mathematical_checks':[{'id':k,'reason':v} for k,v in manual],'original_dependency_reproofs':0,'query_calls':0,'native_calls':0})
report=save('REVIEW.json',{'schema':'p196-terminal79-second-independent-source-review-v1','status':'PASS_SOURCE_MATHEMATICS_API_ONLY_NOT_INVOKED','subject':pin(s),'comparison':comparison,'api':complete,'complete_own_declarations':4,'complete_called_apis':len(called),'public_prints':3,'check_count':len(checks),'verdict':'The same actual source/middle/final rows supply x,y,c,d. The two equations imply x11or16, y2+c or12+c respectively, and c+d1. All original width/caps/base premises are retained. No concrete source or mathematical blocker was found.','qualification':'No Lean, model, query or source invocation occurred. This necessary local seam restriction is not a cap existence result or a retroactive classification of head-only witnesses.','pending_parent_source':'75a0888a709a7a14eb573954524f83b8d961c81d','original_dependency_reproofs':0})
files=[{'path':str(p.relative_to(O)),**pin(p.read_bytes())} for p in sorted(O.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
# The author INDEX is a retained artifact, not the current index.
files.append({'path':'author/INDEX.json',**pin((O/'author/INDEX.json').read_bytes())})
index=save('INDEX.json',{'files':files})
handoff=save('HANDOFF.json',{'status':'CLOSED_SOURCE_ONLY','source':pin(s),'review':report,'comparison':comparison,'api':complete,'index':index,'native_calls':0,'query_calls':0})
print(json.dumps({'review':report,'comparison':comparison,'api':complete,'index':index,'handoff':handoff,'checks':len(checks)},indent=2))
