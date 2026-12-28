from pathlib import Path
import json, hashlib, re, difflib, shutil
B=Path(__file__).resolve().parent
O=Path('/workspace/scratch/root64-ten-mirror-full131')
P=B/'packet';P.mkdir(exist_ok=True)
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,x):(P/n).write_text(json.dumps(x,indent=2)+'\n')
s=(O/'CURRENT_TARGET_SOURCE.lean.txt').read_text()
needle='    rw [cl21, Nat.add_zero, ch22] at he\n    rw [← he]\n'
addition='    simp only [Nat.add_zero] at he\n'
assert s.count(needle)==1
t=s.replace(needle,needle.splitlines(True)[0]+addition+needle.splitlines(True)[1])
assert t.replace(needle.splitlines(True)[0]+addition+needle.splitlines(True)[1],needle)==s
(P/'FULL_SOURCE_BEFORE.lean.txt').write_text(s)
(P/'FULL_SOURCE_REPAIRED.lean.txt').write_text(t)
shutil.copyfile(O/'CURRENT_TARGET_AUDIT.lean.txt',P/'FULL_AUDIT_UNCHANGED.lean.txt')
shutil.copyfile(O/'CURRENT_TARGET_GENUINE_REVIEW.json',P/'ORIGINAL_GENUINE_REVIEW.json')
shutil.copyfile(O/'closed_failure/RUN.json',P/'FAILED_FULL131_RUN.json')
shutil.copyfile(O/'closed_failure/ORIGINAL_STDOUT_STDERR.log',P/'FAILED_FULL131.log')
def declarations(text):
 ms=list(re.finditer(r'^(?:private )?theorem ([A-Za-z0-9_]+)\b',text,re.M));out={}
 for i,m in enumerate(ms):
  body=text[m.start():ms[i+1].start() if i+1<len(ms) else len(text)]
  head,sep,proof=body.partition(':=')
  assert sep
  out[m.group(1)]={'head':head,'body':body,'proof':proof}
 return out
a=declarations(s);b=declarations(t);assert len(a)==22 and a.keys()==b.keys()
changed=[k for k in a if a[k]['body']!=b[k]['body']]
assert changed==['mirror_future22_exclusion']
assert all(a[k]['head']==b[k]['head'] for k in a)
public=[k for k in a if not a[k]['head'].startswith('private ')];assert len(public)==1
assert a[public[0]]==b[public[0]]
assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',t)
(P/'EXACT_SOURCE_DIFF.patch').write_text(''.join(difflib.unified_diff(s.splitlines(True),t.splitlines(True),fromfile='original2c8c',tofile='zero-normalization133')))
r=json.loads((P/'FAILED_FULL131_RUN.json').read_text());assert r['status']=='FAILED_COMPILE' and r['stages'][0]['returncode']==1 and len(r['stages'])==1
assert fp(P/'FULL_SOURCE_BEFORE.lean.txt')==r['source'] and fp(P/'FULL_AUDIT_UNCHANGED.lean.txt')==r['audit'] and fp(P/'FAILED_FULL131.log')==r['stages'][0]['log']
put('SOURCE_COMPARISON.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_FOCUSED_ZERO_NORMALIZATION','original_candidate':'2c8c25630d2917e10804a59fbc71ec21cd864eef','closed_failure':'a8932a30aa54d7bf4022371a21d80b3da5ed7967','original_source':fp(P/'FULL_SOURCE_BEFORE.lean.txt'),'repaired_source':fp(P/'FULL_SOURCE_REPAIRED.lean.txt'),'unchanged_audit':fp(P/'FULL_AUDIT_UNCHANGED.lean.txt'),'original_genuine_review':fp(P/'ORIGINAL_GENUINE_REVIEW.json'),'exact_inverse':True,'added_line':addition.rstrip('\n'),'changed_declarations':changed,'total_declarations':22,'headers_unchanged':22,'complete_other_declarations_unchanged':21,'public_declaration_entirely_unchanged':public,'original17_14_five_unchanged':True,'new_public_premises':0,'change_reason':'The saved error shows C21+0 remains in he while the target has C21. simp only Nat.add_zero normalizes every zero occurrence in he before the existing reverse rewrite.','native_processes':0,'prior_same_theorem_attempts':1,'prior_recorded_wall_seconds':r['stages'][0]['seconds'],'P196':'UNDECIDED'})
shutil.copyfile(__file__,P/'PREPARE_SOURCE.py')
m={str(p.relative_to(P)):fp(p) for p in sorted(P.iterdir()) if p.is_file()}
(B/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n')
print(json.dumps({'status':'SOURCE_ONLY_UNCOMPILED','source':fp(P/'FULL_SOURCE_REPAIRED.lean.txt'),'files':len(m),'changed_declarations':changed,'headers_unchanged':22,'prior_wall_seconds':r['stages'][0]['seconds'],'native_processes':0}))
