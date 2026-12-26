from pathlib import Path
import json,hashlib,re,difflib
ROOT=Path('/workspace/scratch/ab208c869d0b');A=ROOT/'research_cache/u4_following_r1_source';H=Path(__file__).resolve().parent;checks=[]
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def eq(a,b,n):
 if a!=b:raise AssertionError(n)
 checks.append(n)
def headers(s):
 starts=list(re.finditer(r'^(?:private )?theorem (\w+)\b',s,re.M));out={}
 for i,m in enumerate(starts):
  b=s[m.start():starts[i+1].start() if i+1<len(starts) else len(s)];out[m.group(1)]=(b[:b.index(':= by')],b)
 return out
f={p.name:p.read_text() for p in A.iterdir() if p.is_file()};old=f['original.lean.txt'];new=f['ElevenSixFourteenSwappedRFourNineFollowing.r1.lean.txt'];audit=f['ImportedAudit.lean.txt'];log=f['original_compile.log'];meta=json.loads(f['REPAIR.json'])
for s,n,sha,label in [(old,37226,'3a6e444666257a8c50943b7fefafc3d2f6cffee2c601f0d42ea9627975557772','original'),(new,37220,'85a3466295514697a2f1f2a9a0c8547e4ca19afface219ac345e7b32830f1c4f','repair'),(audit,15726,'e82ed8ed3baffd462cb7954f0d41afd9e9a15ca13128b862b04cdebe206d9fcd','audit'),(log,634,'ee18a98d26285a931ac4c2712e1b8a5bd0a483f1287ce3d5b967f3e8d6502ba5','failed log')]:
 eq(pin(s)['bytes'],n,'Exact bytes '+label);eq(pin(s)['sha256'],sha,'Exact digest '+label)
prior=(H/'root_original_source_review.json').read_text()
eq(pin(prior),{'bytes':18128,'sha256':'5128814430d57519fe8cc0f3be460913c073c1c28b8169a1fccbaf10b8a3d862','git_blob':'6f5749c2ebc49f3eac615a09f4e14cb1c59ea47d'},'Complete original independent Root145+17 review')
eq(pin(old)['sha256'] in prior,True,'Original source bound by Root review');eq(pin(audit)['sha256'] in prior,True,'Same full audit bound by Root review')
changes=[('(hxLower : 4≤x)','(_hxLower : 4≤x)'),('have hPrevious : j-1=i+1 := by dsimp [j,v]; omega','have hPrevious : j-1=i+1 := by dsimp [j,v]')]
s=old
for i,(a,b) in enumerate(changes):eq(s.count(a),1,'Unique forward site '+str(i));s=s.replace(a,b)
eq(s,new,'Entire source exactly two substitutions')
for i,(a,b) in reversed(list(enumerate(changes))):eq(s.count(b),1,'Unique inverse site '+str(i));s=s.replace(b,a)
eq(s,old,'Whole source inverse exact');eq(meta['exact_reversible_changes'],[list(x) for x in changes],'Exact declared changes');eq(meta['canonical_acceptance'],False,'No claimed canonical acceptance')
eq(f['SOURCE.diff'],''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original3a6e4446',tofile='r1')),'Exact two-site unified diff')
oh,nh=headers(old),headers(new);eq(set(oh),set(nh),'No added or removed theorem')
public=[]
for name,(head,body) in oh.items():
 nhead,nbody=nh[name]
 if name=='four_following_scalar':
  eq(nhead,head.replace(*changes[0]),'Private binder alpha-equivalent, same type and position')
  eq(nbody[nbody.index(':= by'):],body[body.index(':= by'):],'Entire private scalar proof unchanged')
  eq(len(re.findall(r'\bhxLower\b',body)),1,'Unused binder has no explicit body reference')
 else:eq(nhead,head,'Complete theorem header '+name)
 if not head.startswith('private '):public.append(name)
eq(public,['same_rows_swapped_r_four_nine_following'],'Sole public endpoint unchanged')
for pat in [r'^import .*$',r'^namespace .*$',r'^open .*$',r'^set_option .*$']:eq(re.findall(pat,old,re.M),re.findall(pat,new,re.M),'Unchanged policy '+pat)
mark='private theorem four_following_scalar';eq(old[:old.index(mark)],new[:new.index(mark)],'All tuple/profile/F-family definitions unchanged')
eq(len(re.findall(r'^example(?:\s|:|$)',audit,re.M)),1,'Full1 example unchanged')
eq(re.findall(r'^#print axioms (\S+)',audit,re.M),['P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineFollowing.'+public[0]],'Exact axiom endpoint')
eq(re.findall(r':(\d+):(\d+): error: ([^\n]+)',log),[('128','5','unused variable `hxLower`'),('738','46','no goals to be solved')],'Actual two observed errors')
r=json.loads(f['original_RESULT.json']);eq(r['status'],'FAILED_LOCAL_DIAGNOSTIC','Original retained failure');eq(r['source_sha256'],pin(old)['sha256'],'Failed source binding');eq(r['audit_sha256'],pin(audit)['sha256'],'Failed audit binding');eq('sorryAx' in log,True,'Error-induced axiom output retained as failure only')
eq(old.splitlines()[737].strip(),changes[1][0],'Actual redundant omega source location')
findings=['The private unused parameter rename retains its type, position and every scalar proof-body byte.','The hPrevious equality is unchanged; the actual diagnostic states dsimp closed its goal, so the following omega is redundant.','The entire public endpoint, SAME premises, witnesses and expanded full1 audit remain exact.','All six tuples, even exclusions, surviving odd U5/Q1 case and seven necessary F families are preserved.','No import, option, linter setting, cap or axiom-policy relaxation was introduced.','The original failed output, including error-induced sorryAx, is preserved and not accepted.','verification_route authored the original theorem; Root independently reviewed it. This report reviews only the later Root-authored two-site repair.','No native, checker, controller, restoration or ref operation was executed in this review.']
out={'schema':'p196-u4-r1-independent-delta-review-v1','status':'PASS_NARROW_OBSERVED_ERROR_REPAIR_PUBLIC_FULL1_UNCHANGED_NO_NATIVE','reviewer':'verification_route','original_source_author':'verification_route','repair_author':'root','original_full_source_reviewer':'root','scope':'Independent two-site Root repair review only, not original theorem re-review.','prior_review':pin(prior),'original':pin(old),'source':pin(new),'audit':pin(audit),'original_failed_log':{'pin':pin(log),'content':log},'original_failed_result':pin(f['original_RESULT.json']),'changes':[list(x) for x in changes],'check_count':len(checks),'checks':checks,'findings':findings,'finding_count':len(findings),'native_executions':0,'controller_executions':0,'old_native_executions':0,'ref_mutations':0,'canonical_acceptance_claimed':False,'program':pin(Path(__file__).read_bytes())}
p=H/'verification_source_r1_review.json';p.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':out['status'],'checks':len(checks),'findings':len(findings),'report':pin(p.read_bytes()),'program':out['program']},indent=2))
