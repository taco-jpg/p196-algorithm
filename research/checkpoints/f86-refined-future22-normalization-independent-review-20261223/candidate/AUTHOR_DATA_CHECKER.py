#!/usr/bin/env python3
"""Exact source/data checks only. No Lean or provider operations."""
import hashlib,json,re,sys
from pathlib import Path

def fp(t):
 b=t.encode() if isinstance(t,str) else t
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def decls(s):
 ms=list(re.finditer(r'(?m)^(private )?(theorem|def) ([A-Za-z0-9_]+)',s));out=[]
 for i,m in enumerate(ms):
  b=s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)]
  out.append((m.group(3),b.split(':= by' if ':= by' in b else ':=',1)[0],b))
 return out
def verify(p):
 r=lambda n:(p/n).read_text();a=r('FULL_SOURCE_BEFORE.lean.txt');b=r('FULL_SOURCE_REPAIRED.lean.txt');x=r('ORIGINAL_DECLARATION.lean.txt');y=r('REPAIRED_DECLARATION.lean.txt');d=json.loads(r('EXACT_PROOF_DELTA.json'));rows=[]
 def ck(n,v):rows.append(dict(id=n,passed=bool(v)))
 for n,t,key in [('baseline',a,'baseline_source'),('current',b,'current_source'),('old',x,'before_declaration'),('new',y,'after_declaration')]:ck(n,fp(t)==d[key])
 ck('whole_forward',a.count(x)==1 and a.replace(x,y,1)==b);ck('whole_inverse',b.count(y)==1 and b.replace(y,x,1)==a)
 z=x
 for o in d['operations']:
  ck(o['id']+'.unique_before',z.count(o['before'])==1);z=z.replace(o['before'],o['after'],1)
 ck('four_forward_groups',len(d['operations'])==4 and z==y)
 for o in reversed(d['operations']):
  ck(o['id']+'.unique_after',z.count(o['after'])==1);z=z.replace(o['after'],o['before'],1)
 ck('four_inverse_groups',z==x)
 aa,bb=decls(a),decls(b);ck('fifty_names',[z[0] for z in aa]==[z[0] for z in bb] and len(aa)==50)
 for old,new in zip(aa,bb):
  ck('header.'+old[0],old[1]==new[1])
  if old[0]!=d['declaration']:ck('body.'+old[0],old[2]==new[2])
 ck('original47_plus3_helpers',len(aa)-sum(z[0] in {'carry_bit_cases','bounded_eighteen_cases','five_fifteen_cases'} for z in aa)==47)
 ck('private_header_exact',x.split(':= by',1)[0]==y.split(':= by',1)[0]==r('UNCHANGED_HEADER.lean.txt'))
 ck('thirteen_private_arguments',re.findall(r'\(([A-Za-z0-9_]+)\s*:',r('UNCHANGED_HEADER.lean.txt'))==['q','L','hq','hB','hL','hg','hB0','hC0','hsmall','h17','h18','h19','h20'])
 types=json.loads(r('PUBLIC_TYPES_UNCHANGED.json'));pub=next(z for z in bb if z[0].startswith('actual196_'));audit=r('FULL_AUDIT_UNCHANGED.lean.txt')
 ck('whole_public_suffix',pub[2]==next(z for z in aa if z[0]==pub[0])[2]);ck('source_type',pub[1]==types['full_type'])
 ai=audit.index('example\n');ck('literal_type',audit[ai:audit.index(':= by',ai)]==types['full_literal_type'])
 ck('audit_exact',len(audit.encode())==22737 and fp(audit)['sha256']=='a7a117fa3dc57e68e9f9958f7b42ced0186fc99e51c916672492adedeb7be89e')
 names=re.findall(r'\(([A-Za-z0-9_]+)\s*:',types['public_telescope']);ck('seventeen_binders',names==['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']);ck('fourteen_premises',len([n for n in names if n not in {'t','d','L'}])==14)
 ck('five_implications','columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →' in pub[1])
 for token in ['import','set_option']:ck(token+'_exact',re.findall(r'(?m)^'+token+r' .*$',a)==re.findall(r'(?m)^'+token+r' .*$',b))
 ck('no_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',y))
 for token in ['change Admissible (L + 1) C at hC','change carry B 20 = 1 at bl20','change carry C 20 = 1 at cl20','have hr : carry q (L - 20) =\n        (q 20 + carry q (L - 21)) / 10 := by','simpa only [Nat.reduceAdd] using row_high q L 20 hq (by omega)','simpa only [bl20, Nat.reduceAdd] using','simp only [cl21, Nat.add_zero, ch22, Nat.reduceAdd] at he']:ck('normalization.'+token,token in y)
 run=json.loads(r('ACTUAL_FAILED_RUN.json'));log=r('ACTUAL_FAILED_compile.log');ck('actual_source',run['source']==fp(a));ck('one_failed_compile',len(run['stages'])==1 and run['stages'][0]['stage']=='compile' and run['stages'][0]['returncode']==-9 and run['stages'][0]['timed_out'] is False);ck('saved_log',fp(log)==run['stages'][0]['log'] and len(log.encode())==4096)
 for line in [1012,1590,1603,1654]:ck('actual_line_'+str(line),(':'+str(line)+':') in log)
 ck('source_only',d['compiled'] is False and d['native_acceptance'] is False and d['new_object'] is None)
 f=sum(not z['passed'] for z in rows)
 return dict(schema=1,status='PASS_SOURCE_ONLY_DATA' if f==0 else 'FAIL',check_count=len(rows),failed=f,checks=rows,lean_processes=0,provider_calls=0)
if __name__=='__main__':
 d=verify(Path(sys.argv[1]));Path(sys.argv[2]).write_text(json.dumps(d,indent=2)+'\n');print(json.dumps({k:v for k,v in d.items() if k!='checks'}));sys.exit(bool(d['failed']))
