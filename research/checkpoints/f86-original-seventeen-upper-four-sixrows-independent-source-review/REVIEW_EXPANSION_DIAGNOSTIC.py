from pathlib import Path
import json,re,hashlib
P=Path('/workspace/scratch/audit-original17-compact-review-0001');ns={}
exec((P/'REVIEW_COMPACT.py').read_text().split('records=[]')[0],ns)
parse,expand,read=ns['parse'],ns['expand'],ns['read']
def norm(x):
 if not isinstance(x,tuple):return x
 x=tuple(norm(y) for y in x)
 if len(x)==3 and x[0]=='app' and isinstance(x[1],tuple) and x[1][0]=='app':return norm(('app',x[1][1],x[1][2]+x[2]))
 return x
def type_of_example(s):
 h=s[s.index('\nexample')+1:].split(':=',1)[0];d=0
 for i,c in enumerate(h):
  if c=='(':d+=1
  elif c==')':d-=1
  elif c==':' and d==0:return h[:i],h[i+1:]
 raise ValueError('example colon')
source=norm(ns['strip_arrows'](parse(ns['main_type'](read('reference/Full151Source.lean.txt'))[1]),5))
literal=norm(ns['strip_arrows'](parse(type_of_example(read('reference/Full151Audit.lean.txt'))[1]),5))
rewrites={};mismatches=[]
def walk(a,b,path=()):
 if a==b:return
 if isinstance(a,tuple) and len(a)==3 and a[0]=='app' and a[1][0]=='id' and isinstance(b,tuple) and b[0] in ['bin','quant']:
  key=repr(a)
  if key in rewrites and rewrites[key]['expanded']!=b:raise ValueError('inconsistent expansion')
  rewrites[key]={'name':a[1][1],'source':a,'expanded':b};return
 if type(a)==type(b) and isinstance(a,tuple) and len(a)==len(b):
  for i,(x,y) in enumerate(zip(a,b)):walk(x,y,path+(i,))
 else:mismatches.append({'path':path,'source':repr(a)[:400],'literal':repr(b)[:400]})
walk(source,literal)
def rewrite(x):
 if not isinstance(x,tuple):return x
 key=repr(x)
 if key in rewrites:return rewrites[key]['expanded']
 return tuple(rewrite(y) for y in x)
current=norm(expand(parse('FullSixRowConclusion t d L')))
expected=norm(parse(ns['DA']['full_quantified_exact_iff'].split(':=',1)[0].split('↔',1)[1]))
actual=rewrite(current)
def first(a,b,path=()):
 if a==b:return None
 if type(a)==type(b) and isinstance(a,tuple) and len(a)==len(b):
  for i,(x,y) in enumerate(zip(a,b)):
   d=first(x,y,path+(i,))
   if d:return d
 return {'path':path,'left':repr(a)[:600],'right':repr(b)[:600]}
result={'alias_count':len(rewrites),'aliases':[{'name':v['name'],'source_sha256':hashlib.sha256(k.encode()).hexdigest(),'expanded_sha256':hashlib.sha256(repr(v['expanded']).encode()).hexdigest()} for k,v in rewrites.items()],'parent_unmapped_mismatches':mismatches[:10],'full_current_literal_matches':actual==expected,'first_current_difference':first(actual,expected)}
(P/'EXACT_PARENT_ALIAS_EXPANSIONS.json').write_text(json.dumps(list(rewrites.values()),indent=2)+'\n')
(P/'EXPANSION_DIAGNOSTIC_RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'alias_count':len(rewrites),'aliases':[v['name'] for v in rewrites.values()],'parent_unmapped_mismatches':len(mismatches),'full_current_literal_matches':actual==expected,'first_current_difference':first(actual,expected)},indent=2))
