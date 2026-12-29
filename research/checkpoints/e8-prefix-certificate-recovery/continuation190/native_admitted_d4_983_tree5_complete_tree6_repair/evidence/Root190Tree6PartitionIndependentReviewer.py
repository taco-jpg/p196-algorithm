from pathlib import Path
import hashlib,json,re
P=Path('/workspace/scratch/e8e69f9d0f3e/local-tree6-helpers01')
m=json.loads((P/'MATERIALIZATION.json').read_text())
original=(P/'inputs/Depth6.original.lean').read_bytes()
checks=[]
def check(name,value):
 checks.append({'check':name,'pass':bool(value)})
 assert value,name
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
check('Original complete source identity',pin(original)=={'git_blob':'e7c0899e610f7ef3ac8fbfa860aa0fecbc087dac','bytes':1644889,'sha256':'68e830861715cf593ef69940472ae1601704071fc351d983d90dd73e405f8861'})
rows=m['source_order'];check('Exactly95 helper definitions plus original facade',len(rows)==96 and all(x['definition_only'] and not x['endpoints'] for x in rows[:95]) and len(rows[-1]['endpoints'])==5)
def count_tree(b):
 tokens=re.findall(rb'Tree\.(?:keep|skip|join)|[()]|[0-9]+|[^\s()]+',b)
 def parse(i):
  t=tokens[i]
  if t==b'(':
   v,j=parse(i+1);assert tokens[j]==b')';return v,j+1
  if t in (b'Tree.keep',b'Tree.skip'):
   n=int(tokens[i+1]);return (n,n if t==b'Tree.keep' else 0,1,1),i+2
  assert t==b'Tree.join',t
  l,j=parse(i+1);r,k=parse(j)
  return (l[0]+r[0],l[1]+r[1],l[2]+r[2],max(l[3],r[3])+1),k
 value,end=parse(0);assert end==len(tokens)
 return value
bodies={};spans=[];details=[]
for i,r in enumerate(rows[:95]):
 b=(P/'sources'/r['relative']).read_bytes();tag=r['short'];ns=r['definition'].removesuffix('.value')
 check(tag+': source identity',pin(b)==r['source_pin'])
 match=re.search(rb'^def value : Tree ([0-9]+) ([0-9]+) :=\n  ',b,re.M);assert match
 body=b[match.end():b.rfind(('\n\nend '+ns+'\n').encode())]
 check(tag+': complete transparent source form',b==(('import P196.RetainedIntervalTree\n\n/-! Transparent typed subtree of the unchanged original depth-six retained tree. -/\nnamespace '+ns+'\n\nopen P196.RetainedIntervalTree\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 1000\nset_option maxHeartbeats 12000000\n\ndef value : Tree '+str(r['n'])+' '+str(r['k'])+' :=\n  ').encode()+body+('\n\nend '+ns+'\n').encode()))
 counts=count_tree(body)
 check(tag+': independent constructor type',counts[:2]==(r['n'],r['k']) and int(match[1])==counts[0] and int(match[2])==counts[1])
 check(tag+': original literal subtree bytes',body==original[r['original_start_byte']:r['original_end_byte']] and len(body)==r['original_bytes'] and hashlib.sha256(body).hexdigest()==r['original_sha256'])
 check(tag+': bounded constructor work',counts[2]==r['terminal_nodes'] and counts[2]<=1024 and counts[3]==r['height'])
 bodies[r['reference'].encode()]=body;spans.append((r['original_start_byte'],r['original_end_byte']))
 details.append({'module':r['module'],'source':pin(b),'n':counts[0],'k':counts[1],'terminals':counts[2],'height':counts[3]})
check('Original literal intervals are strictly ordered and disjoint',all(spans[i][1]<=spans[i+1][0] for i in range(94)))
r=rows[-1];facade=(P/'sources'/r['relative']).read_bytes();check('Exact concrete facade identity',pin(facade)==r['source_pin'])
prefix=''.join('import '+x['module']+'\n' for x in rows[:95]).encode()+b'\n';check('Only exact95 helper imports and one separating newline prepended',facade.startswith(prefix))
expanded=facade[len(prefix):]
for ref,body in bodies.items():
 check('Single original subtree reference: '+ref.decode(),expanded.count(ref)==1)
 expanded=expanded.replace(ref,body)
check('Complete recursive inverse equals all1644889 original bytes',expanded==original)
term_start=original.index(b'def tree :')
term_start=original.index(b':=\n  ',term_start)+len(b':=\n  ')
term_end=original.index(b'\n\ndef kept',term_start)
whole=count_tree(original[term_start:term_end])
check('Independent complete original tree type',whole[:2]==(701955,40603))
check('Independent original terminal count',whole[2]==62664)
check('Every95 helper uses only the already-admitted standard tree API',all(x['imports']==['P196.RetainedIntervalTree'] for x in rows[:95]))
names={x['module'] for x in rows};check('Unique source/module paths',len(names)==96 and len({x['relative'] for x in rows})==96)
check('No new source contains forbidden placeholders or new axioms',all(not re.search(rb'\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque)\s',(P/'sources'/x['relative']).read_bytes(),re.M) for x in rows))
out={'schema':'p196.root190.tree6-partition-independent-source-review.v1','status':'EXACT_ORIGINAL_SOURCE_PARTITION_REVIEW_PASSED_NATIVE_PENDING','original_source':pin(original),'materialization':pin((P/'MATERIALIZATION.json').read_bytes()),'facade':pin(facade),'helper_details':details,'checks':checks,'check_count':len(checks),'failed':sum(not x['pass'] for x in checks),'helpers':95,'original_public_endpoints':5,'source_bytes':sum(x['source_pin']['bytes'] for x in rows),'full_original_tree':{'n':whole[0],'k':whole[1],'terminals':whole[2],'height':whole[3]},'original_semantics_unchanged':True,'old_compile':0,'old_replay':0,'native_calls':0,'P196':'UNRESOLVED'}
(P/'ROOT_SOURCE_REVIEW.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'failed':out['failed'],'facade':out['facade'],'helpers':95,'native_calls':0}))
