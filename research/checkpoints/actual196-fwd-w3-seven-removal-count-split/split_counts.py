from pathlib import Path
import re,json,hashlib
R=Path(__file__).resolve().parent
p=R/'FwdW3SevenRemoval.lean';old=p.read_text();b=old.encode()
assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='259854898cc0588b5a53b153096b7663427fc61a'
(R/'FwdW3SevenRemoval_INITIAL.lean.txt').write_bytes(b)
base=Path('/workspace/library-files/p196-root94-provider-recovery-5c8c105226cc/stage/sources/P196/Agent124ForwardInvariant')
badwords=[[2,16,15],[5,13,11],[11,7,3],[5,13,12],[11,7,4],[11,7,5],[11,7,6]]
def code(w):
 c=1
 for x in w:c=c*19+x
 return c
bad=set(map(code,badwords));leaves={}
for name in ['A124W3Data000.lean','A124W3Data001.lean']:
 for line in (base/name).read_text().splitlines():
  match=re.match(r'def (leaf\d{4}) : CodeTree := (.*)',line)
  if match:leaves[match[1]]=list(map(int,re.findall(r'\.node\s+(\d+)',match[2])))
assert len(leaves)==16 and sum(map(len,leaves.values()))==4179
tree=(base/'A124W3Tree.lean').read_text().split('def fset : CodeTree := ',1)[1].split('\n',1)[0]
tokens=re.findall(r'\(|\)|\.node|leaf\d{4}|\d+',tree);pos=0;roots=[]
def parse():
 global pos
 t=tokens[pos];pos+=1
 if t.startswith('leaf'):return t
 assert t=='(' and tokens[pos]=='.node';pos+=1
 key=int(tokens[pos]);rank=int(tokens[pos+1]);pos+=2;left=parse();right=parse();assert tokens[pos]==')';pos+=1;roots.append(key);return (key,rank,left,right)
ast=parse();assert pos==len(tokens) and len(roots)==15 and not (set(roots)&bad)
def formula(n,arg):
 if isinstance(n,str):return 'countUnremoved '+arg+' Agent124.FwdW3.'+n
 return '('+formula(n[2],arg)+' + 1 + '+formula(n[3],arg)+')'
helpers=[];records=[]
for name,keys in sorted(leaves.items()):
 n=len(keys);r=n-len(set(keys)&bad);records.append({'leaf':name,'original':n,'remaining':r})
 for tag,arg,total in [('original','[]',n),('remaining','(bad2.map wordCode)',r)]:
  helpers.append('private theorem '+name+'_'+tag+'_count :\n    countUnremoved '+arg+' Agent124.FwdW3.'+name+'='+str(total)+' := by decide\n')
new=old
for tag,arg,total in [('original','[]',4194),('remaining','(bad2.map wordCode)',4187)]:
 pat=r'(theorem '+tag+r'_count\s*:.*? := by) decide'
 lemmas=',\n    '.join(name+'_'+tag+'_count' for name in sorted(leaves))
 replacement=r'\1\n  change '+formula(ast,arg)+'='+str(total)+'\n  simp only ['+lemmas+', Nat.reduceAdd]'
 new,n=re.subn(pat,replacement,new,count=1,flags=re.S);assert n==1
new=new.replace('theorem original_count', '\n'.join(helpers)+'\ntheorem original_count',1)
for name in ['first_layer','second_layer','original_count','remaining_count','required_targets_remain']:
 line='#print axioms P196.Actual196NongrowthAdjacency.FwdW3SevenRemoval.'+name
 new=new.replace(line+'\n','')
 pat=r'(theorem '+name+r'\s*:.*?)(\n\n)'
 new,n=re.subn(pat,lambda m:m[1]+'\n'+line+m[2],new,count=1,flags=re.S);assert n==1
oldtypes=re.findall(r'^theorem\s+(\w+)(.*?) := by',old,re.M|re.S)
newtypes=re.findall(r'^theorem\s+(\w+)(.*?) := by',new,re.M|re.S)
assert oldtypes==newtypes
p.write_text(new)
(R/'COUNT_SPLIT.json').write_text(json.dumps({'status':'SOURCE_ONLY_REVIEW_PENDING','original_source':'259854898cc0588b5a53b153096b7663427fc61a','public_types_unchanged':True,'definitions_unchanged':True,'leaf_counts':records,'root_nodes':roots,'original_attempt':'compile return-9,27.338180845999887 seconds,no object,no Lean diagnostic; cause not established','change':'32 private leaf count proofs, balanced 15-node composition, earlier unchanged axiom-print commands; no flag or gate changes'},indent=2)+'\n')
print(json.dumps({'private_count_proofs':len(helpers),'public_types_identical':len(oldtypes),'bytes':len(new.encode())}))
