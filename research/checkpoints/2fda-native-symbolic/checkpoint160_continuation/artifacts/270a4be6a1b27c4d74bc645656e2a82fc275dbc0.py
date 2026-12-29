from pathlib import Path
import re,json,hashlib
B=Path('/dev/shm/p196_2fda_native149/recovered158-construction/sources/P196/Agent124ForwardInvariant')
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
defs={};source_pins={}
for n in ['A124W3Tree.lean','A124W3Data000.lean','A124W3Data001.lean']:
 raw=(B/n).read_bytes();source_pins[n]=pin(raw)
 for name,term in re.findall(r'^def (\w+) : CodeTree := (.+)$',raw.decode(),re.M):defs[name]=term
assert source_pins == json.loads("{\"A124W3Tree.lean\":{\"blob\":\"46db660016cf59b08212b170d08a1fcf6f1dd273\",\"sha256\":\"c6c129d427e2b87fa3a17ed5951d3918ec5c33def5e8bac2599a3f8f7c81d0a6\",\"bytes\":774},\"A124W3Data000.lean\":{\"blob\":\"e67df34f67fd8800f7549e0733b242be34324fb2\",\"sha256\":\"a187a2ca29a66df8b9c0946d13723c4afa374835651cd46b790932296718a7d6\",\"bytes\":47093},\"A124W3Data001.lean\":{\"blob\":\"e8fc3151f65252daa0b29411f66444c55aeef128\",\"sha256\":\"4cfd2e35e2983b66b6671ca070975994ed5022237fbcd29dd9316b75ec73aeae\",\"bytes\":48686}}")
cache={}
def parse(name):
 if name in cache:return cache[name]
 toks=re.findall(r'\.node|\.empty|\(|\)|[A-Za-z0-9_]+',defs[name]);i=0
 def one():
  nonlocal i
  t=toks[i];i+=1
  if t=='(':
   x=one();assert toks[i]==')';i+=1;return x
  if t=='.empty':return None
  if t=='.node':
   k=int(toks[i]);r=int(toks[i+1]);i+=2
   l=one();rr=one();return (k,r,l,rr)
  assert t in defs,t
  return t
 x=one();assert i==len(toks)
 cache[name]=x;return x
def lookup(code):
 x='fset';path=[]
 while True:
  if isinstance(x,str):path.append({'definition':x});x=parse(x)
  if x is None:return None,path
  k,r,l,right=x;path.append({'node_key':k,'comparison':'equal' if code==k else 'left' if code<k else 'right'})
  if code==k:return r,path
  x=l if code<k else right
rows=[]
for w in [[9,9,0],[9,9,5]]:
 c=1
 for a in w:c=19*c+a
 value,path=lookup(c);rows.append({'word':w,'wordCode':c,'lookup':{'some':value} if value is not None else None,'exact_tree_path':path})
out={'schema':'p196.root.nine-nine-boundary.exact-forward-fset-two-word-lookup.v1','scope':'Two exact forward-set lookups only; no inverse search or new finite census. No Lean invocation.','source_pins':source_pins,'wordCode_definition':'foldl (fun code digit => 19*code+digit) 1','results':rows,'lookup_defining_source':'P196.Agent117P2641.Agent124CodeCert','interpretation':'Presence does not prove actual reachability; absence, if any, would need the exact forward invariant age/witness interface before use.'}
raw=(json.dumps(out,indent=2)+'\n').encode();dest=Path('/workspace/scratch/p196-manager365-native-recovery/recovered159-root/nine-nine-forward-fset-lookup.json')
with dest.open('xb') as f:f.write(raw)
print(json.dumps({'pin':pin(raw),'results':rows}))

