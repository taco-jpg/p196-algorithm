from pathlib import Path
import json,re,hashlib

P=Path(__file__).resolve().parent
MODULE='P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn'
SOURCE_NAME='OneLowTwoBackBaseOneStopReturn.lean.txt'
def read(n): return (P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(n,s): (P/n).write_text(s)
def jsave(n,x): write(n,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def binders(t):
 names=[];i=0
 while i<len(t):
  if t[i] not in '({': i+=1;continue
  opening=t[i];closing=')' if opening=='(' else '}';a=i;depth=1;i+=1
  while depth:
   if t[i]==opening: depth+=1
   if t[i]==closing: depth-=1
   i+=1
  inner=t[a+1:i-1];depth=0
  for k,ch in enumerate(inner):
   if ch in '([{':depth+=1
   if ch in ')]}':depth-=1
   if ch==':' and depth==0:names+=inner[:k].strip().split();break
 return names
def split_type(t):
 depth=0
 for k,ch in enumerate(t):
  if ch in '([{':depth+=1
  if ch in ')]}':depth-=1
  if ch==':' and depth==0:return t[:k].rstrip(),t[k+1:].strip()
 raise ValueError('missing type separator')
def theorem(s,n):
 m=re.search(r'(?m)^theorem '+re.escape(n)+r'\b',s);assert m,n
 end=s.index(':= by',m.end());return s[m.end():end].rstrip()
def definitions(s):
 out={}
 for m in re.finditer(r'(?m)^def (\w+)\b',s):
  tail=s[m.end():];end=re.search(r'\n(?=(?:def|private theorem|theorem|end)\b)',tail)
  declaration=tail[:end.start()] if end else tail
  args,body=declaration.split(': Prop :=',1)
  out[m[1]]={'parameters':binders(args),'body':body.strip()}
 return out
def alpha_defs(defs):
 result={};renamings={}
 for n,d in defs.items():
  bound=list(dict.fromkeys(re.findall(r'\blet\s+([A-Za-z_][A-Za-z0-9_\']*)|[∀∃]\s+([A-Za-z_][A-Za-z0-9_\']*)',d['body'])))
  bound=[a or b for a,b in bound]
  assert not set(bound)&set(d['parameters']),(n,bound,d['parameters'])
  mapping={x:'audit_'+n+'_'+x for x in bound}
  body=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda m:mapping.get(m[0],m[0]),d['body'])
  result[n]={'parameters':d['parameters'],'body':body};renamings[n]=mapping
 return result,renamings
def arguments(s,i,count):
 out=[]
 for _ in range(count):
  while s[i].isspace():i+=1
  a=i
  if s[i]=='(':
   depth=1;i+=1
   while depth:
    if s[i]=='(':depth+=1
    if s[i]==')':depth-=1
    i+=1
  else:
   m=re.match(r'[A-Za-z_][A-Za-z0-9_\']*|\d+',s[i:]);assert m,(s[i:i+60],count);i+=len(m[0])
  out.append(s[a:i])
 return out,i
def expand(t,defs):
 used=[];pattern=re.compile(r'\b('+'|'.join(sorted(defs,key=len,reverse=True))+r')\b')
 for _ in range(3000):
  m=pattern.search(t)
  if not m:return t,used
  d=defs[m[0]];args,end=arguments(t,m.end(),len(d['parameters']));mapping=dict(zip(d['parameters'],args))
  body=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda x:'('+mapping[x[0]]+')' if x[0] in mapping else x[0],d['body'])
  t=t[:m.start()]+'('+body+')'+t[end:]
  if m[0] not in used:used.append(m[0])
 raise ValueError('definition expansion limit')

def main():
 supplier_map=[('BaseOneFourComplete','OddDeparture.lean.txt','selected_matched_one_four_following'),('BaseOneCorridorComplete','OddSevenCorridor.lean.txt','selected_odd_seven_four_corridor')]
 inherited=[];supplier_types={}
 for result_name,file_name,endpoint in supplier_map:
  typ=theorem(read('context/'+file_name),endpoint);_,result=split_type(typ)
  assert 'currentStop' not in result
  result=re.sub(r'\bi\b','currentStop',result)
  inherited.append('def '+result_name+'\n    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=\n  '+result+'\n\n')
  supplier_types[endpoint]={'context':file_name,'source_type':typ,'result_definition':result_name,'renaming':{'i':'currentStop'},'argument_names':binders(split_type(typ)[0])}
 inherited=''.join(inherited);write('InheritedDefinitions.lean.inc',inherited)
 fragments=['Header.lean.inc','InheritedDefinitions.lean.inc','Definitions.lean.inc','PrivateProof.lean.inc','PublicPoint.lean.inc']
 source=''.join(read(n) for n in fragments)+'end '+MODULE+'\n';write(SOURCE_NAME,source)
 root=json.loads(read('context/OddSevenConstruction.json'))
 external={**root['source_definitions'],**definitions(read('context/NineCorridor.lean.txt'))}
 own=definitions(inherited+read('Definitions.lean.inc'))
 all_defs={**external,**own};audit_defs,renamings=alpha_defs(all_defs)
 examples=[];endpoints=[]
 for m in re.finditer(r'(?m)^theorem (\w+)\b',source):
  n=m[1];typ=theorem(source,n);args,result=split_type(typ);names=binders(args)
  full_args,used_args=expand(args,audit_defs);full_result,used_result=expand(result,audit_defs)
  used=list(dict.fromkeys(used_args+used_result))
  expanded=full_args+' :\n    '+full_result
  example='example'+expanded+' := by\n  exact '+MODULE+'.'+n+' '+' '.join(names)+'\n'
  endpoints.append({'name':n,'fully_qualified_name':MODULE+'.'+n,'argument_count':len(names),'argument_names':names,'source_type':typ,'expanded_type':expanded,'unfolded_definitions':used,'complete_audit_example':example});examples.append(example)
 opens='\n'.join(re.findall(r'(?m)^open .+$',source))+'\n'
 audit='import '+MODULE+'\n\n'+opens+'open '+MODULE+'\nset_option autoImplicit false\n\n'+'\n'.join(examples)+'\n'+''.join('#print axioms '+e['fully_qualified_name']+'\n' for e in endpoints)
 write('ImportedAudit.lean.txt',audit)
 jsave('ENDPOINTS.json',{'module':MODULE,'source':pin(source),'audit':pin(audit),'imports':re.findall(r'(?m)^import (.+)$',source),'full_endpoint_count':len(endpoints),'endpoints':endpoints,'status':'SOURCE_ONLY_NATIVE_PENDING'})
 jsave('CONSTRUCTION.json',{'module':MODULE,'source':pin(source),'audit':pin(audit),'source_fragments':fragments,'supplier_types':supplier_types,'external_definitions':external,'own_definitions':own,'audit_definitions':audit_defs,'audit_local_binder_renamings':renamings})
 print(json.dumps({'source':pin(source),'audit':pin(audit),'argument_counts':[x['argument_count'] for x in endpoints]}))
if __name__=='__main__': main()
