from pathlib import Path
import json,re,hashlib

P=Path(__file__).resolve().parent
MODULE='P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn'
PARENT='P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn'
def read(n):return (P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(n,s):(P/n).write_text(s)
def jsave(n,x):write(n,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def binders(t):
 names=[];i=0
 while i<len(t):
  if t[i] not in '({':i+=1;continue
  a=i;close=')' if t[i]=='(' else '}';opening=t[i];depth=1;i+=1
  while depth:
   if t[i]==opening:depth+=1
   if t[i]==close:depth-=1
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
 raise ValueError('type has no separator')
def definitions(s):
 defs={}
 for m in re.finditer(r'(?m)^def (\w+)\b',s):
  tail=s[m.end():];e=re.search(r'\n(?=(?:def|private theorem|theorem|end)\b)',tail);d=tail[:e.start()] if e else tail
  args,body=d.split(': Prop :=',1);defs[m[1]]={'parameters':binders(args),'body':body.strip()}
 return defs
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
   m=re.match(r'[A-Za-z_][A-Za-z0-9_\']*|\d+',s[i:]);assert m;i+=len(m[0])
  out.append(s[a:i])
 return out,i
def expand(t,defs):
 used=[];pat=re.compile(r'\b('+'|'.join(sorted(defs,key=len,reverse=True))+r')\b')
 for _ in range(1000):
  m=pat.search(t)
  if not m:return t,used
  d=defs[m[0]];args,end=arguments(t,m.end(),len(d['parameters']));mapping=dict(zip(d['parameters'],args))
  body=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda x:'('+mapping[x[0]]+')' if x[0] in mapping else x[0],d['body'])
  t=t[:m.start()]+'('+body+')'+t[end:]
  if m[0] not in used:used.append(m[0])
 raise ValueError('expansion did not terminate')

COMPLETE='P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete'
parent_meta=json.loads(read('context/ParentEndpoints.json'))
parent_construction=json.loads(read('context/ParentConstruction.json'))
parent_args,_=split_type(parent_meta['endpoints'][1]['source_type'])
selected='theorem selected_eight_three_seven_nine_ten_links\n'+parent_args+' :\n    SevenNineTenSelectedProgress e u E L start i selected := by\n'+read('SelectedProof.lean.inc')+'\n'
write('PublicSelected.lean.inc',selected)
opens='open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n'
for n in ['OneLowTwoBackBoundary','OneLowTwoBackEightDeparture','OneLowTwoBackThreeAdvance','OneLowTwoBackThreeFourNine','OneLowTwoBackSevenAdvance','OneLowTwoBackSevenFourReturn','ElevenFiveFourMirroredPairedFirstExit','ElevenFiveFourMirroredOneOneOneFourteen','ElevenFiveFourMirroredZeroOneOneComplete']:
 opens+='open P196.Direct196Nongrowth.'+n+'\n'
header='import '+PARENT+'\nimport '+COMPLETE+'\n\n/-! SAME U7 return: retain the original32 caller and attach existing point tables.\nThe two original-prefix carry facts are distinct; both are supplied explicitly.\nNo historical OneTenZeroNextRows context or unconditional loop is inferred. -/\nnamespace '+MODULE+'\n'+opens+'set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
helpers=json.loads(read('COPIED_HELPERS.json'))
parts=['SupplierDefinitions.lean.inc','Definitions.lean.inc','OriginalGuards.lean.inc','Private.lean.inc','PublicFifteen.lean.inc','PublicPhysical.lean.inc','PublicSelected.lean.inc']
source=header+read(parts[0])+'\n'+read(parts[1])+'\n'+''.join(helpers.values())+''.join(read(n)+'\n' for n in parts[2:])+'end '+MODULE+'\n'
write('OneLowTwoBackSevenNineTenReturn.lean.txt',source)
own_defs={**definitions(read('SupplierDefinitions.lean.inc')),**definitions(read('Definitions.lean.inc'))}
external={**parent_construction['external_definitions'],**parent_construction['own_definitions'],**definitions(read('context/OneOneOneFourteen.lean.txt')),**definitions(read('context/CompleteR1.lean.txt'))}
all_defs={**external,**own_defs}
examples=[];endpoints=[]
for m in re.finditer(r'(?m)^theorem (\w+)\b',source):
 n=m[1];end=source.index(':= by',m.end());typ=source[m.end():end].rstrip();args,res=split_type(typ);names=binders(args);full,used_result=expand(res,all_defs);expanded_args,used_args=expand(args,all_defs);used=list(dict.fromkeys(used_args+used_result))
 example='example'+expanded_args+' :\n    '+full+' := by\n  simpa only ['+','.join(used)+'] using ('+MODULE+'.'+n+' '+' '.join(names)+')\n'
 examples.append(example);endpoints.append({'name':n,'fully_qualified_name':MODULE+'.'+n,'argument_count':len(names),'argument_names':names,'source_type':typ,'expanded_type':expanded_args+' :\n    '+full,'unfolded_definitions':used,'complete_audit_example':example})
audit='import '+MODULE+'\n\n'+opens+'open '+MODULE+'\nset_option autoImplicit false\n\n'+'\n'.join(examples)+'\n'+''.join('#print axioms '+e['fully_qualified_name']+'\n' for e in endpoints)
write('ImportedAudit.lean.txt',audit)
jsave('ENDPOINTS.json',{'module':MODULE,'source':pin(source),'audit':pin(audit),'imports':[PARENT,COMPLETE],'full_endpoint_count':len(endpoints),'endpoints':endpoints,'status':'SOURCE_ONLY_NATIVE_PENDING'})
jsave('CONSTRUCTION.json',{'module':MODULE,'header':header,'ordered_parts':parts,'part_pins':{n:pin(read(n)) for n in parts},'copied_helpers':helpers,'external_definitions':external,'own_definitions':own_defs,'parent_arguments':parent_args,'source':pin(source),'audit':pin(audit)})
print(json.dumps({'source':pin(source),'audit':pin(audit),'arguments':[e['argument_count'] for e in endpoints]},ensure_ascii=False))
