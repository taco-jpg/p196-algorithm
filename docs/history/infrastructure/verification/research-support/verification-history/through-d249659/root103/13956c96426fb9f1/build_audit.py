from pathlib import Path
import re,json,hashlib
W=Path(__file__).resolve().parent
def pin(data):
 return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())
def block(s,kind,name):
 start=s.index(kind+' '+name);tail=s[start:]
 end=re.search(r'\n(?=theorem |def |private theorem |private def |/--|#print|end )',tail)
 return tail[:end.start() if end else len(tail)].rstrip()
out={}
for module in ['BSixFourteenFifteenFourthSelected','BThirteenNineElevenFourthSelected']:
 s=(W/f'{module}.lean').read_text();ns='Direct196Overflow.'+module
 header=s.split('namespace '+ns+'\n',1)[1].split('set_option autoImplicit',1)[0]
 a=f'import P196.Direct196Overflow.{module}\n\nnamespace {ns}Audit\n'+header+f'open {ns}\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 1000000\n\n'
 types={};defs={}
 for name in re.findall(r'^theorem (\w+)',s,re.M):
  b=block(s,'theorem',name);h=b.split(':=',1)[0].rstrip();body=h[len('theorem '+name):].strip();at=body.rfind(' :')
  args=body[:at];result=body[at+2:].strip()
  args=re.sub(r'\((history|room|can|head) :',r'(_\1 :',args)
  assertion=f'example : ∀ {args},\n    {result} :=\n  {ns}.{name}\n\n'
  a+=assertion;types[name]=dict(header=h,audit_assertion=assertion)
 for name in re.findall(r'^def (\w+)',s,re.M):
  rhs=block(s,'def',name).split(':=',1)[1].strip()
  sig=f'#check ({ns}.{name} : Nat → Nat → (Nat → Nat) → Prop)\n\n'
  body=f'example (t n : Nat) (d : Nat → Nat) :\n  {ns}.{name} t n d =\n  ({rhs}) := rfl\n\n'
  a+=sig+body;defs[name]=dict(rhs=rhs,signature=sig,audit_body=body)
 a+='\n'.join(re.findall(r'^#print axioms .+$',s,re.M))+f'\nend {ns}Audit\n'
 (W/f'{module}.full2.audit.lean').write_text(a)
 out[module]=dict(source=pin(s.encode()),audit=pin(a.encode()),full_types=types,predicates=defs)
(W/'public_types.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:dict(source=v['source'],audit=v['audit'])for k,v in out.items()},indent=2))
