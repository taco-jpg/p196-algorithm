from pathlib import Path
import re,json
root=Path(__file__).resolve().parent
module='ZeroNineSeventeenExit'
source=(root/(module+'.lean')).read_text()
seven=Path('/workspace/scratch/uniform-future-nine-seven-transition-0001/FutureNineSevenTransition.lean').read_text()
frame=Path('/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.lean').read_text()
ports=Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean').read_text()
transition=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/FutureNineTwoTransition.lean').read_text()
entry=Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean').read_text()
four=Path('/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.lean').read_text()
twelve=Path('/workspace/scratch/uniform-twelve-state-exit-0001/TwelveStateExitRestriction.lean').read_text()
ancestor=Path('/home/agent/uniform-ancestor-phase-closure-0001/ActualAncestorPhaseClosure.lean').read_text()
seventeen=Path('/home/agent/uniform-seventeen-nine-base-bound-0001/SeventeenNineBaseBound.lean').read_text()
definitions={}
for text,names in [(seventeen,['SeventeenNextRows']),(ancestor,['AncestorPhase','LowerMismatch','UpperMismatch']),(twelve,['TwelveNextRows']),(four,['StateFrame']),(entry,['NextRows']),(transition,['FourFrame','TwoNextRows']),(ports,['Matched','CarryTransfer','TwoPorts','SevenPorts']),(seven,['RunFrame']),(frame,['Frame'])]:
 for name in names:
  start=text.index('def '+name+' '); end=re.search(r'\n(?:private theorem|theorem|def |end |#print)',text[start+1:])
  decl=text[start:start+1+end.start()].strip() if end else text[start:].strip()
  signature,body=decl.split(': Prop :=',1)
  params=[]
  for group in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',signature):params+=group.split()
  definitions[name]={'parameters':params,'body':body.strip(),'declaration':decl}
def expand(text):
 for name in ['SeventeenNextRows','AncestorPhase','LowerMismatch','TwelveNextRows','StateFrame','NextRows','TwoNextRows','FourFrame','TwoPorts','SevenPorts','UpperMismatch','Matched','CarryTransfer','RunFrame','Frame']:
  d=definitions[name]
  while (m:=re.search(r'\b'+name+r'\b',text)):
   pos=m.end();args=[]
   for _ in d['parameters']:
    while text[pos].isspace():pos+=1
    begin=pos
    if text[pos]=='(':
     depth=1;pos+=1
     while depth:
      if text[pos]=='(':depth+=1
      elif text[pos]==')':depth-=1
      pos+=1
    else:
     atom=re.match(r'[A-Za-z_][A-Za-z0-9_]*|[0-9]+',text[pos:]);assert atom,(name,text[pos:pos+50]);pos+=len(atom.group())
    args.append(text[begin:pos])
   values=dict(zip(d['parameters'],args))
   body=re.sub(r'\b(?:'+ '|'.join(map(re.escape,d['parameters']))+r')\b',lambda x:values[x.group()],d['body'])
   text=text[:m.start()]+'('+body+')'+text[pos:]
 return text
names=re.findall(r'^theorem ([A-Za-z0-9_]+)',source,re.M)
audit='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition\nopen P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition\nopen P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit P196.Research.TwelveStateExitRestriction P196.Research.TwelveSixPortExclusion P196.Research.TwelveThreeRowSupport P196.Research.LowNineSevenTransition P196.Research.SeventeenNineBaseBound P196.Research.ActualAncestorPhaseClosure P196.Research.ZeroNineSeventeenExit\nset_option autoImplicit false\nset_option Elab.async false\n\n'
records=[]
for name in names:
 start=source.index('theorem '+name)+len('theorem '+name);end=source.index(' := by',start);header=source[start:end]
 args=[]
 for group in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',header):args+=group.split()
 expanded=expand(header)
 audit+='example'+header+' := '+name+' '+' '.join(args)+'\n\n'
 audit+='example'+expanded+' := '+name+' '+' '.join(args)+'\n\n'
 audit+='#print axioms '+name+'\n\n'
 records.append({'name':name,'compact':header,'expanded':expanded,'arguments':args})
(root/(module+'Audit.lean')).write_text(audit)
(root/'LITERAL_TYPE_EXPANSION.json').write_text(json.dumps({'definitions':definitions,'theorems':records},indent=2)+'\n')
print(json.dumps({'public_theorems':len(names),'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode())}))
