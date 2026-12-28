from pathlib import Path
import re,json,hashlib
r=Path(__file__).resolve().parent;module='UpperTenSmallPhaseSuccessor';parent=Path('/home/agent/uniform-upper-ten-eleven-zero-small-return-0001')
oldname='same_u26_nine_one_fourteen_upper_ten_eleven_zero_small_return';name='same_u26_nine_one_fourteen_upper_ten_small_phase_successor';old=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())[oldname]
def split(h):
 depth=0
 for j,c in enumerate(h):
  depth+=(c=='(')-(c==')')
  if c==':'and depth==0:return h[:j],h[j+1:].strip()
 raise ValueError('No top-level type colon')
prelude=(r/'SOURCE_PREFIX.lean.txt').read_text();scalars=(r/'SCALARS.lean.txt').read_text();generics=[(r/n).read_text()for n in ['OFFSET_GENERIC.lean.txt','LOWER_GENERIC.lean.txt']]
headers=[g.split(' := by',1)[0]for g in generics]
selfsrc=Path('/workspace/scratch/root64-normal-one-fourteen-next-ancestor-0001/NormalOneFourteenNextAncestor.lean').read_text();st=selfsrc.index('theorem same_self_matched_low_zero_successor');selfheader=selfsrc[st:selfsrc.index(' := by',st)]
def at36(s):
 s=re.sub(r'\bi\b','36',s)
 return s
selfgoal=at36(split(selfheader)[1]);offsetgoal=at36(split(headers[0])[1]);lowergoal=at36(split(headers[1])[1])
added='(P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →\n    ((37 < V ∧ Matched A V 36 (P 36) ∧\n    ('+selfgoal+')) ∨\n    (37 < V ∧ ∃ base, base ≤ 2 ∧ P 36 = base + 2 ∧ Matched A V 36 base ∧\n    ('+offsetgoal+')) ∨\n    (Q U L 35 = 16 ∧ U 36 = 11 ∧ P 36 = 1 ∧ LowerMismatch A V 36 ∧\n    ('+lowergoal+'))))'
(r/'ADDED_CONCLUSION.lean.txt').write_text(added+'\n')
ap,ac=split(old['header']);lp,lc=split(old['literal_audit_header']);actual_header=ap.replace(oldname,name)+':\n    ('+ac+') ∧\n    '+added
actual=(r/'ACTUAL_PROOF.lean.txt').read_text().replace('PREVIOUS_APPLICATION',oldname+' '+' '.join(old['argument_names']))
names=[re.search(r'theorem (\w+)',h)[1]for h in headers]
source=prelude+'\n'+scalars+'\n'+'\n'.join(generics)+'\n'+actual_header+actual+'\n'+''.join('#print axioms '+n+'\n'for n in names+[name])+'end P196.Research.'+module+'\n';(r/(module+'.lean')).write_text(source)
definitions={}
for txt,nms in [(Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean').read_text(),['Matched']),(Path('/home/agent/uniform-ancestor-phase-closure-0001/ActualAncestorPhaseClosure.lean').read_text(),['LowerMismatch','UpperMismatch'])]:
 for nm in nms:
  start=txt.index('def '+nm+' ');end=re.search(r'\n(?:private theorem|theorem|def |end |#print)',txt[start+1:]);decl=txt[start:start+1+end.start()].strip();sig,bod=decl.split(': Prop :=',1);params=[]
  for gr in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',sig):params+=gr.split()
  definitions[nm]={'parameters':params,'body':bod.strip(),'declaration':decl}
def expand(text):
 for nm in ['LowerMismatch','UpperMismatch','Matched']:
  d=definitions[nm]
  while(m:=re.search(r'\b'+nm+r'\b',text)):
   pos=m.end();args=[]
   for _ in d['parameters']:
    while text[pos].isspace():pos+=1
    begin=pos
    if text[pos]=='(':
     depth=1;pos+=1
     while depth:depth+=(text[pos]=='(')-(text[pos]==')');pos+=1
    else:
     atom=re.match(r'[A-Za-z_][A-Za-z0-9_]*|[0-9]+',text[pos:]);assert atom;pos+=len(atom[0])
    args.append(text[begin:pos])
   vals=dict(zip(d['parameters'],args));body=re.sub(r'\b(?:'+'|'.join(map(re.escape,d['parameters']))+r')\b',lambda x:vals[x[0]],d['body']);text=text[:m.start()]+'('+body+')'+text[pos:]
 return text
actual_literal=lp.replace(oldname,name)+':\n    ('+lc+') ∧\n    '+expand(added)
opens=prelude.split('namespace P196.Research.'+module+'\n')[1].split('private theorem row_bit')[0];audit='import '+module+'\n'+opens+'open P196.Research.'+module+'\n\n';records=[]
for n,h,l,args in [(nm,h,expand(h),[v for gr in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',split(h)[0])for v in gr.split()])for nm,h in zip(names,headers)]+[(name,actual_header,actual_literal,old['argument_names'])]:
 compact=h[len('theorem '+n):];expanded=l[len('theorem '+n):];audit+='example'+compact+' :=\n  '+n+' '+' '.join(args)+'\n\nexample'+expanded+' :=\n  '+n+' '+' '.join(args)+'\n\n#print axioms '+n+'\n\n';records.append({'name':n,'compact':compact,'expanded':expanded,'arguments':args})
audit_repair=json.loads((r/'AUDIT_ELABORATION_CORRECTION.json').read_text())
op=audit_repair['operation'];at=op['offset'];assert audit[at:at+len(op['before'])]==op['before'];audit=audit[:at]+op['after']+audit[at+len(op['before']):]
(r/(module+'Audit.lean')).write_text(audit)
(r/'PUBLIC_INTERFACES.json').write_text(json.dumps({x['name']:{'header':'theorem '+x['name']+x['compact'],'literal_audit_header':'theorem '+x['name']+x['expanded'],'argument_names':x['arguments']}for x in records},indent=2)+'\n');(r/'LITERAL_TYPE_EXPANSION.json').write_text(json.dumps({'definitions':definitions,'theorems':records},indent=2)+'\n')
(r/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'schema':1,'parent_commit':'fcaf66a6ff41ca6553517a66da4c883b60d7cbe1','parent_source':str(parent/'UpperTenElevenZeroSmallReturn.lean'),'parent_name':oldname,'parent_header':old['header'],'parent_literal_header':old['literal_audit_header'],'entire_parent_conclusion':ac,'entire_expanded_parent_conclusion':lc,'exact_telescope':ap[len('theorem '+oldname):],'argument_names':old['argument_names'],'actual_argument_count':len(old['argument_names']),'new_actual_hypotheses':0,'added_implication':added,'self_matched_public_supplier':selfheader},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'UpperTenElevenZeroSmallReturn.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest()
for path,h in deps.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==h
lines=(parent/'verify_three_stages.py').read_text().splitlines()
for j,line in enumerate(lines):
 if line.startswith('dependency_objects = '):lines[j]='dependency_objects = '+repr(deps)
 if line.startswith('module = '):lines[j]='module = '+repr(module)
 if line.startswith("env['LEAN_PATH'] = "):lines[j]="env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(list(dict.fromkeys(str(Path(p).parent)for p in deps if '/accepted63_objects/'not in p))+['/home/agent/uniform_six_native_prep_0001/accepted63_objects'])+", str(foundation_root), str(runtime/'lean4/lib/lean')])"
driver='\n'.join(lines)+'\n';driver=driver.replace('assert len(groups)==4','assert len(groups)==6');(r/'verify_three_stages.py').write_text(driver);(r/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'argument_counts':[len(x['arguments'])for x in records],'dependencies':len(deps)}))
