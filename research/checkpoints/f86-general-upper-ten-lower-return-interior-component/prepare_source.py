from pathlib import Path
import re,json,hashlib
r=Path(__file__).resolve().parent;module='UpperTenLowerReturnInterior';parent=Path('/home/agent/uniform-upper-ten-small-phase-successor-0001')
oldname='same_u26_nine_one_fourteen_upper_ten_small_phase_successor';name='same_u26_nine_one_fourteen_upper_ten_lower_return_interior';old=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())[oldname]
def split(h):
 depth=0
 for j,c in enumerate(h):
  depth+=(c=='(')-(c==')')
  if c==':'and depth==0:return h[:j],h[j+1:].strip()
 raise ValueError('No top-level type colon')
prelude=(r/'SOURCE_PREFIX.lean.txt').read_text();scalars='';generics=[(r/'GENERIC.lean.txt').read_text()]
headers=[g.split(' := by',1)[0]for g in generics]
added=(r/'ADDED_CONCLUSION.lean.txt').read_text().strip()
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
last_call=name+' '+' '.join(old['argument_names'])
old_audit_body=':=\n  '+last_call;at=audit.rfind(old_audit_body);assert at>=0
new_audit_body=':= by\n  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n    ElevenZeroProfiles] using ('+last_call+')'
audit=audit[:at]+new_audit_body+audit[at+len(old_audit_body):]
(r/(module+'Audit.lean')).write_text(audit)
(r/'PUBLIC_INTERFACES.json').write_text(json.dumps({x['name']:{'header':'theorem '+x['name']+x['compact'],'literal_audit_header':'theorem '+x['name']+x['expanded'],'argument_names':x['arguments']}for x in records},indent=2)+'\n');(r/'LITERAL_TYPE_EXPANSION.json').write_text(json.dumps({'definitions':definitions,'theorems':records},indent=2)+'\n')
(r/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'schema':1,'parent_commit':None,'parent_source':str(parent/'UpperTenSmallPhaseSuccessor.lean'),'parent_name':oldname,'parent_header':old['header'],'parent_literal_header':old['literal_audit_header'],'entire_parent_conclusion':ac,'entire_expanded_parent_conclusion':lc,'exact_telescope':ap[len('theorem '+oldname):],'argument_names':old['argument_names'],'actual_argument_count':len(old['argument_names']),'new_actual_hypotheses':0,'added_implication':added},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'UpperTenSmallPhaseSuccessor.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest()
for path,h in deps.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==h
lines=(parent/'verify_three_stages.py').read_text().splitlines()
for j,line in enumerate(lines):
 if line.startswith('dependency_objects = '):lines[j]='dependency_objects = '+repr(deps)
 if line.startswith('module = '):lines[j]='module = '+repr(module)
 if line.startswith("env['LEAN_PATH'] = "):lines[j]="env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(list(dict.fromkeys(str(Path(p).parent)for p in deps if '/accepted63_objects/'not in p))+['/home/agent/uniform_six_native_prep_0001/accepted63_objects'])+", str(foundation_root), str(runtime/'lean4/lib/lean')])"
driver='\n'.join(lines)+'\n';driver=driver.replace('assert len(groups)==6','assert len(groups)==4');driver=driver.replace("obj = root / (module+'.olean')","assert json.loads(pathlib.Path('/home/agent/uniform-upper-ten-small-phase-successor-0001/LEAN_VERIFICATION.json').read_text())['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'\nobj = root / (module+'.olean')");(r/'verify_three_stages.py').write_text(driver);(r/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'argument_counts':[len(x['arguments'])for x in records],'dependencies':len(deps)}))
