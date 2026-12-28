from pathlib import Path
import ast,re,json,hashlib
r=Path(__file__).resolve().parent;module='UpperTenNextAncestor';parent=Path('/home/agent/uniform-upper-ten-refinements-0001')
ps=(parent/'UpperTenRefinements.lean').read_text();interfaces=json.loads((parent/'PUBLIC_INTERFACES.json').read_text());oldname='same_u26_nine_one_fourteen_upper_ten_refinements';old=interfaces[oldname];name='same_u26_nine_one_fourteen_upper_ten_next_ancestor'
def split(h):
 d=0
 for j,c in enumerate(h):
  if c=='(':d+=1
  elif c==')':d-=1
  elif c==':'and d==0:return h[:j],h[j+1:].strip()
 raise ValueError('colon')
prelude=(r/'SOURCE_PREFIX.lean.txt').read_text();scalars=(r/'SCALARS.lean.txt').read_text();generic=(r/'GENERIC_PROOF.lean.txt').read_text();gname='same_eight_matched_nine_next_ancestor';gh=generic.split(' := by',1)[0];gp,gc=split(gh)
ap,ac=split(old['header']);lp,lc=split(old['literal_audit_header']);added=(r/'ADDED_CONCLUSION.lean.txt').read_text().strip()
actual_header=ap.replace(oldname,name)+':\n    ('+ac+') ∧\n    '+added
actual=(r/'ACTUAL_PROOF.lean.txt').read_text().replace('PREVIOUS_APPLICATION',oldname+' '+' '.join(old['argument_names']))
source=prelude+'\n'+scalars+'\n'+generic+'\n'+actual_header+actual+'\n#print axioms '+gname+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
(r/(module+'.lean')).write_text(source)
definitions={}
for text,names in [(scalars,['EightMatchedPorts','NextUpperSupport','UpperTenNextValues']),(Path('/home/agent/uniform-ancestor-phase-closure-0001/ActualAncestorPhaseClosure.lean').read_text(),['LowerMismatch']),(Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean').read_text(),['Matched'])]:
 for nm in names:
  start=text.index('def '+nm+' ');end=re.search(r'\n(?:private theorem|theorem|def |end |#print)',text[start+1:]);decl=text[start:start+1+end.start()].strip()if end else text[start:].strip();sig,body=decl.split(': Prop :=',1);params=[]
  for group in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',sig):params+=group.split()
  definitions[nm]={'parameters':params,'body':body.strip(),'declaration':decl}
def expand(text):
 for nm in ['EightMatchedPorts','NextUpperSupport','UpperTenNextValues','LowerMismatch','Matched']:
  d=definitions[nm]
  while(match:=re.search(r'\b'+nm+r'\b',text)):
   pos=match.end();args=[]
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
     atom=re.match(r'[A-Za-z_][A-Za-z0-9_]*|[0-9]+',text[pos:]);assert atom;pos+=len(atom.group())
    args.append(text[begin:pos])
   values=dict(zip(d['parameters'],args));body=re.sub(r'\b(?:'+'|'.join(map(re.escape,d['parameters']))+r')\b',lambda x:values[x.group()],d['body']);text=text[:match.start()]+'('+body+')'+text[pos:]
 return text
alit=lp.replace(oldname,name)+':\n    ('+lc+') ∧\n    '+expand(added);glit=expand(gh)
gargs=[]
for group in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',gp):gargs+=group.split()
records=[];opens=prelude.split('namespace P196.Research.'+module+'\n')[1].split('private theorem row_bit')[0]+'open P196.Research.NormalOneFourteenWrapFilter P196.Research.UpperTenSuccessor\n'
audit='import '+module+'\n'+opens+'open P196.Research.'+module+'\n\n'
for n,h,l,args in [(gname,gh,glit,gargs),(name,actual_header,alit,old['argument_names'])]:
 assert h.startswith('theorem '+n)and l.startswith('theorem '+n),(n,l[:80]);compact=h[len('theorem '+n):];expanded=l[len('theorem '+n):]
 audit+='example'+compact+' :=\n  '+n+' '+' '.join(args)+'\n\nexample'+expanded+' :=\n  '+n+' '+' '.join(args)+'\n\n#print axioms '+n+'\n\n';records.append({'name':n,'compact':compact,'expanded':expanded,'arguments':args})
(r/(module+'Audit.lean')).write_text(audit)
(r/'LITERAL_TYPE_EXPANSION.json').write_text(json.dumps({'definitions':definitions,'theorems':records},indent=2)+'\n')
(r/'PUBLIC_INTERFACES.json').write_text(json.dumps({z['name']:{'header':'theorem '+z['name']+z['compact'],'literal_audit_header':'theorem '+z['name']+z['expanded'],'argument_names':z['arguments']}for z in records},indent=2)+'\n')
(r/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'schema':1,'parent_commit':'da428bde44dbb42c0e04ec48b7a448203a858aea','parent_source':str(parent/'UpperTenRefinements.lean'),'parent_name':oldname,'parent_header':old['header'],'parent_literal_header':old['literal_audit_header'],'entire_parent_conclusion':ac,'entire_expanded_parent_conclusion':lc,'exact_telescope':ap[len('theorem '+oldname):],'argument_names':old['argument_names'],'actual_argument_count':len(old['argument_names']),'new_actual_hypotheses':0,'added_implication':added},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'UpperTenRefinements.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest()
other=Path('/home/agent/uniform-ancestor-phase-closure-0001');deps.update(ast.literal_eval(next(line.split(' = ',1)[1] for line in (other/'verify_three_stages.py').read_text().splitlines() if line.startswith('dependency_objects = '))));deps[str(other/'ActualAncestorPhaseClosure.olean')]=hashlib.sha256((other/'ActualAncestorPhaseClosure.olean').read_bytes()).hexdigest()
for p,h in deps.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
lines=(parent/'verify_three_stages.py').read_text().splitlines()
for j,line in enumerate(lines):
 if line.startswith('dependency_objects = '):lines[j]='dependency_objects = '+repr(deps)
 if line.startswith('module = '):lines[j]='module = '+repr(module)
 if line.startswith("env['LEAN_PATH'] = "):lines[j]="env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(list(dict.fromkeys(str(Path(p).parent)for p in deps)))+", str(foundation_root), str(runtime/'lean4/lib/lean')])"
(r/'verify_three_stages.py').write_text('\n'.join(lines)+'\n');(r/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'generic_arguments':len(gargs),'actual_arguments':len(old['argument_names']),'dependencies':len(deps)}))
