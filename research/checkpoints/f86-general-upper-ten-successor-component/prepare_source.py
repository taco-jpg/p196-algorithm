from pathlib import Path
import ast,re,json,hashlib
r=Path(__file__).resolve().parent;module='UpperTenSuccessor';parent=Path('/workspace/scratch/root64-normal-one-fourteen-wrap-filter-0001')
ps=(parent/'NormalOneFourteenWrapFilter.lean').read_text();interfaces=json.loads((parent/'PUBLIC_INTERFACES.json').read_text());oldname='same_u26_nine_one_fourteen_wrap_filters';old=interfaces[oldname];name='same_u26_nine_one_fourteen_upper_ten_successor'
def split(h):
 d=0
 for j,c in enumerate(h):
  if c=='(':d+=1
  elif c==')':d-=1
  elif c==':'and d==0:return h[:j],h[j+1:].strip()
 raise ValueError('colon')
def decls(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));return{m.group(1):s[m.start():ms[i+1].start()if i+1<len(ms)else len(s)].rstrip()for i,m in enumerate(ms)}
copy_source=Path('/home/agent/uniform-sixteen-nine-matched-exit-0001/SixteenNineMatchedExitRestriction.lean').read_text()
helpers='\n\n'.join(decls(copy_source)[n]for n in ['row_bit','row_high','row_low','row_grow'])
prelude=ps.split('namespace P196.Research.NormalOneFourteenWrapFilter\n',1)[1].split('private theorem row_bit',1)[0]+'open P196.Research.NormalOneFourteenWrapFilter\n'
generic=(r/'GENERIC_PROOF.lean.txt').read_text().replace('have he := row_low P (i + 1)','have he : carry P (i + 2) = (P (i + 1) + carry P (i + 1)) / 10 := row_low P (i + 1)')
(r/'GENERIC_PROOF.lean.txt').write_text(generic)
gname='same_upper_ten_successor';gh=generic.split(' := by',1)[0];gp,gc=split(gh)
def normalize(text):
 text=re.sub(r'\bi\b','30',text)
 for n in range(1,7):text=text.replace('(30 + '+str(n)+')',str(30+n)).replace('30 + '+str(n),str(30+n))
 return text
added='(P 30 = 10 →\n    '+normalize(gc)+')'
ap,ac=split(old['header']);lp,lc=split(old['literal_audit_header'])
actual_header=ap.replace(oldname,name)+':\n    ('+ac+') ∧\n    '+added
actual=(r/'ACTUAL_PROOF.lean.txt').read_text().replace('PREVIOUS_APPLICATION',oldname+' '+' '.join(old['argument_names']))
source='import NormalOneFourteenWrapFilter\nnamespace P196.Research.'+module+'\n'+prelude+'\n'+helpers+'\n\n'+generic+'\n'+actual_header+actual+'\n#print axioms '+gname+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
(r/(module+'.lean')).write_text(source)
matched='Matched A V (i + 1) (A (i + 1) - 9)';matched_exp='(A (i + 1) = (A (i + 1) - 9) + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1)))'
assert gh.count(matched)==1
glit=gh.replace(matched,matched_exp)
alit=lp.replace('literal_'+oldname,name).replace(oldname,name)+':\n    ('+lc+') ∧\n    '+'(P 30 = 10 →\n    '+normalize(gc.replace(matched,matched_exp))+')'
gargs=[]
for group in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',gp):gargs+=group.split()
records=[]
audit='import '+module+'\n'+prelude+'open P196.Research.'+module+'\n\n'
for n,h,l,args in [(gname,gh,glit,gargs),(name,actual_header,alit,old['argument_names'])]:
 assert h.startswith('theorem '+n)and l.startswith('theorem '+n),(n,l[:80])
 compact=h[len('theorem '+n):];expanded=l[len('theorem '+n):]
 audit+='example'+compact+' :=\n  '+n+' '+' '.join(args)+'\n\nexample'+expanded+' :=\n  '+n+' '+' '.join(args)+'\n\n#print axioms '+n+'\n\n'
 records.append({'name':n,'compact':compact,'expanded':expanded,'arguments':args})
(r/(module+'Audit.lean')).write_text(audit)
(r/'LITERAL_TYPE_EXPANSION.json').write_text(json.dumps({'definitions':{'Matched':{'source':'NineMatchedAncestorPorts','exact_expansion':matched_exp}},'theorems':records},indent=2)+'\n')
(r/'PUBLIC_INTERFACES.json').write_text(json.dumps({z['name']:{'header':'theorem '+z['name']+z['compact'],'literal_audit_header':'theorem '+z['name']+z['expanded'],'argument_names':z['arguments']}for z in records},indent=2)+'\n')
(r/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'schema':1,'parent_commit':'1d5b1412556086062e6830687863f54a0b96b067','parent_source':str(parent/'NormalOneFourteenWrapFilter.lean'),'parent_name':oldname,'parent_header':old['header'],'parent_literal_header':old['literal_audit_header'],'entire_parent_conclusion':ac,'entire_expanded_parent_conclusion':lc,'exact_telescope':ap[len('theorem '+oldname):],'argument_names':old['argument_names'],'actual_argument_count':len(old['argument_names']),'new_actual_hypotheses':0,'added_implication':added},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'NormalOneFourteenWrapFilter.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest()
for p,h in deps.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
base=Path('/home/agent/uniform-sixteen-nine-matched-exit-0001/verify_three_stages.py').read_text();lines=base.splitlines()
for i,line in enumerate(lines):
 if line.startswith('dependency_objects = '):lines[i]='dependency_objects = '+repr(deps)
 if line.startswith('module = '):lines[i]='module = '+repr(module)
 if line.startswith("env['LEAN_PATH'] = "):lines[i]="env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(list(dict.fromkeys(str(Path(p).parent)for p in deps)))+", str(foundation_root), str(runtime/'lean4/lib/lean')])"
(r/'verify_three_stages.py').write_text('\n'.join(lines)+'\n')
(r/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'generic_arguments':len(gargs),'actual_arguments':len(old['argument_names']),'dependencies':len(deps)}))
