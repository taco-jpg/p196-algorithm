import json,pathlib,hashlib,re
root=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-successor-future-0002')
old=(parent/'NormalSixteenComplementaryEntry.lean').read_text()
old_audit=(parent/'NormalSixteenComplementaryEntryAudit.lean').read_text()
module='NormalSixteenEighteenFilter'
old_name='same_u26_nine_one_nine_complementary_entry'
new_name='same_u26_nine_one_nine_eighteen_next_rows'
def header(s,name):
 a=s.index('theorem '+name);return s[a:s.index(':=',a)].rstrip()
def split(h):
 i=h.index('(');d=0
 for j in range(i,len(h)):
  d+=(h[j]=='(')-(h[j]==')')
  if h[j]==':' and d==0:return h[:j],h[j+1:].strip()
 raise ValueError('header')
def args(h):
 x,_=split(h);i=x.index('(');names=[]
 while i<len(x):
  if x[i]!='(':i+=1;continue
  j=i+1;d=1
  while d:d+=(x[j]=='(')-(x[j]==')');j+=1
  names.extend(x[i+1:j-1].split(':',1)[0].split());i=j
 return names
ph=header(old,old_name);binders,ptype=split(ph)
lh=header(old_audit,'literal_'+old_name);_,ltype=split(lh)
binders=binders.replace('theorem '+old_name,'theorem '+new_name,1)
call='EighteenNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)\n      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))'
new_header=binders+':\n    (\n    '+ptype+') ∧\n    (Q U L 30 = 18 → '+call+')'
prefix=old[:old.index('private theorem frame_sixteen_nine_nine_entry')]
prefix=prefix.replace('import NormalSixteenLowerWrapSuccessor\nimport ComplementaryFutureNineStep','import NormalSixteenComplementaryEntry',1).replace('namespace P196.Research.NormalSixteenComplementaryEntry','namespace P196.Research.'+module,1)
prefix=prefix.replace('open P196.Research.ComplementaryFutureNineStep','open P196.Research.ComplementaryFutureNineStep\nopen P196.Research.NormalSixteenComplementaryEntry',1)
lemmas=(root/'NEW_LEMMAS.lean.txt').read_text()
body=(root/'ACTUAL_BODY.lean.txt').read_text()
source=prefix+lemmas+'\n'+new_header+' := by\n'+body+'\n#print axioms future_eighteen_excludes_bad_next\n#print axioms '+new_name+'\nend P196.Research.'+module+'\n'
(root/(module+'.lean')).write_text(source)
gh=header(source,'future_eighteen_excludes_bad_next')
frame='(q 28 = 9 ∧ carry q 28 = 0 ∧ carry q (L - 28) = 1 ∧ nextColumns q L 28 = 9 ∧ carry (nextColumns q L) 28 = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) 28 = 0)'
g_literal=gh.replace('theorem future_eighteen_excludes_bad_next','theorem literal_future_eighteen_excludes_bad_next',1).replace('Frame q L 28',frame)
u,t,r,q,a,b,c=['U 31','T U L 31','R U L 31','Q U L 31','carry U (L - 32)','carry (T U L) (L - 32)','carry (R U L) (L - 32)']
rows=[(3,7,14,9,0,0,1),(3,7,15,10,0,1,0),(3,7,15,11,0,1,1),(3,8,17,14,1,1,0),(3,8,17,15,1,1,1)]
expanded='('+' ∨\n     '.join('('+' ∧ '.join(f'{term} = {value}' for term,value in zip([u,t,r,q,a,b,c],row))+')' for row in rows)+' ∨\n     '+f'(({u} = 4 ∨ {u} = 9) ∧ {t} = 9 ∧ {r} = 18 ∧ {q} = 16 ∧ {a} = 0 ∧ {b} = 0 ∧ {c} = 0))'
actual_literal=binders.replace('theorem '+new_name,'theorem literal_'+new_name,1)+':\n    (\n    '+ltype+') ∧\n    (Q U L 30 = 18 → '+expanded+')'
audit='import '+module+'\nnamespace P196.Research.'+module+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n\n'+g_literal+' :=\n  future_eighteen_excludes_bad_next '+' '.join(args(gh))+'\n\n#print axioms literal_future_eighteen_excludes_bad_next\n\n'+actual_literal+' :=\n  '+new_name+' '+' '.join(args(new_header))+'\n\n#print axioms literal_'+new_name+'\nend P196.Research.'+module+'Audit\n'
(root/(module+'Audit.lean')).write_text(audit)
interfaces={n:{'header':header(source,n),'argument_names':args(header(source,n)),'literal_audit_header':header(audit,'literal_'+n)} for n in ['future_eighteen_excludes_bad_next',new_name]}
(root/'PUBLIC_INTERFACES.json').write_text(json.dumps(interfaces,indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());p=parent/'NormalSixteenComplementaryEntry.olean';deps[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
(root/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalSixteenComplementaryEntry',module).replace("names=['same_u26_nine_one_nine_complementary_entry']","names=['future_eighteen_excludes_bad_next','"+new_name+"']")
(root/'verify_three_stages.py').write_text(driver)
(root/'PARENT_CONCLUSION_RETENTION.json').write_text(json.dumps({'schema':1,'parent_commit':'af42ad18f6317a30c7264ab3a10de00b223208e6','parent_readback':'6dd9bef30fb85f7b1a44592c4c02b38fcc2ea986','source_conclusion':ptype,'literal_conclusion':ltype,'only_added_hypotheses':[],'argument_count':len(args(new_header)),'new_consequence':'Q30=18 implies six correlated row31 alternatives, including a grouped U31=4 or 9 row; no new width assumption.'},indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'args':{n:len(v['argument_names']) for n,v in interfaces.items()},'dependencies':len(deps)}))
