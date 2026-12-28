import hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-eighteen-filter-0001')
module='NormalSixteenTerminalRoom';old_module='NormalSixteenEighteenFilter'
old=(parent/(old_module+'.lean')).read_text();oa=(parent/(old_module+'Audit.lean')).read_text()
pn='same_u26_nine_one_nine_eighteen_next_rows';name='same_u26_nine_one_nine_has_next_room'
def header(s,n):
 i=s.index('theorem '+n);return s[i:s.index(':=',i)].rstrip()
def split(h):
 i=h.index('(');d=0
 for j in range(i,len(h)):
  d+=(h[j]=='(')-(h[j]==')')
  if h[j]==':' and d==0:return h[:j],h[j+1:].strip()
 raise ValueError('header')
def args(h):
 b,_=split(h);i=b.index('(');o=[]
 while i<len(b):
  if b[i]!='(':i+=1;continue
  j=i+1;d=1
  while d:d+=(b[j]=='(')-(b[j]==')');j+=1
  o.extend(b[i+1:j-1].split(':',1)[0].split());i=j
 return o
ph=header(old,pn);bind,ptype=split(ph);_,ltype=split(header(oa,'literal_'+pn));bind=bind.replace('theorem '+pn,'theorem '+name,1)
append='33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧\n      Matched A V 31 (A 31)'
literal='33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧\n      (A 31 = A 31 + 9 * carry A (V - 31) ∧ carry A (31 + 1) = carry A (V - 31))'
h=bind+':\n    (\n    '+ptype+') ∧\n    ('+append+')'
prefix=old[:old.index('private theorem row_bit')].replace('import '+old_module.replace('EighteenFilter','ComplementaryEntry'),'import '+old_module,1).replace('namespace P196.Research.'+old_module,'namespace P196.Research.'+module,1)
prefix+='open P196.Research.'+old_module+'\n\n'
copies=[]
for n in ['row_bit','row_low','row_ng']:
 i=old.index('private theorem '+n);j=old.index('\nprivate theorem ',i+1);copies.append(old[i:j].strip()+'\n')
source=prefix+'\n'.join(copies)+'\n'+(root/'NEW_LEMMAS.lean.txt').read_text()+'\n'+h+' := by\n'+(root/'ACTUAL_BODY.lean.txt').read_text()+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
(root/(module+'.lean')).write_text(source)
ah=bind.replace('theorem '+name,'theorem literal_'+name,1)+':\n    (\n    '+ltype+') ∧\n    ('+literal+')'
audit='import '+module+'\nnamespace P196.Research.'+module+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n\n'+ah+' :=\n  '+name+' '+' '.join(args(h))+'\n\n#print axioms literal_'+name+'\nend P196.Research.'+module+'Audit\n'
(root/(module+'Audit.lean')).write_text(audit)
(root/'PUBLIC_INTERFACES.json').write_text(json.dumps({name:{'header':h,'argument_names':args(h),'literal_audit_header':ah}},indent=2)+'\n')
(root/'PARENT_CONCLUSION_RETENTION.json').write_text(json.dumps({'schema':1,'parent_commit':'42597312e27b9d62218f9bb1f0c2a9eb931fd0d7','parent_readback':'942bdb2041bd3cf99630e33a4a798c0222cc5518','source_conclusion':ptype,'literal_conclusion':ltype,'only_added_hypotheses':[],'argument_count':51,'new_consequence':'Exclude the terminal V31/L33 alternative using SAME head values and the checked Q30eighteen row restriction; obtain V>=33,L>=35 and the same next matched A/P witness unconditionally within the existing branch.'},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());p=parent/(old_module+'.olean');deps[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest();(root/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace(old_module,module).replace("names=['future_eighteen_excludes_bad_next','same_u26_nine_one_nine_eighteen_next_rows']","names=['"+name+"']")
(root/'verify_three_stages.py').write_text(driver)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'arguments':len(args(h)),'dependencies':len(deps)}))
