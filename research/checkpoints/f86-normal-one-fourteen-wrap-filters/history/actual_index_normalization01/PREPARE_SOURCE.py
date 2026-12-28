import hashlib,json,pathlib,re
B=pathlib.Path(__file__).resolve().parent;parent=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-next-ancestor-0001');rowsroot=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-filtered-0001')
rows=json.loads((rowsroot/'RECORDED_SCALAR_ROWS.json').read_text())['rows']
selection={7:{'14':[5,12],'15':[3,4,10,11,12,13],'16':[0,14]},9:{'14':[4,11,16],'15':[3,10,14],'16':[6,13]}}
def expr(k,q,u,t,r,z,a,b,c):
 names=[u,t,r,z,a,b,c];parts=[]
 for mode,groups in selection.items():
  variants=[]
  for m,indices in groups.items():
   for index in indices:variants.append('('+q+' = '+m+' ∧ '+' ∧ '.join(n+' = '+str(v) for n,v in zip(names,rows[m][index]))+')')
  parts.append('('+k+' = '+str(mode)+' ∧ ('+' ∨\n      '.join(variants)+'))')
 return '('+' ∨\n    '.join(parts)+')'
def split(h):
 d=0
 for j,c in enumerate(h):
  if c=='(':d+=1
  elif c==')':d-=1
  elif c==':' and d==0:return h[:j],h[j+1:].strip()
 raise ValueError('public colon')
definition='def FourteenWrapRows (k q u t r z a b c : Nat) : Prop :=\n  '+expr('k','q','u','t','r','z','a','b','c')+'\n\n'
s=(rowsroot/'NormalOneFourteenFiltered.lean').read_text();helpers='private theorem row_bit'+s.split('private theorem row_bit',1)[1].split('def FourteenFilteredRows',1)[0]
ps=(parent/'NormalOneFourteenNextAncestor.lean').read_text();prelude=ps.split('namespace P196.Research.NormalOneFourteenNextAncestor\n',1)[1].split('private theorem row_bit',1)[0]+'open P196.Research.NormalOneFourteenNextAncestor\n'
cases=''
for m in ['14','15','16']:
 cases+='  · rcases hRows with '+' | '.join(['⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩']*len(rows[m]))+' <;>\n'
 cases+='      rcases hK with rfl | rfl <;> rcases xx with rfl | rfl <;>\n      rcases yy with rfl | rfl <;> rcases dd with rfl | rfl <;>\n      subst v w <;> simp [FourteenWrapRows] at hAffine hu ht hr ⊢\n'
generic=(B/'GENERIC_TEMPLATE.lean.txt').read_text().replace('SCALAR_CASES',cases)
gname='same_fourteen_wrap_next_rows';newname='same_u26_nine_one_fourteen_wrap_filters';oldname='same_u26_nine_one_fourteen_next_ancestor'
gheader='theorem '+gname+generic.split('theorem '+gname,1)[1].split(' := by',1)[0]
gargs=['U','L','i','k','hU','hT','hR','hi','hcU','hcT','hUl','hTl','hRows','hK','hAffine']
vals=['(Q U L i)','(U (i + 1))','(T U L (i + 1))','(R U L (i + 1))','(Q U L (i + 1))','(carry U (L - (i + 2)))','(carry (T U L) (L - (i + 2)))','(carry (R U L) (L - (i + 2)))']
avals=['(Q U L 29)','(U 30)','(T U L 30)','(R U L 30)','(Q U L 30)','(carry U (L - 31))','(carry (T U L) (L - 31))','(carry (R U L) (L - 31))']
old=json.loads((parent/'PUBLIC_INTERFACES.json').read_text())[oldname];ap,ac=split(old['header']);lp,lc=split(old['literal_audit_header'])
add='(P 30 ≤ 7 →\n      (P 31 = P 30 + 10 → FourteenWrapRows 7 '+' '.join(avals)+') ∧\n      (P 31 + 1 = P 30 → FourteenWrapRows 9 '+' '.join(avals)+'))'
aheader=ap.replace(oldname,newname)+':\n    ('+ac+') ∧\n    '+add
aproof=(B/'ACTUAL_PROOF.lean.txt').read_text().replace('PREVIOUS_APPLICATION',oldname+' '+' '.join(old['argument_names']))
source='import NormalOneFourteenNextAncestor\nnamespace P196.Research.NormalOneFourteenWrapFilter\n'+prelude+'\n'+helpers+definition+generic+'\n'+aheader+aproof+'\n#print axioms '+gname+'\n#print axioms '+newname+'\nend P196.Research.NormalOneFourteenWrapFilter\n'
priorG=json.loads((rowsroot/'PUBLIC_INTERFACES.json').read_text())['same_fourteen_filtered_next_rows'];rowLiteral=split(priorG['literal_audit_header'])[1]
gp,gc=split(gheader);gliteral=re.sub(r'\(hRows : ([\s\S]*?)\)\n    \(hK',lambda m:'(hRows : '+rowLiteral+')\n    (hK',gp.replace('theorem '+gname,'theorem literal_'+gname),count=1)+':\n    '+expr('k',*vals)
aliteral=lp.replace(oldname,newname)+':\n    ('+lc+') ∧\n    '+add.replace('FourteenWrapRows 7 '+' '.join(avals),expr('7',*avals)).replace('FourteenWrapRows 9 '+' '.join(avals),expr('9',*avals))
audit='import NormalOneFourteenWrapFilter\nnamespace P196.Research.NormalOneFourteenWrapFilterAudit\n'+prelude+'open P196.Research.NormalOneFourteenWrapFilter\n\n'+gliteral+' :=\n  '+gname+' '+' '.join(gargs)+'\n\n'+aliteral+' :=\n  '+newname+' '+' '.join(old['argument_names'])+'\n\n#print axioms literal_'+gname+'\n#print axioms literal_'+newname+'\nend P196.Research.NormalOneFourteenWrapFilterAudit\n'
(B/'NormalOneFourteenWrapFilter.lean').write_text(source);(B/'NormalOneFourteenWrapFilterAudit.lean').write_text(audit)
(B/'PUBLIC_INTERFACES.json').write_text(json.dumps({gname:{'header':gheader,'argument_names':gargs,'literal_audit_header':gliteral},newname:{'header':aheader,'argument_names':old['argument_names'],'literal_audit_header':aliteral}},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());obj=parent/'NormalOneFourteenNextAncestor.olean';deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest();(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalOneFourteenNextAncestor','NormalOneFourteenWrapFilter').replace("names=['same_self_matched_low_zero_successor','same_u26_nine_one_fourteen_next_ancestor']","names=['"+gname+"','"+newname+"']");(B/'verify_three_stages.py').write_text(driver)
(B/'PARENT_CONCLUSION_PRESERVATION.json').write_text(json.dumps({'parent_source':str(parent/'NormalOneFourteenNextAncestor.lean'),'parent_source_sha256':hashlib.sha256((parent/'NormalOneFourteenNextAncestor.lean').read_bytes()).hexdigest(),'whole_parent_conclusion_preserved':True,'arguments_unchanged':old['argument_names'],'new_actual_hypotheses':0,'upper_selected_rows':10,'lower_selected_rows':8,'exact_selected_indices_in_checked47':selection,'qualification':'Necessary implication only, no realization or original196 closure. Additional Q/B/C future exploration is not asserted by these eighteen selections.'},indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'generic_arguments':len(gargs),'actual_arguments':len(old['argument_names']),'dependencies':len(deps)}))
