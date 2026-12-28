import json,pathlib,re
B=pathlib.Path(__file__).resolve().parent
old=pathlib.Path('/workspace/scratch/cap-normal-sixteen-exit-0002')
s=(old/'NormalSixteenExit.lean').read_text()
prefix=s[:s.index('def SixteenExitRows')].replace('NormalSixteenExit','NormalOneFourteenExit')
helpers=s[s.index('private theorem row_bit'):s.index('private theorem sixteen_next_scalar')]
prior=pathlib.Path('/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.lean').read_text()
a=prior.index('theorem same_u26_nine_u28_one_complete_successor');b=prior.index('    30 ≤ V',a)
actual=prior[a:b].replace('same_u26_nine_u28_one_complete_successor','same_u26_nine_one_fourteen_successor').replace('(hOne : U 28 = 1) :','(hOne : U 28 = 1) (hFourteen : U 29 = 14) :')
source=prefix+helpers+(B/'NEW_BODY.lean.txt').read_text()+actual+(B/'ACTUAL_BODY.lean.txt').read_text()
names=['same_zero_matched_fourteen_exit','same_u26_nine_one_fourteen_successor']
source+='\n'.join('#print axioms '+name for name in names)+'\nend P196.Research.NormalOneFourteenExit\n'
(B/'NormalOneFourteenExit.lean').write_text(source)
def flat(t):return ' '.join(t.split())
def header(name):
 start=source.index('theorem '+name);return source[start:source.index(':=',start)].rstrip()
def arguments(h):
 tail=h.split('\n',1)[1];groups=[];depth=0;begin=0
 for i,c in enumerate(tail):
  if c=='(':
   if depth==0:begin=i+1
   depth+=1
  elif c==')':
   depth-=1
   if depth==0:groups+=tail[begin:i].split(':',1)[0].split()
  elif c==':' and depth==0:break
 return groups
def vals(q,u):return f'(({q} = 14 ∧ ({u} = 4 ∨ {u} = 5 ∨ {u} = 6 ∨ {u} = 9)) ∨ ({q} = 15 ∧ ({u} = 4 ∨ {u} = 6 ∨ {u} = 7 ∨ {u} = 8 ∨ {u} = 9)) ∨ ({q} = 16 ∧ ({u} = 9 ∨ {u} = 10 ∨ {u} = 11)))'
def cuts(q,u,t,r):return f'(({q} = 14 ∧ {u} = 0 ∧ {t} = 1 ∧ {r} = 0) ∨ ({q} = 15 ∧ {u} = 0 ∧ {t} = 1 ∧ {r} = 1) ∨ ({q} = 16 ∧ {u} = 1 ∧ {t} = 0 ∧ {r} = 0))'
audit='import NormalOneFourteenExit\nnamespace P196.Research.NormalOneFourteenExitAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.NormalOneFourteenExit\nset_option autoImplicit false\nset_option Elab.async false\n\n'
interfaces={}
for name in names:
 h=header(name);args=arguments(h);expanded=flat(h).replace('theorem '+name,'theorem literal_'+name)
 replacements={
 'Matched A V i 0':'(A i = 0 + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i))',
 'Matched A V (i + 1) (P (i + 1))':'(A (i + 1) = P (i + 1) + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1)))',
 'Matched A V 29 0':'(A 29 = 0 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29))',
 'Matched A V 30 (P 30)':'(A 30 = P 30 + 9 * carry A (V - 30) ∧ carry A (30 + 1) = carry A (V - 30))',
 'FourteenNextValues (Q U L i) (U (i + 1))':vals('Q U L i','U (i + 1)'),
 'FourteenNextValues (Q U L 29) (U 30)':vals('Q U L 29','U 30'),
 'FourteenCuts (Q U L i) (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1)))':cuts('Q U L i','carry U (L - (i + 1))','carry (T U L) (L - (i + 1))','carry (R U L) (L - (i + 1))')}
 for key,value in replacements.items():expanded=expanded.replace(key,value)
 assert not any(x in expanded for x in ['Matched A','FourteenNextValues','FourteenCuts'])
 audit+=expanded+' :=\n  '+name+' '+' '.join(args)+'\n\n#print axioms literal_'+name+'\n\n'
 interfaces[name]={'header':h,'argument_names':args,'literal_audit_header':expanded}
audit+='end P196.Research.NormalOneFourteenExitAudit\n';(B/'NormalOneFourteenExitAudit.lean').write_text(audit)
(B/'PUBLIC_INTERFACES.json').write_text(json.dumps(interfaces,indent=2)+'\n')
driver=(old/'verify_three_stages.py').read_text().replace('NormalSixteenExit','NormalOneFourteenExit').replace("names=['same_normal_sixteen_exit','same_u26_nine_one_nine_forces_twelve']","names=['same_zero_matched_fourteen_exit','same_u26_nine_one_fourteen_successor']")
(B/'verify_three_stages.py').write_text(driver);(B/'INPUT_OBJECT_BINDINGS.json').write_bytes((old/'INPUT_OBJECT_BINDINGS.json').read_bytes())
assert len(interfaces[names[1]]['argument_names'])==51
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'public_arguments':{n:len(d['argument_names']) for n,d in interfaces.items()},'stage_executions':0}))
