import json,re,hashlib
from pathlib import Path
p=Path('/workspace/scratch/uniform-lower-large-exit-support-0001/packet')
o=Path('/workspace/scratch/root468-large-exit-source-review174')
d=json.loads((p/'SOURCE_CONSTRUCTION.json').read_text())
s=(p/'LowerLargeExitSupport.lean').read_text(); a=(p/'LowerLargeExitSupportAudit.lean').read_text()
ps=(p/'reference/PARENT_SOURCE.lean').read_text(); pa=(p/'reference/PARENT_LITERAL_AUDIT.lean').read_text()
def decl(text,name):
 rest=text.split('theorem '+name,1)[1]; head,body=rest.split(':= by',1); depth=0
 for i,c in enumerate(head):
  depth+=(c in '([{'); depth-=(c in ')]}')
  if c==':' and depth==0:return head[:i],head[i+1:].strip(),body
 raise ValueError(name)
def expand(t):
 for x,y in [('Q U L','(nextColumns (nextColumns (nextColumns U L) L) L)'),('R U L','(nextColumns (nextColumns U L) L)'),('T U L','(nextColumns U L)')]:t=t.replace(x,y)
 return re.sub(r'\s+','',t)
def tail(t):
 depth=0
 for i,c in enumerate(t):
  depth+=(c in '([{');depth-=(c in ')]}')
  if c=='∧' and depth==0:return t[i+1:].strip()
 raise ValueError('No top conjunction')
gn='same_large_predecessor_double_zero_impossible'; an='same_u26_nine_one_fourteen_lower_large_exit_support';pn='same_u26_nine_one_fourteen_lower_four_exit_interior'
g,gc,gb=decl(s,gn);lg,lgc,lgb=decl(a,'literal_'+gn)
h,c,b=decl(s,an);lh,lc,lb=decl(a,'literal_'+an);ph,pc,pb=decl(ps,pn);plh,plc,plb=decl(pa,'literal_'+pn)
checks={}
def check(k,v):checks[k]=bool(v);assert v,k
check('generic_full_literal_type',expand(g+':'+gc)==expand(lg+':'+lgc))
check('source_actual_telescope',h==ph)
check('literal_actual_telescope',lh==plh)
check('source_parent_whole',c.startswith('('+pc+') ∧'))
check('literal_parent_whole',lc.startswith('('+plc+') ∧'))
old=tail(pc);new=tail(c);oldlit=tail(plc);newlit=tail(lc)
newguards='(41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧\n        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15)'
check('full_same_j_base_run_extension',new==old[:-1]+' ∧\n        '+newguards+')')
check('full_literal_same_j_base_run_extension',newlit==oldlit[:-1]+' ∧\n        '+newguards+')')
check('exact_generic_proof',('theorem '+gn+g+': '+gc+' := by'+gb.split('\ntheorem ',1)[0]).strip()==(p/'GENERIC_PROOF.lean.txt').read_text().strip())
args=d['actual_arguments']; application='P196.Research.LowerFourExitInterior.'+pn+' '+' '.join(args)
proof=(p/'ACTUAL_PROOF.lean.txt').read_text().replace('@PARENT_APPLICATION@',application).strip()
check('full_actual_proof_and_same51_application',b.split('\n#print',1)[0].strip()==proof)
check('source_generic_count17',len(d['generic_arguments'])==17 and g.strip()==d['generic_telescope'].strip())
check('actual_count51',len(args)==51 and h.strip()==d['actual_telescope'].strip())
check('source_queries2',len(re.findall(r'^#print axioms ',s,re.M))==2)
check('literal_queries2',len(re.findall(r'^#print axioms ',a,re.M))==2)
check('no_untrusted_tokens',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s+a))
r={'schema':1,'status':'PASS_ROOT_CURRENT_INTERFACE_COMPARISON','checks':checks,'check_count':len(checks),'generic_arguments':17,'actual_arguments':51,'additional_public_premises':[],'new_guards':newguards,'author57_rerun':False,'native_runs':0}
(o/'ROOT_INTERFACE_REVIEW.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
