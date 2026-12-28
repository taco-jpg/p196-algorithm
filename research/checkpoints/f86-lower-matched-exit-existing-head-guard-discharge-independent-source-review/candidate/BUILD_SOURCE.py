from pathlib import Path
import ast, hashlib, json, re
root=Path(__file__).resolve().parent
utility=Path('/workspace/scratch/root468-lower-matched-exit-return167/BUILD_SOURCE.py').read_text()
tree=ast.parse(utility)
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'frozen_build_utilities','exec'))
p=Path('/workspace/scratch/root468-lower-matched-exit-return167-core-tactic-correction/packet')
s=(p/'LowerNineMatchedExitReturn.lean').read_text();a=(p/'LowerNineMatchedExitReturnAudit.lean').read_text()
old='same_u26_nine_one_fourteen_lower_matched_exit_return'
new='same_u26_nine_one_fourteen_lower_matched_exit_head_resolved'
module='LowerNineMatchedExitHeadResolved'
h,c=split(decl(s,old));ah,ac=split(decl(a,'literal_'+old));operands=args(h)
assert len(operands)==51 and args(ah)==operands
g=last_conj(c);ag=last_conj(ac);head='(Q U L 0 ≠ 8 →'
assert g.startswith(head) and g.endswith(')') and ag.startswith(head) and ag.endswith(')')
ng='('+g[len(head):-1].lstrip()+')';nag='('+ag[len(head):-1].lstrip()+')'
prefix=s[:s.index('private theorem row_bit')].replace('import LowerNineFiniteMatchedExit','import LowerNineMatchedExitReturn').replace('namespace P196.Research.LowerNineMatchedExitReturn','namespace P196.Research.'+module)
prefix+='open P196.Research.LowerNineMatchedExitReturn\n\n'
proof=''' := by
  have previous := P196.Research.LowerNineMatchedExitReturn.OLD ARGS
  have headNotEight : Q U L 0 ≠ 8 := by
    intro headEight
    have noGrowth := NormalizationBridge.outer_small_no_overflow
      (Q U L) L hQ (by omega)
    omega
  exact ⟨previous, previous.2 headNotEight⟩
'''.replace('OLD',old).replace('ARGS',' '.join(operands))
out=prefix+'theorem '+new+'\n    '+h+' :\n    ('+c+') ∧\n    '+ng+proof+'\n#print axioms '+new+'\nend P196.Research.'+module+'\n'
aprefix=a[:a.index('theorem literal_')].replace('import LowerNineMatchedExitReturn','import '+module)+'open P196.Research.'+module+'\n\n'
at=a.rindex('simpa only [')+len('simpa only [');aliases=a[at:a.index('] using',at)]
ao=aprefix+'theorem literal_'+new+'\n    '+ah+' :\n    ('+ac+') ∧\n    '+nag+' := by\n  simpa only ['+aliases+'] using ('+new+' '+' '.join(operands)+')\n\n#print axioms literal_'+new+'\n'
assert split(decl(out,new))[0]==h and split(decl(ao,'literal_'+new))[0]==ah
assert '('+c+') ∧' in out and '('+ac+') ∧' in ao
assert ng[1:-1].strip()==g[len(head):-1].strip() and nag[1:-1].strip()==ag[len(head):-1].strip()
assert not re.search(r'\b(sorry|admit|axiom)\b',out+ao)
record={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_PARENT_UNCOMPILED','parent_source':'2bc1562c226bd472a621f85cf8fa8d625d440e66','parent_readback':'d370ef92eca9937c6af1b3e3ed42dae1e2b33ff4','public_name':new,'public_arguments':operands,'public_argument_count':51,'source':pin(out),'audit':pin(ao),'entire_parent_source_conclusion':pin(c),'entire_parent_literal_conclusion':pin(ac),'guard_discharged':'Q U L 0 ≠ 8','existing_supplier':'NormalizationBridge.outer_small_no_overflow','existing_premises_used':['hQ','hcQ'],'new_premises':0,'same_parent_witness_function':'previous.2 headNotEight','remaining_branch_guards':7,'base_zero_retained':True,'finite_exit_or_arithmetic_supplier_reproved':False,'original17_composition':False,'native_executions':0,'P196':'UNDECIDED'}
packet=root/'packet';packet.mkdir(exist_ok=True)
for n,t in [(module+'.lean',out),(module+'Audit.lean',ao),('BUILD_SOURCE.py',Path(__file__).read_text()),('SOURCE_CONSTRUCTION.json',json.dumps(record,indent=2)+'\n')]:
 (packet/n).write_text(t)
(root/'MANIFEST.json').write_text(json.dumps({f.name:pin(f.read_text()) for f in sorted(packet.iterdir()) if f.is_file()},indent=2)+'\n')
print(json.dumps(record))
