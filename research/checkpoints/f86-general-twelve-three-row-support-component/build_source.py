from pathlib import Path
import json
r=Path(__file__).resolve().parent
p=Path('/workspace/scratch/uniform-twelve-six-exclusion-0001/TwelveSixPortExclusion.lean').read_text()
name='same_twelve_matched_excludes_six_and_fifteen';st=p.index('theorem '+name)+len('theorem '+name);header=p[st:p.index(' := by',st)];telescope,conclusion=header.rsplit(' :\n',1)
added='''TwelveThreeRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    (U (i + 1) = 9 → P (i + 1) = 7 ∧ carry P (i + 1) = 0 ∧
      carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 4) ∧
    (Q U L (i + 1) = 9 →
      StateFrame U L (i + 1) 4 9 9 1 0 0 0 1 1 ∨
      StateFrame U L (i + 1) 9 9 9 1 0 0 0 1 1)'''
new=telescope+' :\n    ('+conclusion.strip()+') ∧\n    '+added
main='theorem same_twelve_matched_three_rows'+new+' := by\n'+(r/'MAIN_BODY.lean.txt').read_text()
(r/'MAIN_PUBLIC.lean.txt').write_text(main)
(r/'PARENT_TYPE_PRESERVATION.json').write_text(json.dumps({'supplier':'reference/SixPort.lean','parent_theorem':name,'parent_header':header,'exact_telescope':telescope,'entire_parent_conclusion':conclusion,'added_conclusion':added,'current_header':new},indent=2)+'\n')
names=['same_six_predecessor_excludes_two_zero_cuts','same_two_base_three_nine_port','same_twelve_matched_three_rows']
(r/'SOURCE_SUFFIX.lean.txt').write_text('\n'+''.join('#print axioms '+n+'\n'for n in names)+'end P196.Research.TwelveThreeRowSupport\n')
parts=['SOURCE_PREFIX.lean.txt','INCOMING_SCALAR.lean.txt','NEW_HELPERS.lean.txt','MAIN_PUBLIC.lean.txt','SOURCE_SUFFIX.lean.txt']
(r/'TwelveThreeRowSupport.lean').write_text(''.join((r/n).read_text()for n in parts))
(r/'ASSEMBLY_RECIPE.json').write_text(json.dumps({'ordered_parts':parts,'source':'TwelveThreeRowSupport.lean'},indent=2)+'\n')
print((r/'TwelveThreeRowSupport.lean').stat().st_size)
