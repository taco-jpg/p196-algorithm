from pathlib import Path
import re,json,hashlib
P=Path('/tmp/p196-root95-five-nine-zero-nine-low')
oldsource=Path('/tmp/p196-root95-bound-and-repair-run-1/p196-root95-evidence/targets/FiveNineZeroStrongFourth/source.lean.txt').read_text()
oldraw=re.search(r'^theorem actual196_five_nine_zero_fourth_lower_history([\s\S]*?)\s*:=',oldsource,re.M).group(1).rstrip()
oldresult='FiveNineEarlierAt'+oldraw.split(' :\n    FiveNineEarlierAt',1)[1]
oldinner='''        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10)) ∧'''
newinner='''        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10) ∧
        6≤J ∧ b=0 ∧ wordPrefix (columnSum s J) 3=[11,7,3] ∧
        ((columnSum q R 3=4 ∧ columnSum s J 3=1+9*c) ∨
         (columnSum q R 3=9 ∧ columnSum s J 3=6+9*c))) ∧'''
newtail=''' ∧
        f=0 ∧ (columnSum q R 3=4 ∨ columnSum q R 3=9)'''
assert oldresult.count(oldinner)==1
newresult=oldresult.replace(oldinner,newinner)+newtail
module='P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing'
header=(P/'HEADER.txt').read_text()
raw='''
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,9,0,9]) :
    '''+newresult
name='actual196_five_nine_zero_nine_low_growing_history'
source=header+'\ntheorem '+name+raw+(P/'PROOF.txt').read_text()+'\nend '+module+'\n\n#print axioms '+module+'.'+name+'\n'
(P/'FiveNineZeroNineLowGrowing.lean').write_text(source)
audit='import '+module+'\n\n'+header.split('\nnamespace '+module+'\n',1)[1].split('\nprivate theorem',1)[0].strip()+'\n\nexample'+raw+' :=\n  '+module+'.'+name+' k W d hcanon hprefix\n\n#print axioms '+module+'.'+name+'\n'
(P/'ImportedAudit.lean').write_text(audit)
(P/'PARENT_TYPE.txt').write_text(oldraw+'\n')
(P/'TYPE.txt').write_text(raw+'\n')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert newresult.removesuffix(newtail).replace(newinner,oldinner)==oldresult
api=dict(schema='p196-full-source-api-bindings-v1',status='SOURCE_ONLY_UNCOMPILED',module=module,source=pin(source.encode()),audit=pin(audit.encode()),endpoints=[module+'.'+name],raw_public_types={module+'.'+name:raw},argument_order={module+'.'+name:['k','W','d','hcanon','hprefix']},full_endpoint_count=1,explicit_caller_argument_count=5,parent_raw_type=oldraw,parent_statement_retained_after_erasing_only_new_conjuncts=True,inner_replacement=dict(before=oldinner,after=newinner),new_tail=newtail,same_rows=['q at k-1 widthR','s at (k-1)-1 widthJ'],new_parent_acceptance='039a648b350ec6e4d115881d24c00e337d5a5742')
outeroldraw=re.search(r'^theorem actual196_ten_eighteen_zero_fourth_lower_history([\s\S]*?)\s*:=',oldsource,re.M).group(1).rstrip()
outeroldresult='TenEighteenEarlierAt'+outeroldraw.split(' :\n    TenEighteenEarlierAt',1)[1]
def at_p(s):
    return re.sub(r'\b(k|W|d)\b',lambda m:{'k':'(k-1)','W':'L','d':'p'}[m.group(0)],s)
old_at_p,new_at_p=at_p(oldresult),at_p(newresult)
assert outeroldresult.count(old_at_p)==1, 'literal original parent subhistory'
outertail=''' ∧
        columnSum p L 3=9 ∧ c=0'''
outerresult=outeroldresult.replace(old_at_p,new_at_p)+outertail
assert outerresult.removesuffix(outertail).replace(new_at_p,old_at_p)==outeroldresult
outername='actual196_ten_eighteen_zero_eighteen_low_growing_history'
outerraw='''
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,18,0,18]) :
    '''+outerresult
end='\nend '+module+'\n\n#print axioms '+module+'.'+name+'\n'
assert source.endswith(end)
source=source.removesuffix(end)+'\ntheorem '+outername+outerraw+(P/'OUTER_PROOF.txt').read_text()+end+'#print axioms '+module+'.'+outername+'\n'
audit+='\nexample'+outerraw+' :=\n  '+module+'.'+outername+' k W d hcanon hprefix\n\n#print axioms '+module+'.'+outername+'\n'
(P/'FiveNineZeroNineLowGrowing.lean').write_text(source)
(P/'ImportedAudit.lean').write_text(audit)
(P/'OUTER_PARENT_TYPE.txt').write_text(outeroldraw+'\n')
(P/'OUTER_TYPE.txt').write_text(outerraw+'\n')
api.update(source=pin(source.encode()),audit=pin(audit.encode()),full_endpoint_count=2,explicit_caller_argument_count=10,outer_parent_raw_type=outeroldraw,outer_statement_retained_after_erasing_only_new_conjuncts=True,outer_tail=outertail)
api['endpoints'].append(module+'.'+outername)
api['raw_public_types'][module+'.'+outername]=outerraw
api['argument_order'][module+'.'+outername]=['k','W','d','hcanon','hprefix']
(P/'API_BINDINGS.json').write_text(json.dumps(api,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(source=api['source'],audit=api['audit'],raw_type_bytes=[len(raw.encode()),len(outerraw.encode())],parent_raw_bytes=[len(oldraw.encode()),len(outeroldraw.encode())],explicit_callers=10)))
