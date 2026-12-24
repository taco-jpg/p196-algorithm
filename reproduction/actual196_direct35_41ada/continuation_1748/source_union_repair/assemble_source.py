from pathlib import Path
import re,hashlib,json
r=Path('/workspace/scratch/41adaf5a294f/factoring_local');d=r/'source_union_repair'
s=(r/'source_history/SourceUnionFactorTable.initial.lean.snapshot').read_text();original=s
s=s.replace('List.mem_eraseDups','eraseDups_mem_iff')
def body(name,text):
 global s
 a=s.index('theorem '+name+' ');a=s.index(':= by',a)+len(':= by')
 n=s.find('\ntheorem ',a);m=s.find('\n#print ',a)
 b=min(x for x in [n,m] if x!=-1)
 s=s[:a]+'\n'+text.rstrip()+'\n'+s[b:]
body('triples_mem_iff','''  simp only [triples, eraseDups_mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, hm, h⟩
    change ((j, a), b) = ((target, letter), out) at h
    obtain ⟨hja, hb⟩ := Prod.mk.inj h
    obtain ⟨hj, ha⟩ := Prod.mk.inj hja
    subst j
    subst a
    subst b
    obtain ⟨hi, hl, hr⟩ := (edgeRows_mem_iff i letter target out).1 hm
    exact ⟨i, hi, hl, hr⟩
  · rintro ⟨i, hi, hl, hr⟩
    exact ⟨((i, letter), (target, out)),
      (edgeRows_mem_iff i letter target out).2 ⟨hi, hl, hr⟩, rfl⟩''')
body('sourceGroups_mem_iff','''  simp only [sourceGroups, eraseDups_mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨sources', out⟩, hm, hs⟩
    change sources' = sources at hs
    subst sources'
    exact ⟨out, (applications_mem_iff sources out).1 hm⟩
  · rintro ⟨out, h⟩
    exact ⟨(sources, out), (applications_mem_iff sources out).2 h, rfl⟩''')
body('targetApplications_mem_iff','''  simp only [targetApplications, eraseDups_mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨⟨j, a⟩, b⟩, hm, h⟩
    simp only [List.mem_filter, beq_iff_eq] at hm
    obtain ⟨hm, hja⟩ := hm
    obtain ⟨hj, ha⟩ := Prod.mk.inj hja
    subst j
    subst a
    have hb : b = out := congrArg Prod.snd h
    subst b
    exact ⟨hm, (congrArg Prod.fst h).symm⟩
  · rintro ⟨hm, hs⟩
    refine ⟨((target, letter), out), ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨hm, by simp⟩
    · exact Prod.ext hs.symm rfl''')
# Applications already has explicit witnesses; its only repair is the verified membership helper.
s=s.replace('simp only [applications, List.mem_map]', 'simp only [applications, eraseDups_mem_iff, List.mem_map]')
body('exact_source_union_counts','''  exact ⟨triples_count, applications_count, sourceGroups_count,
    singletonGroups_count, multipleGroups_count, groupLinks_count,
    singletonRoutes_count, routeLinks_count⟩''')
mem=(d/'private_membership_helpers.lean.txt').read_text()+'''\nprivate theorem edgeRows_mem_iff (i a j out : Nat) :
    ((i, a), (j, out)) ∈ Factored.Table.edgeRows ↔
      i < 45 ∧ a < 19 ∧ (j, out) ∈ stepRows i a := by
  simp [Factored.Table.edgeRows]
  constructor
  · rintro ⟨i', hi, a', ha, hr, rfl, rfl⟩
    exact ⟨hi, ha, hr⟩
  · rintro ⟨hi, ha, hr⟩
    exact ⟨i, hi, a, ha, hr, rfl, rfl⟩
\n'''
s=s.replace('theorem triples_mem_iff',mem+'theorem triples_mem_iff',1)
s=s.replace('theorem exact_source_union_counts',(d/'private_counts.lean.txt').read_text()+'\ntheorem exact_source_union_counts',1)
(d/'SourceUnionFactorTable.repaired.lean').write_text(s)
def statements(text):
 return {m.group(1):m.group(0).split(':= by',1)[0] for m in re.finditer(r'^theorem (\w+)[\s\S]*?:= by',text,re.M)}
def defs(text):
 return {m.group(1):m.group(0).rstrip() for m in re.finditer(r'^def (\w+)[\s\S]*?(?=\n(?:def |theorem |private )|\Z)',text,re.M)}
a,b=statements(original),statements(s);assert a==b,(set(a),set(b))
a,b=defs(original),defs(s);assert a==b,(set(a),set(b))
record={'status':'ORIGINAL_PUBLIC_STATEMENTS_AND_DEFINITIONS_EXACT','theorems':len(statements(s)),'definitions':len(defs(s)),'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode()),'compilation':'PENDING'}
(d/'statement_preservation.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
