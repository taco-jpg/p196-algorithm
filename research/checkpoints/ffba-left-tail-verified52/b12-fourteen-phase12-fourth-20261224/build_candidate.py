from pathlib import Path
import hashlib,json,re

here=Path(__file__).parent
parent=here.parent/'f14_late_second_simp/RootEightThirteenTwelveFourteenLateSecond.lean'
old=parent.read_text()
assert hashlib.sha256(old.encode()).hexdigest()=='e32a85f2c3590bd6b2768bc9d0e5b1ec64477bdaebf50e27991824ecd1225020'
old_name='returning_phase10_twelve_one_fourteen_late_second'
new_name='returning_phase10_twelve_one_fourteen_phase12_fourth'
begin=old.index('theorem '+old_name)
end=old.index(' := by\n',begin)
old_header=old[begin:end]
begin_fields=old.rindex('  exact ⟨hold,h8,h9')
end_fields=old.index('⟩',begin_fields)
fields=old[begin_fields+len('  exact ⟨'):end_fields]
assert len(fields.split(','))==72
conditional='(F.headD 0=14 → 7≤(Q 13).tail.tail.tail.headD 0)'
header=old_header.replace(old_name,new_name)+' ∧\n          '+conditional
body=''' := by
  obtain ⟨'''+fields+'''⟩ :=
    returning_phase10_twelve_one_fourteen_late_second
      Q h R z hz hrow10 V B htrace
  let W := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hrow12' : Q 12=(0::4::W)++[2] := h12
  obtain ⟨hU12,h13,h13bound,h13f,h13r,h14⟩ :=
    returning_phase12_two_fourteen_prefix Q h (0::4::W) hrow12'
  have hW : bounded W := by
    intro y hy
    exact hU12 y (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 4 hy))
  have hfourth : '''+conditional+''' := by
    intro hF14
    have hold14 := hfourteen hF14
    have hlate14 := hnew hF14
    exact ThirteenTwelveFourteenPhaseTwelveFourth.late_eleven_second_phase12_fourth_lower
      T W (Q 13) hT hW hold14.2.2.2.2.2.1 hlate14.2.2.2.1
      hlate14.2.2.1 rfl h13
  exact ⟨'''+fields+''',hfourth⟩

#print axioms ThirteenTwelveFourteenPhaseTwelveFourth.late_eleven_second_phase12_fourth_lower
#print axioms returning_phase10_twelve_one_fourteen_phase12_fourth
end UniformCapLeftTailDynamics
'''
source=(here/'raw_source.lean.txt').read_text()+header+body
path=here/'RootEightThirteenTwelveFourteenPhaseTwelveFourth.lean'
assert not path.exists()
path.write_text(source)
headers=[m.group(0).split(' := by')[0] for m in re.finditer(r'(?m)^(?:private )?theorem .*? := by',source,re.S)]
validation={'schema':'p196-fourteen-phase12-fourth-source/v1','status':'SOURCE_ONLY_NATIVE_PENDING',
 'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'source_utf8_bytes':len(source.encode()),
 'parent_source_sha256':hashlib.sha256(old.encode()).hexdigest(),
 'retained_parent_constructor_fields':72,'new_constructor_fields':73,
 'parent_header_prefix_exact':header.startswith(old_header.replace(old_name,new_name)+' ∧'),
 'endpoint_audits':2,'headers':headers,
 'forbidden_tokens_found':bool(re.search(r'\b(?:sorry|admit|axiom)\b',source)),
 'compiler_calls':0,'checker_calls':0,'accepted_replays':0,'outside_frozen_completion37':True,
 'p196_decided':False}
assert validation['parent_header_prefix_exact'] and not validation['forbidden_tokens_found']
(here/'author_validation.json').write_text(json.dumps(validation,indent=2)+'\n')
print(json.dumps({k:v for k,v in validation.items() if k!='headers'}))
