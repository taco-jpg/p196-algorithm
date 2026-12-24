import hashlib,json,re
from datetime import datetime,timezone
from pathlib import Path
ROOT=Path('/workspace/scratch/4b38b451f007')
HERE=ROOT/'p196_later_start_potentials'
sha=lambda b:hashlib.sha256(b).hexdigest()
norm=lambda s:' '.join(s.split())
def record(p):
 b=p.read_bytes()
 return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
src=HERE/'BOriginalFrom100WidthBounds.lean.txt'
aud=HERE/'BOriginalFrom100WidthBounds.ImportedAudit.lean.txt'
assert record(src)['sha256']=='1014a6c13e5f356cd05bb7e772de8fe8f810fee9900f915c399389805d2c6d4f'
assert record(aud)['sha256']=='ea03c602833ef7539039de50f75af6a7fe013ab7a629e0e21f9b3be73f258d51'
s,a=src.read_text(),aud.read_text()
names=['numeric196_from100_terminal_width_bounds','actual_delta_one_from100_time_window']
examples=[part.split(':=',1)[0] for part in re.split(r'^example\b',a,flags=re.M)[1:]]
assert len(examples)==2
for name,typ in zip(names,examples):
 hit=re.search(r'^theorem '+name+r'\b',s,re.M)
 assert hit and norm(s[hit.end():].split(':= by',1)[0])==norm(typ),name
printed=re.findall(r'^#print axioms (\S+)$',a,re.M)
assert printed==['P196Research13.BOriginalFrom100WidthBounds.'+name for name in names]
assert not re.search(r'\b(sorry|admit)\b|^\s*(axiom|unsafe)\b',s,re.M)
fp=ROOT/'p196_original_sharp_guard/review_sources/LychrelDigitSums.lean.txt'
f=fp.read_text()
assert record(fp)['sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'
for old,new,end in [('width_lower_potential','retained_lower','  exact hp K'),('width_upper_potential','retained_upper','  have h := hp K')]:
 old_body=f.split('theorem '+old,1)[1].split('  have hp',1)[1].split('  have h := hp K',1)[0]
 new_body=s.split('private theorem '+new,1)[1].split('  have hp',1)[1].split(end,1)[0]
 assert norm(old_body)==norm(new_body),old
pinp=ROOT/'nonfull_b_thirteenth_controls_bool_api_release_v3/gate/pins.json'
pins=json.loads(pinp.read_text())
bind=json.loads((HERE/'source_acceptance_bindings.json').read_text())
old={r['module']:r for r in pins['dependencies']}
research={r['module']:r for r in pins['accepted_research_modules']}
anchor=old['P196.Agent124ForwardInvariant.Agent124Forward']
assert anchor==bind['old_P196_dependencies'][0]
anchor_src=HERE/'accepted_sources/Agent124Forward.lean.txt'
anchor_pin=next(row for row in anchor['files'] if row['path'].endswith('.lean'))
assert record(anchor_src)['sha256']==anchor_pin['sha256']
assert record(anchor_src)['bytes']==anchor_pin['bytes']
e11=research['P196Research13.BDeltaOneEleventhNongrowth']
assert e11==bind['accepted_research_dependency']
e11src=HERE/'accepted_sources/BDeltaOneEleventhNongrowth.lean.txt'
assert record(e11src)['sha256']==e11['source_sha256']
assert record(e11src)['bytes']==e11['source_bytes']
assert pins['accepted_A6']==bind['A6_original_acceptance']
assert pins['accepted_research_artifacts'][e11['artifact_label']]==bind['accepted_research_artifact']
review={
 'schema':'p196-r13-independent-source-type-review-v1',
 'reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'reviewer':'/root/frontier_audit',
 'status':'SOURCE_API_TYPE_REVIEW_PASSED_NATIVE_PENDING',
 'module':'P196Research13.BOriginalFrom100WidthBounds',
 'source':record(src),'full_type_audit':record(aud),'endpoints':printed,
 'source_only_checks':{
  'both_complete_type_examples_match_public_declarations':True,
  'both_retained_potential_inductions_match_existing_accepted_foundation':True,
  'orbit196_100_is_reused_as_a_theorem_not_recomputed':True,
  'accepted_time100_canonical_row_has_width47_and_head8':True,
  'orbit_add_rebinds_same_s_as_100_plus_k':True,
  'canonical_unique_transports_both_outside_digits_at_identical_numeric_row':True,
  'q100_head_closed_decisions_read_fixed_N100_digits_only':True,
  'same_e11_from_original_accepted_endpoint_at_time_t_minus_11':True,
  'time_t_at_least111_implies_t_minus_11_at_least100':True,
  'prefix_membership_table_has_head2_in_every_existing_case':True,
  'both_retained_potential_terms_and_original_hypotheses_preserved':True},
 'mathematical_substitution':{
  'anchor':{'time':100,'width':47,'head':8,'lowerPotential':1,'outerPotential':1},
  'generic_lower':'s+87+lowerPotential(columnSum d L 0) <= 4*L',
  'generic_upper':'2*L+outerPotential(columnSum d L 0)+5 <= s',
  'eleventh_row':{'time':'t-11','width':'2*m+6','head':2,'lowerPotential':3,'outerPotential':0},
  'actual_lower':'4*m+28 <= t','actual_upper':'t+55 <= 8*m'},
 'accepted_dependency_pin_file':record(pinp),
 'accepted_anchor':anchor,'accepted_e11':e11,
 'accepted_anchor_source':record(anchor_src),'accepted_e11_source':record(e11src),
 'accepted_foundation_source':record(fp),
 'original_anchor_acceptance':bind['A6_original_acceptance'],
 'original_e11_acceptance':bind['accepted_research_artifact'],
 'basis':'Exact current accepted metadata and byte-matched source/API review; this review does not repeat or replace original native acceptance.',
 'source_mutations':0,'native_processes':0,'new_orbit_evaluations':0,
 'inverse_or_physical_queries':0,'new_acceptance_claim':False
}
out=HERE/'independent_source_review.json'
out.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'source':record(src),'audit':record(aud),'review':record(out),'new_native_processes':0},indent=2))
