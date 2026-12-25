from pathlib import Path
import hashlib,json,re
R=Path('/workspace/scratch/ab208c869d0b/research_cache')
D=R/'q_sixteen_tail_attachment';D.mkdir(parents=True,exist_ok=True)
parent_path=R/'future_eleventh_exits/revisions/r1/ElevenSixFourteenFutureEleventhExits.r1.lean.txt'
generic_path=R/'q16_nine_tail/Q1127161716NineTailCut.lean.txt'
parent=parent_path.read_text();generic=generic_path.read_text()
assert hashlib.sha256(parent.encode()).hexdigest()=='3a23703cca6402ade77daedeb4d3f3375704208e0c95df4012436c34c43f9044'
assert hashlib.sha256(generic.encode()).hexdigest()=='7904ce087fd24f26a3675f2e9cfafe49a2458a8ae83a23797e4d437e10a06912'
module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment'
endpoint='actual196_q_sixteen_tail_attachment'
def declaration(s,name):
 st=s.index('theorem '+name);en=s.index(' := by',st);return s[st:en]
base=declaration(parent,'actual196_future_eleventh_exits')
cut=base.index(' :\n    let u :=')
premises=base[len('theorem actual196_future_eleventh_exits'):cut+2]
conclusion=base[cut+3:]
mark='    let phi := carry R (L-11)\n';pos=conclusion.index(mark)+len(mark)
lets,parent_expr=conclusion[:pos],conclusion[pos:]
width=declaration(parent,'actual196_future_eleventh_width')
width_expr=width.split('    let Q := nextColumns R L\n',1)[1]
numeric=declaration(generic,'numeric_fourth_palindrome_tail_cut')
tail=numeric.split('    let r := nextColumns t (L+1)\n',1)[1]
rename={'q':'Q','s':'S','t':'Z','r':'W'}
tail_expr=re.sub(r'\b(q|s|t|r)\b',lambda m:rename[m.group()],tail)
type_source='theorem '+endpoint+premises+'\n'+lets+'    (\n'+parent_expr+'\n    ) ∧\n    ('+width_expr.strip()+') ∧\n'+r'''    (Q 5 = 16 →
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      (
'''+tail_expr+'\n      ) ∧\n'+r'''      1 ≤ Q 10 ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9) ∧
      (u 10 = 9 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 0 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 1 →
        Q 10 = 1+2*theta+phi ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4)) ∧
      (u 10 = 5 →
        Q 10 = 9 ∧ T 10 = 12 ∧ R 10 = 4 ∧
        eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0))'''
parts=[]
parts.append(r'''  have hparent := ElevenSixFourteenFutureEleventhExits.actual196_future_eleventh_exits
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  have hwidth := ElevenSixFourteenFutureEleventhExits.actual196_future_eleventh_width
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-11)
  let theta := carry T (L-11)
  let phi := carry R (L-11)
  refine ⟨hparent,hwidth,?_⟩
  intro h16
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  have hhigh : Q 5 = 16 ∨ Q 5 = 17 := Or.inl h16
  have hL21 : 21 ≤ L := (hwidth hhigh).1
  obtain ⟨_hu6,_hUB7,_hT6,_hTB7,hR6,hRB7⟩ :=
    hparent.1.1.1.1.2.2.2.1 h16
  obtain ⟨_hL11,_hu7,_hT7,hR7,_hUB8,_hTB8,hRB8,_hUL8,_hTL8⟩ :=
    hparent.1.1.1.2 hhigh
  obtain ⟨_hL12,_hu8,_hT8,hR8,_hUB9,_hTB9,hRB9,_hUL9,_hTL9⟩ :=
    hparent.1.1.2 hhigh
  obtain ⟨_hL16,_hu9,_hT9,hR9,_hUB10,_hTB10,hRB10,_hUL10,_hTL10⟩ :=
    hparent.1.2 hhigh
  change R 6 = 9 at hR6
  change R 7 = 9 at hR7
  change R 8 = 9 at hR8
  change R 9 = 9 at hR9
  change carry R (L-7) = 0 at hRB7
  change carry R (L-8) = Q 5 - 16 at hRB8
  change carry R (L-9) = Q 5 - 16 at hRB9
  change carry R (L-10) = Q 5 - 16 at hRB10
  have hRB8Zero : carry R (L-8) = 0 := by rw [hRB8,h16]
  have hRB9Zero : carry R (L-9) = 0 := by rw [hRB9,h16]
  have hRB10Zero : carry R (L-10) = 0 := by rw [hRB10,h16]
  have hsix := ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth
    t d L hd hL hp hcU hcT hcR
  obtain ⟨hhead,_hUB6,_hUB5,_hTL5,_hTL6,_hTB5,_hRL5,hRL6,_hRB5,
    _hT5,_hR5,_hQ5,_hTB6,_hRB6,_hLower,_hUpper⟩ := hsix
  change carry R 6 = 1 at hRL6
  change [Q 0,Q 1,Q 2,Q 3,Q 4] = [11,2,7,16,17] at hhead
''')
parts.append(r'''  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have wU : nextWidth u L = L := by simp [nextWidth,hcU]
  have wT : nextWidth T L = L := by simp [nextWidth,hcT]
  have wR : nextWidth R L = L := by simp [nextWidth,hcR]
  have wQ : nextWidth Q L = L+1 := by simp [nextWidth,hcQ]
  have wS : nextWidth S (L+1) = L+1 := by simp [nextWidth,hcS]
  have wZ : nextWidth Z (L+1) = L+1 := by simp [nextWidth,hcZ]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hQ : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hR
''')
# Generate only four fixed proof statements, not a finite input evaluation.
for i in range(6,10):
 parts.append(f'''  have hRL{i+1} : carry R {i+1} = 1 := by
    change (R {i} + carry R {i}) / 10 = 1
    rw [hR{i},hRL{i}]
''')
for i,back in [(6,'hRB7'),(7,'hRB8Zero'),(8,'hRB9Zero'),(9,'hRB10Zero')]:
 parts.append(f'''  have hQ{i} : Q {i} = 9 := by
    have h := folded_emission_no_overflow R L {i} (by omega) hR.2.2.2.1 hcR
    have hi : L-1-{i} = L-{i+1} := by omega
    rw [hi] at h
    change Q {i} = (R {i} + carry R {i}) % 10 +
      (R {i} + carry R (L-{i+1})) % 10 at h
    simpa only [hR{i},hRL{i},{back}] using h
''')
for i,v in enumerate([11,2,7,16,17]):
 parts.append(f'''  have hQ{i} := congrArg (fun w : List Nat => w.getD {i} 0) hhead
  change Q {i} = {v} at hQ{i}
''')
parts.append(r'''  have hprefix : [Q 0,Q 1,Q 2,Q 3,Q 4,Q 5,Q 6,Q 7,Q 8,Q 9] =
      [11,2,7,16,17,16,9,9,9,9] := by
    rw [hQ0,hQ1,hQ2,hQ3,hQ4,h16,hQ6,hQ7,hQ8,hQ9]
  have hphysical :=
    Q1127161716NineTailCut.growth_two_nongrowths_nine_tail_cut
      Q L hQ (by omega) hcQ hcS hcZ hprefix
  have hstate : iterPairs u L 6 = (L+1,W) := by
    change iterPairs T (nextWidth u L) 5 = (L+1,W)
    rw [wU]
    change iterPairs R (nextWidth T L) 4 = (L+1,W)
    rw [wT]
    change iterPairs Q (nextWidth R L) 3 = (L+1,W)
    rw [wR]
    change iterPairs S (nextWidth Q L) 2 = (L+1,W)
    rw [wQ]
    change iterPairs Z (nextWidth S (L+1)) 1 = (L+1,W)
    rw [wS]
    change (nextWidth Z (L+1),W) = (L+1,W)
    rw [wZ]
  obtain ⟨e,he,hr⟩ := iterPairs_representation (orbit 196 t) d u L 6 hd
    (fun _ _ => rfl)
  rw [hstate] at he hr
  change Canonical (orbit (orbit 196 t) 6) e (L+1) at he
  change (∀ i, i < L+1 → columnSum e (L+1) i = W i) at hr
  have hpal6 : Palindrome (step (orbit (orbit 196 t) 6)) := by
    change Palindrome (orbit (orbit 196 t) 7)
    simpa only [orbit_add] using hpal
  have hpalValue : Palindrome (step (value e (L+1))) := by
    rw [he.2.2.2]
    exact hpal6
  have hcriterion :=
    (step_palindrome_iff e (L+1) he.1 he.2.1 he.2.2.1).mp hpalValue
  have hsmall : ∀ i, i < L+1 → W i ≤ 9 := by
    rcases hcriterion with hordinary | hexceptional
    · intro i hi
      have h := hordinary i hi
      rw [hr i hi] at h
      exact h
    · have houter := hexceptional.1
      rw [hr 0 (by omega),hphysical.1] at houter
      omega
  have hTailFull := hphysical.2 hsmall
  have hTailSaved := hTailFull
  obtain ⟨_hQB6,_hSB7,_hZB7,_hQB10,_hSB10,_hZB10,hQCases,
    _hQTwo,_hQFour,_hQNine⟩ := hTailFull
''')
parts.append(r'''  obtain ⟨_hL18,hGeneric,_hBack10,_hFiveImpliesQ16,_hFourImpliesQ16,_hSeventeen⟩ :=
    hparent.2 hhigh
  obtain ⟨hEta,hTheta,hPhi,hCasesU,hNine,hFour0,hFour1,hFive⟩ := hGeneric
  change eta ≤ 1 at hEta
  change theta ≤ 1 at hTheta
  change phi ≤ 1 at hPhi
  change u 10 = 4 ∨ u 10 = 5 ∨ u 10 = 9 at hCasesU
  have he10 := next_column_no_overflow R L 10 (by omega) hR.2.2.2.1 hcR
  have hi10 : L-1-10 = L-11 := by omega
  rw [hi10] at he10
  change Q 10 + 10*(carry R 11+carry R (L-10)) =
    2*R 10+carry R 10+phi at he10
  rw [hRB10Zero,hRL10] at he10
  have hBalance : Q 10 + 10*carry R 11 = 2*R 10+1+phi := by omega
  have hNineQ : u 10 = 9 → Q 10 = 9 := by
    intro h9
    obtain ⟨_heta0,_hT10,_htheta,hR10,hEq,_hUL11,_hTL11⟩ := hNine h9
    change R 10 = 9 at hR10
    change carry R (L-10) = phi at hEq
    have hphi0 : phi = 0 := by omega
    have hRL11 : carry R 11 = 1 := by
      change (R 10 + carry R 10) / 10 = 1
      rw [hR10,hRL10]
    have h := hBalance
    rw [hR10,hRL11,hphi0] at h
    omega
  have hFourZeroQ : u 10 = 4 → eta = 0 → Q 10 = 9 := by
    intro h4 heta0
    obtain ⟨_hT10,hR10,_htheta,hEq,_hUL11,_hTL11⟩ := hFour0 h4 heta0
    change R 10 = 9 at hR10
    change carry R (L-10) = phi at hEq
    have hphi0 : phi = 0 := by omega
    have hRL11 : carry R 11 = 1 := by
      change (R 10 + carry R 10) / 10 = 1
      rw [hR10,hRL10]
    have h := hBalance
    rw [hR10,hRL11,hphi0] at h
    omega
  have hFourOneQ : u 10 = 4 → eta = 1 →
      Q 10 = 1+2*theta+phi ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4) := by
    intro h4 heta1
    obtain ⟨_hT10,hR10,_hBack,_hUL11,_hTL11⟩ := hFour1 h4 heta1
    change R 10 = theta at hR10
    have hR10le : R 10 ≤ 1 := by omega
    have hRL11 : carry R 11 = 0 := by
      change (R 10 + carry R 10) / 10 = 0
      rw [hRL10]
      omega
    have h := hBalance
    rw [hRL11,hR10] at h
    have heq : Q 10 = 1+2*theta+phi := by omega
    exact ⟨heq,by omega⟩
''')
parts.append(r'''  have hFiveQ : u 10 = 5 →
      Q 10 = 9 ∧ T 10 = 12 ∧ R 10 = 4 ∧
      eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0 := by
    intro h5
    obtain ⟨hT10,hR10,hR10le,_hBack,_hUL11,_hTL11⟩ := hFive h5
    change T 10 = 11+eta at hT10
    change R 10 = 2+2*eta+theta at hR10
    change R 10 ≤ 5 at hR10le
    have hR10lo : 2 ≤ R 10 := by omega
    have hRL11 : carry R 11 = 0 := by
      change (R 10 + carry R 10) / 10 = 0
      rw [hRL10]
      omega
    have heq := hBalance
    rw [hRL11] at heq
    have hQlo : 5 ≤ Q 10 := by omega
    have hQ9 : Q 10 = 9 := by omega
    have hR4 : R 10 = 4 := by omega
    have hphi0 : phi = 0 := by omega
    have heta1 : eta = 1 := by omega
    have htheta0 : theta = 0 := by omega
    have hT12 : T 10 = 12 := by omega
    exact ⟨hQ9,hT12,hR4,heta1,htheta0,hphi0,hRL11⟩
  have hQPositive : 1 ≤ Q 10 := by
    rcases hCasesU with h4 | h5 | h9
    · by_cases heta0 : eta = 0
      · have h := hFourZeroQ h4 heta0
        omega
      · have heta1 : eta = 1 := by omega
        have h := (hFourOneQ h4 heta1).1
        omega
    · have h := (hFiveQ h5).1
      omega
    · have h := hNineQ h9
      omega
  have hQRefined : Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9 := by omega
  exact ⟨⟨hphysical.1,hsmall,hTailSaved⟩,hQPositive,hQRefined,
    hNineQ,hFourZeroQ,hFourOneQ,hFiveQ⟩
''')
imports=['P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits',
         'P196.Direct196Nongrowth.Q1127161716NineTailCut']
settings='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
header='\n'.join('import '+x for x in imports)+'\n\n'+'''/-! SAME actual Q16 attachment. The complete FutureEleventh conclusion and width
corollary are retained, as is the complete generic tail profile. All new facts
are conclusions about the supplied current row and its deterministic successors.
Source only: original native verification is still pending. -/
'''+f'namespace {module}\n'+settings+'\n'
source=header+type_source+' := by\n'+''.join(parts)+f'\n#print axioms {endpoint}\nend {module}\n'
audit_header=f'import {module}\n'+settings+'\n'
example=type_source.replace('theorem '+endpoint,'example',1)+' :=\n  '+module+'.'+endpoint+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit=audit_header+example+'\n#print axioms '+module+'.'+endpoint+'\n'
metadata={'module':module,'endpoints':[module+'.'+endpoint],
          'type_examples':[example],'audit_header':audit_header,'audit_layout':'batched'}
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
         'gitblob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save_json(path,obj):path.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n')
(D/'ElevenSixFourteenQSixteenTailAttachment.lean.txt').write_text(source)
(D/'ImportedAudit.lean.txt').write_text(audit)
save_json(D/'ENDPOINTS.json',metadata)
checks=[]
def check(name,condition):
 checks.append({'name':name,'pass':bool(condition)})
 if not condition:raise AssertionError(name)
check('exact_pinned_FutureEleventh_R1',pin(parent)['sha256']=='3a23703cca6402ade77daedeb4d3f3375704208e0c95df4012436c34c43f9044')
check('exact_pinned_Q16_generic',pin(generic)['sha256']=='7904ce087fd24f26a3675f2e9cfafe49a2458a8ae83a23797e4d437e10a06912')
check('public_parameters_byte_exact',declaration(source,endpoint)[len('theorem '+endpoint):].startswith(premises))
check('complete_parent_conclusion_literal',source.count(parent_expr)==1 and audit.count(parent_expr)==1)
check('complete_parent_width_conclusion_literal',width_expr.strip() in source and width_expr.strip() in audit)
check('complete_generic_numeric_tail_alpha_copy',tail_expr in source and tail_expr in audit)
check('generic_alpha_map_is_invertible',re.sub(r'\b(Q|S|Z|W)\b',lambda m:{'Q':'q','S':'s','Z':'t','W':'r'}[m.group()],tail_expr)==tail)
check('only_two_direct_imports',re.findall(r'^import (.+)$',source,re.M)==imports)
check('exactly_one_public_endpoint',re.findall(r'^theorem (\w+)',source,re.M)==[endpoint])
check('full1_audit_exact_regeneration',audit==metadata['audit_header']+'\n'.join(metadata['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in metadata['endpoints']))
check('full1_audit_type_exact',example.startswith(type_source.replace('theorem '+endpoint,'example',1)))
check('audit_layout_batched',metadata['audit_layout']=='batched')
check('no_admitted_or_native_proof',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',source))
check('no_new_public_age_or_tail_premise','h16' not in premises and 'eta' not in premises and premises==base[len('theorem actual196_future_eleventh_exits'):cut+2])
check('original_terminal_clock_preserved',all(x in premises for x in ['hcU','hcT','hcR','hcQ','hcS','hcZ','hpal']))
check('same_actual_six_step_representation','iterPairs_representation (orbit 196 t) d u L 6 hd' in source and 'orbit_add' in source)
check('no_replacement_Q_canonical_witness','Canonical' not in ''.join(parts).split('have hstate')[0])
check('entire_tail_retained_before_projection','have hTailSaved := hTailFull' in source)
check('generic_physical_consumed_once',source.count('Q1127161716NineTailCut.growth_two_nongrowths_nine_tail_cut')==1)
check('genuine_sixth_API_consumed_once',source.count('ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth')==1)
check('current_nongrowth_column_equation_consumed','next_column_no_overflow R L 10' in source)
check('all_fixed_tail_emissions_present',all(f'have hQ{i} : Q {i} = 9' in source for i in range(6,10)))
check('all_fixed_actual_low_carries_present',all(f'have hRL{i} : carry R {i} = 1' in source for i in range(7,11)))
check('five_case_actual_cuts_in_conclusion','eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0' in type_source)
check('source_options_preserved',all(x in source for x in ['autoImplicit false','Elab.async false','maxRecDepth 100000','maxHeartbeats 4000000']))
save_json(D/'STATIC_CHECKS.json',{'status':'PASS_AUTHOR_STATIC_ONLY_NO_NATIVE','checks':checks,'count':len(checks),'source':pin(source),'audit':pin(audit)})
provenance={
 'status':'SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING',
 'module':module,'public_endpoint_count':1,'direct_imports':imports,
 'source':pin(source),'audit':pin(audit),'metadata':pin((D/'ENDPOINTS.json').read_bytes()),
 'parent_bindings':[
  {'module':imports[0],'local_path':str(parent_path),'pin':pin(parent),
   'revision':'prelaunch R1 full3','native_status':'PENDING',
   'public_apis':['actual196_future_eleventh_exits','actual196_future_eleventh_width'],
   'immutable_owner':'Use the existing root source-bundle manifest; not reconstructed by this author.'},
  {'module':imports[1],'local_path':str(generic_path),'pin':pin(generic),
   'source_owner':'8c50089ea05ff8c94f4b2544ea6299cec48bb545',
   'source_directory':'research/checkpoints/serotine91-q1127161716-nine-tail-cut-20261224',
   'native_status':'PENDING','independent_source_review':'40 static checks and 12 mathematical findings; root archived the exact report.'}
 ],
 'preservation':{
  'public_parameters':'Byte-identical to actual196_future_eleventh_exits.',
  'first_conjunct':'Complete parent conclusion copied literally, including every conditional branch and actual carry.',
  'second_conjunct':'Complete existing actual196_future_eleventh_width conclusion.',
  'conditional_tail':'Complete numeric_fourth_palindrome_tail_cut conclusion, with only q/s/t/r renamed to Q/S/Z/W.',
  'same_history':'SAME supplied d,L; all successor arrays are deterministic nextColumns expressions. The original t+6 representation supplies the last pre-palindrome row.',
  'generic_proof':'Imported unchanged; no new generic obstruction or palindrome criterion.'
 },
 'api_reuse':{
  'genuine_sixth':'actual196_six_fourteen_future_sixth supplies exact Q first5 and low carry R6=1.',
  'foundation_source':{'path':str(R/'r5_review_dependencies/LychrelDigitSums.lean.txt'),
    'sha256':'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'},
  'foundation_apis':['folded_emission_no_overflow','next_column_no_overflow',
    'NormalizationBridge.canonical_admissible','NormalizationBridge.admissible_next',
    'iterPairs_representation','step_palindrome_iff','orbit_add'],
  'numeric_transport_template':{'path':str(R/'q_seventeen_exclusion/ElevenSixFourteenQSeventeenExclusion.lean.txt'),
    'source_owner':'3f6ad797476e8d7960e8ce66ec2961e0338df82d',
    'source_sha256':'b52f4ff0bb446d7ff8755d030945c17738aaa1fe6d9194f7e965b10b5a53b6f1',
    'scope':'Existing SAME global six-step representation text; the final all-small conclusion is the attachment-specific use.'}
 },
 'new_conclusions':[
  'Under Q5=16, Q6=Q7=Q8=Q9=9, so the exact ten-column generic prefix applies.',
  'The generic full tail profile is retained and Q10 is restricted to {1,2,4,9}.',
  'U10=9 or U10=4 with eta=0 implies Q10=9.',
  'U10=4 with eta=1 implies Q10=1+2*theta+phi and Q10 in {1,2,4}.',
  'U10=5 implies Q10=9,T10=12,R10=4,eta=1,theta=phi=0 and low carry R11=0.'
 ],
 'scope_records':{'initial':8052,'clarified':8056,'prior_no_exact_owned_endpoint_reply':8028},
 'verification':{'author_static_checks':len(checks),'native_processes':0,'inverse_queries':0,
                 'orbit_queries':0,'finite_input_evaluations':0,'ref_mutations':0,
                 'qualification':'Static author checks are not original Lean acceptance.'}
}
save_json(D/'PROVENANCE.json',provenance)
print(json.dumps({'status':provenance['status'],'files':{
 p.name:pin(p.read_bytes()) for p in sorted(D.iterdir()) if p.is_file() and p.name!='build_source.py'},
 'author_static_checks':len(checks)},indent=2))
