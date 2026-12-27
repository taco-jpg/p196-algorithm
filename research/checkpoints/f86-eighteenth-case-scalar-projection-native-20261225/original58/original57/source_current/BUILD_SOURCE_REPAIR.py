import hashlib,json,pathlib,re
BASE=pathlib.Path('/home/agent/root64-post173-recovery/current56-original-custody/original/r64-fourteen-three-fifteenth-seventeenth-native')
OLD=pathlib.Path('/workspace/scratch/f86b97150128/current-recovery/root-three-nine-seventeenth-source/packet')
OUT=pathlib.Path('/home/agent/root64-post173-recovery/seventeenth-normalization-repair')
NAME='OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport'
source=(BASE/'lean/P196/Actual196NongrowthAdjacency'/f'{NAME}.lean').read_text();original=source;operations=[]
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def replace(old,new,kind,expected=1):
 global source
 assert source.count(old)==expected,(kind,source.count(old),expected)
 for _ in range(expected):
  i=source.index(old);operations.append({'kind':kind,'offset':i,'before':old,'after':new});source=source[:i]+new+source[i+len(old):]
replace('SOURCE_ONLY_UNCOMPILED. The original complete telescope and prior conclusion are retained.','REPAIR_SOURCE_ONLY_UNCOMPILED. The original complete telescope and prior conclusion are retained.\nThe prior b496fe94 native attempt failed; this successor normalizes local proof expressions.','accurate_prior_failure_provenance')
pattern=re.compile(r'^( *)have (\w+) := (row_high|row_ng|row_grow) (.+) (L|W|\(L \+ 1\)) (\d+) (.+)$',re.M)
matches=list(pattern.finditer(source));assert len(matches)==35,len(matches)
for m in reversed(matches):
 indent,name,lemma,X,N,i,tail=m.groups();i=int(i)
 if lemma=='row_high':prop=f'carry {X} ({N} - {i}) = ({X} {i} + carry {X} ({N} - {i+1})) / 10'
 elif lemma=='row_ng':prop=f'nextColumns {X} {N} {i} = ({X} {i} + carry {X} {i}) % 10 +\n{indent}    ({X} {i} + carry {X} ({N} - {i+1})) % 10'
 else:prop=f'nextColumns {X} {N} {i+1} = ({X} {i+1} + carry {X} {i+1}) % 10 +\n{indent}    ({X} {i} + carry {X} ({N} - {i+1})) % 10'
 new=f'{indent}have {name} : {prop} :=\n{indent}  {lemma} {X} {N} {i} {tail}';old=m.group(0);pos=m.start();assert source[pos:pos+len(old)]==old
 operations.append({'kind':'concrete_definitional_row_type','offset':pos,'before':old,'after':new});source=source[:pos]+new+source[pos+len(old):]
replace('  let C := nextColumns B (L + 1)\n  have hC : Admissible (L + 1) C := by','  let C := nextColumns B (L + 1)\n  change carry B (L + 1) = 0 at hB0\n  have hC : Admissible (L + 1) C := by','match_local_B_nongrowth_equality',4)
replace('    future_prefix_zero q L hq hB hL hg h12 h13\n  have qbit','    future_prefix_zero q L hq hB hL hg h12 h13\n  change carry B 14 = 0 at hBl14\n  have qbit','match_first_prefix_local_B_equality')
replace('    future_prefix_zero q L hq hB hL hg h12 h13\n  have bbit','    future_prefix_zero q L hq hB hL hg h12 h13\n  change B 13 = 0 at hB13\n  change carry B 14 = 0 at hBl14\n  have bbit','match_second_prefix_local_B_equalities')
replace('      NormalizationBridge.admissible_next B (L + 1) hB\n  have qb16','      NormalizationBridge.admissible_next B (L + 1) hB\n  change carry B 16 = 0 at hBl16\n  change carry C 16 = 0 at hCl16\n  change carry B ((L + 1) - 16) = 1 at hBh16\n  change carry C ((L + 1) - 16) = 1 at hCh16\n  have qb16','match_sixteenth_local_equalities')
replace('      NormalizationBridge.admissible_next B (L + 1) hB\n  have qb18','      NormalizationBridge.admissible_next B (L + 1) hB\n  change carry B 17 = 0 at hBl17\n  change carry C 17 = 0 at hCl17\n  change carry B ((L + 1) - 17) = 1 at hBh17\n  change carry C ((L + 1) - 17) = 1 at hCh17\n  have qb18','match_seventeenth_local_equalities')
replace('      have hLow1 : carry P 1 = 1 := by rw [row_low P 0, hP0]','      have hLow1 : carry P 1 = 1 := by simp only [carry, hP0]','explicit_carry_zero_base_case')
reverse=source
for op in reversed(operations):
 i=op['offset'];assert reverse[i:i+len(op['after'])]==op['after'];reverse=reverse[:i]+op['before']+reverse[i+len(op['after']):]
assert reverse==original
def headers(s):return [(m.group(0),s[m.start():s.index(':=',m.end())]) for m in re.finditer(r'^(?:private )?theorem \w+',s,re.M)]
assert headers(source)==headers(original)
assert re.findall(r'^(?:import|open|set_option|namespace|end) .+$',source,re.M)==re.findall(r'^(?:import|open|set_option|namespace|end) .+$',original,re.M)
audit=(BASE/'lean/Audits'/f'{NAME}.lean').read_bytes();OUT.mkdir(parents=True,exist_ok=True)
files={f'{NAME}.lean.txt':source.encode(),'FullTypeAudit.lean.txt':audit,'prior/FailedSource.lean.txt':original.encode(),'prior/OriginalCompileFailure.log':(BASE/'evidence'/f'{NAME}.compile.log').read_bytes(),'prior/OriginalRun.json':(BASE/'evidence/run.json').read_bytes(),'PUBLIC_TYPES.json':(OLD/'PUBLIC_TYPES.json').read_bytes(),'PRIOR_EXACT_SOURCE_CLOSURE.json':(OLD/'EXACT_SOURCE_CLOSURE.json').read_bytes(),'REPAIR_OPERATIONS.json':(json.dumps({'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','operations':operations,'full_inverse':True,'public_headers_unchanged':True},indent=2)+'\n').encode()}
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','P196':'UNDECIDED','failed_actual_head':'b496fe94715f2c634f7a104bd5d25d176bedacca','failed_original_custody':'b12865accda83f91cac2cdaa06e65a5f2dc1d9c2','original_run':52036712608,'original_job':160895761513,'attempt':1,'source':fp(source),'audit':fp(audit),'source_author':'root','original_source':'3d7608206cec5c4989f445c2ad6d47128b332f78','original_source_sha256':fp(original)['sha256'],'original17_14_five_full_type_unchanged':True,'all_declaration_headers_unchanged':len(headers(source)),'operations':len(operations),'concrete_row_type_annotations':35,'mathematical_conclusion_changed':False,'imports_options_resources_unchanged':True,'dependencies':'ThreeFifteenth original three-stage success is under independent original verification; no new dependency admission asserted by this source repair.','native_execution':0,'full_original_diagnostic_preserved':True,'independent_review':None}
files['SOURCE_REPAIR_SCOPE.json']=(json.dumps(scope,indent=2)+'\n').encode()
types=json.loads(files['PUBLIC_TYPES.json']);files['prior/PUBLIC_TYPES.json']=files['PUBLIC_TYPES.json'];types['source']={'file':f'{NAME}.lean.txt',**fp(source)};files['PUBLIC_TYPES.json']=(json.dumps(types,indent=2,ensure_ascii=False)+'\n').encode()
closure=json.loads(files['PRIOR_EXACT_SOURCE_CLOSURE.json']);closure['current_target']['source']={'file':f'{NAME}.lean.txt',**fp(source)};closure['qualification']='Historical 54 accepted records and three pending source descriptors are preserved. Current source alone is repaired; graph, imports and public endpoint are unchanged. Any later native gate must bind current original admissions separately.';files['EXACT_SOURCE_CLOSURE.json']=(json.dumps(closure,indent=2,ensure_ascii=False)+'\n').encode()
for name,b in files.items():
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
(OUT/'BODY_BINDINGS.json').write_text(json.dumps({'schema':1,'files':{n:fp(b) for n,b in files.items()}},indent=2)+'\n')
print(json.dumps({'directory':str(OUT),'source':fp(source),'audit':fp(audit),'operations':len(operations),'row_annotations':len(matches),'theorems':len(headers(source))}))
