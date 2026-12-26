"""Read-only finite-source and retained-list review. No Lean or transition calls."""
from pathlib import Path
import hashlib
import json
import re

BASE = Path('/workspace/scratch/494839441414')
ROOT = BASE / 'cp99_root'
SRC = ROOT / 'src/P196/W20ScalarT240'
OUT = BASE / 'frontier_cp113_finite_review'
OUT.mkdir(exist_ok=True)

def pin(raw):
    if isinstance(raw, str): raw = raw.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}

checks = []
def ck(name, result, detail=None):
    checks.append({'check':name,'pass':bool(result),**({} if detail is None else {'detail':detail})})
    if not result: raise AssertionError(name)

def declarations(text):
    starts = list(re.finditer(r'(?m)^(private )?(def|theorem) (\w+)\b', text))
    result=[]
    for i,m in enumerate(starts):
        block=text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
        block=block.split('\n#print axioms',1)[0].split('\nend W20ScalarT240.',1)[0].rstrip()+'\n'
        typ=block.split(':=',1)[0].rstrip()+'\n'
        result.append({'name':m.group(3),'kind':m.group(2),'private':bool(m.group(1)),
            'declaration':pin(block),'type':pin(typ),'complete_type':typ})
    return result

def parse_tree(expr):
    token_re=re.compile(r'\s*(\.node|\.empty|\(|\)|\[[0-9, ]*\])')
    tokens=[]; pos=0
    while pos<len(expr):
        m=token_re.match(expr,pos)
        if not m:
            if not expr[pos:].strip():break
            raise AssertionError('non-literal tree syntax')
        tokens.append(m.group(1));pos=m.end()
    def read(i):
        if tokens[i]=='.empty':return [],0,i+1
        assert tokens[i:i+2]==['(','.node']
        left,lh,j=read(i+2)
        assert tokens[j].startswith('[')
        value=json.loads(tokens[j]);right,rh,k=read(j+1)
        assert tokens[k]==')'
        return left+[value]+right,max(lh,rh)+1,k+1
    members,height,end=read(0)
    assert end==len(tokens)
    return members,height

saved_path=ROOT/'NEW_N12_PHASE22_DEPTH11_TO36_DATA.json'
saved_raw=saved_path.read_bytes();saved=json.loads(saved_raw)
ck('saved_C_exact_identity',pin(saved_raw)=={
    'git_blob':'b3d79027878579e80206e3d818207527cd3748eb',
    'bytes':len(saved_raw),'sha256':'d47bebb00f2a3db8a91ecaa8622a8893e034afb28bd39ba385097f2ab4e0bc03'})
origin_early=json.loads((ROOT/'N12_GOOD_ELEVEN_PHASE31_ORIGIN.json').read_bytes())
origin_late=json.loads((ROOT/'N12_GOOD_LATE_PHASE36_ORIGIN.json').read_bytes())
pairs={(5,1),(6,0),(9,1),(10,0),(10,1),(14,1),(15,0)}
ck('both_saved_origins_exact_pair_family',set(map(tuple,origin_early['pairs']))==pairs==set(map(tuple,origin_late['pairs'])))
ck('both_origins_exact_saved_C',origin_early['input_git']==origin_late['input_git']==pin(saved_raw)['git_blob'] and origin_early['input_sha256']==origin_late['input_sha256']==pin(saved_raw)['sha256'])
ck('no_transition_rerun_in_saved_origin',origin_early['transitions_executed']==origin_late['new_transitions']==saved['new_transitions_during_parsing']==0)
prefixes={32:[18,1,2,0,7,3],33:[10,3,2,7,10],34:[1,7,4,15,1],35:[6,8,11,10,7]}
early_name='Terminal22N12GoodElevenTrees';late_name='Terminal31N12GoodLateTrees'
tree_sources={early_name:(SRC/(early_name+'.lean')).read_text(),late_name:(SRC/(late_name+'.lean')).read_text()}
lists={};tree_records=[]
for name,text in tree_sources.items():
    ck(name+':no_untrusted_proof_directives',not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',text))
    for m in re.finditer(r'(?m)^def tree(\d+) : PrefixTree := (.*)$',text):
        s=int(m.group(1));members,height=parse_tree(m.group(2));lists[s]=members
        union=sorted({tuple(q) for r in saved['records'] if r['phase']==s and (r['V'],r['K']) in pairs for q in r['states']})
        if s in prefixes:union=[q for q in union if list(q[:len(prefixes[s])])==prefixes[s]]
        if s==36:union=[q for q in union if q[4]==15]
        ck(f'phase{s}:literal_tree_equals_saved_union_with_exact_current_guard',members==list(map(list,union)))
        ck(f'phase{s}:bounded_digits_and_unique_members',len({tuple(q) for q in members})==len(members) and all(all(0<=x<=18 for x in q) for q in members))
        ck(f'phase{s}:at_alias_is_complete_tree_members',f'def at{s} : List (List Nat) := members tree{s}' in text)
        count=(origin_early['phase_counts'] if s<=31 else origin_late['counts'])[str(s)]
        ck(f'phase{s}:saved_count',len(members)==count)
        tree_records.append({'phase':s,'count':len(members),'prefix_lengths':sorted({len(q) for q in members}),
            'tree_height':height,'literal_expression':pin(m.group(2)),
            'ordered_members':pin(json.dumps(members,separators=(',',':'))+'\n'),
            'saved_pair_records':sum(r['phase']==s and (r['V'],r['K']) in pairs for r in saved['records']),
            'filter':prefixes.get(s,'index4=15' if s==36 else None)})
ck('fifteen_unique_phase_lists',sorted(lists)==list(range(22,37)))
early_guard='def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  if s=27 then decide (q.getD 6 0≠10) else true'
late_guard='def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  if s=32 then decide (q.take 6=[18,1,2,0,7,3]) else\n  if s=33 then decide (q.take 5=[10,3,2,7,10]) else\n  if s=34 then decide (q.take 5=[1,7,4,15,1]) else\n  if s=35 then decide (q.take 5=[6,8,11,10,7]) else\n  if s=36 then decide (q.getD 4 0=15) else true'
ck('early_actual27_guard_exact',early_guard in tree_sources[early_name])
ck('late_exact_first_tuple_prefix_and_terminal_guards',late_guard in tree_sources[late_name])

capture_path=ROOT/'checkpoint113/ROOT_CAPTURE.json'
capture_raw=capture_path.read_bytes();capture=json.loads(capture_raw)
captured={x['module']:x for x in capture['modules']}
stage_records=[];declaration_records=[];file_pins={str(saved_path):pin(saved_raw),str(capture_path):pin(capture_raw)}
for name,text in tree_sources.items():
    file_pins[str(SRC/(name+'.lean'))]=pin(text)
    declaration_records.append({'module':name,'source':pin(text),'declarations':declarations(text)})
    ck(name+':capture_source_exact',all(pin(text)[k]==captured[name]['source'][k] for k in ('git_blob','bytes','sha256')))
for s in range(22,36):
    name=(f'Terminal22N12GoodElevenStep{s}' if s<=30 else f'Terminal31N12GoodLateStep{s}')
    dep=early_name if s<=30 else late_name
    source_path=SRC/(name+'.lean');text=source_path.read_text()
    parts=[json.loads(x) for x in re.findall(r'(?m)^private def part\d+ : List \(List Nat\) := (\[.*\])$',text)]
    flat=[q for part in parts for q in part]
    ck(name+':full_exact_partition',flat==lists[s])
    ck(name+':all_parts_bounded_eight',all(1<=len(x)<=8 for x in parts))
    header=f'import P196.W20ScalarT240.{dep}\n\nnamespace W20ScalarT240.{name}\nopen PrefixTreeMembership PrefixWindow45 ExceptionalPrefix\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\nopen {dep}\n\n'
    blocks=[]
    for i,part in enumerate(parts):
        blocks.append(f'private def part{i} : List (List Nat) := '+json.dumps(part,separators=(',',':'))+'\n'+
          f'theorem piece{i} : ∀ c : Fin 2, part{i}.all (fun q => decide (\n'+
          f'    partialEdgeB {s} q ((partialRaw {s} q c.val).drop (advance {s})) c.val=true →\n'+
          f'    targetGuard {s+1} ((partialRaw {s} q c.val).drop (advance {s}))=true →\n'+
          f'    contains ((partialRaw {s} q c.val).drop (advance {s})) tree{s+1}=true))=true := by\n'+
          f'  decide +kernel\n#print axioms piece{i}\n\n')
    src=f'Terminal22N12GoodElevenTrees.at31' if s==31 else f'at{s}'
    partition='part'+str(len(parts)-1)
    for i in reversed(range(len(parts)-1)):partition=f'part{i} ++ ({partition})'
    proof=f'theorem phase{s} : treeStepClaim {s} {src} tree{s+1} (targetGuard {s+1}) := by\n  unfold treeStepClaim\n  intro c\n  have partition : {src}={partition} := by rfl\n  rw [partition]\n  repeat rw [List.all_append]\n  rw ['+', '.join(f'piece{i} c' for i in range(len(parts)))+f'] <;> rfl\n\n#print axioms phase{s}\nend W20ScalarT240.{name}\n'
    ck(name+':entire_source_equals_exact_finite_schema',text==header+''.join(blocks)+proof)
    ck(name+':capture_source_exact',all(pin(text)[k]==captured[name]['source'][k] for k in ('git_blob','bytes','sha256')))
    run_paths=sorted(ROOT.glob(name+'.attempt*.run.json'))
    runs=[json.loads(x.read_bytes()) for x in run_paths]
    successful=[(p,r) for p,r in zip(run_paths,runs) if r['exit_code']==0]
    ck(name+':exactly_one_pass_for_current_source',len(successful)==1 and successful[0][1]['actual_source_sha256']==pin(text)['sha256'])
    run_path,run=successful[0]
    ck(name+':original_bounds_and_no_dependency_execution',run['bounds']=={'seconds':1200,'address_space_bytes':6442450944} and run['source_unchanged_during_run'] is True and run['accepted_foundation_compiles']==run['accepted_foundation_replays']==0 and run['canonical_acceptance'] is False)
    log=Path(run['log']).read_text()
    observed=re.sub(r'\.olean serialization took [^\n]*\n','',log)
    ck(name+':all_piece_axioms_observed_empty',all(f"'W20ScalarT240.{name}.piece{i}' does not depend on any axioms" in observed for i in range(len(parts))))
    ck(name+':aggregate_axioms_observed_propext',f"'W20ScalarT240.{name}.phase{s}' depends on axioms: [propext]" in observed)
    stage_records.append({'phase':s,'module':name,'source':pin(text),'piece_count':len(parts),
        'source_count':len(flat),'target_count':len(lists[s+1]),'exact_type':proof.split(':= by',1)[0].rstrip()+'\n',
        'review_scope':'author_source_and_partition_check; independent semantic peer separately pending' if 27<=s<=30 else 'independent complete source/type/body/partition review',
        'original_successful_run':pin(run_path.read_bytes()),'original_log':pin(log),
        'elapsed_seconds':run['elapsed_seconds'],'failed_attempts_preserved':[pin(p.read_bytes()) for p,r in zip(run_paths,runs) if r['exit_code']!=0],
        'observed_piece_axioms':[],'observed_aggregate_axioms':['propext'],
        'original_object_metadata':captured[name]['original_object'],
        'object_bytes_read_or_recompiled_in_this_review':False})
    declaration_records.append({'module':name,'source':pin(text),'declarations':declarations(text)})
    file_pins[str(source_path)]=pin(text)
    for p,r in zip(run_paths,runs):
        file_pins[str(p)]=pin(p.read_bytes());lp=Path(r['log']);file_pins[str(lp)]=pin(lp.read_bytes())

seed_name='Terminal22N12GoodElevenSeed';seed=(SRC/(seed_name+'.lean')).read_text()
ck('seed_exact_kernel_decision_and_finite_domains','∀ V : Fin 19, ∀ K : Fin 2, ∀ B : Fin 19,' in seed and '(V.val,K.val)∈goodPairs' in seed and '(V.val+1)%10+(V.val+K.val)%10,B.val] tree22=true := by\n  decide +kernel' in seed)
ck('seed_no_extra_axiom_or_oracle',not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',seed))
file_pins[str(SRC/(seed_name+'.lean'))]=pin(seed)
declaration_records.append({'module':seed_name,'source':pin(seed),'declarations':declarations(seed)})
final_observation={'phase36_states':len(lists[36]),'sixth_values':sorted({q[5] for q in lists[36]}),
    'seventh_values_if_sixth15':sorted({q[6] for q in lists[36] if q[5]==15}),
    'sixth15_seventh5_row_count':sum(q[5]==15 and q[6]==5 for q in lists[36]),
    'transition_evaluation':False,'operation':'Projection of already retained exact final literal rows only.'}
ck('final_sixth_domain_exact_saved_rows',final_observation['sixth_values']==[2,15])
ck('corrected_auxiliary_seventh_retains_five',final_observation['seventh_values_if_sixth15']==[0,1,2,3,5] and final_observation['sixth15_seventh5_row_count']==8)
result={'schema':'p196-cp113-fourteen-finite-stages-review-comparison-v1',
    'status':'PASS_SAVED_DATA_PARTITIONS_AND_FULL_FINITE_SOURCE_SCHEMA',
    'checks':checks,'check_count':len(checks),'saved_data':pin(saved_raw),
    'root_capture':pin(capture_raw),'phase_trees':tree_records,'stages':stage_records,
    'complete_declarations':declaration_records,'file_pins':file_pins,
    'final_saved_projection':final_observation,
    'review_execution':{'Lean_invocations':0,'transition_evaluations':0,'original_object_byte_reads':0,
        'artifact_acquisitions':0,'ref_mutations':0},
    'scope_qualification':'Root ten stages independently reviewed; frontier four stages receive source/partition author checks here and an independent semantic peer separately. Actual-row wrappers are reviewed in runtime lane.'}
raw=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
(OUT/'COMPARISON.json').write_bytes(raw)
print(json.dumps({'comparison':pin(raw),'checks':len(checks),'stages':len(stage_records),
    'pieces':sum(x['piece_count'] for x in stage_records),
    'declarations':sum(len(x['declarations']) for x in declaration_records),
    'final_saved_projection':final_observation,'files':len(file_pins)}))
