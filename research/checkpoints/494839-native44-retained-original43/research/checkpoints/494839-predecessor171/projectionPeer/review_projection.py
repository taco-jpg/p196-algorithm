"""Independent source/API metadata comparison; no Lean or model invocation."""
from pathlib import Path
import hashlib,json,re,ast

ROOT=Path('/workspace/scratch/494839441414')
AUTHOR=ROOT/'root_terminal_five_lift/projection'
OUT=Path(__file__).resolve().parent
checks=[]

def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

def check(name,test):
    checks.append({'check':name,'pass':bool(test)})
    if not test:raise AssertionError(name)

def put(name,v):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    raw=(json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode()
    with p.open('xb') as f:f.write(raw)
    return {'path':name,**pin(raw)}

def copy(path,name):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    raw=path.read_bytes()
    with p.open('xb') as f:f.write(raw)
    return {'path':name,**pin(raw)}

def declarations(text):
    starts=list(re.finditer(r'(?m)^(?:(private) )?(def|theorem|structure) ([A-Za-z0-9_]+)',text))
    result=[]
    for m in starts:
        stop=re.search(r'(?m)^(?:private )?(?:def|theorem|structure) |^#print axioms |^end ',text[m.end():])
        end=m.end()+stop.start() if stop else len(text)
        full=text[m.start():end]
        result.append({'name':m[3],'kind':m[2],'visibility':'private' if m[1] else 'public','full':full,'full_pin':pin(full.encode())})
    return result

index_raw=(AUTHOR/'INDEX.json').read_bytes();index=json.loads(index_raw)
check('author_index_exact',pin(index_raw)['git_blob']=='d898dc379a978347aa8c1ac737f93370946035b5')
for f in index['files']:
    raw=(AUTHOR/f['path']).read_bytes()
    check('whole_file_pin:'+f['path'],all(pin(raw)[k]==f[k] for k in ('git_blob','bytes','sha256')))
    copy(AUTHOR/f['path'],'author/'+f['path'])
copy(AUTHOR/'INDEX.json','author/INDEX.json');copy(AUTHOR/'HANDOFF.json','author/HANDOFF.json')
api=json.loads((AUTHOR/'COMPLETE_API.json').read_text());handoff=json.loads((AUTHOR/'HANDOFF.json').read_text())
src=(AUTHOR/'PartialPrefixProjection.lean.txt').read_text()
check('current_subject_exact',pin(src.encode())==api['source']==handoff['source'] and api['source']['git_blob']=='bb10e6544b4ad6163b5bcb8e47895582325f7237')
check('current_whole_api_exact',pin((AUTHOR/'COMPLETE_API.json').read_bytes())==handoff['full_api'] and handoff['full_api']['git_blob']=='039c851e375b3b0875c819153980f7e29fc053a1')
check('source_status',index['status']==api['status']==handoff['status']=='SOURCE_ONLY_NOT_INVOKED' and handoff['native']=='NOT_INVOKED')
check('whole_source_in_api',api['complete_source']==src)
own=declarations(src);names=[x['name'] for x in own]
check('three_exact_declarations',names==api['declarations']==api['prints']==['partialRaw_append_take','partial_edge_append_prefix','partial_edge_one_column'])
check('three_exact_prints',re.findall(r'(?m)^#print axioms (\S+)$',src)==names)
types=[d['full'].split(' := by',1)[0] for d in own]
check('all_public_types_exact',types==api['complete_types'])
check('no_unsafe_or_unproved_terms',not re.search(r'\b(?:sorry|admit|native_decide|axiom)\b',re.sub(r'/\-.*?\-/','',src,flags=re.S)))
check('scope_and_visibility','namespace W20ScalarT240.PartialPrefixProjection' in src and 'open ExceptionalPrefix' in src and 'set_option autoImplicit false' in src)
check('sole_import',re.findall(r'(?m)^import (\S+)$',src)==['P196.W20ScalarT240.PrefixPhysical'])

foundation_path=ROOT/'root_native4_repair_control_review/reference/MANIFEST.json'
foundation_raw=foundation_path.read_bytes();foundation=json.loads(foundation_raw)
selected={x['module'].split('.')[-1]:x for x in foundation['foundation_bundle']['selected']}
references={};original_rows=[]
for r in api['references']:
    text=(AUTHOR/r['path']).read_text();module=Path(r['path']).name.split('.')[0]
    check('reference_complete_text:'+module,text==r['complete_text'])
    check('reference_complete_pin:'+module,pin(text.encode())==r['source'])
    check('exact_accepted_source_sha:'+module,r['source']['sha256']==selected[module]['source_sha256'])
    check('complete_qualification_record:'+module,r['qualification']==selected[module])
    references[module]={'path':r['path'],'pin':r['source'],'text':text,'declarations':declarations(text),'imports':re.findall(r'(?m)^import (\S+)$',text)}
    original_rows.append(selected[module])
check('all_five_references',set(references)=={'PrefixPhysical','ExceptionalPrefix','Tail','Spec','GaugeLists'})
check('direct_import_closure',references['PrefixPhysical']['imports']==['P196.W20ScalarT240.Tail','P196.W20ScalarT240.GaugeLists','P196.W20ScalarT240.ExceptionalPrefix'])
check('tail_namespace','namespace W20ScalarT240\n' in references['Tail']['text'])
check('gauge_namespace','namespace W20ScalarGauge\n' in references['GaugeLists']['text'])
check('exceptional_namespace','namespace W20ScalarT240.ExceptionalPrefix\n' in references['ExceptionalPrefix']['text'])

where={'norm_append_eq':'Tail','norm_carry_le_one':'Tail','norm_length_eq':'Tail','W20ScalarGauge.list_eq_of_getD':'GaugeLists','partialRaw':'ExceptionalPrefix','partialEdgeB':'ExceptionalPrefix','norm':'Spec','clock':'Spec','advance':'Spec','cut':'Spec','leftLow':'Spec','leftHigh':'Spec','leftHighDigit':'Spec','leftRow':'Spec'}
check('fourteen_called_names',api['called_project_apis']==list(where))
called=[]
for n,module in where.items():
    matches=[d for d in references[module]['declarations'] if d['name']==n.split('.')[-1]]
    check('one_complete_called_declaration:'+n,len(matches)==1)
    d=matches[0]
    check('public_called_api:'+n,d['visibility']=='public')
    called.append({'qualified_name':n,'source':references[module]['pin'],'source_path':references[module]['path'],**d})

project=references['PrefixPhysical']['text']
pd={d['name']:d for d in references['PrefixPhysical']['declarations']}
old_raw=pd['partialRaw_getD']['full'].split(' := by',1)[1]
old_raw=old_raw[:old_raw.find('\n\n/--')] if '\n\n/--' in old_raw else old_raw
raw_local=re.search(r'  have raw_get .*? := by\n(.*?)  have hleft',src,re.S)[1]
old_raw_body=old_raw.strip();new_raw_body='\n'.join(line[2:] if line.startswith('  ') else line for line in raw_local.rstrip().splitlines()).strip()
check('raw_lookup_proof_reuses_exact_accepted_body',old_raw_body==new_raw_body)
check('source_has_empty_A_raw_generality','theorem partialRaw_append_take (t : Nat) (A B : List Nat) (c : Nat) :' in types[0] and '(hA' not in types[0])
check('general_suffix_bound_derived_from_edge','have hbB : ∀ x ∈ B.reverse, x ≤ 18 := by' in src and 'norm_carry_le_one B.reverse c hbB hc' in src)
check('all_7_partial_edge_components','rcases h with ⟨⟨⟨⟨⟨⟨ht, _hpos⟩, hs⟩, hd⟩, hc⟩, hhigh⟩, hout⟩' in src and 'refine ⟨⟨⟨⟨⟨⟨ht, hA⟩, hbA⟩, hbDst⟩, hcB⟩, hhighA⟩, ?_⟩' in src)
check('induced_suffix_carry_exact','(norm B.reverse c).2 = true' in types[1])
check('same_moving_head','List.getElem?_take_of_lt hA] using hout.1' in src)
check('moving_crop_same_as_accepted','rw [← hraw, List.drop_take, hout.2]' in src and 'rw [← hraw, List.drop_take, hout.2]' in project)
check('stationary_case_zero_advance','rw [hz, Nat.sub_zero, ← hraw, hout]' in src)
check('one_column_same_edge_premise','(he : partialEdgeB t (A ++ [x]) dst c = true) (hA : 0 < A.length)' in types[2])
check('one_column_exact_carry','((x+c)/10) = true' in types[2])
check('one_column_reduces_general_theorem','using partial_edge_append_prefix t A [x] dst c he hA' in src)
check('no_cap_or_width_premise',all('capsB' not in t and 'width' not in t for t in types))
check('no_finite_computation',not re.search(r'\b(?:decide \+kernel|native_decide|by decide)\b',src))

std=Path('/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4/src/lean/Init/Data/List')
std_requests=[('Range.lean','getElem?_range'),('TakeDrop.lean','getElem?_take_of_lt'),('Nat/TakeDrop.lean','drop_take'),('Sublist.lean','mem_of_mem_take'),('Lemmas.lean','getElem?_append_left')]
standard=[]
for rel,name in std_requests:
    raw=(std/rel).read_bytes();text=raw.decode()
    pattern=r'(?m)^theorem '+re.escape(name)+r'(?=\s|\s*:).*?(?=\n\n)'
    m=re.search(pattern,text,re.S)
    check('exact_standard_api:'+name,m is not None)
    standard.append({'name':'List.'+name,'path':str(std/rel),'source_pin':pin(raw),'full':m[0],'full_pin':pin(m[0].encode()),'access':'READ_ONLY_OBSERVED_LEAN4.19_SOURCE'})
check('drop_take_exact_truncation','drop i (take j l) = take (j - i) (drop i l)' in next(r['full'] for r in standard if r['name']=='List.drop_take'))
ast.parse((AUTHOR/'prepare_packet.py').read_text())
check('author_metadata_utility_parse_only',True)

put('COMPLETE_API.json',{'schema':'p196-partial-prefix-projection-independent-complete-api-v1','source':pin(src.encode()),'own_declarations':own,'complete_public_types':types,'called_declarations':called,'standard_declarations':standard,'author_api':pin((AUTHOR/'COMPLETE_API.json').read_bytes()),'source_status':'NOT_INVOKED','dependency_reproofs':0})
put('ORIGINAL_REFERENCE_RECORDS.json',{'schema':'p196-partial-prefix-projection-original-records-v1','basis_file':str(foundation_path),'basis_pin':pin(foundation_raw),'whole_selected_records':original_rows,'reference_source_pins':[{'name':k,**v['pin']} for k,v in references.items()],'payload_access':False,'original_object_acquisition':False})
comparison=put('COMPARISON.json',{'schema':'p196-partial-prefix-projection-independent-source-api-comparison-v1','checks':checks,'checks_passed':len(checks),'complete_source':src,'own_declarations':own,'called_project_apis':called,'standard_api_count':len(standard),'source_changes':0,'compiler_invocations':0,'query_invocations':0,'old_proof_replays':0,'status':'PASS_SOURCE_MATH_API_STATIC'})
print(json.dumps({'comparison':comparison,'checks':len(checks),'own_declarations':len(own),'called_apis':len(called),'standard_apis':len(standard)}))
