from pathlib import Path
import copy, difflib, hashlib, json, shutil

ROOT=Path('/workspace/scratch/494839441414/semantic_terminal79_preparation')
def pin_bytes(data):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
def pin(name):return pin_bytes((ROOT/name).read_bytes())
def load(name):return json.loads((ROOT/name).read_text())
def save(name,value):
    p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
    return pin(name)
def ref(name):return {'path':name,**pin(name)}

api=load('COMPLETE_API.json'); graph=load('IMPORTS_AND_QUALIFICATIONS.json')
bindings=load('driver/DRIVER_BINDINGS.json'); boundary=load('BOUNDARY.json')
assert bindings['ready'] is False
assert boundary['program']==pin('phase65_to79.js')
assert len(api['own'])==7 and len(api['called'])==47 and len(api['source_files'])==12

# Retain the initial eight-file lookup while completing its exact twelve-file map.
old_reference=ROOT/'history/REFERENCE_PINS.initial-eight.json'
if not old_reference.exists():shutil.copyfile(ROOT/'REFERENCE_PINS.json',old_reference)
reference={Path(r['path']).name:{k:r[k] for k in ['git_blob','bytes','sha256']} for r in api['source_files']}
old_map=json.loads(old_reference.read_text())
assert all(reference[k]==v for k,v in old_map.items())
save('REFERENCE_PINS.json',reference)
save('REFERENCE_MAP_EXTENSION.json',{
 'schema':'p196-terminal79-reference-map-extension-v1','prior':ref('history/REFERENCE_PINS.initial-eight.json'),
 'current':ref('REFERENCE_PINS.json'),'preserved_entries':8,'added_entries':4,
 'added_names':sorted(set(reference)-set(old_map)),'full_api_authority':ref('COMPLETE_API.json'),
 'original_source_bytes_changed':False})

# Exact byte inverses for the source-pin-only dependent controls.
rebound=[]
for name in ['BOUNDARY.json','driver/run_terminal79_once.cjs','driver/monitor_once.py',
             'driver/DRIVER_BINDINGS.json','driver/WHOLE_CONTROL_INVERSE.json','driver/AUTHOR_CONTROLS.json']:
    before=(ROOT/'history/pre_syntax_fix'/name).read_bytes();after=(ROOT/name).read_bytes()
    before_lines=before.splitlines(keepends=True);after_lines=after.splitlines(keepends=True)
    bo=[0];ao=[0]
    for line in before_lines:bo.append(bo[-1]+len(line))
    for line in after_lines:ao.append(ao[-1]+len(line))
    edits=[]
    for tag,i,j,k,l in difflib.SequenceMatcher(None,before_lines,after_lines,autojunk=False).get_opcodes():
        if tag!='equal':edits.append({'before_start':bo[i],'before_end':bo[j],
          'after_start':ao[k],'after_end':ao[l],'before':b''.join(before_lines[i:j]).decode(),
          'after':b''.join(after_lines[k:l]).decode()})
    forward=before
    for e in reversed(edits):forward=forward[:e['before_start']]+e['after'].encode()+forward[e['before_end']:]
    inverse=after
    for e in reversed(edits):inverse=inverse[:e['after_start']]+e['before'].encode()+inverse[e['after_end']:]
    assert forward==after and inverse==before
    rebound.append({'path':name,'before':pin_bytes(before),'after':pin_bytes(after),
                    'edits':edits,'whole_forward_exact':True,'whole_inverse_exact':True})
old_boundary=load('history/pre_syntax_fix/BOUNDARY.json')
before=copy.deepcopy(old_boundary);before['program']=boundary['program'];assert before==boundary
old_binding=load('history/pre_syntax_fix/driver/DRIVER_BINDINGS.json')
before=copy.deepcopy(old_binding)
for field in ['worker_pin','source_pin','boundary_pin']:before[field]=bindings[field]
assert before==bindings
save('CONTROL_PIN_REBIND.json',{'schema':'p196-terminal79-syntax-fix-dependent-controls-v1',
 'status':'EXACT_PIN_REBIND_ONLY_READY_FALSE','source_correction':ref('SYNTAX_CORRECTION.json'),
 'boundary_json_fields':['program'],'bindings_json_fields':['worker_pin','source_pin','boundary_pin'],
 'worker_executable_changes':'Two complete constant lines: BOUNDARY_PIN and SOURCE_PIN.',
 'monitor_executable_changes':'One complete constant line: BINDINGS_PIN.',
 'records':rebound,'query_or_controller_invocations':0})

state_path=ROOT.parent/'semantic_terminal65_restoration/inputs/CP162_STATE.json'
state_data=state_path.read_bytes();state=json.loads(state_data)
prior=state['math']['continuation162']['terminal_extension']
save('PRIOR_REUSE_PROJECTION.json',{'schema':'p196-terminal79-prior-reuse-projection-v1',
 'source_state':pin_bytes(state_data),'source_pointer':'/math/continuation162/terminal_extension',
 'complete_original_subtree':prior,'projection_only':True,'query_calls':0})
save('REUSE_AUDIT.json',{'schema':'p196-terminal79-prior-work-scope-audit-v1',
 'status':'SOURCE_AND_RETAINED_METADATA_REUSE_ONLY',
 'retained_prior':ref('PRIOR_REUSE_PROJECTION.json'),'visited_prefixes':ref('PRIOR_VISITED_TERMINALS.json'),
 'prior53_through65':{'program':prior['program'],'result':prior['result'],
  'final_retained_phase':65,'outgoing65_evaluated_by_that_program':False,
  'reused_here':'Exact physical definitions, existing actual transport, retained input identity, bounded control protocol.'},
 'new_scope':{'initial_prefix_count':6859,'source_phases':[65,78],'final_retained_phase':79,
  'only_previously_visited20':False,'initial_seed_filter_from_prior_results':False},
 'overlap_search_qualification':'The parent reported the current issue/default-code overlap search. The retained local catalogue/source-name inspection found no exact complete6859 phase65-through79 classifier. This is not a repository-wide nonexistence proof.',
 'old_queries_replayed':0,'new_query_evaluated':False,
 'reuse_boundary':'The20 visited prefixes and86 earlier complete witnesses are cross-check data only; alternate earlier paths are not excluded by a failed selected terminal.'})

save('PAPER_CROSSCHECK.json',{'schema':'p196-terminal79-parent-manual-trace-v1',
 'status':'UNEVALUATED_PAPER_OBSERVATION_NOT_A_QUERY_RESULT',
 'origin':'Parent message; no program, finite decision, or Lean evaluation performed in this packet.',
 'proposed_rows':{'65':[[5,18,9,7]],'66':[[11,16,9,15],[11,16,9,16]],
 '67':[[11,9,7,6],[11,9,7,7]],'68':[[3,9,15,12],[3,9,15,13],[3,9,15,14],[3,9,15,15]]},
 'proposed_failure':{'source_phase':68,'target_phase':69,'all_admissible_next_heads':13,'required_head_domain':[12]},
 'verification_plan':'Compare the single forthcoming complete census records for this seed, then derive a small closed four-step certificate from the retained original obligations if confirmed. No separate query.',
 'qualification':'A rejected selected terminal does not reject its parent when an alternate path may exist.'})

save('THEOREM_CONTRACTS.json',{'schema':'p196-terminal79-exact-conditional-theorem-contracts-v1',
 'status':'SOURCE_NOT_INVOKED_FINITE_CERTIFICATES_PENDING',
 'complete_api':ref('COMPLETE_API.json'),
 'exact_implemented_types':[{'name':r['name'],'module':r['module'],'source':r['source'],
      'type':r['type'],'type_pin':r['type_pin'],'full_pin':r['full_pin']} for r in api['own']],
 'actual_scope':{'caps':'capsB width rows = true','width_lower_bound':4,'base_offsets':[0,80,160],
  'first_actual_row':'rows.getD (b+65) []','last_actual_row':'rows.getD (b+79) []',
  'actual_source_phases':list(range(65,79)),'closing_239_to_0':False,
  'N12_or_middle_profile_premises':False,'old_visited_terminal_membership_premise':False},
 'planned_finite_obligations':{
  'status':'SCHEME_ONLY_NO_GENERATED_FINITE_RESULT',
  'deadTree':'Nat -> PrefixTree, used only at phases65..79',
  'steps':'forall s, 65 <= s -> s <= 78 -> treeStepClaim s (members (deadTree s)) (deadTree (s+1)) (headGuard (s+1))',
  'empty79':'members (deadTree 79) = []',
  'complete_initial_cover':'forall q, q in universe65 -> q in members (deadTree 65) or q in live65',
  'conditional_actual_conclusion':'(rows.getD (b+65) []).take 4 in live65',
  'positive_qualification':'A finite live prefix path need not extend to a cap.'},
 'Lean_invocations':0,'finite_transition_evaluations':0})

save('STATUS_QUALIFICATIONS.json',{'schema':'p196-terminal79-status-qualifications-v1',
 'new_query':'NOT_INVOKED','new_Lean_sources':'NOT_INVOKED',
 'control_bindings':{'pin':pin('driver/DRIVER_BINDINGS.json'),'ready':False},
 'dependency_graph_snapshot':ref('IMPORTS_AND_QUALIFICATIONS.json'),
 'LateForward_original_Native103_history':graph['lateforward_history'],
 'separate_Native65':{'activation_receipt_git_blob':'45b9984c80ea7844138e1c401f1ec11b9af5e220',
  'active_commit':'4d580d3c5ac67459fd671a013aef3b898a94fd67',
  'status':'ACTIVATED_BY_RUNTIME_NO_SUBJECT_OUTCOME_OBSERVED_IN_THIS_PACKET',
  'qualification':'The retained graph is a pre-activation source snapshot. Its pending-verification fields do not establish current individual invocation status. No accepted LateForward object is inferred.'},
 'native_action_owner':'/root/runtime_setup','original_log_or_artifact_acquisitions':0,
 'source_review':'PENDING_PARENT_INDEPENDENT_CLOSURE','control_review':'PENDING_INDEPENDENT_CLOSURE'})

argument='''# Phase65 through79: complete four-prefix preparation

## Mathematical contract

The intended necessary restriction concerns the actual row `(rows.getD (b+65) []).take 4` under `capsB width rows = true`, `4 <= width`, with `b = 0`, `80`, or `160`. The unconditional phase65 head is5; the remaining three coefficients have bounds0..18. Therefore every such actual prefix belongs to the complete6859-element universe `[5,x,y,z]`.

The source keeps the actual row at every phase. `ActualPrefixLateForward.caps_window_partial_edge78` supplies its real omitted-suffix high carry, with the exact physical phase ports. `caps_tree_forward_mem78` transports membership using that same actual edge. No temporal suffix realization is inferred from a finite positive path.

## Finite decision scheme

The new function starts with every bounded phase65 prefix. It evaluates source phases65..78; both inward bits are considered for every retained source. Each candidate target is the single exact `partialRaw` result with the physical head advance removed. The complete `partialEdgeB` conditions remain present, including source/target coefficient bounds, high-exit consistency, consumed head, exact target equality. The unconditional next head domain is required at every retained target.

The retained lengths are4 at65..68,3 at69..72,2 at73..76,1 at77..79. Only source68,72,76 consumes a head. Phase79 is free after its necessary head guard. There is no outgoing79 edge, scalar endpoint check, or closing239-to0 edge.

Every phase in this interval has a singleton head domain. Hence the exhaustive state bound is `4*19^3 + 4*19^2 + 4*19 + 3 = 28959`; the complete source-bit obligation bound is `2*(28959-1) = 57916`. The source retains every attempted bit, raw target, seven Boolean edge conditions, head-guard result, target index. Forward completion is followed by backward classification from free terminal79. A complete positive witness follows only retained edges. Interruption before complete classification leaves every initial root UNKNOWN; partial classifications are not promoted to negative results.

## Lean proof scheme

The current two Lean files already state the generic actual universe, actual head guard, fourteen same-row membership transports, negative-tree exclusion, conditional survivor restriction. Their finite tree steps, empty79 condition, full initial cover remain explicit theorem inputs. No guessed finite list is embedded.

After one reviewed query, a separate finite source set can use the completed dead states at each phase. Every accepted guarded successor of a dead state is dead at the next phase; the terminal dead tree is empty. Closed finite proofs discharge each `treeStepClaim` over both `Fin 2` values. Full initial coverage then instantiates `caps_phase65_four_prefix_survives`. Positive finite paths remain computational prefix paths, not cap witnesses. The generic API does not assume N12, a middle profile, or membership in the previously visited20 terminals.

## Exact imported contracts

`COMPLETE_API.json` retains all7 own declarations plus47 complete called declarations from12 exact source files. This includes `take_succ_getD`, `three_prefix`, `partial_bounds`, both full LateForward endpoints, physical actual-prefix transport, the HeadData length field, the unconditional head theorem, the Spec ports, full prefix edge definitions. The LowCore accessor's exact private source targets remain explicit; the four complete private declarations are retained. Equation-style `norm`, `members`, `contains` signatures preserve their whole bodies. The58-node graph preserves55 old originals, the source-reviewed LateForward dependency, the two new conditional files. Prior Native103 UNKNOWN history remains unchanged; a separate Native65 activation does not imply an observed source success.

## Reuse boundary

The prior selected terminal extension stops at65. Its complete checkpoint subtree is copied exactly in `PRIOR_REUSE_PROJECTION.json`. The20 visited physical terminals are a cross-check only. They do not restrict the6859 universe. The parent's proposed four-step failure of `[5,18,9,7]` is preserved as an unevaluated paper observation for comparison against the same forthcoming census. No separate query is introduced.

## Bounded controls

The inert bindings have `ready=false` plus invalid pending peer fields. The monitor checks those fields before creating the exclusive output directory. A future exact three-field ready/review binding must itself be preserved after independent source/control review.

The host protocol permits one owned Node child, one mathematical call, no retry. It binds `SPEC_PORT_ROWS.json.leftRows` explicitly; passing the whole wrapper object is rejected. Limits are60 seconds through child exit, sampled2GiB RSS,1536MiB Node old space,128MiB result bytes,10-second internal decision budget. Source/preflight/serialization are inside the host wall scope. Final custody hashing follows child exit. Sampled RSS is qualified as sampled, not continuous accounting. The original raw output is retained before the receipt. Ambiguous or interrupted outcomes remain explicit.

## Preserved preparation defect

The first syntax-only parse rejected an internal strict-mode directive in a function with a default parameter. No source evaluation occurred. The exact failed source, stderr, initial inert controls remain in `history/pre_syntax_fix`. The current successor only moves that directive to top-level; the mathematical body, default argument, function name remain identical. The source correction, six dependent pin rebindings, complete baseline control inverses are retained. Both current JavaScript files pass Node syntax-only parsing; Python monitor AST parsing passes. These checks do not execute the monitor, worker, query, or Lean.

## Current outcome

Preparation is complete for independent source/control review. Query invocation count0; Lean invocation count0. No phase65-through79 result, finite exclusion, or new cap contradiction is claimed.
'''
(ROOT/'ARGUMENT.md').write_text(argument)

excluded={'MANIFEST.json','INDEX.json','HANDOFF.json','PUBLICATION.json','LOCAL_PACKAGE_PINS.json'}
content=sorted(str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file()
               and p.name not in excluded and '__pycache__' not in p.parts)
manifest={'schema':'p196-terminal65-through79-preparation-manifest-v1',
 'status':'FROZEN_SOURCE_AND_INERT_CONTROLS_PENDING_INDEPENDENT_REVIEW',
 'query':ref('phase65_to79.js'),'boundary':ref('BOUNDARY.json'),
 'worker':ref('driver/run_terminal79_once.cjs'),'monitor':ref('driver/monitor_once.py'),
 'bindings':ref('driver/DRIVER_BINDINGS.json'),'whole_control_inverse':ref('driver/WHOLE_CONTROL_INVERSE.json'),
 'syntax_correction':ref('SYNTAX_CORRECTION.json'),'dependent_rebinding':ref('CONTROL_PIN_REBIND.json'),
 'static_preflight':ref('driver/STATIC_PREFLIGHT.json'),'complete_api':ref('COMPLETE_API.json'),
 'import_graph':ref('IMPORTS_AND_QUALIFICATIONS.json'),'Lean_source_index':ref('LEAN_SOURCE_INDEX.json'),
 'contracts':ref('THEOREM_CONTRACTS.json'),'argument':ref('ARGUMENT.md'),
 'reuse':ref('REUSE_AUDIT.json'),'qualifications':ref('STATUS_QUALIFICATIONS.json'),
 'input':ref('SPEC_PORT_ROWS.json'),'required_input_field':'leftRows',
 'scope':boundary['scope'],'algorithm_limits':boundary['algorithm_limits'],'host_limits':boundary['host_limits'],
 'content_files':[ref(n) for n in content],
 'ready':False,'source_review':None,'control_review':None,
 'query_invocations':0,'Lean_invocations':0,'native_or_original_payload_actions':0}
save('MANIFEST.json',manifest)
indexed=content+['MANIFEST.json']
index={'schema':'p196-terminal65-through79-preparation-file-index-v1',
 'status':'EXACT_LOCAL_FROZEN_FILES_PUBLICATION_PENDING',
 'files':[ref(n) for n in sorted(indexed)],'count':len(indexed),
 'query_invocations':0,'Lean_invocations':0}
save('INDEX.json',index)
handoff={'schema':'p196-terminal65-through79-preparation-handoff-v1',
 'status':'FROZEN_INERT_PACKET_FOR_INDEPENDENT_SOURCE_CONTROL_REVIEW',
 'manifest':ref('MANIFEST.json'),'index':ref('INDEX.json'),
 'source':ref('phase65_to79.js'),'boundary':ref('BOUNDARY.json'),
 'worker':ref('driver/run_terminal79_once.cjs'),'monitor':ref('driver/monitor_once.py'),
 'bindings':ref('driver/DRIVER_BINDINGS.json'),'source_correction':ref('SYNTAX_CORRECTION.json'),
 'complete_api':ref('COMPLETE_API.json'),'graph':ref('IMPORTS_AND_QUALIFICATIONS.json'),
 'argument':ref('ARGUMENT.md'),'contracts':ref('THEOREM_CONTRACTS.json'),
 'local_root':str(ROOT),'source_file_count':2,'complete_own_declarations':7,
 'complete_called_declarations':47,'full_called_sources':12,'graph_nodes':58,
 'scope':{'initial_prefixes':6859,'source_phase_first':65,'source_phase_last':78,
          'last_retained_phase':79,'width_lower_bound':4,'print_commands':5},
 'required_next':'Independent source/API review plus independent controls review. Preserve the subsequent ready/review-pin-only binding before one bounded query.',
 'ready':False,'query_invocations':0,'Lean_invocations':0,
 'qualification':'No result or finite certificate is asserted. Prior Native103 UNKNOWN and current Native65 outcome uncertainty remain explicit; all current source bodies are unchanged by the status metadata.'}
save('HANDOFF.json',handoff)
publication_files=indexed+['INDEX.json','HANDOFF.json']
save('LOCAL_PACKAGE_PINS.json',{'files':[ref(n) for n in sorted(publication_files)],'count':len(publication_files)})
print(json.dumps({'manifest':pin('MANIFEST.json'),'index':pin('INDEX.json'),'handoff':pin('HANDOFF.json'),
 'indexed_files':len(indexed),'publication_files':len(publication_files),'query_invocations':0}))
