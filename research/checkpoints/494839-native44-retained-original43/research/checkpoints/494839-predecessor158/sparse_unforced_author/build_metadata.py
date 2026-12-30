from pathlib import Path
import json,hashlib,difflib,re

ROOT=Path(__file__).resolve().parent
PREP=Path('/workspace/scratch/494839441414/frontier_third_column_preparation')
LOOKUP=Path('/workspace/scratch/494839441414/frontier_third_column_lookup')
THIRD=Path('/workspace/scratch/494839441414/root_third_column_execution/RESULT_DATA.json')
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(n,v):
 text=v if isinstance(v,str) else json.dumps(v,indent=2)+'\n'
 p=ROOT/n
 if p.exists():assert p.read_text()==text,n
 else:p.write_text(text)
 return pin(text)

old=(PREP/'persistent_third_column.js').read_text();new=(ROOT/'sparse_unforced_third_column.js').read_text()
assert pin(old)['git_blob']=='67be6e4ca720ac43d473fe632d8ef6e9cf9eca03'
assert pin(new)['git_blob']=='101b4d70407461fa457034252d9852510b4b53c0'
lean=(ROOT/'SparseUnforcedThirdColumnSupport.lean.txt').read_text()
inputs=[]
for argument,n,g in [
 ('flat','flat.json','d28845cb5f2c91f06c0fdbfc08d9fdc8d7f2c5ee'),
 ('leftRows','left_rows.json','6ba9acb587cbd702e2878e95b274ec4360847304'),
 ('firstBase','one_base.json','d5e9fa65544e5cf19fa7b282b784d9355fa9faff'),
 ('firstDelta','one_delta.json','a700b0bee8f6376202ec0bb2f8c1720c879b87ad'),
 ('twoBase','two_base.json','35d8a3788fbd6594bf5ad5bd02ec34e0193b73f8'),
 ('twoDelta','two_delta.json','8606d092da1cdd20e510c5024faf03a69cb0787a')]:
 p=PREP/'inputs'/n;b=p.read_bytes();q=pin(b);assert q['git_blob']==g
 inputs.append({'argument':argument,'path':str(p),'pin':q,'json_field':'source_stages' if argument=='flat' else None})
for argument,p,g in [('thirdBase',THIRD,'178c001ffe5daaee40e45d1480488d3a064fe692'),('lookup',LOOKUP/'RESULT_DATA.json','e8c40f9739f077bf99dde5abe68d9eeae1099783')]:
 q=pin(p.read_bytes());assert q['git_blob']==g
 inputs.append({'argument':argument,'path':str(p),'pin':q,'json_field':None})

boundary={'schema':'P196.sparse-unforced-third-column-preexecution-boundary.v1','status':'SOURCE_ONLY_AWAITING_ROOT_REVIEW_NOT_INVOKED',
 'program':pin(new),'function':'sparseUnforcedThirdColumn','inputs':inputs,
 'field_origin':{'leftRows':{'source_git':'de7351243e4138128234e625253cd72c0a45e6e8','field':'Spec.leftRows','exact_rows':json.loads((PREP/'inputs/left_rows.json').read_text())}},
 'root_contract':{'phase':22,'width_at_least':15,'triples_per_root':6859,'unknown_only':4332,'known_negative_preserved':23104,
  'roots':[[6,0,0,1],[6,0,0,10],[6,0,5,4],[14,1,0,0]],'old_indices':[134,143,156,931],
  'unknown_first_extras':[[3,9,12,18],[3,12,18],[0,5,14],[9,18]],'second_and_third_extras':'all0..18',
  'incoming_preimage_premise':False,'fixed_initial_carry_code_premise':False},
 'memo_reuse':{'one':124289,'two':38020,'third_unforced':66547,'third_unforced_live':7144,'third_unforced_dead':59403,
  'two_forced_history_retained':73115,'third_forced_history_retained':66624,'forced_history_used_in_recurrence':False},
 'algorithm_limits':{'max_entered_states':2000000,'max_memo_buckets':500000,'max_transition_attempts':4000000,'max_elapsed_ms':30000},
 'driver_requirements':{'wall_seconds':60,'node_max_old_space_mib':1536,'process_memory_limit_mib':2048,'max_result_bytes':134217728,
  'scope':'Single new invocation only after root review; runtime owns native work separately.',
  'timer_scope':'Algorithm timer starts after immutable input shape checks and covers sparse root iteration plus every new state/transition. Driver wall limit covers loading, validation and serialization.',
  'failure_rule':'Preserve exact start/command/stdout/stderr/status. No automatic retry. A hard-stop outcome is UNKNOWN without a complete result.'},
 'terminal_rule':'Only phase53 is freely live. Phase22 is never declared live without a path or a completed unforced third memo decision.',
 'negative_commit_rule':'Both eta branches must fail before storing a negative. Resource interruption preserves completed deltas and explicit unfinished keys.',
 'positive_rule':'Retain every positive initial triple and its witness bits. A partial positive obstructs unconditional closure, not the incoming-conditioned exclusion.',
 'continuation_rule':'Any later partial continuation must import the complete new memo delta and preserve all prior decisions; no restart of67be or this increment.',
 'finite_extraction_rule':'Only after a completed negative result, reconstruct finite one/two/three layers; reuse exact formal38584 one states and842 two states at their own phases. Saved edge absence alone is never a Lean premise.',
 'new_recurrence_calls':0,'source_function_invocations':0,'Lean_invocations':0,
 'prior_reviews':{'third_source':'035ea146a5ef7f661430429e7e48965f25abb288','third_data':'4ff2adf32d661c6b14ce4c39696a68f50ed18105',
  'third_data_index':'da109bf9fb6da696b103185e430810da57178ef0','two_source_data':'5d040052035f2123ed8e32782cf8697f32f1a4e7'},
 'lookup_packet':{'handoff':'c1741c91afe27ff8a19ec91ea9740ed49e959005','index':'f45057973ebb2c7a735a3d114bd9d5d00648f70d'},
 'third_source_only_companion':pin(lean)}
write('BOUNDARY.json',boundary)

# A complete line-indexed forward/inverse retains every changed source byte.
a=old.splitlines(keepends=True);b=new.splitlines(keepends=True);ops=[]
for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
 if tag!='equal':ops.append({'old_start':i,'old_end':j,'new_start':k,'new_end':l,'old_text':''.join(a[i:j]),'new_text':''.join(b[k:l])})
forward=a[:]
for x in reversed(ops):assert ''.join(forward[x['old_start']:x['old_end']])==x['old_text'];forward[x['old_start']:x['old_end']]=x['new_text'].splitlines(keepends=True)
inverse=b[:]
for x in reversed(ops):assert ''.join(inverse[x['new_start']:x['new_end']])==x['new_text'];inverse[x['new_start']:x['new_end']]=x['old_text'].splitlines(keepends=True)
assert ''.join(forward)==new and ''.join(inverse)==old
write('SOURCE_DELTA.json',{'schema':'P196.complete-source-line-delta.v1','old':pin(old),'new':pin(new),'operations':ops,'forward_exact':True,'inverse_exact':True})

prior=json.loads((PREP/'DECLARATIONS.json').read_text())
names=['threeOutputs','three_projection','caps_three_extra_prefix']
called=[d for d in prior['declarations'] if d['name'] in names];assert len(called)==3
full=lean[lean.index('theorem caps_phase22_three_extra_prefix'):lean.index('\n#print axioms')]
at=full.index(' := by\n');typ=full[:at];separator=' := ';body=full[at+len(separator):]
assert typ+separator+body==full
decl={'name':'caps_phase22_three_extra_prefix','full':full,'type':typ,'separator':separator,'body':body,'full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)}
write('CALLED_API.json',{'schema':'P196.sparse-third-complete-api.v1','source':pin(lean),'namespace':'W20ScalarT240.SparseUnforcedThirdColumnSupport',
 'direct_import':{'module':'P196.W20ScalarT240.PersistentThirdColumnSupport','source':prior['source'],'status':'SOURCE_ONLY_NOT_INVOKED'},
 'called_and_correspondence_declarations':called,'new_declarations':[decl],
 'prints':['W20ScalarT240.SparseUnforcedThirdColumnSupport.caps_phase22_three_extra_prefix'],
 'qualification':'Exact specialization only. No finite memo claim or generic tree transport is duplicated.'})
write('IMPORTS_AND_STATUS.json',{'schema':'P196.source-only-import-status.v1','module':'P196.W20ScalarT240.SparseUnforcedThirdColumnSupport',
 'source':pin(lean),'imports':['P196.W20ScalarT240.PersistentThirdColumnSupport'],'import_source_git':'6f23ef1a613bcf9a78fc20cf3bf93b67c6206988',
 'axiom_commands':['#print axioms caps_phase22_three_extra_prefix'],'status':'NOT_INVOKED','object':None})
write('API_DELTA.json',{'schema':'P196.sparse-third-api-delta.v1','old_signature':old.splitlines()[0],'new_signature':new.splitlines()[0],
 'old_source':pin(old),'new_source':pin(new),'removed_search_interfaces':['forced','witness','incomingContext','allowedTriples','check'],
 'added_interfaces':['validateForcedHistory','baseThree immutable lookup','exact four-root unknown-mask schedule','separate completed memo_extension and unfinished_keys'],
 'unchanged_mathematics':['norm/low complete block','update complete block','same shorter-negative predicate with dependency-reference recording'],
 'changed_contract':'The new root domain is unforced phase22 plus arbitrary bounded extras. Incoming preimages and initial carry codes are not root premises.',
 'qualification':'A positive result is a truncated path, and never a full-cap witness. A negative remains computational until finite completeness and actual-row transport are checked.'})
print(json.dumps({'program':pin(new),'boundary':pin((ROOT/'BOUNDARY.json').read_bytes()),'companion':pin(lean),'delta_operations':len(ops)}))
