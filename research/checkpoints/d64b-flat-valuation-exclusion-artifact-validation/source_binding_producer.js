return function(I,H){
const checks=[], ck=(n,p)=>{checks.push({name:n,pass:!!p});if(!p)throw Error(n)}, enc=x=>JSON.stringify(x,null,2)+'\n', eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), sort=x=>[...x].sort();
const m=JSON.parse(I.manifest),r=JSON.parse(I.report),s=JSON.parse(I.receipt),o=JSON.parse(I.outcome),g=JSON.parse(I.commit),p=JSON.parse(I.prospective_packet);
for(const k of ['manifest','report','receipt','outcome'])ck(k+'.pin',eq(H(I[k]),I.pins[k]));
ck('source/tree/parent',g.sha===o.source_commit&&g.tree.sha===o.source_tree&&eq(g.parents.map(x=>x.sha),[o.immediate_parent])&&o.canonical_base===o.immediate_parent);
ck('source_exact',g.sha==='184c85818c7eff199417c8e36697a559a4507c23'&&g.tree.sha==='a7ff93159a4a4b400f985efa14b703b7e6690920');
ck('run_success',o.canonical_run.id===51796257447&&o.canonical_run.run_attempt===1&&o.canonical_run.head_sha===g.sha&&o.canonical_run.conclusion==='success'&&o.canonical_run.status==='completed');
ck('job_success',o.canonical_jobs.length===1&&o.canonical_jobs[0].id===160128881171&&o.canonical_jobs[0].conclusion==='success');
ck('artifact_exact',o.artifact.id===17853319561&&o.artifact.size_in_bytes===4538879&&o.artifact.digest==='sha256:7bc9d21216e3d61c22bfcfb8241eda42c54dab19bbf79eb41f32d47a1de03800'&&!o.artifact.expired);
ck('report_receipt_pass',r.status==='passed'&&r.mode==='changed'&&r.errors.length===0&&s.status==='VERIFIED_CHANGED_ONLY'&&s.errors.length===0);
ck('source_base_match',r.source_commit===g.sha&&s.source_commit===g.sha&&r.base===m.base_commit&&s.base_commit===m.base_commit&&m.base_commit===o.canonical_base);
ck('receipt_report_pin',s.verification_sha256===H(I.report).sha256);
ck('four_phases',eq(sort(Object.keys(r.phases)),['axioms','build','kernel_replay','rules']));
for(const[n,v]of Object.entries(r.phases))ck('phase.'+n,v.status==='passed'&&!(v.errors||[]).length);
ck('2fresh0reuse',r.phases.kernel_replay.requested_replay_count===2&&r.phases.kernel_replay.accepted_unchanged_count===0&&r.phases.kernel_replay.incomplete_count===0);
ck('333/331/2/1',Object.keys(m.modules).length===333&&m.baseline_modules.length===331&&m.new_modules.length===2&&r.phases.axioms.endpoint_entries_checked===1);
ck('selected_exact',eq(sort(m.new_modules),['P196.N76LiteralBridge.FlatValuation','P196.N76LiteralBridge.FlatValuationExclusion'])&&eq(sort(r.requested_build_modules),sort(m.new_modules)));
for(const[n,row]of Object.entries(m.modules))ck('source.'+n,r.source_modules_sha256[n]===row.sha256);
ck('axioms',eq(sort(r.allowed_axioms),['Classical.choice','Quot.sound','propext']));
ck('endpoint',eq(m.required_final_endpoints,['N76LiteralBridge.FlatValuation.flat_owned_impossible']));
const receiptNames=s.files.map(x=>x.path),ancillary=p.archive_layout.ancillary_names,names=sort([...receiptNames,...ancillary]);
ck('40+16=56',receiptNames.length===40&&new Set(receiptNames).size===40&&ancillary.length===16&&new Set(names).size===56&&names.length===56);
ck('both_ledgers',receiptNames.includes('kernel-replay-before.json')&&receiptNames.includes('kernel-replay-ok.json'));
ck('safe_names',names.every(n=>!n.startsWith('/')&&!n.split('/').includes('..')));
const delivery={schema:'p196-flat-valuation-exclusion-canonical-delivery-v1',repository:o.repository,commit:g,run:o.canonical_run,jobs:{total_count:o.canonical_jobs.length,jobs:o.canonical_jobs},artifacts:{total_count:1,artifacts:[o.artifact]},source_provenance:{canonical_run_jobs_artifact:'Exact unmodified API records in root-owned canonical outcome '+I.pins.outcome.git_blob,commit:'Actual immutable Git commit API read at canonical source',original_job_log:o.full_job_log,root_outcome:I.pins.outcome,original_archive_transfer_count:0,owner_validator_invocations:0}};
const dt=enc(delivery),dp=H(dt);
function edit(base,groups,label){let t=base;for(const x of groups){ck(label+'.count.'+x.name,t.split(x.old).length-1===x.count);t=t.split(x.old).join(x.new)}let inv=t;for(const x of [...groups].reverse()){ck(label+'.inverse_count.'+x.name,inv.split(x.new).length-1===x.count);inv=inv.split(x.new).join(x.old)}ck(label+'.exact_inverse',inv===base);return t}
const vg=[
{name:'guard',old:'ACTUAL_BINDINGS_READY = False',new:'ACTUAL_BINDINGS_READY = True',count:1},
{name:'fresh',old:"EXPECTED_FRESH_REPLAYS = 'UNBOUND_ACTUAL_FRESH_REPLAYS'",new:'EXPECTED_FRESH_REPLAYS = 2',count:1},
{name:'reuse',old:"EXPECTED_UNCHANGED_REPLAYS = 'UNBOUND_ACTUAL_UNCHANGED_REPLAYS'",new:'EXPECTED_UNCHANGED_REPLAYS = 0',count:1},
{name:'report',old:'UNBOUND_ACTUAL_REPORT_SHA256',new:I.pins.report.sha256,count:1},
{name:'receipt',old:'UNBOUND_ACTUAL_RECEIPT_SHA256',new:I.pins.receipt.sha256,count:1}];
const vt=edit(I.validator,vg,'validator'),vp=H(vt);
const lg=[
{name:'guard',old:'ACTUAL_BINDINGS_READY = False',new:'ACTUAL_BINDINGS_READY = True',count:1},
{name:'archive_hash',old:'UNBOUND_ACTUAL_ARCHIVE_SHA256',new:o.artifact.digest.slice(7),count:1},
{name:'delivery_hash',old:'UNBOUND_ACTUAL_DELIVERY_SHA256',new:dp.sha256,count:1},
{name:'validator_hash',old:H(I.validator).sha256,new:vp.sha256,count:1},
{name:'report_hash',old:'UNBOUND_ACTUAL_REPORT_SHA256',new:I.pins.report.sha256,count:1},
{name:'receipt_hash',old:'UNBOUND_ACTUAL_RECEIPT_SHA256',new:I.pins.receipt.sha256,count:1},
{name:'archive_bytes',old:"'UNBOUND_ACTUAL_ARCHIVE_BYTES'",new:String(o.artifact.size_in_bytes),count:1},
{name:'run_attempt',old:"'--run-attempt', 'UNBOUND_ACTUAL_RUN_ATTEMPT'",new:"'--run-attempt', '1'",count:1},
{name:'artifact_command',old:"'--artifact-id', 'UNBOUND_ACTUAL_ARTIFACT_ID'",new:"'--artifact-id', '17853319561'",count:1},
{name:'artifact_record',old:"'canonical_artifact_id': 'UNBOUND_ACTUAL_ARTIFACT_ID'",new:"'canonical_artifact_id': 17853319561",count:1}];
const lt=edit(I.launcher,lg,'launcher'),lp=H(lt);
ck('no_actual_placeholders',!vt.includes('UNBOUND_ACTUAL_')&&!lt.includes('UNBOUND_ACTUAL_'));
ck('scope_exact',vt.includes(p.scope));
const inputPins={'original_artifact.zip':o.artifact.digest.slice(7),'delivery.json':dp.sha256,'payload/research/checkpoints/d64b-flat-valuation-exclusion-artifact-validation/validate_artifact.py':vp.sha256,'payload/research/checkpoints/d64b-flat-valuation-exclusion-gates/manifest.json':I.pins.manifest.sha256,'exact_artifact/verification.json':I.pins.report.sha256,'exact_artifact/source_bound_receipt.json':I.pins.receipt.sha256};
return {texts:{delivery:dt,validator:vt,launcher:lt},packet:{schema:'p196-flat-valuation-exclusion-actual-intake-source-binding-v1',status:'ACTUAL_INPUTS_BOUND_SOURCE_REVIEW_PENDING_FINAL_REMOTE_CONTEXT_PENDING',owner:'/root/carry_invariant',final_reviewer:'/root',source_commit:g.sha,source_tree:g.tree.sha,immediate_parent:o.immediate_parent,canonical_base:o.canonical_base,canonical_run_id:51796257447,canonical_job_id:160128881171,canonical_artifact_id:17853319561,actual_counts:o.counts,prospective_packet:I.pins.prospective_packet,prospective_source_review:I.pins.prospective_peer,original_canonical_outcome:I.pins.outcome,original_canonical_log:o.full_job_log,root_canonical_outcome_comparison:o.comparison,report:I.pins.report,receipt:I.pins.receipt,canonical_manifest:I.pins.manifest,delivery:dp,validator:vp,launcher:lp,validator_sha256:vp.sha256,launcher_sha256:lp.sha256,input_pins:inputPins,expected_archive_members:names,expected_ancillary_names:ancillary,archive_member_count_basis:'Derived from forty exact logged receipt paths plus sixteen distinct workflow ancillary paths. No archive bytes or members have been observed by this preparation.',exact_transformations:{validator:vg,launcher:lg},counts:{closure:333,baseline:331,selected:2,fresh:2,reused:0,audits:1,expected_receipt_files:40,expected_archive_members:56},both_ledgers_mandatory:true,scope:p.scope,final_remote_context_approved:false,owner_validator_invocations:0,original_archive_transfers:0,compiler_model_or_query_invocations:0,branch_or_ref_actions:0,original_actions_log_fetches_by_carry:0,source_binding_only:true,P196_status:'UNRESOLVED'},comparison:{schema:'p196-flat-valuation-exclusion-actual-intake-source-binding-comparison-v1',status:'PASS',checks_passed:checks.length,checks,validator_edits:vg,launcher_edits:lg,source_only:true,original_archive_transfers:0,validator_invocations:0,compiler_model_or_query_invocations:0}};
}