
const checks=[],c=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
for(const [k,r]of Object.entries(records)){c("record_identity:"+k,eq(hashes(r.body),r.pin));c("input_record:"+k,eq(input.records[k],r.pin));}
const p=records.packet.value,b=records.bundle.value,idx=records.index.value,m=records.manifest.value,d=records.delta.value,base="research/checkpoints/"+p.case_id;
const files={...b.files,...b.unchanged_parent_files};
c("new14_old3",Object.keys(b.files).length===14&&Object.keys(b.unchanged_parent_files).length===3);
for(const [path,row]of Object.entries(files))c("body:"+path,eq(hashes(row.body),row.pin));
c("14_unique_index",idx.entries.length===14&&new Set(idx.entries.map(x=>x.path)).size===14);
for(const e of idx.entries)c("indexed:"+e.path,e.mode==="100644"&&eq(files[e.path]?.pin,e.pin));
c("16_unique_manifest",m.files.length===16&&new Set(m.files.map(x=>x.path)).size===16);
for(const e of m.files){c("manifest:"+e.path,eq(files[e.path]?.pin,e.pin));c("safe_path:"+e.path,!e.path.startsWith("/")&&!e.path.split("/").includes(".."));}
c("packet_exact_records",eq(p.complete_body_bundle,records.bundle.pin)&&eq(p.tree_index,records.index.pin)&&eq(p.source_manifest,records.manifest.pin)&&eq(p.source_packet,records.sourcePacket.pin));
c("five_program_deltas_and_one_Lean_goal",d.groups.length===6&&d.groups.map(g=>g.edits.length).join(",")==="4,4,3,2,1,3");
for(const g of d.groups){
 const before=priorBundle.value.files[g.old_path],after=files[g.new_path];
 c("old_program:"+g.new_path,eq(before.pin,g.old_pin));c("new_program:"+g.new_path,eq(after.pin,g.new_pin));
 let current=before.body;const steps=[];
 for(let n=0;n<g.edits.length;n++){
  const e=g.edits[n],positions=[];if(!e.before.length)throw Error("Unsupported empty before");
  for(let at=current.indexOf(e.before);at>=0;at=current.indexOf(e.before,at+e.before.length))positions.push(at);
  c("edit_count:"+g.new_path+":"+n,positions.length===e.count);
  steps.push({e,positions});
  let next="",at=0;for(const pos of positions){next+=current.slice(at,pos)+e.after;at=pos+e.before.length;}current=next+current.slice(at);
 }
 c("whole_forward:"+g.new_path,current===after.body);
 for(const {e,positions}of steps.reverse()){
  let next="",at=0;for(let i=0;i<positions.length;i++){const pos=positions[i]+i*(e.after.length-e.before.length);if(current.slice(pos,pos+e.after.length)!==e.after)throw Error("Inverse segment mismatch "+g.new_path);next+=current.slice(at,pos)+e.before;at=pos+e.after.length;}current=next+current.slice(at);
 }
 c("whole_inverse:"+g.new_path,current===before.body);
}
for(const name of ["worker.py","requirements.txt"])c("byte_exact_reuse:"+name,priorBundle.value.files[input.prior_base+"/"+name].body===files[base+"/"+name].body&&eq(priorBundle.value.files[input.prior_base+"/"+name].pin,files[base+"/"+name].pin));
for(const [path,row]of Object.entries(b.unchanged_parent_files))c("original_parent_reuse:"+path,priorBundle.value.unchanged_parent_files[path].body===row.body);
const worker=files[base+"/worker.py"].body,launch=files[base+"/run_once.py"].body,wf=files[".github/workflows/"+p.case_id+".yml"].body;
c("same_worker",eq(files[base+"/worker.py"].pin,input.prior_worker));
c("launcher_only_case_delta",d.groups.find(x=>x.new_path.endsWith("/run_once.py")).edits.length===1&&launch.includes('CASE_ID = "'+p.case_id+'"'));
c("same1solver",worker.split("solver.solve()").length===2&&worker.split("encoder.Cadical153(").length===2);
c("same_resource_caps",JSON.stringify(p.resource_caps)===JSON.stringify(input.resource_caps)&&JSON.stringify(m.resource_caps)===JSON.stringify(input.resource_caps));
c("same_provider",files[base+"/requirements.txt"].body==="python-sat==1.9.dev27\n");
c("literal_workflow_branch",wf.includes("on:\n  push:\n    branches:\n      - "+p.branch+"\n")&&!wf.includes("workflow_dispatch"));
c("read_only_workflow",wf.includes("permissions:\n  contents: read\n"));
c("same_timeout_and_preservation",wf.includes("timeout-minutes: 35")&&wf.includes("timeout-minutes: 5")&&wf.includes("timeout-minutes: 23")&&wf.includes("if: always()")&&wf.includes("retention-days: 90"));
c("no_retry_width_sweep",p.automatic_retry===false&&p.automatic_fallback===false&&p.automatic_width_sweep===false&&m.old_query_replays===0&&m.compiler_calls===0);
c("single_prefix_scope",m.scope.width===19&&m.scope.original_edges===228&&m.scope.lap_equality===false&&m.scope.mass_class_restriction===false&&m.scope.added_unit_clauses===3&&m.scope.added_variables===0&&JSON.stringify(m.scope.selected_Q193_prefixes)==="[[10,6,6]]"&&m.scope.extra_tail_or_carry_cuts.length===0);
c("exact_completed_parent",p.sole_parent===input.parent&&p.sole_parent_tree===input.parent_tree&&records.priorOutcome.value.candidate===input.parent);
const history=m.prior_consumed_queries; c("prior_observation_reused",eq(history.third_family_prefix_only.evidence_envelope,records.priorEnvelope.pin)&&history.third_family_prefix_only.candidate===input.parent&&history.third_family_prefix_only.replay_authorized===false&&records.priorActual.value.passed===113&&records.priorActual.value.failed===0); c("older_constrained_query_retained",eq(history.constrained_two_family.outcome,records.olderOutcome.pin)&&eq(history.constrained_two_family.retention,records.olderRetention.pin));
c("prior_runtime239_reused",records.priorRuntimePeer.value.passed===239&&records.priorRuntimePeer.value.failed===0);
c("96_inherited",input.inherited_workflows.length===96);
for(const row of input.inherited_workflows)c("inherited_exclusion:"+row.path,row.excludes_candidate_branch===true&&(!row.has_push||row.push_branches.length>0&&row.push_branches.every(x=>x!==p.branch&&!/[*?!\[\]]/.test(x))));
return {schema:"d64b-relaxed1066-independent-root-runtime-comparison-v1",aborted_comparison_invocations:1,completed_comparison_invocations:1,completed_comparison_replays:0,status:checks.every(x=>x.pass)?"PASS_RUNTIME_DELTA_PENDING_SEPARATE_SOURCE_RELEASE":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,input:hashes(inputBody),prior_runtime_checks_reused:239,prior_actual_observation_checks_reused:113,whole_inverse_counts:[4,4,3,2,1,3],old_query_replays:0,mathematical_evaluations:0,python_invocations:0,compiler_invocations:0,original_evidence_requests:0,host_probes:0,execution_authorized:false,qualification:"Independent SOURCE peer and exact actual candidate/parent/workflow/branch/history guards remain required before one Root activation."};
