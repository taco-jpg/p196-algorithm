function reviewGuard4Candidate(E,H){
"use strict";
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),pinEq=(a,b)=>eq(pin(a),pin(b));
const F=E.files,p=F.projection.value,r=F.ready_projection.value,idx=F.index.value,cfg=F.inputs.value,base=F.baseline_inputs.value,M=E.restoration.value;
const scope={subjects:4,original_dependencies:25,accepted191_dependencies:25,other_original_dependencies:0,total_modules:29,new_source_axiom_commands:18,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
for(const [k,f]of Object.entries(F))check("file_identity."+k,pinEq(H.pin(f.text),f.pin)&&f.remote_full_readback===true,f.pin);
for(const [k,f]of Object.entries(E.git))check("git_response_identity."+k,pinEq(H.pin(f.text),f.pin)&&f.remote_full_readback===true,f.pin);
check("stage.closed1284",E.stage_comparison.status==="PASS"&&E.stage_comparison.failed===0&&E.stage_comparison.checks===1284);
check("fixture.closed740",E.fixture_review.value.status==="CLOSED_SOURCE_API_AND_WHOLE_INVERSE_NATIVE_PENDING"&&E.fixture_review.value.checks===740);
const inv=F.inputs_inverse.value;
check("inputs.inverse_endpoints",pinEq(inv.baseline,F.baseline_inputs.pin)&&pinEq(inv.current,F.inputs.pin));
check("inputs.exact3_operations",eq(inv.operations.map(x=>x.path),[["source_stage_commit"],["source_stage_tree"],["source_packet"]]));
const forward=JSON.parse(JSON.stringify(base)),reverse=JSON.parse(JSON.stringify(cfg));
for(const op of inv.operations){const k=op.path[0];check("inputs.operation_before."+k,op.path.length===1&&Object.hasOwn(forward,k)&&eq(forward[k],op.before));check("inputs.operation_after."+k,Object.hasOwn(reverse,k)&&eq(reverse[k],op.after));forward[k]=op.after;reverse[k]=op.before;}
check("inputs.whole_forward",JSON.stringify(forward,null,2)+"\n"===F.inputs.text);
check("inputs.whole_reverse",JSON.stringify(reverse,null,2)+"\n"===F.baseline_inputs.text);
const changed=[...new Set([...Object.keys(base),...Object.keys(cfg)])].filter(k=>!eq(base[k],cfg[k])).sort();
check("inputs.only3_changed",eq(changed,["source_packet","source_stage_commit","source_stage_tree"]));
for(const k of Object.keys(base).filter(k=>!changed.includes(k)))check("inputs.preserved."+k,eq(base[k],cfg[k]));
const pk=[...new Set([...Object.keys(base.source_packet),...Object.keys(cfg.source_packet)])].filter(k=>!eq(base.source_packet[k],cfg.source_packet[k])).sort();
check("source_packet.exact5_bindings",eq(pk,["fixture_independent_comparison","fixture_independent_handoff","fixture_independent_index","fixture_independent_peer","source_stage_handoff"]));
for(const [key,value]of Object.entries(E.expected_packet_bindings))check("source_packet.binding."+key,pinEq(cfg.source_packet[key],value));
for(const k of Object.keys(base.source_packet).filter(k=>!pk.includes(k)))check("source_packet.preserved."+k,eq(base.source_packet[k],cfg.source_packet[k]));
check("peers.core926",pinEq(cfg.controller_review,E.core_review.pin)&&pinEq(cfg.restoration_review,E.core_review.pin)&&pinEq(cfg.source_packet.independent_core_peer,E.core_review.pin));
check("peers.fixture740",pinEq(cfg.source_packet.fixture_independent_peer,E.fixture_review.pin)&&pinEq(E.fixture_review.value.source,E.fixture.pin));
for(const [key,value]of Object.entries({inputs:cfg.scope,index:idx.scope,projection:p.scope,restoration:M.scope,operative:F.operative_inputs.value.current_source_scope}))check("scope."+key,eq(value,scope));
check("scope.fixed35",cfg.required_synthetic_tests===35&&idx.required_cases===35&&p.required_cases===35);
check("scope.exact4_25_29",M.subjects.length===4&&M.foundation_bundle.selected.length===25&&M.original_objects.length===0&&Object.keys(M.imports).length===29);
check("scope.exact18prints",eq(M.subjects.map(x=>x.axiom_commands.length),[4,8,0,6]));
check("scope.limits_unchanged",cfg.limits.per_subject_wall_seconds===1200&&cfg.limits.per_subject_address_space_bytes===6442450944&&eq(cfg.limits,base.limits));
for(const [key,file]of Object.entries({controller:E.controller,tests:E.fixture,restoration:E.restoration}))check("operative.pin."+key,pinEq(cfg[key],file.pin));
for(let j=0;j<4;j++){const s=M.subjects[j],b=cfg.source_packet.current_sources[j];check("subject.source."+j,s.module===b.module&&pinEq(s.source,b.source)&&eq(s.imports,b.imports)&&eq(s.axiom_commands,b.axiom_commands)&&s.stored_source===b.stored_source);check("subject.first_invocation."+j,s.prior_status==="NOT_INVOKED"&&b.prior_status==="NOT_INVOKED"&&b.status==="NOT_INVOKED");}
check("data.zero_prints",M.subjects[2].axiom_commands.length===0);
const wi=F.workflow_inverse.value,wo=wi.operations[0];
check("workflow.inverse_endpoints",pinEq(wi.baseline,F.baseline_workflow.pin)&&pinEq(wi.current,F.workflow.pin));
check("workflow.sole_digest_operation",wi.operations.length===1&&wo.before===F.baseline_inputs.pin.sha256&&wo.after===F.inputs.pin.sha256&&F.baseline_workflow.text.split(wo.before).length===2);
check("workflow.whole_forward",F.baseline_workflow.text.replace(wo.before,wo.after)===F.workflow.text);
check("workflow.whole_reverse",F.workflow.text.replace(wo.after,wo.before)===F.baseline_workflow.text);
check("candidate.inert",cfg.ready===false&&idx.ready===false&&p.ready===false&&idx.native_invocations===0&&p.native_invocations===0);
const ac=E.git.candidate_commit.value,sc=E.git.stage_commit.value;
check("candidate.commit",ac.sha==="cc379a5ff2318d9639b5bd07690f768232b3ac5a");
check("candidate.root",ac.tree.sha==="8619a84ebe6b85d24caac3b673e860bf7eff0bc0"&&ac.tree.sha===p.expected_root_tree&&E.git.root.value.sha===ac.tree.sha);
check("candidate.sole_stage_parent",ac.parents.length===1&&ac.parents[0].sha==="1ebe35f04fee5d0a54536dccfa52aca659760b46"&&ac.parents[0].sha===sc.sha&&cfg.source_stage_commit===sc.sha);
check("candidate.stage_tree",sc.tree.sha===cfg.source_stage_tree&&sc.tree.sha===p.parent_tree&&sc.tree.sha===idx.parent_tree&&sc.tree.sha==="b322e33e3e1c7cb8b69bee709707c4b2763e3fb7");
check("candidate.stage_parent_CP215",sc.parents.length===1&&sc.parents[0].sha===cfg.source_checkpoint&&cfg.source_checkpoint==="409b4da14083d01b2a474efd702864beeb9c1bb2");
check("projection.index_pin",pinEq(p.index,F.index.pin));
check("projection.workflow_pin",pinEq(p.workflow,F.workflow.pin)&&p.workflow.path===cfg.workflow&&idx.workflow.path===cfg.workflow&&pinEq(idx.workflow,F.workflow.pin));
const entry=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha??x.git_blob}),join=(a,b)=>a?a+"/"+b:b;
function cat(parts){const out=new Uint8Array(parts.reduce((n,x)=>n+x.length,0));let off=0;for(const x of parts){out.set(x,off);off+=x.length;}return out;}
function treePin(t){const body=cat(t.tree.map(e=>cat([H.utf8((e.type==="tree"?"40000":e.mode)+" "+e.path+"\0"),new Uint8Array(e.sha.match(/../g).map(x=>parseInt(x,16)))])));return {sha:H.sha1Bytes(cat([H.utf8("tree "+body.length+"\0"),body])),bytes:body.length};}
function projected(label,owned,ancestors,expectedOwned,expectedRoot){
 const trees=[...owned,...ancestors],om=new Map(owned.map(t=>[t.path,t])),am=new Map(ancestors.map(t=>[t.path,t])),allEntries=new Map(),leaves=new Map();
 check(label+".tree_counts",owned.length===48&&ancestors.length===5&&om.size===48&&am.size===5);
 for(let j=0;j<trees.length;j++){const t=trees[j],id=treePin(t);check(label+".tree_identity."+j,id.sha===t.sha&&(t.bytes===undefined||t.bytes===id.bytes));check(label+".tree_modes."+j,t.tree.every(x=>(x.type==="tree"&&x.mode==="040000")||(x.type==="blob"&&x.mode==="100644")));const sorted=[...t.tree].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});check(label+".tree_order."+j,eq(sorted.map(entry),t.tree.map(entry)));}
 check(label+".owned_root",om.get("")?.sha===expectedOwned);
 check(label+".root",am.get("")?.sha===expectedRoot);
 for(const t of owned)for(const x of t.tree){const path=join(t.path,x.path);check(label+".unique_entry."+path,!allEntries.has(path));allEntries.set(path,{...entry(x),path});if(x.type==="tree")check(label+".child_tree."+path,om.get(path)?.sha===x.sha);else leaves.set(path,{...entry(x),path});}
 check(label+".215leaves262entries",leaves.size===215&&allEntries.size===262);
 for(const t of ancestors)for(const x of t.tree)if(x.type==="tree"){const path=join(t.path,x.path),desc=am.get(path);if(desc)check(label+".ancestor_link."+path,desc.sha===x.sha);if(path===p.owned_prefix)check(label+".owned_link",x.sha===expectedOwned);}
 return {om,am,entries:allEntries,leaves};
}
const P=projected("candidate_tree",p.owned_records,p.ancestor_records,p.new_owned_tree,p.expected_root_tree);
const R=projected("ready_tree",r.owned_records,r.ancestor_records,r.expected_ready_owned_tree,r.expected_ready_tree);
check("candidate.actual_root_complete",E.git.root.value.truncated===false&&eq(E.git.root.value.tree.map(entry),P.am.get("").tree.map(entry)));
const actual=E.git.owned.value;
check("candidate.actual_owned_complete",actual.truncated===false&&actual.sha===p.new_owned_tree&&actual.tree.length===262);
for(const x of actual.tree)check("candidate.actual_owned."+x.path,eq(entry(x),P.entries.get(x.path)));
const stageEntries=new Map(E.git.stage_owned.value.tree.map(x=>[x.path,entry(x)])),stageLeaves=new Map([...stageEntries].filter(([,x])=>x.type==="blob"));
check("stage167_and_actual_complete",stageLeaves.size===167&&E.git.stage_owned.value.truncated===false&&E.git.stage_owned.value.sha===p.base_owned_tree);
const added=[],modified=[],preserved=[],deleted=[];
for(const [path,x]of P.leaves){const old=stageLeaves.get(path);if(!old)added.push(path);else if(!eq(old,x))modified.push(path);else preserved.push(path);}
for(const path of stageLeaves.keys())if(!P.leaves.has(path))deleted.push(path);
check("candidate.exact_delta_counts",added.length===48&&modified.length===1&&preserved.length===166&&deleted.length===0);
check("candidate.only_INPUTS_modified",eq(modified,["gate/INPUTS.json"]));
check("candidate.claimed_counts",eq(p.counts,{base_owned_leaves:167,new_owned_leaves:215,added:48,modified:1,preserved:166,deleted:0}));
for(const path of preserved)check("candidate.preserved."+path,eq(stageLeaves.get(path),P.leaves.get(path)));
check("candidate.index48",idx.files.length===48&&new Set(idx.files.map(x=>x.path)).size===48);
const effective=new Map(stageLeaves);
for(const row of idx.files){check("index.leaf."+row.path,eq(entry(row),P.leaves.get(row.path)));effective.set(row.path,entry(row));}
effective.set("FINAL_INDEX.json",{path:"FINAL_INDEX.json",mode:"100644",type:"blob",sha:F.index.pin.git_blob});
check("index.union215",effective.size===215);
for(const [path,x]of effective)check("index.union_exact."+path,eq(x,P.leaves.get(path)));
const changePaths=[...added,...modified].sort();
check("projection.exact49_changes",p.changes.length===49&&eq(p.changes.map(x=>x.path).sort(),changePaths));
for(const x of p.changes)check("projection.change."+x.path,eq(entry(x),P.leaves.get(x.path)));
const stageAnc=new Map(E.stage_projection.value.ancestor_records.map(x=>[x.path,x]));
function compareAnc(label,before,after,ownedSha,workflowSha){
 const expected={"":["research",".github"],research:["checkpoints"],"research/checkpoints":[p.owned_prefix.split("/").pop()],".github":["workflows"],".github/workflows":[cfg.workflow.split("/").pop()]};
 for(const [path,allowed]of Object.entries(expected)){const a=before.get(path),b=after.get(path);check(label+".ancestor_exists."+path,!!a&&!!b);if(!a||!b)continue;const am=new Map(a.tree.map(x=>[x.path,entry(x)])),bm=new Map(b.tree.map(x=>[x.path,entry(x)]));check(label+".same_entries."+path,eq([...am.keys()].sort(),[...bm.keys()].sort()));const changes=[...am.keys()].filter(k=>!eq(am.get(k),bm.get(k))).sort();check(label+".only_expected_edges."+path,eq(changes,[...allowed].sort()));for(const [k,x]of am)if(!allowed.includes(k))check(label+".unchanged_sibling."+join(path,k),eq(x,bm.get(k)));}
 check(label+".owned_leaf",after.get("research/checkpoints").tree.find(x=>x.path===p.owned_prefix.split("/").pop())?.sha===ownedSha);
 check(label+".workflow_leaf",after.get(".github/workflows").tree.find(x=>x.path===cfg.workflow.split("/").pop())?.sha===workflowSha);
}
compareAnc("stage_to_candidate",stageAnc,P.am,p.new_owned_tree,F.workflow.pin.git_blob);
compareAnc("candidate_to_ready",P.am,R.am,r.expected_ready_owned_tree,F.ready_workflow.pin.git_blob);
const lit=F.literal_projection.value;
check("ready.literal_projection_pin",pinEq(r.literal_projection,F.literal_projection.pin));
for(const [field,f]of Object.entries({inert_inputs:F.inputs,ready_inputs:F.ready_inputs,inert_workflow:F.workflow,ready_workflow:F.ready_workflow}))check("ready.literal_pin."+field,pinEq(lit[field],f.pin));
check("ready.sole_literal_flip",F.inputs.text.split('"ready": false').length===2&&F.inputs.text.replace('"ready": false','"ready": true')===F.ready_inputs.text);
check("ready.sole_workflow_digest",F.workflow.text.split(F.inputs.pin.sha256).length===2&&F.workflow.text.replace(F.inputs.pin.sha256,F.ready_inputs.pin.sha256)===F.ready_workflow.text);
const readyCfg=JSON.parse(JSON.stringify(cfg));readyCfg.ready=true;
check("ready.whole_config_exact",JSON.stringify(readyCfg,null,2)+"\n"===F.ready_inputs.text);
check("ready.not_materialized_or_released",r.root_release==="PENDING"&&r.activation_commit_created===false&&r.native_invocations===0&&lit.ready_tree_created===false&&lit.native_invocations===0);
check("ready.exact_roots",r.candidate_tree===p.expected_root_tree&&r.candidate_owned_tree===p.new_owned_tree&&r.expected_ready_tree==="ed1fdbb402784e31c8c21d58887abe37303110f4"&&r.expected_ready_owned_tree==="d2de9a24495696a44a841181f9de9c5accb0afc2");
const readyDiff=[];
for(const [path,x]of P.leaves){if(!eq(x,R.leaves.get(path)))readyDiff.push(path);else check("ready.preserved."+path,eq(x,R.leaves.get(path)));}
check("ready.only_owned_INPUTS",eq(readyDiff,["gate/INPUTS.json"])&&R.leaves.get("gate/INPUTS.json").sha===F.ready_inputs.pin.git_blob);
check("ready.exact_two_paths",eq(r.exact_changed_paths,[p.owned_prefix+"/gate/INPUTS.json",cfg.workflow])&&eq(lit.paths,r.exact_changed_paths));
const operative=F.operative_inputs.value;
check("operative10_inventory",operative.count===10&&operative.paths.length===10&&E.committed.length===10&&pinEq(operative.inputs,F.inputs.pin)&&pinEq(operative.workflow,F.workflow.pin));
let committedBytes=0;
for(const c of E.committed){committedBytes+=c.pin.bytes;const op=operative.paths.find(x=>x.path===c.path);check("committed.full_identity."+c.path,pinEq(H.pin(c.text),c.pin)&&c.remote_full_readback===true&&c.ref===ac.sha&&!!op&&pinEq(op.pin,c.pin));const relative=c.path.startsWith(p.owned_prefix+"/")?c.path.slice(p.owned_prefix.length+1):null;check("committed.actual_tree."+c.path,relative?P.leaves.get(relative)?.sha===c.pin.git_blob:c.path===cfg.workflow&&pinEq(c.pin,F.workflow.pin));}
const apiRecord=E.activation_api_record,activation=apiRecord.after;
check("activation.exact_complete_block",pinEq(H.pin(activation.text),activation.pin)&&E.controller.text.includes(activation.text));
for(const [id,fragment]of Object.entries({ready:'require(cfg["ready"] is True',attempt:'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',sole_parent:'require(len(rows) == 2',stage_parent:'parent_rows[1] == cfg["source_stage_commit"]',stage_tree:'cfg["source_stage_tree"], "source-stage tree"',config_inverse:'previous.replace(b\'"ready": false\', b\'"ready": true\', 1) == config_raw',workflow_inverse:'previous_workflow.replace(old_digest, new_digest, 1) == current_workflow',exact_two_paths:'sorted(["M\\t" + config_path, "M\\t" + WORKFLOW])'}))check("activation.retained_gate."+id,activation.text.includes(fragment));
check("activation.depth3",F.workflow.text.includes("fetch-depth: 3")&&ac.parents[0].sha===cfg.source_stage_commit);
check("workflow.inert_gate_before_fixtures",F.workflow.text.indexOf('if cfg["ready"] is not True')<F.workflow.text.indexOf("timeout --signal=TERM --kill-after=5s 120s"));
check("workflow.fixture35_before_restore",F.workflow.text.includes('cfg["required_synthetic_tests"] != 35')&&F.workflow.text.indexOf("120s python3")<F.workflow.text.indexOf("185m python3"));
check("workflow.limits_preserved",F.workflow.text.includes("timeout-minutes: 200")&&F.workflow.text.includes("resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))"));
check("no_execution",Object.values(E.operation_counts).every(x=>x===0));
return {schema:"p196.guard4.independent_final_candidate_review.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,candidate:ac.sha,candidate_tree:ac.tree.sha,sole_parent:ac.parents[0].sha,expected_ready_tree:r.expected_ready_tree,scope,required_cases:35,tree_identities:106,owned_leaves:215,added:added.length,modified:modified.length,preserved:preserved.length,deleted:deleted.length,full_committed_reads:E.committed.length,full_committed_bytes:committedBytes,inputs:F.inputs.pin,workflow:F.workflow.pin,ready_inputs:F.ready_inputs.pin,ready_workflow:F.ready_workflow.pin,activation_api:activation.pin,operation_counts:E.operation_counts,rows};
}
