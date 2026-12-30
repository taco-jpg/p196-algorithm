function reviewHead13Candidate(E,H){
"use strict";
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pinEq=(a,b)=>eq(pin(a),pin(b)),F=E.files;
for(const [name,f]of Object.entries(F))check("file_identity."+name,pinEq(H.pin(f.text),f.pin)&&f.remote_full_readback===true,f.pin);
const p=F.projection.value,r=F.ready_projection.value,idx=F.index.value,h=F.handoff.value,lit=F.literal_projection.value,stage=E.stage_projection.value,commit=E.git.commit.value;
check("prior_stage_review.pass",E.stage_comparison.status==="PASS"&&E.stage_comparison.checks===2804&&E.stage_comparison.failed===0);
check("candidate.exact_commit",commit.sha==="2425525badababf8409073aefbe71a4c2c0190a8"&&h.candidate===commit.sha);
check("candidate.exact_tree",commit.tree.sha==="76d80647f843f57379a9539c874b0db86ebed4f8"&&p.expected_root_tree===commit.tree.sha&&h.tree===commit.tree.sha);
check("candidate.sole_stage_parent",commit.parents.length===1&&commit.parents[0].sha==="9aa7f06f36217b928bf2bf7fc4cf5ba45a448f44"&&p.parent_commit===commit.parents[0].sha&&h.sole_parent===commit.parents[0].sha);
check("candidate.parent_tree",p.parent_tree===stage.expected_root_tree&&p.parent_tree==="1b75460f05b194457be85a8c3383c7ddd42f43c6"&&h.source_stage_tree===p.parent_tree);
check("candidate.owned_tree",p.new_owned_tree==="e3db01193bef9feb90ac2418dbe0aab052583888"&&h.owned_tree===p.new_owned_tree&&E.git.owned.value.sha===p.new_owned_tree);
check("candidate.owned_prefix",p.owned_prefix===stage.owned_prefix&&h.owned_prefix===p.owned_prefix&&r.owned_prefix===p.owned_prefix);
check("candidate.index_pin",pinEq(p.index,F.index.pin)&&pinEq(h.candidate_alias_index,F.index.pin));
check("candidate.source_stage_handoff",pinEq(h.source_stage_handoff,E.stage_handoff.pin));
check("candidate.scope_preserved",eq(p.scope,E.stage_comparison.scope)&&eq(h.scope,E.stage_comparison.scope)&&eq(idx.scope,E.stage_comparison.scope));
check("candidate.fixture37",h.required_cases===37&&idx.required_cases===37);
const join=(a,b)=>a?a+"/"+b:b,entry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha??e.git_blob});
function cat(a){const out=new Uint8Array(a.reduce((n,x)=>n+x.length,0));let off=0;for(const b of a){out.set(b,off);off+=b.length;}return out;}
function treeHash(t){const body=cat(t.tree.map(e=>cat([H.utf8((e.type==="tree"?"40000":e.mode)+" "+e.path+"\0"),new Uint8Array(e.sha.match(/../g).map(x=>parseInt(x,16)))])));return {sha:H.sha1Bytes(cat([H.utf8("tree "+body.length+"\0"),body])),bytes:body.length};}
function treeProjection(label,projection,root,owned){
 const records=[...projection.owned_records,...projection.ancestor_records];
 for(let i=0;i<records.length;i++){
  const t=records[i],actual=treeHash(t);
  check(label+".tree_hash."+i+"."+t.path,actual.sha===t.sha&&actual.bytes===t.bytes);
  check(label+".tree_kinds."+i,t.tree.every(e=>(e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&e.mode==="100644")));
  const sorted=[...t.tree].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  check(label+".tree_order."+i,eq(t.tree.map(entry),sorted.map(entry)));
 }
 const byPath=new Map(projection.owned_records.map(x=>[x.path,x])),entries=new Map();
 check(label+".119_unique_owned_trees",byPath.size===119&&projection.owned_records.length===119);
 check(label+".owned_root",byPath.get("").sha===owned);
 for(const t of projection.owned_records)for(const e of t.tree){
  const path=join(t.path,e.path);
  check(label+".unique_entry."+path,!entries.has(path));
  entries.set(path,{path,mode:e.mode,type:e.type,sha:e.sha});
  if(e.type==="tree")check(label+".linked_child."+path,byPath.get(path)?.sha===e.sha);
 }
 const am=new Map(projection.ancestor_records.map(x=>[x.path,x])),ownedName=projection.owned_prefix.split("/").pop();
 check(label+".ancestor_root",am.size===5&&am.get("").sha===root);
 check(label+".root_research",am.get("").tree.find(x=>x.path==="research").sha===am.get("research").sha);
 check(label+".research_checkpoints",am.get("research").tree.find(x=>x.path==="checkpoints").sha===am.get("research/checkpoints").sha);
 check(label+".owned_link",am.get("research/checkpoints").tree.find(x=>x.path===ownedName).sha===owned);
 check(label+".root_github",am.get("").tree.find(x=>x.path===".github").sha===am.get(".github").sha);
 check(label+".github_workflows",am.get(".github").tree.find(x=>x.path==="workflows").sha===am.get(".github/workflows").sha);
 check(label+".688_entries",entries.size===688);
 return {entries,leaves:new Map([...entries].filter(([,x])=>x.type==="blob")),ancestors:am};
}
const current=treeProjection("candidate_projection",p,p.expected_root_tree,p.new_owned_tree);
const ready=treeProjection("ready_projection",r,r.expected_ready_tree,r.expected_ready_owned_tree);
check("candidate.actual_owned_untruncated",E.git.owned.value.truncated===false&&E.git.owned.value.tree.length===688);
for(const x of E.git.owned.value.tree)check("candidate.actual_entry."+x.path,eq(entry(x),current.entries.get(x.path)));
check("candidate.actual_root_untruncated",E.git.root.value.truncated===false&&E.git.root.value.sha===commit.tree.sha);
check("candidate.actual_root_entries",eq(E.git.root.value.tree.map(entry),current.ancestors.get("").tree.map(entry)));
const base=new Map(E.stage_owned.value.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
const dif={added:[],modified:[],preserved:[],deleted:[]};
for(const [path,x]of current.leaves){const b=base.get(path);dif[b?(eq(entry(b),entry(x))?"preserved":"modified"):"added"].push(path);}
for(const path of base.keys())if(!current.leaves.has(path))dif.deleted.push(path);
for(const [k,n]of Object.entries({added:49,modified:1,preserved:520,deleted:0}))check("candidate.diff."+k,dif[k].length===n&&p.counts[k]===n&&h.counts[k]===n);
check("candidate.570_leaves",current.leaves.size===570&&p.counts.new_owned_leaves===570&&h.counts.new_owned_leaves===570);
check("candidate.only_modified_inputs",eq(dif.modified,["gate/INPUTS.json"]));
const change=new Map(p.changes.map(x=>[x.path,x])),actualMap=new Map(E.git.owned.value.tree.map(x=>[x.path,x]));
check("candidate.50_projected_changes",change.size===50&&p.changes.length===50);
check("candidate.exact_change_paths",eq([...change.keys()].sort(),[...dif.added,...dif.modified].sort()));
for(const [path,x]of change)check("candidate.changed_leaf."+path,actualMap.get(path)?.sha===x.git_blob&&actualMap.get(path)?.size===x.bytes&&actualMap.get(path)?.mode===x.mode);
check("candidate.49_alias_files",idx.files.length===49&&new Set(idx.files.map(x=>x.path)).size===49);
for(const x of idx.files)check("candidate.index_file."+x.path,actualMap.get(x.path)?.sha===x.git_blob&&actualMap.get(x.path)?.size===x.bytes);
const selfPaths=[...change.keys()].filter(x=>!idx.files.some(y=>y.path===x));
check("candidate.index_self_only",selfPaths.length===1&&actualMap.get(selfPaths[0]).sha===F.index.pin.git_blob&&actualMap.get(selfPaths[0]).size===F.index.pin.bytes);

const alias=new Map(idx.files.map(x=>[x.path,x]));
for(const [label,prefix,original]of [["fixture_author","corrected_attempt/fixture_author/",F.fixture_author_index],["fixture_peer","corrected_attempt/fixture_peer/",F.fixture_peer_index]]){
 for(const x of original.value.files)check("retained_packet."+label+"."+x.path,pinEq(alias.get(prefix+x.path),x));
 check("retained_packet."+label+".index",pinEq(alias.get(prefix+"INDEX.json"),original.pin));
}
check("retained_packet.fixture_author_handoff",pinEq(alias.get("corrected_attempt/fixture_author/HANDOFF.json"),E.fixture_author.pin));
check("retained_packet.fixture_peer_handoff",pinEq(alias.get("corrected_attempt/fixture_peer/HANDOFF.json"),E.fixture_peer_handoff.pin));
for(const [name,f]of Object.entries({HANDOFF:E.stage_handoff,TREE_PROJECTION:E.stage_projection,ACTUAL_COMMIT:E.stage_receipt,FULL_READBACKS:E.stage_readbacks})){
 check("retained_stage_metadata."+name,pinEq(alias.get("corrected_attempt/source_stage/"+name+".json"),f.pin));
}
for(const [name,f]of Object.entries({INPUTS_INVERSE:E.inputs_inverse,WORKFLOW_INVERSE:E.workflow_inverse,OPERATIVE_INPUTS:F.operative_inputs,READY_PROJECTION:F.literal_projection})){
 check("current_control_metadata."+name,pinEq(alias.get("corrected_attempt/final_controls/"+name+".json"),f.pin));
}
const ownedName=p.owned_prefix.split("/").pop(),workflowName=p.workflow.path.split("/").pop();
const allowed={"":["research",".github"],research:["checkpoints"],"research/checkpoints":[ownedName],".github":["workflows"],".github/workflows":[workflowName]};
function compareAncestors(label,oldRecords,newRecords){
 const oldMap=new Map(oldRecords.map(x=>[x.path,x])),newMap=new Map(newRecords.map(x=>[x.path,x]));
 for(const [path,allowedNames]of Object.entries(allowed)){
  const old=oldMap.get(path),now=newMap.get(path),om=new Map(old.tree.map(x=>[x.path,x])),nm=new Map(now.tree.map(x=>[x.path,x]));
  check(label+".same_keys."+path,eq([...om.keys()].sort(),[...nm.keys()].sort()));
  const changes=[];
  for(const [name,x]of nm){if(!eq(entry(om.get(name)),entry(x)))changes.push(name);else check(label+".unchanged_sibling."+path+"/"+name,true);}
  check(label+".exact_changes."+path,eq(changes.sort(),[...allowedNames].sort()));
 }
}
compareAncestors("stage_to_candidate",stage.ancestor_records,p.ancestor_records);
compareAncestors("candidate_to_ready",p.ancestor_records,r.ancestor_records);
check("candidate.workflow_digest_only",F.workflow.text===E.stage_workflow.text.replace(E.stage_inputs.pin.sha256,F.inputs.pin.sha256));
check("candidate.workflow_leaf",current.ancestors.get(".github/workflows").tree.find(x=>x.path===workflowName).sha===F.workflow.pin.git_blob);
check("candidate.input_leaf",current.leaves.get("gate/INPUTS.json").sha===F.inputs.pin.git_blob);
check("candidate.current_scope",eq(F.inputs.value.scope,E.stage_comparison.scope));
check("candidate.closed_core",pinEq(h.closed_peers.core,E.core_peer.pin)&&h.closed_peers.core_checks===619);
check("candidate.closed_source",pinEq(h.closed_peers.source,E.source_peer.pin)&&h.closed_peers.source_checks===23407);
check("candidate.closed_fixture",pinEq(h.closed_peers.fixture,E.fixture_peer.pin)&&h.closed_peers.fixture_checks===636);
for(const [k,f]of Object.entries({controller:E.controller,fixture:E.fixture,restoration:E.restoration,inputs:F.inputs,workflow:F.workflow}))check("candidate.handoff_current."+k,pinEq(h.current[k],f.pin));
check("candidate.full_inverse_binding",pinEq(h.inverses.inputs,E.inputs_inverse.pin)&&pinEq(h.inverses.workflow,E.workflow_inverse.pin));
check("ready.candidate_link",r.candidate_tree===p.expected_root_tree&&r.candidate_owned_tree===p.new_owned_tree);
check("ready.exact_root",r.expected_ready_tree==="19276f0fa7d8943538253caab1ad9644fbb6df69"&&h.expected_ready_tree===r.expected_ready_tree);
check("ready.exact_owned",r.expected_ready_owned_tree==="bc24fcf40a2ac88e57b15f94b6f42356f0194107"&&h.expected_ready_owned_tree===r.expected_ready_owned_tree);
check("ready.literal_projection_pin",pinEq(r.literal_projection,F.literal_projection.pin));
check("ready.input_pin",pinEq(r.ready_inputs,F.ready_inputs.pin)&&pinEq(h.ready_inputs,F.ready_inputs.pin)&&pinEq(lit.ready_inputs,F.ready_inputs.pin));
check("ready.workflow_pin",pinEq(r.ready_workflow,F.ready_workflow.pin)&&pinEq(h.ready_workflow,F.ready_workflow.pin)&&pinEq(lit.ready_workflow,F.ready_workflow.pin));
check("ready.inert_pin",pinEq(lit.inert_inputs,F.inputs.pin)&&pinEq(lit.inert_workflow,F.workflow.pin));
check("ready.input_bytes",F.inputs.text.replace('"ready": false','"ready": true')===F.ready_inputs.text&&F.inputs.text.split('"ready": false').length===2);
check("ready.workflow_bytes",F.workflow.text.replace(F.inputs.pin.sha256,F.ready_inputs.pin.sha256)===F.ready_workflow.text&&F.workflow.text.split(F.inputs.pin.sha256).length===2);
check("ready.570_same_leaf_paths",ready.leaves.size===570&&eq([...ready.leaves.keys()].sort(),[...current.leaves.keys()].sort()));
const readyDiff=[];
for(const [path,x]of ready.leaves){
 const old=current.leaves.get(path);
 if(!eq(entry(old),entry(x)))readyDiff.push(path);else check("ready.preserved_leaf."+path,true);
}
check("ready.sole_owned_change",eq(readyDiff,["gate/INPUTS.json"]));
check("ready.input_leaf",ready.leaves.get("gate/INPUTS.json").sha===F.ready_inputs.pin.git_blob);
check("ready.workflow_leaf",ready.ancestors.get(".github/workflows").tree.find(x=>x.path===workflowName).sha===F.ready_workflow.pin.git_blob);
const exactPaths=[p.owned_prefix+"/gate/INPUTS.json",p.workflow.path];
check("ready.exact_declared_paths",eq(r.exact_changed_paths,exactPaths)&&eq(h.exact_ready_paths,exactPaths)&&eq(lit.paths,exactPaths));
check("ready.no_materialized_activation",r.activation_commit_created===false&&h.ready_tree_materialized===false&&lit.ready_tree_created===false);
check("ready.root_release_pending",r.root_release==="PENDING"&&lit.activation_authorization==="PENDING_EXACT_ROOT_RELEASE_AND_FRESH_GUARDS");
check("activation.stage_binding",F.inputs.value.source_stage_commit===commit.parents[0].sha&&F.inputs.value.source_stage_tree===p.parent_tree);
check("activation.ready_only_depth3",F.workflow.text.includes("fetch-depth: 3")&&F.inputs.value.ready===false&&F.ready_inputs.value.ready===true);
const expected=new Map(F.operative_inputs.value.paths.map(x=>[x.path,x.pin]));
check("committed_reads.33",E.committed.length===33&&expected.size===33&&F.operative_inputs.value.count===33);
const seen=new Set();
for(const x of E.committed){
 check("committed_unique."+x.path,!seen.has(x.path));seen.add(x.path);
 const rel=x.path.startsWith(p.owned_prefix+"/")?x.path.slice(p.owned_prefix.length+1):null;
 check("committed_complete."+x.path,x.ref===commit.sha&&x.remote_full_readback===true&&pinEq(H.pin(x.text),x.pin)&&pinEq(expected.get(x.path),x.pin)&&(rel?current.leaves.get(rel)?.sha===x.pin.git_blob:x.pin.git_blob===F.workflow.pin.git_blob));
 const before=E.stage_committed.find(y=>y.path===x.path);
 if(rel!=="gate/INPUTS.json"&&x.path!==p.workflow.path)check("committed_stage_bytes_preserved."+x.path,!!before&&before.text===x.text);
}
check("committed.source_pair_unchanged",E.subjects.every(s=>E.committed.some(x=>x.path===p.owned_prefix+"/"+s.stored_source&&pinEq(x.pin,s.source))));
check("scope.full57_restoration_unchanged",E.committed.some(x=>x.path===p.owned_prefix+"/gate/RESTORATION.json"&&x.text===E.restoration.text));
check("prior_history.all5_committed",["RESULT","AUTHENTICATION","DIAGNOSTICS","CUSTODY_HANDOFF","PUBLICATION"].every(x=>E.committed.some(y=>y.path===p.owned_prefix+"/gate/PRIOR_HEAD13_"+x+".json")));
check("qualification.historical_failed_data_and_blocked_cover_preserved",F.inputs.value.scope.planned_observed_failure_repair_invocations===1&&F.inputs.value.scope.planned_current_source_first_invocations===1);
check("qualification.raw_gates_unmodified",E.controller.pin.git_blob==="13b8fd43ec3ff3bcf6c380f4b2ce288145bb2afc"&&E.restoration.pin.git_blob==="3be2bd435b5cff38ab93634031e526b8d3a9e415");
check("qualification.original_old_scope",E.subjects.length===2&&E.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===6&&F.inputs.value.required_synthetic_tests===37);
check("no_review_invocation",Object.values(E.operation_counts).every(n=>n===0));
return {schema:"p196-head13-corrected2-independent-candidate-ready-comparison-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,candidate:commit.sha,tree:commit.tree.sha,sole_parent:commit.parents[0].sha,owned_tree:p.new_owned_tree,expected_ready_tree:r.expected_ready_tree,expected_ready_owned_tree:r.expected_ready_owned_tree,scope:E.stage_comparison.scope,required_cases:37,owned_diff:Object.fromEntries(Object.entries(dif).map(([k,v])=>[k,v.length])),full_committed_reads:E.committed.length,closed_prior_checks:{source:23407,core:619,fixture:636},prior_stage_checks:2804,operation_counts:E.operation_counts,rows};
}
