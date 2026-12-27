function reviewHead13Stage(E,H){
"use strict";
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const clone=x=>JSON.parse(JSON.stringify(x));
const normPin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const pinEq=(a,b)=>eq(normPin(a),normPin(b)),F=E.files,C=E.core;
for(const [name,f] of Object.entries(F))check("file_identity."+name,pinEq(H.pin(f.text),f.pin)&&f.remote_full_readback===true,f.pin);
const cfg=F.final_inputs.value,stageCfg=F.stage_inputs.value,baseCfg=F.baseline_inputs.value;
function objectInverse(label,oldf,newf,inv,keys){
 check(label+".baseline_pin",pinEq(inv.baseline,oldf.pin));
 check(label+".current_pin",pinEq(inv.current,newf.pin));
 check(label+".exact_keys",eq(inv.operations.map(x=>x.key),keys));
 const f=clone(oldf.value),r=clone(newf.value);
 for(const op of inv.operations){
  check(label+".before."+op.key,Object.hasOwn(f,op.key)===op.before_present&&(!op.before_present||eq(f[op.key],op.before)));
  check(label+".after."+op.key,Object.hasOwn(r,op.key)===op.after_present&&(!op.after_present||eq(r[op.key],op.after)));
  if(op.after_present)f[op.key]=op.after;else delete f[op.key];
  if(op.before_present)r[op.key]=op.before;else delete r[op.key];
 }
 check(label+".whole_forward_bytes",JSON.stringify(f,null,2)+"\n"===newf.text);
 check(label+".whole_reverse_bytes",JSON.stringify(r,null,2)+"\n"===oldf.text);
 const changed=[...new Set([...Object.keys(oldf.value),...Object.keys(newf.value)])].filter(k=>Object.hasOwn(oldf.value,k)!==Object.hasOwn(newf.value,k)||!eq(oldf.value[k],newf.value[k])).sort();
 check(label+".no_unlisted_field_change",eq(changed,[...keys].sort()));
}
objectInverse("stage_inputs_inverse",F.baseline_inputs,F.stage_inputs,F.stage_inputs_inverse.value,
["source_stage_commit","source_stage_tree","controller","tests","restoration","restoration_review","restoration_comparison","controller_review","controller_comparison","scope","qualification","source_packet","author_comparison","fixture_author","fixture_inverse","restoration_author","source_controller_inverses","author_validation","subject_history","staged_metadata_bindings","prior_head13_metadata_bindings","corrected_attempt_history","preparation_status"]);
objectInverse("final_inputs_inverse",F.stage_inputs,F.final_inputs,F.final_inputs_inverse.value,
["source_stage_commit","source_stage_tree","source_packet","fixture_author","corrected_attempt_history","preparation_status"]);
function textInverse(label,oldf,newf,inv){
 check(label+".baseline_pin",pinEq(inv.baseline,oldf.pin));
 check(label+".current_pin",pinEq(inv.current,newf.pin));
 check(label+".one_region",inv.operations.length===1);
 const op=inv.operations[0];
 check(label+".before_occurs_once",oldf.text.split(op.before).length===2);
 check(label+".after_occurs_once",newf.text.split(op.after).length===2);
 check(label+".whole_forward",oldf.text.replace(op.before,op.after)===newf.text);
 check(label+".whole_reverse",newf.text.replace(op.after,op.before)===oldf.text);
}
textInverse("stage_workflow_inverse",F.baseline_workflow,F.stage_workflow,F.stage_workflow_inverse.value);
textInverse("final_workflow_inverse",F.stage_workflow,F.final_workflow,F.final_workflow_inverse.value);
check("ready.inert_false",cfg.ready===false&&stageCfg.ready===false&&baseCfg.ready===false);
check("ready.single_literal",F.final_inputs.text.split('"ready": false').length===2);
check("ready.whole_inputs",F.final_inputs.text.replace('"ready": false','"ready": true')===F.ready_inputs.text);
check("ready.byte_delta",F.ready_inputs.pin.bytes===F.final_inputs.pin.bytes-1);
check("ready.single_workflow_digest",F.final_workflow.text.split(F.final_inputs.pin.sha256).length===2);
check("ready.whole_workflow",F.final_workflow.text.replace(F.final_inputs.pin.sha256,F.ready_inputs.pin.sha256)===F.ready_workflow.text);
check("ready.true_only_changed_field",Object.keys(cfg).every(k=>k==="ready"?F.ready_inputs.value[k]===true:eq(cfg[k],F.ready_inputs.value[k]))&&Object.keys(cfg).length===Object.keys(F.ready_inputs.value).length);
const scope={subjects:2,original_dependencies:57,accepted191_dependencies:50,other_original_dependencies:7,total_modules:59,new_source_axiom_commands:6,planned_current_source_first_invocations:1,planned_observed_failure_repair_invocations:1,planned_qualification_gap_reverifications:0,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
for(const [name,s]of Object.entries({current:cfg.scope,restoration:C.restoration.value.scope,contract:C.contract.value.scope,stage:stageCfg.scope}))check("scope."+name,eq(s,scope));
check("scope.fixture37",cfg.required_synthetic_tests===37&&C.restoration.value.required_synthetic_cases===37&&C.contract.value.required_synthetic_cases===37);
check("scope.59_import_lists",Object.keys(C.restoration.value.imports).length===59);
check("scope.2_subjects",C.restoration.value.subjects.length===2);
check("scope.6_prints",C.restoration.value.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===6);
for(const field of ["toolchain","limits","evidence","actions","official_success_authentication_basis","selected_official_modules","import_layout_verification","historical_authentication_basis","baseline_provenance","recent_originals_api","forward_official_originals_api","original_intake_parser","preinvocation_control_history","source_checkpoint","source_checkpoint_role"])check("unchanged_control."+field,eq(cfg[field],baseCfg[field]));
check("limits.subject_1200_seconds",cfg.limits.per_subject_wall_seconds===1200);
check("limits.subject_6GiB",cfg.limits.per_subject_address_space_bytes===6442450944);
for(const [field,ref] of [["controller",C.controller],["restoration",C.restoration],["tests",E.committed.find(x=>x.path.endsWith("/gate/tests.py"))]])check("current_pin."+field,pinEq(cfg[field],ref.pin)&&pinEq(stageCfg[field],ref.pin));
check("current_core_review",pinEq(cfg.controller_review,F.core_peer.pin)&&pinEq(cfg.restoration_review,F.core_peer.pin));
check("current_source_review",pinEq(cfg.source_packet.closed_source_review,C.source_peer.pin));
check("current_fixture_review",pinEq(cfg.source_packet.fixture_independent_review,F.fixture_peer.pin));
check("current_fixture_handoff",pinEq(cfg.source_packet.fixture_independent_handoff,F.fixture_peer_handoff.pin));
check("current_fixture_author",pinEq(cfg.fixture_author,F.fixture_author.pin));
check("current_source_stage_handoff",pinEq(cfg.source_packet.corrected_source_stage_handoff,F.stage_handoff.pin));
check("current_source_stage_commit",cfg.source_stage_commit==="9aa7f06f36217b928bf2bf7fc4cf5ba45a448f44");
check("current_source_stage_tree",cfg.source_stage_tree==="1b75460f05b194457be85a8c3383c7ddd42f43c6");
check("current_preparation_status",cfg.preparation_status==="EXACT_CORRECTED_SOURCE_CONTROL_FIXTURE_BINDINGS_COMPLETE");
for(let i=0;i<2;i++){
 const s=C.restoration.value.subjects[i],p=cfg.source_packet.current_sources[i];
 check("subject."+i+".source_module_prints",s.module===p.module&&pinEq(s.source,p.source)&&eq(s.axiom_commands,p.axiom_commands));
 check("subject."+i+".not_invoked",s.status==="NOT_INVOKED");
}
check("historical_author_validation_retained",eq(cfg.author_validation,stageCfg.author_validation));
check("historical_author_validation_not_executable_gate",!/\bauthor_validation\b|\bpreparation_status\b/.test(C.controller.text));
check("prior_failure_history_retained",eq(cfg.prior_head13_metadata_bindings,stageCfg.prior_head13_metadata_bindings)&&eq(cfg.subject_history,stageCfg.subject_history));
check("fixture_review_only_history_delta",pinEq(cfg.corrected_attempt_history.final_fixture_peer,F.fixture_peer.pin));

const idx=F.stage_index.value,p=F.stage_projection.value,ac=E.git.stage_commit.value,bc=E.git.base_commit.value;
check("actual_stage.commit",ac.sha===cfg.source_stage_commit);
check("actual_stage.root",ac.tree.sha===cfg.source_stage_tree);
check("actual_stage.sole_parent",ac.parents.length===1&&ac.parents[0].sha==="ca275f98f3a2e688628a49b8e35f8afe81ca5726");
check("actual_base.commit",bc.sha===ac.parents[0].sha);
check("actual_base.root",bc.tree.sha===idx.parent_tree&&bc.tree.sha===p.parent_tree);
check("projection.parent",p.parent_commit===ac.parents[0].sha&&idx.parent_commit===p.parent_commit);
check("projection.root",p.expected_root_tree===ac.tree.sha);
check("projection.index",pinEq(p.stage_index,F.stage_index.pin));
check("projection.base_tree",p.base_owned_tree===idx.base_owned_tree&&p.base_owned_tree===E.git.base_owned.value.sha);
check("projection.new_tree",p.new_owned_tree===E.git.stage_owned.value.sha);
const join=(a,b)=>a?a+"/"+b:b;
function cat(parts){const out=new Uint8Array(parts.reduce((n,x)=>n+x.length,0));let at=0;for(const a of parts){out.set(a,at);at+=a.length;}return out;}
function treeIdentity(entries){
 const body=cat(entries.map(e=>cat([H.utf8((e.type==="tree"?"40000":e.mode)+" "+e.path+"\0"),new Uint8Array(e.sha.match(/../g).map(x=>parseInt(x,16)))])));
 return {sha:H.sha1Bytes(cat([H.utf8("tree "+body.length+"\0"),body])),bytes:body.length};
}
function entry(e){return {path:e.path,mode:e.mode,type:e.type,sha:e.sha??e.git_blob};}
const allTrees=[...p.owned_records,...p.ancestor_records];
for(let i=0;i<allTrees.length;i++){
 const t=allTrees[i],id=treeIdentity(t.tree);
 check("tree_hash."+i+"."+t.path,id.sha===t.sha&&id.bytes===t.bytes);
 check("tree_entry_kinds."+i,t.tree.every(e=>(e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&e.mode==="100644")));
 const sorted=[...t.tree].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 check("tree_git_order."+i,eq(t.tree.map(entry),sorted.map(entry)));
}
const byPath=new Map(p.owned_records.map(t=>[t.path,t]));
check("owned_tree_unique_paths",byPath.size===p.owned_records.length&&byPath.size===113);
check("owned_tree_root",byPath.get("").sha===p.new_owned_tree);
const projectedEntries=new Map();
for(const t of p.owned_records)for(const e of t.tree){
 const full=join(t.path,e.path);
 check("owned_tree_unique_entry."+full,!projectedEntries.has(full));
 projectedEntries.set(full,{path:full,mode:e.mode,type:e.type,sha:e.sha});
 if(e.type==="tree")check("owned_tree_child."+full,byPath.get(full)?.sha===e.sha);
}
const actual=E.git.stage_owned.value;
check("actual_owned.untruncated",actual.truncated===false);
check("actual_owned.entry_count",actual.tree.length===633&&projectedEntries.size===633);
for(const e of actual.tree)check("actual_owned.entry."+e.path,eq(entry(e),projectedEntries.get(e.path)));
const leaves=actual.tree.filter(e=>e.type==="blob"),base=E.git.base_owned.value;
const lm=new Map(leaves.map(e=>[e.path,e])),bm=new Map(base.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
check("actual_base.untruncated",base.truncated===false);
check("actual_leaves.521",lm.size===521);
check("base_leaves.351",bm.size===351&&idx.base_owned_leaves===351);
const diff={added:[],modified:[],preserved:[],deleted:[]};
for(const [path,e]of lm){const old=bm.get(path);diff[old?(eq(entry(old),entry(e))?"preserved":"modified"):"added"].push(path);}
for(const path of bm.keys())if(!lm.has(path))diff.deleted.push(path);
for(const [kind,n]of Object.entries({added:170,modified:6,preserved:345,deleted:0}))check("owned_diff."+kind,diff[kind].length===n,n);
const changed=new Map(p.changes.map(x=>[x.path,x]));
check("changes.unique",changed.size===p.changes.length&&changed.size===176);
check("changes.exact_paths",eq([...changed.keys()].sort(),[...diff.added,...diff.modified].sort()));
for(const [path,x]of changed)check("changes.actual_leaf."+path,lm.get(path)?.sha===x.git_blob&&lm.get(path)?.mode===x.mode&&lm.get(path)?.type===x.type&&lm.get(path)?.size===x.bytes);
check("index.change_count",idx.changes.length===175&&idx.current_bindings.length===176);
check("index.changes_without_self",eq(idx.changes.map(x=>x.path).sort(),[...changed.keys()].filter(x=>x!=="corrected_attempt/STAGE_INDEX.json").sort()));
for(const x of idx.changes){
 const old=bm.get(x.path);
 check("index.previous."+x.path,(x.previous===null&&!old)||(x.previous!==null&&old?.sha===(typeof x.previous==="string"?x.previous:x.previous.git_blob??x.previous.sha)));
}
for(const x of idx.current_bindings)check("index.binding."+x.path,lm.get(x.path)?.sha===x.git_blob&&lm.get(x.path)?.size===x.bytes);
check("index.self",lm.get("corrected_attempt/STAGE_INDEX.json")?.sha===F.stage_index.pin.git_blob&&lm.get("corrected_attempt/STAGE_INDEX.json")?.size===F.stage_index.pin.bytes);
check("metadata.count",idx.operative_metadata.length===25&&Object.keys(cfg.staged_metadata_bindings).length===25);
for(const x of idx.operative_metadata){
 const name=x.path.slice("gate/".length);
 check("metadata.index_tree."+name,lm.get(x.path)?.sha===x.git_blob&&lm.get(x.path)?.size===x.bytes);
 check("metadata.cfg_pin."+name,pinEq(cfg.staged_metadata_bindings[name],x));
}
const am=new Map(p.ancestor_records.map(x=>[x.path,x]));
const baseMap={"":E.git.base_root.value,"research":E.git.base_research.value,"research/checkpoints":E.git.base_checkpoints.value,".github":E.git.base_github.value,".github/workflows":E.git.base_workflows.value};
const ownedName=idx.owned_prefix.split("/").pop(),workflowName=idx.workflow.path.split("/").pop();
const allowed={"":["research",".github"],research:["checkpoints"],"research/checkpoints":[ownedName],".github":["workflows"],".github/workflows":[workflowName]};
for(const [path,b]of Object.entries(baseMap)){
 const t=am.get(path);
 check("ancestor.present."+path,!!t&&b.truncated===false);
 const old=new Map(b.tree.map(x=>[x.path,x])),now=new Map(t.tree.map(x=>[x.path,x]));
 check("ancestor.keys."+path,eq([...old.keys()].sort(),[...now.keys()].sort()));
 const changedNames=[];
 for(const [name,x]of now){if(!eq(entry(old.get(name)),entry(x)))changedNames.push(name);else check("ancestor.unchanged_sibling."+path+"/"+name,true);}
 check("ancestor.exact_changes."+path,eq(changedNames.sort(),[...allowed[path]].sort()));
}
check("ancestor.root_research",am.get("").tree.find(x=>x.path==="research").sha===am.get("research").sha);
check("ancestor.root_github",am.get("").tree.find(x=>x.path===".github").sha===am.get(".github").sha);
check("ancestor.research_checkpoints",am.get("research").tree.find(x=>x.path==="checkpoints").sha===am.get("research/checkpoints").sha);
check("ancestor.owned_link",am.get("research/checkpoints").tree.find(x=>x.path===ownedName).sha===p.new_owned_tree);
check("ancestor.github_workflows",am.get(".github").tree.find(x=>x.path==="workflows").sha===am.get(".github/workflows").sha);
check("ancestor.workflow_link",am.get(".github/workflows").tree.find(x=>x.path===workflowName).sha===F.stage_workflow.pin.git_blob);

const expectedPaths=new Set([idx.owned_prefix+"/gate/INPUTS.json",idx.workflow.path,...E.committed_requests.map(x=>idx.owned_prefix+"/"+x.path)]);
check("committed_reads.exact34",E.committed.length===34&&expectedPaths.size===34);
for(const x of E.committed){
 const rel=x.path.startsWith(idx.owned_prefix+"/")?x.path.slice(idx.owned_prefix.length+1):null;
 check("committed_read."+x.path,x.ref===cfg.source_stage_commit&&x.remote_full_readback===true&&expectedPaths.has(x.path)&&pinEq(H.pin(x.text),x.pin)&&(rel?lm.get(rel)?.sha===x.pin.git_blob:x.pin.git_blob===F.stage_workflow.pin.git_blob));
}
const wf=F.final_workflow.text;
check("workflow.fixed_branch",wf.includes("      - "+cfg.branch+"\n"));
check("workflow.fetch_depth3",wf.includes("          fetch-depth: 3\n"));
check("workflow.sparse_owned_prefix",wf.includes("            /"+idx.owned_prefix+"/\n"));
check("workflow.current_input_digest",wf.includes("P196_INPUTS_SHA256: "+F.final_inputs.pin.sha256));
check("workflow.fixture_before_controller",wf.indexOf("run 37 synthetic controller cases")<wf.indexOf("Restore57 exact original imports"));
check("workflow.mandatory37",wf.includes('if cfg["required_synthetic_tests"] != 37:'));
check("workflow.pre_payload_identity_gates",["controller.py","tests.py","RESTORATION.json","OFFICIAL_AUTHENTICATION_BASIS.json"].every(x=>wf.includes('("'+x+'"'))&&wf.includes('for filename, pin in cfg["staged_metadata_bindings"].items():'));
check("workflow.immutable_checkout_and_upload",wf.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
const start=C.controller.text.indexOf("def validate_activation("),end=C.controller.text.indexOf("\ndef ",start+1),body=C.controller.text.slice(start,end);
check("activation.complete_block_present",start>=0&&end>start);
const marks=['require(len(rows) == 2, "activation sole parent")','parent_rows[1] == cfg["source_stage_commit"]','== cfg["source_stage_tree"]','previous.count(b\'"ready": false\') == 1','previous.replace(b\'"ready": false\', b\'"ready": true\', 1) == config_raw','previous_workflow.replace(old_digest, new_digest, 1) == current_workflow','sorted(["M\\t" + config_path, "M\\t" + WORKFLOW])','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'];
for(let i=0;i<marks.length;i++)check("activation.boundary."+i,body.includes(marks[i]));
check("no_review_invocation",Object.values(E.operation_counts).every(n=>n===0));
return {schema:"p196-head13-corrected2-independent-stage-template-comparison-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,scope,synthetic_cases:37,stage_commit:ac.sha,stage_tree:ac.tree.sha,owned_tree:p.new_owned_tree,owned_diff:Object.fromEntries(Object.entries(diff).map(([k,v])=>[k,v.length])),whole_committed_text_reads:E.committed.length,current_inputs:F.final_inputs.pin,current_workflow:F.final_workflow.pin,ready_inputs:F.ready_inputs.pin,ready_workflow:F.ready_workflow.pin,operation_counts:E.operation_counts,rows};
}
