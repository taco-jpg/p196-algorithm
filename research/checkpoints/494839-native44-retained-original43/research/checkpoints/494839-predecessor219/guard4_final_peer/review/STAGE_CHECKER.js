function reviewGuard4Stage(E,H){
"use strict";
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),pinEq=(a,b)=>eq(pin(a),pin(b));
const F=E.files,idx=F.index.value,p=F.projection.value,h=F.handoff.value,cfg=F.inputs.value,M=E.restoration.value;
for(const [k,f]of Object.entries(F))check("file_identity."+k,pinEq(H.pin(f.text),f.pin)&&f.remote_full_readback===true,f.pin);
const inv=F.inputs_inverse.value,base=F.baseline_inputs.value;
check("inputs.inverse_endpoints",pinEq(inv.baseline,F.baseline_inputs.pin)&&pinEq(inv.current,F.inputs.pin));
check("inputs.exact9_fields",eq(inv.operations.map(x=>x.path),[["tests"],["restoration_review"],["restoration_comparison"],["controller_review"],["controller_comparison"],["source_packet"],["fixture_author"],["fixture_inverse"],["fixture_correction_inverse"]]));
const forward=JSON.parse(JSON.stringify(base)),reverse=JSON.parse(JSON.stringify(cfg));
for(const op of inv.operations){
 const key=op.path[0];
 check("inputs.before."+key,op.path.length===1&&Object.hasOwn(forward,key)&&eq(forward[key],op.before));
 check("inputs.after."+key,Object.hasOwn(reverse,key)&&eq(reverse[key],op.after));
 forward[key]=op.after;reverse[key]=op.before;
}
check("inputs.whole_forward",JSON.stringify(forward,null,2)+"\n"===F.inputs.text);
check("inputs.whole_reverse",JSON.stringify(reverse,null,2)+"\n"===F.baseline_inputs.text);
const changed=[...new Set([...Object.keys(base),...Object.keys(cfg)])].filter(k=>!eq(base[k],cfg[k])).sort();
check("inputs.only9_changed",eq(changed,inv.operations.map(x=>x.path[0]).sort()));
const w=F.workflow_inverse.value,op=w.operations[0];
check("workflow.inverse_endpoints",pinEq(w.baseline,F.baseline_workflow.pin)&&pinEq(w.current,F.workflow.pin));
check("workflow.sole_digest",w.operations.length===1&&op.before===F.baseline_inputs.pin.sha256&&op.after===F.inputs.pin.sha256&&F.baseline_workflow.text.split(op.before).length===2);
check("workflow.whole_forward",F.baseline_workflow.text.replace(op.before,op.after)===F.workflow.text);
check("workflow.whole_reverse",F.workflow.text.replace(op.after,op.before)===F.baseline_workflow.text);
const scope={subjects:4,original_dependencies:25,accepted191_dependencies:25,other_original_dependencies:0,total_modules:29,new_source_axiom_commands:18,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
for(const [key,value]of Object.entries({config:cfg.scope,restoration:M.scope,index:idx.scope,projection:p.scope,handoff:h.scope}))check("scope."+key,eq(value,scope));
check("scope.35fixtures",cfg.required_synthetic_tests===35&&idx.required_cases===35&&p.required_cases===35&&h.required_cases===35);
check("scope.4subjects_29modules_25foundations",M.subjects.length===4&&Object.keys(M.imports).length===29&&M.foundation_bundle.selected.length===25&&M.original_objects.length===0);
check("scope.prints4_8_0_6",eq(M.subjects.map(x=>x.axiom_commands.length),[4,8,0,6]));
for(const [key,f]of Object.entries({controller:E.controller,restoration:E.restoration,tests:E.fixture}))check("operative."+key,pinEq(cfg[key],f.pin));
check("closed926.core_binding",pinEq(cfg.controller_review,E.core_review.pin)&&pinEq(cfg.restoration_review,E.core_review.pin)&&pinEq(h.independent_core_peer,E.core_review.pin));
check("closed740.fixture_source",E.fixture_review.value.status==="CLOSED_SOURCE_API_AND_WHOLE_INVERSE_NATIVE_PENDING"&&E.fixture_review.value.checks===740&&pinEq(E.fixture_review.value.source,E.fixture.pin));
check("stage.inert_pending_fields",cfg.ready===false&&cfg.source_stage_commit===null&&cfg.source_stage_tree===null&&idx.ready===false&&h.fixture_independent_peer===null);
for(const k of ["toolchain","limits","scope","evidence","actions","official_success_authentication_basis","selected_official_modules","source_checkpoint","source_checkpoint_role","qualification","historical_authentication_basis","baseline_provenance","author_validation"])check("preserved_control."+k,eq(cfg[k],base[k]));
check("scope.subject_limits",cfg.limits.per_subject_wall_seconds===1200&&cfg.limits.per_subject_address_space_bytes===6442450944);
const ac=E.git.stage_commit.value,bc=E.git.base_commit.value;
check("actual_commit.stage",ac.sha==="1ebe35f04fee5d0a54536dccfa52aca659760b46"&&ac.sha===h.commit);
check("actual_commit.tree",ac.tree.sha==="b322e33e3e1c7cb8b69bee709707c4b2763e3fb7"&&ac.tree.sha===h.tree&&ac.tree.sha===p.expected_root_tree);
check("actual_commit.sole_CP215",ac.parents.length===1&&ac.parents[0].sha==="409b4da14083d01b2a474efd702864beeb9c1bb2"&&bc.sha===ac.parents[0].sha&&cfg.source_checkpoint===bc.sha);
check("actual_commit.parent_tree",bc.tree.sha===p.parent_tree&&bc.tree.sha===idx.parent_tree&&E.git.base_root.value.sha===bc.tree.sha);
const entry=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha??x.git_blob}),join=(a,b)=>a?a+"/"+b:b;
function cat(parts){const out=new Uint8Array(parts.reduce((n,x)=>n+x.length,0));let off=0;for(const x of parts){out.set(x,off);off+=x.length;}return out;}
function treePin(t){const body=cat(t.tree.map(e=>cat([H.utf8((e.type==="tree"?"40000":e.mode)+" "+e.path+"\0"),new Uint8Array(e.sha.match(/../g).map(x=>parseInt(x,16)))])));return {sha:H.sha1Bytes(cat([H.utf8("tree "+body.length+"\0"),body])),bytes:body.length};}
const all=[...p.owned_records,...p.ancestor_records,...p.base_ancestor_records];
for(let i=0;i<all.length;i++){
 const t=all[i],id=treePin(t);
 check("tree_identity."+i,id.sha===t.sha&&(t.bytes===undefined||t.bytes===id.bytes));
 check("tree_modes."+i,t.tree.every(x=>(x.type==="tree"&&x.mode==="040000")||(x.type==="blob"&&x.mode==="100644")));
 const sorted=[...t.tree].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 check("tree_order."+i,eq(sorted.map(entry),t.tree.map(entry)));
}
check("tree_counts.48",all.length===48&&p.owned_records.length===38&&p.ancestor_records.length===5&&p.base_ancestor_records.length===5);
const ownMap=new Map(p.owned_records.map(x=>[x.path,x])),entries=new Map();
check("tree_owned.root",ownMap.size===38&&ownMap.get("").sha===h.owned_tree&&h.owned_tree===p.new_owned_tree);
for(const t of p.owned_records)for(const x of t.tree){
 const path=join(t.path,x.path);
 check("tree_owned.unique."+path,!entries.has(path));
 entries.set(path,{path,mode:x.mode,type:x.type,sha:x.sha});
 if(x.type==="tree")check("tree_owned.child."+path,ownMap.get(path)?.sha===x.sha);
}
const actual=E.git.owned.value;
check("actual_owned.complete204",actual.sha===p.new_owned_tree&&actual.truncated===false&&actual.tree.length===204&&entries.size===204);
for(const x of actual.tree)check("actual_owned.entry."+x.path,eq(entry(x),entries.get(x.path)));
const leaves=new Map(actual.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
check("owned167new_leaves",leaves.size===167&&p.base_owned_tree===null&&h.counts.owned_additions===167&&h.counts.modifications===0&&h.counts.deletions===0);
check("index.166_files_plus_self",idx.files.length===166&&new Set(idx.files.map(x=>x.path)).size===166&&leaves.get("INDEX.json")?.sha===F.index.pin.git_blob);
for(const x of idx.files)check("index.leaf."+x.path,leaves.get(x.path)?.sha===x.git_blob&&leaves.get(x.path)?.size===x.bytes&&leaves.get(x.path)?.mode===x.mode);
check("projection.exact167_changes",p.changes.length===167&&eq(p.changes.map(x=>x.path).sort(),[...leaves.keys()].sort()));
for(const x of p.changes)check("projection.change."+x.path,leaves.get(x.path)?.sha===x.git_blob&&leaves.get(x.path)?.size===x.bytes);
const current=new Map(p.ancestor_records.map(x=>[x.path,x])),baseBySHA=new Map(p.base_ancestor_records.map(x=>[x.sha,x]));
const root=baseBySHA.get(bc.tree.sha);
check("base.actual_root_entries",root&&E.git.base_root.value.truncated===false&&eq(root.tree.map(entry),E.git.base_root.value.tree.map(entry)));
function child(t,name){return baseBySHA.get(t.tree.find(x=>x.path===name)?.sha);}
const research=child(root,"research"),github=child(root,".github"),checkpoints=child(research,"checkpoints"),workflows=child(github,"workflows");
const oldAncestors={"":root,research,"research/checkpoints":checkpoints,".github":github,".github/workflows":workflows};
const ownedName=p.owned_prefix.split("/").pop(),workflowName=p.workflow.path.split("/").pop();
check("base.owned_prefix_absent",!checkpoints.tree.some(x=>x.path===ownedName));
check("base.workflow_absent",!workflows.tree.some(x=>x.path===workflowName));
const allowed={"":["research",".github"],research:["checkpoints"],"research/checkpoints":[ownedName],".github":["workflows"],".github/workflows":[workflowName]};
for(const [path,old]of Object.entries(oldAncestors)){
 const now=current.get(path),om=new Map(old.tree.map(x=>[x.path,x])),nm=new Map(now.tree.map(x=>[x.path,x]));
 const different=[];
 for(const [name,x]of nm){if(!om.has(name)||!eq(entry(om.get(name)),entry(x)))different.push(name);else check("ancestor.unchanged_sibling."+path+"/"+name,true);}
 check("ancestor.no_deleted_sibling."+path,[...om.keys()].every(x=>nm.has(x)));
 check("ancestor.exact_changes."+path,eq(different.sort(),[...allowed[path]].sort()));
 check("ancestor.addition_count."+path,nm.size-om.size===((path==="research/checkpoints"||path===".github/workflows")?1:0));
}
for(const [parent,name,next]of [["","research","research"],["research","checkpoints","research/checkpoints"],["",".github",".github"],[".github","workflows",".github/workflows"]])check("ancestor.link."+parent+"/"+name,current.get(parent).tree.find(x=>x.path===name)?.sha===current.get(next).sha);
check("ancestor.owned_link",current.get("research/checkpoints").tree.find(x=>x.path===ownedName)?.sha===p.new_owned_tree);
check("ancestor.workflow_link",current.get(".github/workflows").tree.find(x=>x.path===workflowName)?.sha===F.workflow.pin.git_blob);
check("committed.exact10",E.committed.length===10&&new Set(E.committed.map(x=>x.path)).size===10);
for(const x of E.committed){
 const rel=x.path.startsWith(p.owned_prefix+"/")?x.path.slice(p.owned_prefix.length+1):null;
 check("committed.full."+x.path,x.ref===ac.sha&&x.remote_full_readback===true&&pinEq(H.pin(x.text),x.pin)&&(rel?leaves.get(rel)?.sha===x.pin.git_blob:x.pin.git_blob===F.workflow.pin.git_blob));
}
const wf=F.workflow.text;
check("workflow.fetch_depth3",wf.includes("fetch-depth: 3"));
check("workflow.fixed_branch",wf.includes("      - "+cfg.branch+"\n"));
check("workflow.digest",wf.includes("P196_INPUTS_SHA256: "+F.inputs.pin.sha256));
check("workflow.fixtures_before_restoration",wf.indexOf("run 35 synthetic controller cases")<wf.indexOf("Restore25 exact original imports"));
check("workflow.fixed35",wf.includes('cfg["required_synthetic_tests"] != 35'));
check("workflow.subject_identity_before_fixture",wf.indexOf('for subject in manifest["subjects"]:')<wf.indexOf("fixture_rc=$?"));
check("workflow.exact_limits",wf.includes(" 120s python3 ")&&wf.includes(" 185m python3 ")&&wf.includes("timeout-minutes: 200"));
check("review.no_invocations",Object.values(E.operation_counts).every(x=>x===0));
return {schema:"p196-guard4-independent-stage-comparison-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,stage_commit:ac.sha,stage_tree:ac.tree.sha,sole_parent:bc.sha,owned_tree:p.new_owned_tree,scope,required_cases:35,owned_additions:167,workflow_additions:1,unchanged_siblings:true,reconstructed_tree_identities:48,full_committed_reads:E.committed.length,current_inputs:F.inputs.pin,current_workflow:F.workflow.pin,operation_counts:E.operation_counts,rows};
}
