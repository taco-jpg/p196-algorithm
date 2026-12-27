function rootLateBoundary(C,H){
 const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ck=(name,pass,detail=null)=>records.push({name,pass:!!pass,detail});
 const {b,s,h,texts,actualTrees:T,commits}=C,norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 for(const [label,map]of [["base",s.base_trees],["stage",s.actual_trees],["candidate",b.actual_trees]])for(const [path,t]of Object.entries(map)){
   const a=T[t.sha];ck(label+" actual tree "+path,a&&a.sha===t.sha&&!a.truncated&&eq(a.tree.map(norm),t.tree.map(norm)));
 }
 for(const [label,want]of [["base",s.base_commit],["stage",s.stage_commit],["candidate",b.candidate_commit]]){
  const a=commits[want.sha];ck(label+" commit/tree/parents",a&&a.sha===want.sha&&a.tree.sha===want.tree.sha&&eq(a.parents.map(x=>x.sha),want.parents.map(x=>x.sha)));
 }
 ck("stage sole base",s.stage_commit.parents.length===1&&s.stage_commit.parents[0].sha===s.base_commit.sha);
 ck("candidate sole stage",b.candidate_commit.parents.length===1&&b.candidate_commit.parents[0].sha===s.stage_commit.sha);
 const own=h.owned_prefix,workflow=h.workflow_path;
 function walk(sha,prefix){let out=[];for(const e of T[sha].tree){const p=prefix?prefix+"/"+e.path:e.path;if(e.type==="tree")out=out.concat(walk(e.sha,p));else out.push({path:p,mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size});}return out;}
 const leaf=(map,path)=>{const at=path.lastIndexOf("/"),dir=path.slice(0,at),name=path.slice(at+1);const t=T[map[dir].sha];const e=t.tree.find(x=>x.path===name);return e&&{path,mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size};};
 const stage=walk(s.actual_trees[own].sha,own).concat(leaf(s.actual_trees,workflow)),candidate=walk(b.actual_trees[own].sha,own).concat(leaf(b.actual_trees,workflow));
 const sorted=x=>x.slice().sort((a,b)=>a.path.localeCompare(b.path));
 ck("stage 85 exact leaves",stage.length===85&&eq(sorted(stage),sorted(s.actual_owned_and_workflow_leaves)));
 ck("candidate 220 exact leaves",candidate.length===220&&eq(sorted(candidate),sorted(b.actual_owned_and_workflow_leaves)));
 for(const f of s.expected_additions){const a=stage.find(x=>x.path===f.path);ck("stage addition "+f.path,a&&a.git_blob===f.pin.git_blob&&a.bytes===f.pin.bytes&&a.mode==="100644");}
 const allowed={"root":["research",".github"],"research":["checkpoints"],"research/checkpoints":[own.split("/").pop()],".github":["workflows"],".github/workflows":[workflow.split("/").pop()]};
 for(const [path,names]of Object.entries(allowed)){
  const base=T[s.base_trees[path].sha].tree,st=T[s.actual_trees[path].sha].tree,ca=T[b.actual_trees[path].sha].tree;
  const keep=x=>x.filter(e=>!names.includes(e.path)).map(norm);
  ck("base→stage unchanged outside "+path,eq(keep(base),keep(st)));
  ck("stage→candidate unchanged outside "+path,eq(keep(st),keep(ca)));
 }
 ck("base owned prefix absent",!T[s.base_trees["research/checkpoints"].sha].tree.some(e=>e.path===own.split("/").pop()));
 ck("base workflow absent",!T[s.base_trees[".github/workflows"].sha].tree.some(e=>e.path===workflow.split("/").pop()));
 const delta=[];for(const f of candidate){const old=stage.find(x=>x.path===f.path);if(!old||old.git_blob!==f.git_blob)delta.push({path:f.path,git_blob:f.git_blob,bytes:f.bytes,kind:old?"MODIFY":"ADD"});}
 for(const f of stage)if(!candidate.some(x=>x.path===f.path))delta.push({path:f.path,kind:"DELETE"});
 ck("candidate exact 135add2modify",delta.filter(x=>x.kind==="ADD").length===135&&delta.filter(x=>x.kind==="MODIFY").length===2&&delta.length===137);
 for(const d of b.delta){const a=delta.find(x=>x.path===d.path);ck("declared candidate change "+d.path,a&&a.kind===d.kind&&a.git_blob===d.pin.git_blob&&a.bytes===d.pin.bytes);}
 ck("83 preserved stage leaves",stage.filter(x=>candidate.some(y=>y.path===x.path&&y.git_blob===x.git_blob)).length===83);
 for(const [phase,defs,leaves]of [["stage",s.complete_committed_text_readbacks,stage],["candidate",b.complete_committed_text_readbacks,candidate],["operative",b.operative_inputs,candidate]])for(const f of defs){
  const a=leaves.find(x=>x.path===f.path),t=texts[f.pin.git_blob];
  ck(phase+" committed binding "+f.path,a&&a.git_blob===f.pin.git_blob&&a.bytes===f.pin.bytes&&typeof t==="string"&&pinEq(H.pin(t),f.pin));
 }
 const I=JSON.parse(texts[h.inputs.git_blob]),inv=C.inverse,oldText=texts[inv.before.inputs.git_blob],old=JSON.parse(oldText),W=texts[h.workflow.git_blob],oldW=texts[inv.before.workflow.git_blob];
 ck("whole initial input pin",pinEq(H.pin(oldText),inv.before.inputs));
 ck("whole final input pin",pinEq(H.pin(texts[h.inputs.git_blob]),inv.after.inputs));
 let forward=JSON.parse(oldText);for(const op of inv.input_operations){ck("input old field "+op.field,eq(forward[op.field],op.before));forward[op.field]=op.after;}
 ck("10field whole forward",inv.input_operations.length===10&&JSON.stringify(forward,null,2)+"\n"===texts[h.inputs.git_blob]);
 let reverse=JSON.parse(texts[h.inputs.git_blob]);for(const op of [...inv.input_operations].reverse()){ck("input new field "+op.field,eq(reverse[op.field],op.after));reverse[op.field]=op.before;}
 ck("10field whole reverse",JSON.stringify(reverse,null,2)+"\n"===oldText);
 ck("sole workflow digest",oldW.split(inv.workflow_operation.before).length===2&&oldW.replace(inv.workflow_operation.before,inv.workflow_operation.after)===W&&W.replace(inv.workflow_operation.after,inv.workflow_operation.before)===oldW);
 ck("ready one literal",texts[h.inputs.git_blob].split('"ready": false').length===2&&texts[h.inputs.git_blob].replace('"ready": false','"ready": true')===C.ready_inputs);
 ck("ready sole workflow digest",W.split(h.inputs.sha256).length===2&&W.replace(h.inputs.sha256,h.ready_inputs.sha256)===C.ready_workflow);
 ck("ready output pins",pinEq(H.pin(C.ready_inputs),h.ready_inputs)&&pinEq(H.pin(C.ready_workflow),h.ready_workflow));
 ck("stage configuration",I.ready===false&&I.source_stage_commit===s.stage_commit.sha&&I.source_stage_tree===s.stage_commit.tree.sha&&I.source_checkpoint===s.base_commit.sha);
 ck("closed core peer",C.peer.status==="CLOSED_SOURCE_CONTROL_METADATA_DELTA_PEER_EXECUTION_PENDING"&&C.peer.checks===632&&Array.isArray(C.peer.failed)&&C.peer.failed.length===0);
 for(const field of ["controller_review","restoration_review"])ck("exact operative peer "+field,pinEq(I[field],h.core_peer));
 for(const [field,expected]of [["controller",h.controller],["tests",h.fixture],["restoration",h.restoration]])ck("unchanged operative "+field,pinEq(I[field],expected));
 ck("exact same scope",eq(I.scope,h.scope)&&eq(I.scope,C.peer.scope)&&eq(C.projection.scope,h.scope));
 ck("same source/prints",pinEq(I.source_packet.current_source,h.source)&&(texts[h.source.git_blob].match(/^#print axioms /gm)||[]).length===3);
 ck("fixed35 and bounded host",I.required_synthetic_tests===35&&I.limits.fixture_wall_seconds===120&&I.limits.fixture_address_space_bytes===2147483648&&I.limits.per_subject_wall_seconds===1200&&I.limits.per_subject_address_space_bytes<=8589934592);
 ck("no canonical or ledger adoption",I.scope.canonical_acceptance===false&&I.scope.ledger_adoption===false&&I.scope.old_source_compiles===0&&I.scope.old_proof_replays===0);
 ck("Forward qualification retained",I.qualification.includes("QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")&&I.qualification.includes("Raw Forward bytes must be verified before installation"));
 for(const token of [h.branch,"contents: read","cancel-in-progress: false","fetch-depth: 3","persist-credentials: false","if: always()","retention-days: 90","compression-level: 0","overwrite: false",'os.environ["GITHUB_RUN_ATTEMPT"] != "1"','cfg["required_synthetic_tests"] != 35',"ast.parse","120s python3","185m python3","resource.RLIMIT_AS"] )ck("workflow retained "+token,C.ready_workflow.includes(token));
 const treeHash=entries=>{const cmp=(a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;};const bytes=[];for(const e of entries.slice().sort(cmp)){bytes.push(...H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}return H.sha1Bytes(H.utf8("tree "+bytes.length+"\0").concat(bytes));};
 for(const [sha,t]of Object.entries(T))ck("actual tree binary identity "+sha,treeHash(t.tree)===sha);
 const replacements={[own+"/gate/INPUTS.json"]:h.ready_inputs.git_blob,[workflow]:h.ready_workflow.git_blob};
 function overlay(sha,prefix){const entries=T[sha].tree.map(e=>{const p=prefix?prefix+"/"+e.path:e.path;if(replacements[p])return{...e,sha:replacements[p]};if(e.type==="tree"&&Object.keys(replacements).some(x=>x.startsWith(p+"/")))return{...e,sha:overlay(e.sha,p)};return e;});return treeHash(entries);}
 const predicted=overlay(b.candidate_commit.tree.sha,"");
 ck("independent ready-tree prediction",predicted===h.expected_ready_tree&&predicted===C.projection.expected_ready_tree);
 return{schema:"p196-late-prefix-root-immutable-boundary-review-v1",status:records.every(x=>x.pass)?"PASS_EXACT_READY_PROJECTION":"FAILED_BOUNDARY",checks:records.length,failures:records.filter(x=>!x.pass),records,candidate:b.candidate_commit.sha,stage:s.stage_commit.sha,predicted_ready_tree:predicted,scope:h.scope,actions:{ref_actions:0,AST:0,fixture:0,native:0,original_acquisitions:0},qualification:"Closed632 source/control delta peer and closed1062 mathematical source peer reused. This review checks actual immutable bindings and ready projection; only the separate Runtime owner may activate after fresh guards. Hosted AST/fixed35 remain mandatory."};
}