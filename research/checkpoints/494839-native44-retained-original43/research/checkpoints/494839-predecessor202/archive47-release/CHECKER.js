function rootArchiveBoundary(C,H){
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
 ck("stage 93 exact leaves",stage.length===93&&eq(sorted(stage),sorted(s.actual_owned_and_workflow_leaves)));
 ck("candidate 175 exact leaves",candidate.length===175&&eq(sorted(candidate),sorted(b.actual_owned_and_workflow_leaves)));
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
 ck("candidate exact 82add3modify",delta.filter(x=>x.kind==="ADD").length===82&&delta.filter(x=>x.kind==="MODIFY").length===3&&delta.length===85);
 for(const d of b.delta){const a=delta.find(x=>x.path===d.path);ck("declared candidate change "+d.path,a&&a.kind===d.kind&&a.git_blob===d.pin.git_blob&&a.bytes===d.pin.bytes);}
 ck("90 preserved stage leaves",stage.filter(x=>candidate.some(y=>y.path===x.path&&y.git_blob===x.git_blob)).length===90);
 for(const [phase,defs,leaves]of [["stage",s.complete_committed_text_readbacks,stage],["candidate",b.complete_committed_text_readbacks,candidate],["operative",b.operative_inputs,candidate]])for(const f of defs){
  const a=leaves.find(x=>x.path===f.path),t=texts[f.pin.git_blob];
  ck(phase+" committed binding "+f.path,a&&a.git_blob===f.pin.git_blob&&a.bytes===f.pin.bytes&&typeof t==="string"&&pinEq(H.pin(t),f.pin));
 }

 const inv=C.inverse,I=JSON.parse(texts[h.inputs.git_blob]),oldText=texts[inv.source_inputs.git_blob],
       oldW=texts[inv.source_workflow.git_blob],W=texts[h.workflow.git_blob];
 ck("full reviewed base input",pinEq(H.pin(oldText),inv.source_inputs)&&pinEq(inv.source_inputs,C.peer.inputs));
 ck("full reviewed base workflow",pinEq(H.pin(oldW),inv.source_workflow)&&pinEq(inv.source_workflow,C.peer.workflow));
 let forward=JSON.parse(oldText);
 for(const op of inv.operations){ck("fourfield before "+op.field,eq(forward[op.field],op.before));forward[op.field]=op.after;}
 ck("fourfield whole forward",inv.operations.length===4&&JSON.stringify(forward,null,2)+"\n"===texts[h.inputs.git_blob]);
 let reverse=JSON.parse(texts[h.inputs.git_blob]);
 for(const op of [...inv.operations].reverse()){ck("fourfield after "+op.field,eq(reverse[op.field],op.after));reverse[op.field]=op.before;}
 ck("fourfield whole inverse",JSON.stringify(reverse,null,2)+"\n"===oldText);
 ck("only workflow binding digest",oldW.split(inv.workflow_digest.before).length===2&&oldW.replace(inv.workflow_digest.before,inv.workflow_digest.after)===W&&W.replace(inv.workflow_digest.after,inv.workflow_digest.before)===oldW);
 ck("only ready literal",texts[h.inputs.git_blob].split('"ready": false').length===2&&texts[h.inputs.git_blob].replace('"ready": false','"ready": true')===C.ready_inputs);
 ck("only ready workflow digest",W.split(h.inputs.sha256).length===2&&W.replace(h.inputs.sha256,h.ready_inputs.sha256)===C.ready_workflow);
 ck("exact ready pins",pinEq(H.pin(C.ready_inputs),h.ready_inputs)&&pinEq(H.pin(C.ready_workflow),h.ready_workflow));
 ck("exact inert stage",I.ready===false&&I.source_stage_commit===s.stage_commit.sha&&I.source_stage_tree===s.stage_commit.tree.sha&&I.source_checkpoint===s.base_commit.sha);
 ck("combined599 peer closed",C.peer.status==="CLOSED_SOURCE_FIXTURE_WORKFLOW_CONTROL_EXECUTION_PENDING"&&C.peer.root_static_checks===599&&C.peer.root_failures===0&&C.peer.remaining_half_counts.unresolved_blockers===0);
 ck("exact same reader",pinEq(I.reader,h.reader)&&pinEq(I.reader,C.peer.reader));
 ck("exact corrected fixture",pinEq(I.tests,h.fixture)&&pinEq(I.tests,C.peer.fixture));
 ck("exact source and fixture peers",pinEq(I.source_peer,h.source_peer)&&pinEq(I.fixture_peer,h.combined_fixture_workflow_peer));
 ck("exact contract",pinEq(I.contract,h.contract)&&pinEq(I.contract,C.peer.contract));
 ck("all16 operative files",b.operative_inputs.length===16);
 for(const [name,p]of Object.entries(I.bindings)){
  const f=candidate.find(x=>x.path===own+"/gate/"+name);
  ck("retained exact history "+name,f&&f.git_blob===p.git_blob&&f.bytes===p.bytes&&pinEq(H.pin(texts[p.git_blob]),p));
 }
 ck("exact9 metadata bindings",Object.keys(I.bindings).length===9);
 ck("exact17 members",I.expected_members.length===17);
 ck("frozen limits",eq(I.limits,h.limits));
 ck("single existing archive transfer only",I.required_synthetic_tests===12&&I.current_archive_transfer_ordinal===2&&I.maximum_current_archive_requests===1&&I.original_job_log_requests===0&&I.Lean_invocations===0&&I.source_invocations===0&&I.target.artifact_id===17965264935&&I.target.archive_bytes===16774812&&I.target.archive_sha256==="900f3c5f46a31f12aed86a31020a7d66081d0cf7a8e36f87c48b867ef6faa8ea");
 ck("first request UNKNOWN and no automatic retries",I.authorization.first_original_log_outcome==="UNKNOWN_NO_BYTES_RETURNED"&&I.authorization.automatic_retries===0&&I.authorization.raw_object_decodes===0&&I.authorization.original_log_semantic_parsing===0&&I.authorization.Git_ref_changes===0&&I.authorization.Git_commit_or_tree_changes===0);
 ck("raw reported identity unpromoted",I.raw_log.git_blob==="9b64d5f534a08b395d252a81e233bb13c361a7dc"&&I.raw_log.bytes===16702240&&h.qualification.canonical_acceptance===false&&h.qualification.ledger_adoption===false);
 ck("scope projection unchanged",eq(h.scope,C.projection.scope));
 for(const token of [h.branch,"contents: write","actions: read","cancel-in-progress: false","fetch-depth: 3","persist-credentials: false","if: always()","retention-days: 90","compression-level: 0","overwrite: false",'os.environ["GITHUB_RUN_ATTEMPT"] != "1"','cfg["required_synthetic_tests"] != 12',"ast.parse","120s python3","20m python3","resource.RLIMIT_AS",'2147483648','reader_pipeline=("${PIPESTATUS[@]}")','"stdout_tee_returncode"','GH_TOKEN: ${{ github.token }}'])ck("workflow retained "+token,C.ready_workflow.includes(token));
 const treeHash=entries=>{const cmp=(a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;};const bytes=[];for(const e of entries.slice().sort(cmp)){bytes.push(...H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}return H.sha1Bytes(H.utf8("tree "+bytes.length+"\0").concat(bytes));};
 for(const [sha,t]of Object.entries(T))ck("actual tree binary identity "+sha,treeHash(t.tree)===sha);
 const replacements={[own+"/gate/INPUTS.json"]:h.ready_inputs.git_blob,[workflow]:h.ready_workflow.git_blob};
 function overlay(sha,prefix){const entries=T[sha].tree.map(e=>{const p=prefix?prefix+"/"+e.path:e.path;if(replacements[p])return{...e,sha:replacements[p]};if(e.type==="tree"&&Object.keys(replacements).some(x=>x.startsWith(p+"/")))return{...e,sha:overlay(e.sha,p)};return e;});return treeHash(entries);}
 const predicted=overlay(b.candidate_commit.tree.sha,"");
 ck("independent ready-tree prediction",predicted===h.expected_ready_tree&&predicted===C.projection.expected_ready_tree);
 return {schema:"p196-native47-archive-root-boundary-review-v1",status:records.every(x=>x.pass)?"PASS_EXACT_READY_PROJECTION":"FAILED_BOUNDARY",checks:records.length,failures:records.filter(x=>!x.pass),records,candidate:b.candidate_commit.sha,stage:s.stage_commit.sha,predicted_ready_tree:predicted,scope:h.scope,actions:{ref_actions:0,AST:0,fixture:0,reader:0,archive:0,native:0,original47:0},qualification:"Closed599 combined source/fixture/workflow peer and unchanged406 reader peer reused. Only the exact existing-archive transfer may follow hosted AST and fixed12, with Runtime sole ownership and fresh guards; no proof semantic adoption, original47 request, Lean call or raw-object decode."};
}
