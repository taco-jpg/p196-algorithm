function reviewStd2Boundary(input,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const check=(name,pass,evidence)=>{const r={name,pass:!!pass};if(evidence!==undefined)r.evidence=evidence;checks.push(r);};
 const h=input.handoff.value,idx=input.index.value,delta=input.binding.value,before=JSON.parse(input.old_inputs.text),after=JSON.parse(input.inputs.text);
 for(const [key,descriptor,parent]of [["checkpoint",h.source_checkpoint,null],["stage",h.stage,h.source_checkpoint.commit],["candidate",h.candidate,h.stage.commit]]){
  const c=input.commits[key].value;check(key+" exact commit",c.sha===descriptor.commit);check(key+" exact tree",c.tree.sha===descriptor.tree);if(parent)check(key+" sole parent",c.parents.length===1&&c.parents[0].sha===parent);
 }
 check("source checkpoint prior binding",after.source_checkpoint===h.source_checkpoint.commit&&before.source_checkpoint===h.source_checkpoint.commit);
 const originalPaths=input.author_index.value.files.map(r=>({path:h.owned_prefix+"/"+r.path,...r})).map(r=>({...r,path:h.owned_prefix+"/"+r.path.replace(h.owned_prefix+"/","")}));
 const expectedStage=input.author_index.value.files.map(r=>({path:h.owned_prefix+"/"+r.path,git_blob:r.git_blob,bytes:r.bytes,mode:"100644"}));
 expectedStage.push({path:h.owned_prefix+"/AUTHOR_PACKET_INDEX.json",git_blob:input.author_index.pin.git_blob,bytes:input.author_index.pin.bytes,mode:"100644"},{path:h.owned_prefix+"/AUTHOR_HANDOFF.json",git_blob:input.author_handoff.pin.git_blob,bytes:input.author_handoff.pin.bytes,mode:"100644"});
 const expectedCandidate=[
 {path:h.owned_prefix+"/gate/INPUTS.json",...input.inputs.pin,mode:"100644"},
 {path:h.workflow_path,...input.workflow.pin,mode:"100644"},
 {path:h.owned_prefix+"/independent-review/EXECUTABLE_REVIEW.json",...input.source_peer.pin,mode:"100644"},
 {path:h.owned_prefix+"/independent-review/EXECUTABLE_COMPARISON.json",...input.source_comparison.pin,mode:"100644"},
 {path:h.owned_prefix+"/review-preparation/FINAL_BINDING.json",...input.binding.pin,mode:"100644"}
 ];
 const expectedAll=[...expectedStage,...expectedCandidate],indexMap=new Map(idx.files.map(r=>[r.path,r]));
 check("27 unique indexed paths",idx.files.length===27&&indexMap.size===27);
 check("index exact candidate and tree",idx.candidate===h.candidate.commit&&idx.tree===h.candidate.tree);
 for(const e of expectedAll){const r=indexMap.get(e.path);check("index exact expected leaf "+e.path,!!r&&r.git_blob===e.git_blob&&r.bytes===e.bytes&&r.mode===e.mode);}
 for(const [name,expected,count]of [["stage",expectedStage,22],["candidate",expectedCandidate,5]]){
  const raw=input.tree_comparison.comparisons.find(r=>r.name===name),cmp=input.compare[name];
  check(name+" raw exact number",raw.changes.length===count);check(name+" only additions",raw.changes.every(r=>r.status==="added"));
  check(name+" root pair",raw.before===(name==="stage"?h.source_checkpoint.tree:h.stage.tree)&&raw.after===(name==="stage"?h.stage.tree:h.candidate.tree));
  check(name+" compare exact one child",cmp.status==="ahead"&&cmp.ahead_by===1&&cmp.behind_by===0&&cmp.total_commits===1&&!cmp.too_large);
  check(name+" compare exact complete paths",eq(cmp.files.map(r=>r.filename).sort(),expected.map(r=>r.path).sort())&&cmp.files.every(r=>r.status==="added"&&r.deletions===0));
  for(const row of raw.changes){const e=expected.find(r=>r.path===row.path);check(name+" complete raw leaf "+row.path,!!e&&row.type==="blob"&&row.mode===e.mode&&row.git_blob===e.git_blob&&row.bytes===e.bytes);}
 }
 check("four exact binding operation fields",eq(delta.inputs.operations.map(r=>r.field),["source_stage_commit","source_stage_tree","controller_review","controller_comparison"]));
 const forward=JSON.parse(input.old_inputs.text),backward=JSON.parse(input.inputs.text);
 for(const r of delta.inputs.operations){check("config before "+r.field,eq(forward[r.field],r.before));check("config after "+r.field,eq(backward[r.field],r.after));forward[r.field]=r.after;backward[r.field]=r.before;}
 check("whole config forward exact bytes",JSON.stringify(forward,null,2)+"\n"===input.inputs.text);
 check("whole config inverse exact bytes",JSON.stringify(backward,null,2)+"\n"===input.old_inputs.text);
 check("config pins bound",eq(delta.inputs.before,input.old_inputs.pin)&&eq(delta.inputs.after,input.inputs.pin)&&eq(delta.inputs.whole_inverse,input.old_inputs.pin));
 check("workflow old digest occurs once",input.old_workflow.text.split(input.old_inputs.pin.sha256).length===2);
 check("workflow new digest occurs once",input.workflow.text.split(input.inputs.pin.sha256).length===2);
 check("whole workflow forward exact",input.old_workflow.text.replace(input.old_inputs.pin.sha256,input.inputs.pin.sha256)===input.workflow.text);
 check("whole workflow inverse exact",input.workflow.text.replace(input.inputs.pin.sha256,input.old_inputs.pin.sha256)===input.old_workflow.text);
 check("workflow pins bound",eq(delta.workflow.before,input.old_workflow.pin)&&eq(delta.workflow.after,input.workflow.pin));
 check("candidate remains inert",after.ready===false&&h.ready===false);
 check("stage identities concrete exact",after.source_stage_commit===h.stage.commit&&after.source_stage_tree===h.stage.tree);
 check("closed source peer pinned exactly",eq(after.controller_review,input.source_peer.pin)&&eq(after.controller_comparison,input.source_comparison.pin));
 check("two subjects original scope retained",eq(after.scope,before.scope)&&eq(after.scope,h.scope)&&after.scope.subjects===2&&after.scope.original_research_dependencies===0&&after.scope.new_source_axiom_commands===7);
 check("twenty fixtures retained",after.required_synthetic_tests===20&&h.required_synthetic_tests===20);
 for(const field of ["controller","tests","restoration","toolchain","source_reviews","limits","actions","evidence","qualification","baseline_provenance"])check("full unchanged config field "+field,eq(after[field],before[field]));
 check("ten complete committed reads",input.reads.length===10);
 for(const r of input.reads)check("committed full text "+r.path,r.commit===h.candidate.commit&&r.complete_text_readback===true&&eq(r.expected,r.actual)&&indexMap.get(r.path)?.git_blob===r.actual.git_blob,r);
 const readyText=input.inputs.text.replace('"ready": false','"ready": true'),readyPin=H.pin(readyText),readyWorkflow=input.workflow.text.replace(input.inputs.pin.sha256,readyPin.sha256),readyWorkflowPin=H.pin(readyWorkflow);
 check("one ready literal",input.inputs.text.split('"ready": false').length===2);
 check("ready projection exact INPUTS",eq(readyPin,h.activation_projection.inputs));
 check("ready projection exact workflow",eq(readyWorkflowPin,h.activation_projection.workflow));
 check("projection sole parent exact",h.activation_projection.sole_parent===h.candidate.commit);
 check("projection exact two paths",eq(h.activation_projection.exact_modified_paths,[h.owned_prefix+"/gate/INPUTS.json",h.workflow_path]));
 check("projection only calculated",h.activation_projection.status==="CALCULATED_ONLY_NOT_CREATED_OR_ACTIVATED"&&h.activation_projection.source_or_controller_changes===0);
 const treeRecords=Object.entries(input.raw_trees).map(([sha,r])=>({sha,url:r.url,response_pin:H.pin(r.text),entries:r.value.tree,truncated:r.value.truncated}));
 for(const r of treeRecords)check("complete immutable raw tree "+r.sha,r.truncated!==true&&Array.isArray(r.entries));
 return {schema:"p196-clock-zero-std-independent-immutable-boundary-comparison-v1",status:checks.every(r=>r.pass)?"PASS_IMMUTABLE_SOURCE_BOUNDARY":"FAIL",checks,check_count:checks.length,failures:checks.filter(r=>!r.pass),source_peer:input.source_peer.pin,source_comparison:input.source_comparison.pin,author_handoff:input.handoff.pin,author_index:input.index.pin,commits:Object.fromEntries(Object.entries(input.commits).map(([k,v])=>[k,{url:v.url,response_pin:H.pin(v.text),value:v.value}])),complete_raw_tree_records:treeRecords,complete_changed_tree_comparison:input.tree_comparison,api_compare:input.compare,all27_indexed_pins:idx.files,committed_text_reads:input.reads,full_binding:delta,complete_inert_inputs:after,complete_inert_workflow:input.workflow.text,ready_projection:{status:"CALCULATED_ONLY_NOT_PUBLISHED_OR_ACTIVATED_BY_REVIEWER",inputs:readyPin,workflow:readyWorkflowPin,sole_parent:h.candidate.commit,changed_paths:h.activation_projection.exact_modified_paths},execution:{controller:0,fixtures:0,Lean:0,original_research_payloads:0,original_actions_log_or_artifact_acquisitions:0,ref_mutations:0,activation:0},qualification:"Read-only immutable source/configuration/tree review. Runtime must perform fresh instructions/ref/concurrency checks before any separately authorized activation; this report does not claim current ref absence or future native outcomes."};
}