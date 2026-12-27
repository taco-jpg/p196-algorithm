function reviewCore1(ctx) {
 const checks=[]; const canon=x=>Array.isArray(x)?x.map(canon):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x); const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(name,condition,detail)=>{checks.push({name,ok:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw Error(name);};
 const {h,b,s,index,commits,tree,texts}=ctx;
 const get=p=>texts[p.git_blob], pin=p=>ctx.pin(get(p));
 const proj=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha});
 for(const [key,e] of [["candidate",h.candidate],["stage",h.source_stage]]) {
  ck(key+" actual commit",commits[key].sha===e.sha);
  ck(key+" tree",commits[key].tree.sha===e.tree);
  ck(key+" sole parent",eq(commits[key].parents.map(x=>x.sha),[e.sole_parent]));
 }
 ck("source stage base",commits.base.sha===h.base_commit && h.source_stage.sole_parent===h.base_commit);
 for(const [kind,bounds] of [["stage",s.ancestor_boundaries],["candidate",b.ancestor_boundaries]]) {
  ck(kind+" boundary count",bounds.length===5);
  for(const z of bounds) {
   const before=tree(z.before_tree).tree,after=tree(z.after_tree).tree;
   const beforeOther=before.filter(x=>!z.excluded.includes(x.path)).map(proj);
   const afterOther=after.filter(x=>!z.excluded.includes(x.path)).map(proj);
   ck(kind+" unchanged siblings "+z.path,eq(beforeOther,afterOther));
   ck(kind+" recorded siblings "+z.path,eq(beforeOther,z.unchanged_siblings));
  }
 }
 const stage=tree(h.source_stage.owned_tree,true).tree.filter(x=>x.type==="blob");
 const candidate=tree(h.candidate.owned_tree,true).tree.filter(x=>x.type==="blob");
 ck("stage148 leaves",stage.length===148);ck("candidate154 leaves",candidate.length===154);
 const sm=new Map(stage.map(x=>[x.path,x])),cm=new Map(candidate.map(x=>[x.path,x]));
 let preserved=0;const delta=[];
 for(const old of stage){const n=cm.get(old.path);ck("stage leaf retained "+old.path,!!n);
  if(eq(proj(old),proj(n)))preserved++;else delta.push({path:h.owned_prefix+"/"+old.path,status:"M",git_blob:n.sha,bytes:n.size});}
 for(const n of candidate)if(!sm.has(n.path))delta.push({path:h.owned_prefix+"/"+n.path,status:"A",git_blob:n.sha,bytes:n.size});
 ck("147 preserved stage leaves",preserved===147);
 const finalwf=tree(b.ancestor_boundaries.find(x=>x.path===".github/workflows").after_tree).tree.find(x=>x.path===h.workflow.split("/").pop());
 const stagewf=tree(b.ancestor_boundaries.find(x=>x.path===".github/workflows").before_tree).tree.find(x=>x.path===h.workflow.split("/").pop());
 ck("workflow candidate pin",finalwf.sha===h.current_workflow.git_blob&&finalwf.size===h.current_workflow.bytes);
 ck("workflow modified",stagewf.sha!==finalwf.sha);
 delta.push({path:h.workflow,status:"M",git_blob:finalwf.sha,bytes:finalwf.size});
 const norm=a=>a.map(x=>({path:x.path,status:x.status,git_blob:x.git_blob,bytes:x.bytes})).sort((a,b)=>a.path.localeCompare(b.path));
 ck("whole exact candidate delta",eq(norm(delta),norm(b.exact_delta)));
 ck("six additions two modifications",delta.filter(x=>x.status==="A").length===6&&delta.filter(x=>x.status==="M").length===2);
 const sbp=s.ancestor_boundaries.find(x=>x.path==="research/checkpoints");
 ck("owned stage absent at base",!tree(sbp.before_tree).tree.some(x=>x.path===h.owned_prefix.split("/").pop()));
 ck("149 source-stage additions",stage.length+1===s.exact_additions);
 ck("index159",index.file_count===159&&index.files.length===159);
 for(const f of index.files.filter(x=>x.committed_path)){
  const n=f.committed_path===h.workflow?finalwf:cm.get(f.committed_path.slice(h.owned_prefix.length+1));
  ck("index path "+f.path,!!n&&n.sha===f.git_blob&&n.size===f.bytes);
 }
 const manifest=JSON.parse(get(s.files_manifest));
 ck("stage manifest count",manifest.count===manifest.files.length);
 for(const f of manifest.files){
  const n=f.path===h.workflow?stagewf:sm.get(f.path.startsWith(h.owned_prefix+"/")?f.path.slice(h.owned_prefix.length+1):f.path);
  ck("stage manifest "+f.path,!!n&&n.sha===f.git_blob&&n.size===f.bytes);
 }
 for(const f of [...s.full_committed_text_readbacks,...b.full_changed_text_readbacks]){
  ck("full committed text identity "+f.git_blob,eq(pin(f),{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256}));
  const n=f.path===h.workflow?(b.full_changed_text_readbacks.includes(f)?finalwf:stagewf):(b.full_changed_text_readbacks.includes(f)?cm:sm).get(f.path.slice(h.owned_prefix.length+1));
  ck("full text actual tree binding "+f.path+" "+f.git_blob,!!n&&n.sha===f.git_blob&&n.size===f.bytes);
 }
 const iv=JSON.parse(get(h.final_binding_inverse));
 const si=JSON.parse(get(s.stage_config_binding_inverse));
 for(const [kind,v] of [["stage",si],["final",iv]]){
  const old=JSON.parse(get(v.baseline_inputs)),current=JSON.parse(get(v.current_inputs)),inverse=JSON.parse(get(v.current_inputs));
  const changed=Object.keys(current).filter(k=>!eq(old[k],current[k]));
  ck(kind+" configuration fields",eq([...changed].sort(),v.configuration_operations.map(x=>x.field).sort()));
  for(const op of v.configuration_operations){ck(kind+" before "+op.field,eq(old[op.field],op.before));ck(kind+" after "+op.field,eq(current[op.field],op.after));inverse[op.field]=op.before;}
  ck(kind+" whole configuration inverse",JSON.stringify(inverse,null,2)+"\n"===get(v.baseline_inputs));
  const op=v.workflow_operation,now=get(v.current_workflow),before=get(v.baseline_workflow);
  ck(kind+" one workflow digest occurrence",now.split(op.after).length-1===1&&before.split(op.before).length-1===1);
  ck(kind+" whole workflow inverse",now.replace(op.after,op.before)===before);
 }
 ck("final four fields",iv.configuration_operations.length===4);
 const current=JSON.parse(get(h.inputs)),ready=JSON.parse(get(h.ready_projection.inputs));
 ck("inert current",current.ready===false);ck("ready exact sole field",ready.ready===true&&get(h.inputs).replace('"ready": false','"ready": true')===get(h.ready_projection.inputs));
 ck("ready workflow one digest",get(h.current_workflow).split(h.inputs.sha256).length-1===1);
 ck("ready workflow exact",get(h.current_workflow).replace(h.inputs.sha256,h.ready_projection.inputs.sha256)===get(h.ready_projection.workflow));
 for(const p of [h.inputs,h.current_workflow,h.ready_projection.inputs,h.ready_projection.workflow,h.controller,h.fixture,h.restoration])ck("final full pin "+p.git_blob,eq(pin(p),p));
 ck("scope exact",eq(current.scope,h.scope)&&eq(current.scope,iv.scope));
 ck("one55fiftysix3",current.scope.subjects===1&&current.scope.original_dependencies===55&&current.scope.total_modules===56&&current.scope.new_source_axiom_commands===3);
 ck("36 mandatory",current.required_synthetic_tests===36&&current.import_layout_verification.synthetic_fixture_requirement===36);
 ck("stage bindings",current.source_stage_commit===h.source_stage.sha&&current.source_stage_tree===h.source_stage.tree);
 ck("base-only source checkpoint",current.source_checkpoint===h.base_commit&&current.source_checkpoint_role==="BASE_ONLY");
 ck("no object qualification promotion",current.scope.canonical_acceptance===false&&current.scope.ledger_adoption===false&&current.qualification.native195_raw_adoption===false);
 ck("current controller fixture restoration",eq(current.controller,h.controller)&&eq(current.tests,h.fixture)&&eq(current.restoration,h.restoration));
 ck("four closed peers",Object.keys(h.closed_peers).length===4&&eq(current.restoration_review,h.closed_peers.metadata)&&eq(current.controller_review,h.closed_peers.controller)&&eq(current.source_packet.fixture_independent_review,h.closed_peers.fixture)&&eq(current.source_packet.closed_source_review,h.closed_peers.mathematical));
 ck("18 operative inputs",b.all18_operative_paths.operative_inputs.length===18);
 for(const f of b.all18_operative_paths.operative_inputs) {
  const n=cm.get(f.path);ck("operative tree "+f.path,!!n&&n.sha===f.git_blob&&n.size===f.bytes);
  ck("operative exact bytes "+f.path,eq(pin(f),{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256}));
 }
 const wf=get(h.current_workflow);
 for(const token of ['ast.parse(data.decode("utf-8")','if cfg["required_synthetic_tests"] != 36','GITHUB_RUN_ATTEMPT','cancel-in-progress: false','fetch-depth: 3','overwrite: false'])ck("hosted binding "+token,wf.includes(token));
 ck("source-execution unchanged",h.qualification.AST_fixture_controller_native_invocations===0);
 return {schema:"p196-core1-root-final-boundary-comparison-v1",status:"ALL_CHECKS_PASS",checks:checks.length,records:checks,source_execution:false,synthetic_execution:false,native_execution:false};
}
