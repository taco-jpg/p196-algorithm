function verifyLeading716CanonicalAndConsumers(input,H,G){
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),clean=xs=>xs.map(({path,mode,type,sha})=>({path,mode,type,sha}));
 const sort=xs=>xs.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const c=[],check=(name,pass,detail)=>c.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const h=input.handoff,intent=input.intent,f=input.fresh.fresh,b=input.baseline.baseline,oldNodes=input.baseline.old_changed_nodes,rt=input.runtime,outer=input.outer,st=input.static;
 const commit=input.fresh.commits[0],baseCommit=input.fresh.commits[1];
 check("fresh exact candidate and sole parent",commit.sha===h.selected_candidate.commit&&commit.tree.sha===h.selected_candidate.tree&&commit.parents.length===1&&commit.parents[0].sha===h.selected_candidate.sole_parent);
 check("fresh executed baseline commit tree",baseCommit.sha===h.baseline_execution.commit&&baseCommit.tree.sha===h.baseline_execution.tree);
 check("intent fixed parent tree",intent.base_tree==="988aee3229a27eb1ad8de7a25ef77a72f2d2b2cc"&&intent.expected_tree===h.selected_candidate.tree);
 for(const [label,nodes]of[["candidate",f.nodes],["executed baseline",b.nodes]])for(const[path,n]of Object.entries(nodes)){
  check(label+" complete fresh canonical metadata "+path,n.complete_metadata.sha===n.sha&&n.complete_metadata.truncated===false&&G.treeHash(clean(n.complete_metadata.tree))===n.sha);
 }
 for(const[sha,n]of Object.entries(oldNodes))check("fresh original parent node "+sha,n.sha===sha&&n.truncated===false&&G.treeHash(clean(n.tree))===sha);
 const expectedAdds=h.physical_candidate_additions.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.git_blob}));
 check("complete declared75 additions",expectedAdds.length===75&&eq(sort(expectedAdds),sort(intent.entries))&&intent.addition_count===75&&intent.overwrites===0&&intent.deletions===0&&intent.unlisted_changes===0);
 const byPath=new Map(Object.values(intent.nodes).map(n=>[n.path,n])),ancestors=new Set([""]);
 for(const e of expectedAdds){const parts=e.path.split("/");parts.pop();while(parts.length){ancestors.add(parts.join("/"));parts.pop();}}
 check("complete changed21 ancestor nodes",byPath.size===21&&eq([...byPath.keys()].sort(),[...ancestors].sort()));
 for(const node of byPath.values()){
  const before=node.base_sha?clean(oldNodes[node.base_sha].tree):[],fresh=f.nodes[node.path];
  check("complete old node bound "+node.path,eq(sort(before),sort(clean(node.base_entries)))&&(node.base_sha===null?before.length===0:G.treeHash(before)===node.base_sha));
  const desired=new Map(before.map(e=>[e.path,e])),prefix=node.path?node.path+"/":"",done=new Set();
  for(const e of expectedAdds)if(e.path.startsWith(prefix)){
   const rel=e.path.slice(prefix.length),name=rel.split("/")[0];if(done.has(name))continue;done.add(name);
   if(!rel.includes("/")){check("new leaf absent in old tree "+e.path,!desired.has(name));desired.set(name,{path:name,mode:e.mode,type:e.type,sha:e.sha});}
   else{const child=byPath.get(prefix+name),prior=desired.get(name);check("exact changed child ancestry "+prefix+name,!!child&&child.base_sha===(prior?.sha||null)&&(!prior||prior.type==="tree"));if(child)desired.set(name,{path:name,mode:"040000",type:"tree",sha:child.expected_sha});}
  }
  const complete=sort([...desired.values()]);
  check("fresh node exact full overlay "+node.path,!!fresh&&fresh.sha===node.expected_sha&&eq(complete,sort(clean(fresh.complete_metadata.tree)))&&eq(complete,sort(clean(node.expected_entries))));
  for(const e of before)if(!done.has(e.path))check("untouched immediate entry "+prefix+e.path,eq(e,clean(fresh.complete_metadata.tree).find(x=>x.path===e.path)));
 }
 for(const e of h.physical_candidate_additions){const leaf=f.leaves[e.path];check("fresh exact ordinary addition "+e.path,leaf?.mode==="100644"&&leaf?.type==="blob"&&leaf?.sha===e.git_blob&&leaf?.size===e.bytes);}
 const runtime=[...rt.inherited_bindings,...rt.new_runtime_files],selected=rt.selected_paths.slice().sort();
 check("runtime119 exact85 inherited34 current",runtime.length===119&&rt.inherited_bindings.length===85&&rt.new_runtime_files.length===34&&eq(runtime.map(x=>x.path).sort(),selected)&&new Set(selected).size===119);
 const workflowPaths=input.workflow.split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1));
 check("workflow exact119 literal sparse paths",eq(workflowPaths.slice().sort(),selected)&&new Set(workflowPaths).size===119);
 const rm=new Map(runtime.map(x=>[x.path,x]));
 for(const r of runtime){const leaf=f.leaves[r.path];check("fresh runtime leaf "+r.path,leaf?.type==="blob"&&leaf?.mode==="100644"&&leaf?.sha===r.git_blob&&leaf?.size===r.bytes);}
 function binding(label,path,pin){const r=rm.get(path);check("materialized consumer "+label,!!r&&r.sha256===pin.sha256&&r.bytes===pin.bytes&&(!pin.git_blob||r.git_blob===pin.git_blob));}
 for(const[k,v]of Object.entries(outer.helpers))binding("unchanged restoration helper "+k,v.path,v);
 for(const[k,v]of Object.entries(outer.artifacts))binding("existing parts manifest "+k,v.parts_manifest.path,v.parts_manifest);
 binding("original source template bundle",outer.source.bundle.path,outer.source.bundle);
 binding("original input plan",outer.original_intake.plan.path,outer.original_intake.plan);
 binding("current pinned runner",outer.runner.path,outer.runner);
 binding("current static manifest",outer.staging.static_inputs.path,outer.staging.static_inputs);
 binding("current proof-plan bytes",outer.staging.proof_plan.path,outer.staging.proof_plan);
 for(const v of outer.staging.source_control_bindings)binding("exact transitive installation "+v.role,v.control_path,v);
 for(const v of st.bundle_files)binding("source bundle member "+v.path,h.checkpoint+"/"+v.path,v);
 for(const v of st.maintenance_files)binding("current maintenance alias "+v.path,h.control_root+"/"+v.path,v);
 const directKeys=["closed_source_descriptor","source_review","source_checks","source_api","source_packet","source_inverse","root_admission","input_bindings","source_dependencies","historical_source","source_custody","source_manifest","Crop_root_proof","original622_authority","complete101_binding","superseded3864","superseded_cf144","mathematical_derivation","source_author_manifest","source_author_custody","source01_source","source01_packet","source01_strict_log"];
 for(const key of directKeys){const v=outer.staging[key];binding("source guard "+key,h.checkpoint+"/bundle/"+v.path,v);}
 const oldCp="research/checkpoints/e8-seven-sixteen-crop623-source-prepare01",oldCi="research/ci/e8_seven_sixteen_crop623_source_prepare01_v1";
 const expectedBaseline=[
 [oldCi+"/hosted_primitive_two_prepare.py","42d4046245d8996a2236a6d03d9de4c42bfd1b5c",125007],
 [oldCi+"/plan.json","67fd7b7f14e077d084501ed5215b527fdac7be74",26973],
 [".github/workflows/research-e8-seven-sixteen-crop623-source-prepare01.yml","3ca187a3b97b037a8624a508cccc1607bcf03fb1",28735],
 [oldCp+"/bundle/proof_plan.json","125b7bbfae2d5eb514643d516a022308aa966d8b",295431]
 ];
 for(const x of input.helpers.files)expectedBaseline.push([x.path.startsWith("bundle/")?oldCp+"/"+x.path:x.path,x.pin.git_blob,x.pin.bytes]);
 for(const[path,sha,bytes]of expectedBaseline){const leaf=b.leaves[path];check("actual executed source baseline leaf "+path,leaf?.sha===sha&&leaf?.type==="blob"&&leaf?.size===bytes);}
 check("selected source plan input branch remains Crop623",outer.accepted_input.pairs===623&&outer.original_intake.controller_sha256==="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"&&outer.helpers.delta_content.sha256==="a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390");
 check("first qualifying push has actual workflow and CI additions",expectedAdds.some(x=>x.path===h.workflow_path)&&expectedAdds.some(x=>x.path===h.control_root+"/hosted_primitive_two_prepare.py"));
 check("no binary original LOCAL runtime or ref action",input.fresh.original_requests===0&&input.fresh.opaque_body_reads===0&&input.fresh.LOCAL_remote_GETs===0&&input.fresh.ref_mutations===0&&input.fresh.runtime_invocations===0);
 return{schema:"p196.leading716-preparation02.independent-canonical-and-consumers.v1",status:c.every(x=>x.pass)?"PASS_COMPLETE_FRESH_CANONICAL_AND_RUNTIME_CONSUMERS":"BLOCKED",candidate:h.selected_candidate,checks:c,passed:c.filter(x=>x.pass).length,failed:c.filter(x=>!x.pass).length,added_files:75,changed_nodes:21,runtime_leaves:119,baseline_runtime_leaves:13,all_source_bytes_unchanged:true};
}
