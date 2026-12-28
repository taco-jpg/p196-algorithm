(function Q14PreparationDiagnosticCollectorCanonicalReview(input,G){
 const checks=[],ck=(name,c)=>checks.push({name,status:c===true?"PASS":"FAIL"}),pick=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),plan=input.plan,observed=input.observed,parents=input.parent_nodes,nodes={...input.fixed_physical_nodes};
 const byPath=Object.fromEntries(plan.nodes.map(x=>[x.path,x]));
 for(const node of plan.nodes){
  const actual=observed[node.sha];ck("complete actual tree "+node.path,!!actual&&actual.truncated===false&&Array.isArray(actual.tree));
  if(!actual)continue;ck("actual canonical Git tree hash "+node.path,G.treeHash(actual.tree)===node.sha);ck("actual full entry count "+node.path,actual.tree.length===node.entries.length);
  for(const e of node.entries){const got=actual.tree.find(x=>x.path===e.path);ck("actual exact entry "+(node.path?node.path+"/":"")+e.path,!!got&&eq(pick(got),pick(e)));if(e.type==="blob"&&e.size!==undefined)ck("actual exact blob size "+(node.path?node.path+"/":"")+e.path,got?.size===e.size);}
  if(node.before){ck("canonical complete original node "+node.path,G.treeHash(node.before.entries)===node.before.sha&&parents[node.path].sha===node.before.sha);for(const e of node.before.entries){const path=(node.path?node.path+"/":"")+e.path,got=actual.tree.find(x=>x.path===e.path),changed=byPath[path];ck("preserve original entry "+path,!!got&&(changed?e.type==="tree"&&got.type==="tree"&&got.mode===e.mode&&got.sha===changed.sha:eq(pick(got),pick(e))));}}
  nodes[node.sha]={metadata:actual};
 }
 const commit=input.commit;ck("actual candidate commit",commit.sha===input.candidate);ck("actual candidate root",commit.tree.sha===plan.tree);ck("actual sole fixed parent",commit.parents.length===1&&commit.parents[0].sha===plan.fixed_parent.commit);
 function resolve(path){let sha=plan.tree,entry;const parts=path.split("/");for(let i=0;i<parts.length;i++){const meta=nodes[sha]?.metadata;if(!meta||meta.truncated)throw Error("missing complete canonical path "+path+" at "+sha);entry=meta.tree.find(e=>e.path===parts[i]);if(!entry)throw Error("missing entry "+path);if(i+1<parts.length){if(entry.type!=="tree"||entry.mode!=="040000")throw Error("non-directory path "+path);sha=entry.sha;}}return entry;}
 for(const file of plan.files){const e=resolve(file.path);ck("full additive leaf identity "+file.path,e.type==="blob"&&e.mode==="100644"&&e.sha===file.pin.git_blob&&e.size===file.pin.bytes);}
 const runtime=[];
 for(const row of input.runtime.paths){const e=resolve(row.path);ck("full physical runtime identity "+row.path,e.type==="blob"&&e.mode==="100644"&&e.sha===row.git_blob&&e.size===row.bytes);runtime.push({path:row.path,pin:{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes},opaque:row.opaque,inherited:row.inherited,actual:e});}
 ck("exact two ordinary execution leaves",runtime.length===2&&runtime.every(x=>!x.inherited&&!x.opaque));
 ck("exact selected workflow physical leaf",runtime.some(x=>x.path===input.configuration.workflow_path&&x.pin.git_blob===input.controls.workflow.git_blob));
 ck("exact selected publisher physical leaf",runtime.some(x=>x.path===input.configuration.control_directory+"/publish_original_artifacts.py"&&x.pin.git_blob===input.controls.publisher.git_blob));
 ck("no reports mutations",plan.files.every(x=>!x.path.startsWith("reports/"))&&plan.nodes.every(x=>!x.path.startsWith("reports/")));
 const failed=checks.filter(x=>x.status==="FAIL").length;
 return{schema:"p196.q14-source04-prepare03-first-diagnostic-collector01.complete-canonical-and-physical-checks.v1",status:failed?"FAIL":"PASS",candidate:input.candidate,tree:plan.tree,sole_parent:plan.fixed_parent.commit,counts:plan.counts,passed:checks.length-failed,failed,checks,complete_runtime_paths:runtime,actions:{original:0,ownlog:0,opaque_body:0,LOCAL:0,ref:0,runtime:0},no_detached_snapshot:true};
})
