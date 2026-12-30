function nativeBoundaryTrees(load){
const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=load("cp182_native_repair_stage_boundary"),b=load("cp182_native_candidate_boundary");
const f=load("cp182_native_failed_commit"),a=load("cp182_native_stage_commit"),c=load("cp182_native_candidate_commit");
ck("exact ancestry",f.sha==="77d371c078429bbe5a92f94e5e50f3e1c6ac5d08"&&f.parents.length===1&&f.parents[0].sha==="14dd62323df8cee64372f579759d8c25ade19e95"&&a.sha===s.commit&&a.tree.sha===s.tree&&a.parents.length===1&&a.parents[0].sha===f.sha&&c.sha===b.commit&&c.tree.sha===b.tree&&c.parents.length===1&&c.parents[0].sha===a.sha);
for(const [rows,old,next]of [[s.ancestor_comparisons,"cp182_native_stage_before_","cp182_native_stage_after_"],[b.unchanged_ancestor_boundaries,"cp182_native_stage_after_","cp182_native_candidate_after_"]])for(const q of rows){const key=q.path||"root",x=load(old+key),y=load(next+key);ck("complete ancestor "+next+key,x.truncated===false&&y.truncated===false&&x.sha===q.before&&y.sha===q.after);const norm=t=>t.tree.filter(v=>!q.allowed_children.includes(v.path)).map(v=>[v.path,v.sha,v.mode,v.type]).sort();ck("unchanged siblings "+next+key,eq(norm(x),norm(y))&&norm(x).length===q.unchanged_siblings);}
const maps={};for(const [k,key,n]of [["old","cp182_native_failed_owned",176],["stage","cp182_native_stage_owned",197],["candidate","cp182_native_candidate_owned",206]]){const t=load(key);maps[k]=Object.fromEntries(t.tree.filter(v=>v.type==="blob").map(v=>[v.path,v]));ck(k+" complete leaves",t.truncated===false&&Object.keys(maps[k]).length===n);}
for(const [label,files,map]of [["stage",s.owned_files,maps.stage],["candidate",b.owned_files,maps.candidate],["stage index",load("cp182_native_repair_stage_index").files,maps.stage],["candidate index",load("cp182_native_candidate_index").files,maps.candidate]]){ck(label+" unique",new Set(files.map(v=>v.path)).size===files.length);for(const v of files){const x=map[v.path];ck(label+" "+v.path,x?.sha===v.git_blob&&x.size===v.bytes&&x.mode===v.mode&&x.type===v.type);}}
ck("index counts",load("cp182_native_repair_stage_index").files.length===196&&load("cp182_native_candidate_index").files.length===205);
for(const [p,map]of [[s.index,maps.stage],[b.candidate_index,maps.candidate]])ck("index own leaf "+p.git_blob,Object.values(map).some(x=>x.sha===p.git_blob&&x.size===p.bytes));
const aliases=load("cp182_native_stage_aliases").aliases;ck("176 old aliases",aliases.length===176);for(const v of aliases)ck("old bytes retained "+v.logical_path,maps.old[v.logical_path]?.sha===v.git_blob&&maps.stage[v.path]?.sha===v.git_blob&&maps.candidate[v.path]?.sha===v.git_blob);
const prefix=b.owned_prefix+"/",wf=b.workflow_path,wfn=wf.split("/").at(-1),all={};
for(const [k,key]of [["old","cp182_native_stage_before_.github/workflows"],["stage","cp182_native_stage_after_.github/workflows"],["candidate","cp182_native_candidate_after_.github/workflows"]]){all[k]=Object.fromEntries(Object.entries(maps[k]).map(([p,v])=>[prefix+p,v]));all[k][wf]=load(key).tree.find(x=>x.path===wfn);}
function diff(x,y){return{added:Object.keys(y).filter(p=>!x[p]).sort(),modified:Object.keys(y).filter(p=>x[p]&&(x[p].sha!==y[p].sha||x[p].mode!==y[p].mode||x[p].type!==y[p].type)).sort(),deleted:Object.keys(x).filter(p=>!y[p]).sort()};}
const sd=diff(all.old,all.stage),cd=diff(all.stage,all.candidate);
ck("stage21/4/0",sd.added.length===21&&sd.modified.length===4&&sd.deleted.length===0);
ck("stage exact delta",eq(sd.added,s.exact_diff.added.map(x=>prefix+x.path).sort())&&eq(sd.modified,[...s.exact_diff.modified_owned.map(x=>prefix+x.path),wf].sort()));
ck("candidate9/3/0",cd.added.length===9&&cd.modified.length===3&&cd.deleted.length===0);
ck("candidate exact12 paths",eq([...cd.added,...cd.modified].sort(),b.exact_changed_paths.map(x=>x.path).sort()));
return{checks,maps:all,stage_delta:sd,candidate_delta:cd};
}

function nativeBoundaryBindings(load,H){
const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),get=s=>load("cp182_blob_"+s)??load("cp181_blob_"+s)??load("cp180_blob_"+s);
const b=load("cp182_native_candidate_boundary"),p=load("cp182_native_candidate_projection"),i=load("cp182_native_candidate_inverse"),t=load("cp182_native_stage_inverse"),maps=load("cp182_native_tree_review").maps;
const pin=x=>ck("full text "+x.git_blob,typeof get(x.git_blob)==="string"&&eq(p3(H.pin(get(x.git_blob))),p3(x)));
for(const x of b.exact_changed_paths){ck("changed actual leaf "+x.path,maps.candidate[x.path]?.sha===x.pin.git_blob);pin(x.pin);}
for(const x of [t.before_inputs,t.after_inputs,t.before_workflow,t.after_workflow,i.old_inputs,i.new_inputs,i.old_workflow,i.new_workflow,p.ready_inputs,p.ready_workflow])pin(x);
const tmp=JSON.parse(get(t.after_inputs.git_blob));ck("exact10 template fields",eq(t.operations.map(x=>x.field),["ready","source_stage_commit","source_stage_tree","controller","controller_review","controller_comparison","author_comparison","source_controller_inverses","author_validation","preflight_correction"]));
for(const x of t.operations){ck("template value "+x.field,eq(tmp[x.field],x.new_value));if(x.old_exists)tmp[x.field]=x.old_value;else delete tmp[x.field];}
ck("whole10-field inverse",JSON.stringify(tmp,null,2)+"\n"===get(t.before_inputs.git_blob));
const tw=t.workflow_operations[0];ck("whole template digest inverse",get(t.after_workflow.git_blob).split(tw.new).length===2&&get(t.after_workflow.git_blob).replace(tw.new,tw.old)===get(t.before_workflow.git_blob));
const cur=JSON.parse(get(i.new_inputs.git_blob));ck("exact4 binding fields",eq(i.operations.map(x=>x.path),[["source_stage_commit"],["source_stage_tree"],["controller_review"],["controller_comparison"]]));
for(const x of i.operations){ck("binding value "+x.path[0],eq(cur[x.path[0]],x.after));cur[x.path[0]]=x.before;}
ck("whole4-field inverse",JSON.stringify(cur,null,2)+"\n"===get(i.old_inputs.git_blob));
const w=i.workflow_operation;ck("whole binding digest inverse",get(i.new_workflow.git_blob).split(w.after).length===2&&get(i.new_workflow.git_blob).replace(w.after,w.before)===get(i.old_workflow.git_blob));
const cfg=JSON.parse(get(p.inert_inputs.git_blob)),ready=JSON.parse(get(p.ready_inputs.git_blob));ck("inertfalse readytrue",cfg.ready===false&&ready.ready===true);ready.ready=false;
ck("whole ready-only config inverse",JSON.stringify(ready,null,2)+"\n"===get(p.inert_inputs.git_blob));
ck("whole ready workflow digest-only inverse",get(p.ready_workflow.git_blob).split(p.ready_inputs.sha256).length===2&&get(p.ready_workflow.git_blob).replace(p.ready_inputs.sha256,p.inert_inputs.sha256)===get(p.inert_workflow.git_blob));
ck("exact2 activation paths",eq(p.operations.map(x=>x.path),[b.owned_prefix+"/gate/INPUTS.json",b.workflow_path]));
ck("retained failure and leased nonforce",p.expected_old_tip==="77d371c078429bbe5a92f94e5e50f3e1c6ac5d08"&&p.update.force===false&&p.update.lease_required===true&&p.original_failed_run_retained===52056183310);
ck("exact root peer",cfg.controller_review.git_blob==="14a1f4a331c1bc3a3b443558404daaa40ce6a08e"&&cfg.controller_comparison.git_blob==="c30edc84ee7b4747a3d94a3d4cdb23216034fa75");
ck("exact reviewed controller and unchanged fixture/restoration",cfg.controller.git_blob==="ce6cfb63fbd80429231c952e226220799b9d1452"&&cfg.tests.git_blob==="2800a8205a08a1d0f61740e895d54eb8958826e8"&&cfg.restoration.git_blob==="f6bd9bfbdce938d1f1c27152f1a85a5d540a6e15");
return{checks,cfg,ready_projection:p};
}

function nativeBoundaryPaths(load){
const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p3=p=>p?({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}):null;
const b=load("cp182_native_candidate_boundary"),r=load("cp182_native_binding_review"),cfg=r.cfg,p=r.ready_projection,m=load("cp181_native_manifest"),maps=load("cp182_native_tree_review").maps,pre=b.owned_prefix+"/";
const paths=[{path:pre+"gate/INPUTS.json",pin:p.inert_inputs}];
for(const [file,key]of [["controller.py","controller"],["tests.py","tests"],["RESTORATION.json","restoration"],["OFFICIAL_AUTHENTICATION_BASIS.json","official_success_authentication_basis"]])paths.push({path:pre+"gate/"+file,pin:cfg[key]});
ck("same7 metadata bindings",cfg.native65_metadata_bindings.length===7&&eq(cfg.native65_metadata_bindings,m.native65_metadata_bindings));
for(const x of cfg.native65_metadata_bindings)paths.push({path:pre+x.path,pin:x.pin});for(const x of m.subjects)paths.push({path:pre+x.stored_source,pin:x.source});
ck("59 distinct actual inputs",paths.length===59&&new Set(paths.map(x=>x.path)).size===59);
const inventory=load("cp182_native_candidate_paths");ck("inventory59 complete",inventory.input_count===59&&inventory.inputs.length===59);const im=new Map(inventory.inputs.map(x=>[x.path,x]));
for(const x of paths){ck("actual path "+x.path,maps.candidate[x.path]?.sha===x.pin.git_blob&&maps.candidate[x.path]?.size===x.pin.bytes);ck("inventory path "+x.path,eq(p3(im.get(x.path)?.pin),p3(x.pin)));}
ck("all47source bytes unchanged",m.subjects.length===47&&m.subjects.every(x=>["old","stage","candidate"].every(k=>maps[k][pre+x.stored_source]?.sha===x.source.git_blob)));
ck("scope47/73/120/313 and noold",eq(cfg.scope,m.scope)&&cfg.scope.subjects===47&&cfg.scope.original_dependencies===73&&cfg.scope.total_modules===120&&cfg.scope.new_source_axiom_commands===313&&cfg.scope.old_source_compiles===0);
const get=s=>load("cp182_blob_"+s)??load("cp181_blob_"+s)??load("cp180_blob_"+s),wf=get(p.inert_workflow.git_blob);
ck("same35 mandatory before controller",cfg.required_synthetic_tests===35&&wf.indexOf('exit "$fixture_rc"')<wf.indexOf("185m python3 -u"));
ck("attempt1 exactcheckout depth3",wf.includes('os.environ["GITHUB_RUN_ATTEMPT"] != "1"')&&wf.includes("ref: ${{ github.sha }}")&&wf.includes("fetch-depth: 3"));
ck("actualworkflow tree exact",maps.candidate[b.workflow_path]?.sha===p.inert_workflow.git_blob);
return{checks,required_paths:paths};
}
