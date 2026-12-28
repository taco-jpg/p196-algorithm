"use strict";
function checkEdgeRepair(input,H,U){
 const checks=[],check=(id,p)=>checks.push({id,pass:Boolean(p)}),eq=(a,b)=>JSON.stringify(U.stable(a))===JSON.stringify(U.stable(b));
 const B=input.baseline,F=input.current,P=input.parent,meta=input.metadata,oldController=B["prepare_next_history_gate.py"],controller=F["prepare_next_history_gate.py"],oldProject=JSON.parse(B["PROJECT_CLOSURE.json"]),project=JSON.parse(F["PROJECT_CLOSURE.json"]),union=JSON.parse(B["PROVIDER_UNION124.json"]),scope=JSON.parse(F["scope.json"]),parentScope=JSON.parse(P["scope.json"]),delta=JSON.parse(F["project-edge-retry/REPAIR_DELTA.json"]),normal=JSON.parse(F["project-edge-retry/ACTUAL_PARENT_NORMALIZATION.json"]),superseded=JSON.parse(F["project-edge-retry/CONTROL_SUPERSESSION.json"]);
 const currentLeaves=Object.fromEntries(meta.leaves.current.map(x=>[x.path,x])),parentLeaves=Object.fromEntries(meta.leaves.parent.map(x=>[x.path,x]));
 check("actual.sole-retired-parent",meta.core.sha===input.source_core&&meta.core.parents.length===1&&meta.core.parents[0].sha===meta.parent.sha&&meta.parent.sha===delta.actual_retired_parent);
 check("actual.outside-checkpoint-literal",meta.outside.every(x=>x.equal)&&meta.outside.length===3);
 check("actual.exact-ten-leaf-delta",eq(meta.delta.map(x=>[x.path,x.kind]),[["CHECKPOINT.md","MODIFY"],["CONTROL_REVIEW_CONTRACT.json","MODIFY"],["PROJECT_CLOSURE.json","MODIFY"],["READINESS.json","MODIFY"],["binding/ACTUAL_SOURCE_BINDING.json","MODIFY"],["prepare_next_history_gate.py","MODIFY"],["scope.json","MODIFY"],["project-edge-retry/ACTUAL_PARENT_NORMALIZATION.json","ADD"],["project-edge-retry/CONTROL_SUPERSESSION.json","ADD"],["project-edge-retry/REPAIR_DELTA.json","ADD"]]));
 check("actual.parent-controller-project-literal549d",parentLeaves["prepare_next_history_gate.py"].sha===H(oldController).git_blob&&parentLeaves["PROJECT_CLOSURE.json"].sha===H(B["PROJECT_CLOSURE.json"]).git_blob);
 check("delta.before-after-project-pins",eq(delta.project_before,H(B["PROJECT_CLOSURE.json"]))&&eq(delta.project_after,H(F["PROJECT_CLOSURE.json"])));
 check("delta.before-after-controller-pins",eq(delta.controller_before,H(oldController))&&eq(delta.controller_after,H(controller)));
 const wrongModules=["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Foundations.LychrelDigitSums"];
 check("delta.exact-three-module-frames",delta.project_frames.length===3&&eq(delta.project_frames.map(x=>x.module),wrongModules));
 let forward=B["PROJECT_CLOSURE.json"],inverse=F["PROJECT_CLOSURE.json"];
 for(const [i,f]of delta.project_frames.entries()){
  check("delta.project-frame-unique."+i,forward.split(f.before).length-1===1&&inverse.split(f.after).length-1===1);
  forward=forward.replace(f.before,f.after);
 }
 for(const f of [...delta.project_frames].reverse())inverse=inverse.replace(f.after,f.before);
 check("delta.project-whole-forward-inverse",forward===F["PROJECT_CLOSURE.json"]&&inverse===B["PROJECT_CLOSURE.json"]);
 const cf=delta.controller_frame;
 check("delta.controller-unique-frame",oldController.split(cf.before).length-1===1&&controller.split(cf.after).length-1===1);
 check("delta.controller-whole-forward-inverse",oldController.replace(cf.before,cf.after)===controller&&controller.replace(cf.after,cf.before)===oldController);
 const altered=JSON.parse(JSON.stringify(oldProject));for(const module of wrongModules){check("regression.before-Std."+module,eq(oldProject.project_edges[module],["Std"]));altered.project_edges[module]=[];check("regression.after-project-only."+module,eq(project.project_edges[module],[])&&eq(project.old_modules.find(x=>x.module===module).imports,["Std"]));}
 check("delta.only-three-project-adjacencies",eq(altered,project));
 const ob=U.receiverBlocks(oldController),nb=U.receiverBlocks(controller),om=U.methods(oldController),nm=U.methods(controller);
 check("controller.28-top-level-blocks",Object.keys(ob).length===28&&eq(Object.keys(ob),Object.keys(nb)));
 for(const name of Object.keys(ob))check("controller.literal-block."+name,ob[name]===nb[name]);
 check("controller.seven-native-methods",Object.keys(om).length===7&&eq(Object.keys(om),Object.keys(nm)));
 for(const name of Object.keys(om))check("controller.literal-method."+name,om[name]===nm[name]);
 check("controller.strict5290-stage",H(nm.stage).bytes===5290&&eq(H(nm.stage),delta.strict_stage)&&H(nm.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 check("controller.exact-project-only-filter-and-equality",nb.preflight.includes('deps=[n for n in node["imports"] if n.startswith("P196.")]\n        assert project["project_edges"][node["module"]]==deps'));

 const beforePins=U.pyJSON(U.pyAssignment(oldController,"INPUT_PINS").raw),pins=U.pyJSON(U.pyAssignment(controller,"INPUT_PINS").raw);
 check("pins.69-exact-keys",Object.keys(pins).length===69&&eq(Object.keys(pins),Object.keys(beforePins)));
 for(const [name,pin]of Object.entries(pins)){
  check("pins.current-whole."+name,eq(pin,H(F[name])));
  check("pins.actual-source-leaf."+name,currentLeaves[name]&&currentLeaves[name].sha===pin.git_blob&&currentLeaves[name].size===pin.bytes&&currentLeaves[name].mode==="100644");
  check("pins.allowed-delta."+name,name==="PROJECT_CLOSURE.json"?eq(pin,H(F[name])):eq(pin,beforePins[name]));
 }
 check("scope.fixed1-4-3-124",scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===124&&scope.provider_union_count===124);
 check("scope.prepared-baseline-literal",F["scope.json"]===B["scope.json"]);
 const reset=["status","source_commit","activation_base","root_control_review","independent_control_review"];
 check("scope.exact-five-normalization-frames",eq(normal.frames.map(x=>x.key),reset)&&normal.actual_retired_parent===meta.parent.sha);
 const norm=JSON.parse(JSON.stringify(parentScope));for(const f of normal.frames){check("scope.actual-normalization."+f.key,eq(norm[f.key],f.before)&&eq(scope[f.key],f.after));norm[f.key]=f.after;}
 check("scope.whole-parent-normalization",eq(norm,scope));
 check("scope.no-current-control-reuse",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 check("scope.target-authorities-literal",eq(scope.targets,JSON.parse(B["scope.json"]).targets));
 check("project.counts",project.old_module_count===124&&project.new_module_count===1&&project.new_endpoint_count===4&&project.new_native_stages===3);
 check("project.complete124-union",union.provider_count===124&&union.source_object_files===248&&union.providers.length===124);
 const fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 for(let i=0;i<124;i++)check("project.complete-provider-row."+i,eq(project.old_modules[i],Object.fromEntries(fields.map(k=>[k,union.providers[i][k]])))&&eq(project.old_modules[i],oldProject.old_modules[i]));
 check("project.selected-new-row-literal",eq(project.new_modules,oldProject.new_modules)&&eq(project.new_modules,scope.targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]])))));
 const nodes=[...project.old_modules,...project.new_modules],oldNodes=[...oldProject.old_modules,...oldProject.new_modules],seen=new Set();let internal=0,rawStd=0;
 check("project.exact125-node-order",nodes.length===125&&eq(nodes.map(n=>n.module),project.project_order)&&eq(project.project_order,[...union.order,...scope.targets.map(t=>t.module)])&&new Set(project.project_order).size===125);
 check("project.exact-adjacency-key-set",eq(Object.keys(project.project_edges).sort(),nodes.map(n=>n.module).sort()));
 for(let i=0;i<nodes.length;i++){const n=nodes[i],deps=n.imports.filter(x=>x.startsWith("P196."));internal+=deps.length;rawStd+=n.imports.filter(x=>x==="Std").length;
  check("project.literal-imports."+n.module,eq(n.imports,oldNodes[i].imports));
  check("project.exact-filtered-adjacency."+n.module,eq(project.project_edges[n.module],deps));
  check("project.topological-order."+n.module,deps.every(x=>seen.has(x)));seen.add(n.module);
 }
 check("project.internal240-separate-three-Std-imports",internal===240&&Object.values(project.project_edges).reduce((n,x)=>n+x.length,0)===240&&rawStd===3);
 check("project.no-unselected-reexecution",eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
 const baselineFailures=oldNodes.filter(n=>!eq(oldProject.project_edges[n.module],n.imports.filter(x=>x.startsWith("P196.")))).map(n=>n.module);
 check("regression.baseline-rejected-only-three-rows",eq(baselineFailures,wrongModules));
 for(const module of wrongModules){const mutant=JSON.parse(JSON.stringify(project));mutant.project_edges[module]=["Std"];const failures=nodes.filter(n=>!eq(mutant.project_edges[n.module],n.imports.filter(x=>x.startsWith("P196.")))).map(n=>n.module);check("regression.single-Std-reintroduction-rejected."+module,eq(failures,[module]));}

 const contract=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]);
 check("contract.current-schema-counts",contract.required_report_schema==="p196-next-one-union124-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===1&&contract.new_endpoint_count===4&&contract.old_module_count===124&&contract.new_native_stages===3);
 check("contract.target-hash",contract.target_descriptor_sha256===H(U.canonical(scope.targets)).sha256&&U.pyJSON(U.pyAssignment(controller,"TARGET_DESCRIPTOR_SHA").raw)===contract.target_descriptor_sha256);
 check("contract.actual72-role-set",Object.keys(contract.roles).length===72);
 for(const [role,item]of Object.entries(contract.roles)){const name=item.path.slice(input.prefix.length+1),pin=H(F[name]);check("contract.current-role."+role,item.path===input.prefix+"/"+name&&["bytes","sha256","git_blob"].every(k=>item[k]===pin[k])&&currentLeaves[name]?.sha===pin.git_blob&&currentLeaves[name]?.mode==="100644"&&currentLeaves[name]?.size===pin.bytes);}
 const beforeCache=meta.leaves.parent.filter(x=>x.path.startsWith("origin-cache/")),afterCache=meta.leaves.current.filter(x=>x.path.startsWith("origin-cache/"));
 const leafTuple=x=>[x.path,x.mode,x.type,x.sha,x.size];
 check("cache.actual481-immutable-leaves",beforeCache.length===481&&afterCache.length===481&&eq(beforeCache.map(leafTuple),afterCache.map(leafTuple)));
 check("cache.manifest-reader-binding-literal",["GIT_ORIGIN_CACHE_MANIFEST.json","ORIGIN_CACHE_BINDING.json","git_origin_cache.py"].every(name=>F[name]===B[name]));
 for(const name of ["source_review_contract.py","validate_received_originals.py","research-serotine95-next-history.yml.txt","PROVIDER_UNION124.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","sources/OneSixFourteenEightReturnObstruction.lean.txt","sources/ImportedAudit1.lean.txt","source-reviews/OneSixFourteenEightReturnObstruction/COMBINED_REVIEW.json"])check("selected-authority.literal."+name,F[name]===B[name]&&currentLeaves[name]?.sha===H(B[name]).git_blob);
 check("supersession.current-old-controls-closed",superseded.status==="SUPERSEDED_FOR_FUTURE_ACTIVATION_BY_MEASURED_PROJECT_GRAPH_FAILURE"&&superseded.failed_executable===delta.failed_source&&superseded.independent_review==="46ab62ebdbfcc0d6e0b51582f4fa6aa036e56d21"&&superseded.root_review==="517fd6961345bb74218b83e62e579aed5a77f2d4");
 check("supersession.exact-wrong-rows",eq(superseded.wrong_rows.map(x=>({module:x.module,actual:x.actual,required:x.required})),wrongModules.map(module=>({module,actual:["Std"],required:[]}))));
 return {schema:"p196-native117-project-edge-current-review-checks-v1",source_core:input.source_core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,binding_and_author_final_pending:true,original_requests:0,original_parser_invocations:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={checkEdgeRepair};
