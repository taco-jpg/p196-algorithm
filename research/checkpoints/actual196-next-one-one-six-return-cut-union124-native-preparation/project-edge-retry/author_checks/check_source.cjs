"use strict";
function checkProjectEdgeRepair(manifest,files,H) {
 const rows=[]; const check=(name,pass,detail)=>{const r={name,pass:pass===true};if(detail!==undefined)r.detail=detail;rows.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const prefix=manifest.prefix, get=p=>{if(typeof files[p]!=="string")throw Error("Missing whole input: "+p);return files[p];};
 const role=n=>get(manifest.roles[n].path);
 const file=n=>get(prefix+"/"+n);
 const parse=n=>JSON.parse(file(n));
 const computed={};
 for(const entry of manifest.files){
   const value=get(entry.path), h=H(value);computed[entry.path]=h;
   check("whole input "+entry.name,eq(h,pin(entry)));
 }
 const d=parse("project-edge-retry/REPAIR_DELTA.json");
 const currentProject=file("PROJECT_CLOSURE.json"),currentController=file("prepare_next_history_gate.py");
 let beforeProject=currentProject;
 for(const frame of [...d.project_frames].reverse()){
   check("unique inverse project frame "+frame.module,beforeProject.split(frame.after).length===2);
   beforeProject=beforeProject.replace(frame.after,frame.before);
 }
 let forward=beforeProject;
 for(const frame of d.project_frames)forward=forward.replace(frame.before,frame.after);
 check("complete project forward/inverse",forward===currentProject&&eq(H(beforeProject),d.project_before)&&eq(H(currentProject),d.project_after));
 check("unique controller pin inverse",currentController.split(d.controller_frame.after).length===2);
 const beforeController=currentController.replace(d.controller_frame.after,d.controller_frame.before);
 check("whole controller outside pin literal",eq(H(beforeController),d.controller_before)&&eq(H(currentController),d.controller_after));
 const project=JSON.parse(currentProject),oldProject=JSON.parse(beforeProject);
 check("only project adjacency changed",eq({...project,project_edges:null},{...oldProject,project_edges:null}));
 check("complete 124 provider rows literal",eq(project.old_modules,oldProject.old_modules)&&project.old_modules.length===124);
 check("single unchanged new node",eq(project.new_modules,oldProject.new_modules)&&project.new_modules.length===1);
 check("unchanged 125-node order",eq(project.project_order,oldProject.project_order)&&project.project_order.length===125);
 const nodes=[...project.old_modules,...project.new_modules],seen=new Set();let edges=0;
 const badBefore=[];
 for(const node of nodes){
   const deps=node.imports.filter(n=>n.startsWith("P196."));
   check("executed adjacency equality "+node.module,eq(project.project_edges[node.module],deps));
   if(!eq(oldProject.project_edges[node.module],deps))badBefore.push(node.module);
   check("literal import list "+node.module,eq(node.imports,[...oldProject.old_modules,...oldProject.new_modules].find(v=>v.module===node.module).imports));
   for(const dependency of deps){edges++;check("ordered internal edge "+node.module+" -> "+dependency,seen.has(dependency));}
   seen.add(node.module);
 }
 check("exact 240 internal edges",edges===240);
 check("exact three measured wrong rows",eq(badBefore,d.project_frames.map(x=>x.module)));
 const validGraph=g=>nodes.every(n=>eq(g[n.module],n.imports.filter(x=>x.startsWith("P196."))));
 for(const frame of d.project_frames){
   const mutation={...project.project_edges,[frame.module]:["Std"]};
   check("Std reintroduction rejected "+frame.module,!validGraph(mutation));
 }
 const union=JSON.parse(role("complete_provider_union"));
 const keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 check("current union cardinality",union.provider_count===124&&union.providers.length===124);
 for(let i=0;i<124;i++){
   const p=union.providers[i],projected=Object.fromEntries(keys.map(k=>[k,p[k]]));
   check("complete seven-field provider projection "+p.module,eq(project.old_modules[i],projected));
 }
 const predicate='deps=[n for n in node["imports"] if n.startswith("P196.")]\n        assert project["project_edges"][node["module"]]==deps';
 check("literal executed project predicate",currentController.includes(predicate)&&beforeController.includes(predicate));
 const s=currentController.indexOf("    def stage("),e=currentController.indexOf("\n    def ",s+8);
 const stage=currentController.slice(s,e+1);
 check("strict native stage literal",eq(H(stage),d.strict_stage)&&stage.length===5290);
 const pre=currentController.slice(currentController.indexOf("def preflight("),currentController.indexOf("\ndef ",currentController.indexOf("def preflight(")+1));
 check("complete preflight literal",beforeController.includes(pre)&&pre.includes(predicate));
 const parseObject=(text,label)=>{
   const start=text.indexOf("{",text.indexOf(label));let depth=0,quote=false,escape=false;
   for(let i=start;i<text.length;i++){const c=text[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
     if(c==='"')quote=true;else if(c==="{")depth++;else if(c==="}"&&--depth===0)return JSON.parse(text.slice(start,i+1));}
   throw Error("Unclosed pinned JSON object "+label);
 };
 const pins=parseObject(currentController,"INPUT_PINS="),oldPins=parseObject(beforeController,"INPUT_PINS=");
 check("69 unchanged input names",Object.keys(pins).length===69&&eq(Object.keys(pins),Object.keys(oldPins)));
 for(const [name,p]of Object.entries(pins)){
   const h=computed[prefix+"/"+name];
   check("current controller input pin "+name,h!==undefined&&eq(h,p));
   if(name!=="PROJECT_CLOSURE.json")check("inherited input pin literal "+name,eq(p,oldPins[name]));
 }
 const binding=parse("binding/ACTUAL_SOURCE_BINDING.json"),contract=parse("CONTROL_REVIEW_CONTRACT.json");
 check("current immutable source binding",binding.source_commit===manifest.source_core&&binding.source_tree===manifest.source_tree&&binding.source_subtree===manifest.source_subtree);
 check("bound contract source",contract.reviewed_commit===manifest.source_core&&contract.actual_installer_core===manifest.source_core&&contract.source_identity_binding_pending===false);
 check("bound current input pins",eq(binding.input_pins,pins));
 check("72 exact role names",Object.keys(binding.roles).length===72&&eq(Object.keys(binding.roles),Object.keys(contract.roles)));
 for(const [name,r]of Object.entries(binding.roles)){
   check("complete current role pin "+name,eq(pin(r),computed[r.path])&&eq(r,contract.roles[name]));
   const leaf=binding.actual_role_leaves.find(x=>x.kind==="role"&&x.role===name);
   check("actual current Git role leaf "+name,leaf.current_commit===manifest.source_core&&leaf.leaf.sha===r.git_blob&&leaf.leaf.type==="blob"&&leaf.leaf.mode==="100644");
 }
 check("76 current role/scope/target leaves",Object.keys(binding.actual_role_leaves).length===76);
 const scope=parse("scope.json"),norm=parse("project-edge-retry/ACTUAL_PARENT_NORMALIZATION.json");
 const normalizedKeys=["status","source_commit","activation_base","root_control_review","independent_control_review"];
 check("exact five normalization fields",eq(norm.frames.map(x=>x.key),normalizedKeys));
 const frozen=JSON.parse(JSON.stringify(scope));
 for(const frame of norm.frames){check("normalized field "+frame.key,eq(scope[frame.key],frame.after));frozen[frame.key]=frame.before;}
 check("full frozen scope inverse",eq(H(JSON.stringify(frozen,null,2)+"\n"),manifest.retired_frozen_scope_pin));
 check("sole Task33 scope",scope.targets.length===1&&scope.targets[0].module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"&&scope.targets[0].endpoints.length===4);
 check("fixed 1/4/3/124/125 counts",scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===124&&project.project_order.length===125);
 check("no accepted rebuild or replay",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.canonical_verifier_invoked===false);
 check("current controls still absent",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.source_commit===null&&scope.activation_base===null);
 check("Task32 remains import only",!scope.targets.some(x=>x.module.endsWith(".OneSixFourteenEightIncoming"))&&union.providers.some(x=>x.module.endsWith(".OneSixFourteenEightIncoming")));
 const currentGenuine=JSON.parse(file("source-reviews/OneSixFourteenEightReturnObstruction/COMBINED_REVIEW.json"));
 check("current mathematical review remains native pending",currentGenuine.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("literal current proof origin",scope.targets[0].source_origin_commit==="945e5025f6cafffe41df2937b1894415dec7ef9a");
 check("literal original audit origin",scope.targets[0].audit_origin_commit==="e655c30867c3139a776cac8c593e91aa14cd0bb2");
 check("unchanged actual cache",binding.data_core==="4e291a582281e62515b3cb32d39ab093c9a8bef8"&&binding.data_cache_binding.snapshot_cache_tree==="fb385c3d4cadfb4b8d141bb88cdc0aac4573790b");
 check("current contract needs distinct reviews",eq(contract.controls_required,["root","independent"])&&contract.current_approval===null);
 const supersession=parse("project-edge-retry/CONTROL_SUPERSESSION.json");
 check("prior controls explicitly superseded",supersession.status==="SUPERSEDED_FOR_FUTURE_ACTIVATION_BY_MEASURED_PROJECT_GRAPH_FAILURE"&&supersession.root_review==="517fd6961345bb74218b83e62e579aed5a77f2d4"&&supersession.independent_review==="46ab62ebdbfcc0d6e0b51582f4fa6aa036e56d21");
 check("author omission explicitly disclosed",manifest.author_disclosure.includes("full imports")&&manifest.author_disclosure.includes("P196"));
 return {schema:"p196-focused-project-edge-repair-author-checks-v1",source_core:manifest.source_core,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,prior_suites_rerun:false,native_processes:0,actual_original_calls:0,original_reacquisitions:0,opaque_body_reads:0,accepted_proof_replays:0,ref_mutations:0,native_acceptance:false};
}
module.exports={checkProjectEdgeRepair};
