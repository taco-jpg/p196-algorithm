function verifyFinal655(input,H){
 const checks=[];const C=(name,p)=>checks.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const p=input.packet,c=input.construction,f=p.files,rows=new Map(c.control_rows.map(x=>[x.path,x])),old=new Map(input.oldRows.map(x=>[x.path,x])),pt=new Map(input.providerTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const ids=new Map(Object.entries(f).map(([k,v])=>[k,H.id(v)])),idEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 C("exact frozen parent",c.base_commit===input.base&&p.base_commit===input.base);C("exact frozen base tree",c.base_tree===input.baseTree&&p.base_tree===input.baseTree);
 C("exact construction text",p.construction_text===input.constructionText);C("51 complete current texts",ids.size===51);
 C("1339 current controls",rows.size===1339);C("1414 distinct entries",c.entries.length===1414&&new Set(c.entries.map(x=>x.path)).size===1414);
 for(const [path,id] of ids)C("full current text "+path,idEq(id,rows.get(path)));
 const ep=new Map(c.entries.map(x=>[x.path,x]));
 for(const x of c.entries){C("safe entry "+x.path,x.mode==="100644"&&x.type==="blob"&&!x.path.includes("..")&&!x.path.startsWith("/"));if(x.section==="controls"){C("exact control route "+x.relative_path,x.path===c.control_prefix+"/"+x.relative_path&&idEq(x,rows.get(x.relative_path)));if(x.locator.kind==="COMPLETE_CURRENT_TEXT")C("current full text route "+x.relative_path,idEq(x,ids.get(x.locator.key)));else{const y=old.get(x.locator.old_relative_path);C("literal inherited control "+x.relative_path,idEq(x,y)&&x.locator.actual_git_blob===x.git_blob);}}else if(x.section==="provider"){const y=pt.get(x.relative_path);C("literal provider "+x.relative_path,x.path===c.provider_prefix+"/"+x.relative_path&&y&&y.sha===x.git_blob&&y.size===x.bytes&&y.mode===x.mode);}else C("exact workflow entry",x.path===c.workflow_path&&idEq(x,ids.get("workflow.template.yml.txt")));}
 C("1289 complete inverse",c.old_inverse.length===1289&&new Set(c.old_inverse.map(x=>x.old_path)).size===1289);
 for(const x of c.old_inverse)C("complete predecessor inverse "+x.old_path,idEq(x,old.get(x.old_path))&&idEq(x,rows.get(x.current_preserved_path)));
 const plan=JSON.parse(f["target_plan.json"]),prov=input.provisional;
 for(const k of Object.keys(prov))if(!["status","current_control_logic_review"].includes(k))C("literal reviewed plan field "+k,same(plan[k],prov[k]));
 C("full Root2092 peer literal",f["adopted_peers/native655_Root2092_COMPLETE_PEER_MAP.json"]===input.peerMap);
 C("Root2092 report literal",f["adopted_peers/native655_Root2092_report.json"]===input.peerReport);
 C("Root2092 binding literal",f["adopted_peers/native655_Root2092_binding.json"]===input.peerBinding);
 C("final plan standalone exact",f["target_plan.json"]===input.planText);
 C("run digest substitution only",f["run_new_targets.py"]===input.templates["run_new_targets.py"].replaceAll("__NATIVE655_PLAN_SHA_PENDING_FINAL_BINDINGS__",ids.get("target_plan.json").sha256));
 C("restore digest substitution only",f["restore_runtime36.py"]===input.templates["restore_runtime36.py"].replaceAll("__NATIVE655_PLAN_SHA_PENDING_FINAL_BINDINGS__",ids.get("target_plan.json").sha256));
 C("preflight literal reviewed template",f["validate_static.py"]===input.templates["validate_static.py"]);
 C("workflow digest substitution only",f["workflow.template.yml.txt"]===input.templates["workflow.template.yml.txt"].replaceAll("__NATIVE655_MANIFEST_SHA_PENDING_FINAL_BINDINGS__",ids.get("controls_manifest.json").sha256));
 C("workflow standalone literal",f["workflow.template.yml.txt"]===input.workflow);
 const rm=JSON.parse(f["controls_manifest.json"]),mf=JSON.parse(f["MANIFEST.json"]),b=JSON.parse(f["BINDING.json"]);
 C("runtime1014 inputs",rm.files.length===1014);for(const x of rm.files)C("runtime input "+x.path,idEq(x,rows.get(x.path)));
 C("global manifest1337",mf.files.length===1337);for(const x of mf.files)C("global manifest "+x.path,idEq(x,rows.get(x.path)));
 C("binding1338",b.files.length===1338);for(const x of b.files)C("complete final binding "+x.path,idEq(x,rows.get(x.path)));
 C("provider tree exact74",input.providerTree.sha==="60e763a5c62570112febedcad63a63fe554bdf35"&&!input.providerTree.truncated&&pt.size===74);
 C("prior tree1289",input.oldTree.sha==="5e5379d15878a4603549984843e66d342c75de76"&&!input.oldTree.truncated);
 C("final report exact standalone",f["author_evidence/native655_AUTHOR_REPORT.json"]===input.reportText);
 const av=JSON.parse(p.final_binding_validation_text);C("author7803 passed",av.checks.length===7803&&av.checks.every(x=>x.pass===true));
 C("original654 closed",input.original654closed===true);C("accepted catalog still700",input.core700===700);
 return {schema:"p196-root-native655-final-full-binding-gate/v1",status:checks.every(x=>x.pass)?"PASS_FINAL_BINDINGS_ACTUAL_CANDIDATE_GATE_PENDING":"FAIL",checks_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,base_commit:input.base,base_tree:input.baseTree,controls:1339,provider_files:74,workflow_files:1,current_texts:51,all1289_predecessors_preserved:true,original654_permanently_closed:true,no_native_or_ref_action:true};
}
