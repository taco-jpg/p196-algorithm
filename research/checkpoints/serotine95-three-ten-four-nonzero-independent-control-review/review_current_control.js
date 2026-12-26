function stable(value) {
 if (Array.isArray(value)) return "["+value.map(stable).join(",")+"]";
 if (value && typeof value==="object") return "{"+Object.keys(value).sort().map(k=>JSON.stringify(k)+":"+stable(value[k])).join(",")+"}";
 return JSON.stringify(value);
}
function same(a,b){return stable(a)===stable(b);}
function assignment(source,name){
 const matches=[...source.matchAll(new RegExp("^"+name+"\\s*=\\s*","gm"))];
 if(matches.length!==1)throw Error("assignment occurrence "+name);
 const pos=matches[0].index+matches[0][0].length;
 let end=pos,depth=0,quote=false,escape=false;
 for(;end<source.length;end++){
  const c=source[end];
  if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
  if(c==='"'){quote=true;continue;}
  if(c==="["||c==="{")depth++;
  if(c==="]"||c==="}"){depth--;if(depth===0){end++;break;}}
  if(depth===0&&c==="\n")break;
 }
 return JSON.parse(source.slice(pos,end).trim());
}
function forward(source,patches,reverse=false){
 const steps=reverse?[...patches].reverse():patches;
 for(const p of steps){
  const a=reverse?p.after:p.before,b=reverse?p.before:p.after;
  if(typeof a!=="string"||!a||source.split(a).length!==2)throw Error("non-unique full substitution: "+p.reason);
  source=source.replace(a,b);
 }
 return source;
}
function explicitArguments(rawType){
 let pos=0;const names=[];
 while(pos<rawType.length){
  while(/\s/.test(rawType[pos]||"")&&pos<rawType.length)pos++;
  if(rawType[pos]===":")return names;
  if(rawType[pos]!=="(")throw Error("unsupported explicit binder at "+pos);
  const start=++pos;let depth=1,colon=-1;
  for(;pos<rawType.length&&depth;pos++){
   if(rawType[pos]==="(")depth++;
   else if(rawType[pos]===")")depth--;
   else if(rawType[pos]===":"&&depth===1&&colon<0)colon=pos;
  }
  if(depth||colon<0)throw Error("unbalanced or untyped binder");
  const ns=rawType.slice(start,colon).trim().split(/\s+/);
  if(ns.some(x=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("nonliteral binder");
  names.push(...ns);
 }
 throw Error("missing result separator");
}
function fullAudit(source,audit,module,parse){
 const pub=parse(source).filter(x=>!x.private);
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(pub.length!==examples.length)throw Error("public/audit cardinality");
 return pub.map((p,n)=>{
  const start=examples[n].index+7,sep=audit.indexOf(":=",start);
  if(sep<0)throw Error("missing example body");
  let end=examples[n+1]?.index??audit.length;
  const nextCommand=audit.slice(sep+2,end).search(/^(?:#print|end\b)/m);
  if(nextCommand>=0)end=sep+2+nextCommand;
  const rawAudit=audit.slice(start,sep);
  const body=audit.slice(sep+2,end).trim().replace(/^by\s+exact\s+/,"");
  return {endpoint:module+"."+p.name,raw_public_type:p.raw_type,raw_audit_type:rawAudit,arguments:explicitArguments(p.raw_type),application:body,source_declaration:p.text};
 });
}
function semanticChanges(before,after,path=[]){
 if(same(before,after))return [];
 if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){
  return [...new Set([...Object.keys(before),...Object.keys(after)])].flatMap(k=>semanticChanges(before[k],after[k],path.concat(k)));
 }
 return [{path,before,after}];
}
function trimmedMap(x){return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v.trim()]));}


function constructExpectedThree(sources,baselineProject,prefix,H,P,stable,fullAudit){
 const targets=sources.map((r,n)=>{
  const peer=JSON.parse(r.peer_origin.content),module=peer.module,name=module.split(".").pop(),full=fullAudit(r.source.content,r.audit.content,module,P);
  const prints=text=>(text.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice("#print axioms ".length));
  const sourcePrints=prints(r.source.content),auditPrints=prints(r.audit.content),imports=(r.source.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),s=H(r.source.content),a=H(r.audit.content),rp=H(r.peer_origin.content);
  return {module,endpoints:full.map(x=>x.endpoint),source_origin_commit:r.source.commit,source_origin_path:r.source.path,source_path:prefix+"/sources/"+name+".lean.txt",source_bytes:s.bytes,source_sha256:s.sha256,source_git_blob:s.git_blob,audit_origin_commit:r.audit.commit,audit_origin_path:r.audit.path,audit_path:prefix+"/sources/ImportedAudit"+(n+1)+".lean.txt",audit_bytes:a.bytes,audit_sha256:a.sha256,audit_git_blob:a.git_blob,imports,source_axiom_commands:sourcePrints,audit_axiom_commands:auditPrints,source_axiom_namespace:module,source_axiom_resolved_endpoints:sourcePrints.map(x=>x.includes(".")?x:module+"."+x),explicit_imported_types:full.length,original_source_review:{commit:r.peer_origin.commit,path:r.peer_origin.path,bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob,local_file:"reviews/"+name+".COMBINED_REVIEW.json"},source_or_audit_edited:false};
 });
 const inventory={schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:3,new_endpoint_count:3,modules:targets.map((t,n)=>{
  const full=fullAudit(sources[n].source.content,sources[n].audit.content,t.module,P),v={module:t.module,endpoints:t.endpoints,full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}};
  for(const x of full){v.full_public_types[x.endpoint]=x.raw_public_type.trim();v.full_expanded_types[x.endpoint]=x.raw_audit_type.trim();v.raw_public_types[x.endpoint]=x.raw_public_type;v.raw_expanded_types[x.endpoint]=x.raw_audit_type;}return v;
 })};
 const project=JSON.parse(baselineProject),prior=project.new_modules.map(x=>x.module);
 project.new_module_count=3;project.new_endpoint_count=3;project.new_native_stages=9;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(targets.map(t=>t.module));
 const edges={};for(const[name,imports]of Object.entries(project.project_edges))if(!prior.includes(name))edges[name]=imports;for(const t of targets)edges[t.module]=t.imports;project.project_edges=edges;
 const inventoryText=JSON.stringify(inventory,null,2)+"\n",projectText=JSON.stringify(project,null,2)+"\n";
 const order=project.project_order,topological=Object.entries(project.project_edges).every(([module,deps])=>deps.every(dep=>order.indexOf(dep)>=0&&order.indexOf(dep)<order.indexOf(module)));
 return {targets,descriptor:H(stable(targets)).sha256,inventory:{content:inventoryText,pin:H(inventoryText)},project:{content:projectText,pin:H(projectText)},topological,counts:{new_module_count:3,new_endpoint_count:3,new_native_stages:9,old_module_count:6}};
}

function reconstructExpectedThreeExecutable(old,oldWorkflow,oldTargets,e,H,assignment,forward){
 const frames=[],add=(reason,before,after)=>frames.push({reason,before,after}),lit=(name,value)=>name+"="+JSON.stringify(value,null,1);
 add("fixed module and endpoint description",'"""Inactive five new modules/full-nine successor with six original import-only modules."""','"""Inactive three new modules/full-three successor with six original import-only modules."""');
 add("fixed current scope schema",'assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-five-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-three-scope-v1"');
 for(const[name,value]of [["EXPECTED_MODULES",e.targets.map(x=>x.module)],["EXPECTED_ENDPOINTS",e.targets.flatMap(x=>x.endpoints)],["TARGET_DESCRIPTOR_SHA",e.descriptor]])add("exact current "+name,lit(name,assignment(old,name)),lit(name,value));
 const bp=assignment(old,"INPUT_PINS"),ap=JSON.parse(JSON.stringify(bp));
 for(const [name,x]of [["PROJECT_CLOSURE.json",e.project],["FULL_TYPE_INVENTORY.json",e.inventory]])ap[name]={bytes:x.pin.bytes,sha256:x.pin.sha256};
 add("only closure and complete-type pins",lit("INPUT_PINS",bp),lit("INPUT_PINS",ap));
 const oldReviews=new Set(oldTargets.map(x=>x.original_source_review.local_file)),newReviews=e.targets.map(x=>x.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const before=assignment(old,name),first=before.findIndex(x=>oldReviews.has(x));if(first<0)throw Error("Missing baseline review list");const after=before.flatMap((x,n)=>n===first?newReviews:oldReviews.has(x)?[]:[x]);add("current genuine review paths in "+name,lit(name,before),lit(name,after));}
 const countFrames=[
 ['assert scope["new_module_count"]==5 and scope["new_endpoint_count"]==9','assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==3'],
 ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==15','assert scope["old_module_count"]==6 and scope["new_native_stages"]==9'],
 ['assert review["new_module_count"]==5 and review["new_endpoint_count"]==9','assert review["new_module_count"]==3 and review["new_endpoint_count"]==3'],
 ['assert review["old_module_count"]==6 and review["new_native_stages"]==15','assert review["old_module_count"]==6 and review["new_native_stages"]==9'],
 ['assert project["old_module_count"]==6 and project["new_module_count"]==5','assert project["old_module_count"]==6 and project["new_module_count"]==3'],
 ['assert project["new_endpoint_count"]==9 and project["new_native_stages"]==15','assert project["new_endpoint_count"]==3 and project["new_native_stages"]==9'],
 ['assert index in (0,1,2,3,4)','assert index in (0,1,2)'],
 ['assert len(self.receipts)==15 and len(self.accepted)==5','assert len(self.receipts)==9 and len(self.accepted)==3'],
 ['"modules":self.accepted,"endpoint_count":9,"explicit_imported_types":9','"modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3'],
 ['"strict_compilations":5,"official_same_object_replays":5,"native_processes":15','"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'],
 ['for index in range(1,6):','for index in range(1,4):']
 ];countFrames.forEach(([before,after],n)=>add("exact 3/3/9 cardinality "+n,before,after));
 const workflowFrames=[
 {reason:"workflow display title",before:"name: Verify Serotine95 five new affine consumers with nine complete endpoints",after:"name: Verify Serotine95 three new affine consumers with three complete endpoints"},
 {reason:"workflow display review step",before:"Check five reviewed modules, nine endpoints and six original imports",after:"Check three reviewed modules, three endpoints and six original imports"},
 {reason:"workflow display audit step",before:"Five strict compiles, official same-object replays and nine-type imported audits",after:"Three strict compiles, official same-object replays and three-type imported audits"}
 ];
 const controller=forward(old,frames),workflow=forward(oldWorkflow,workflowFrames);
 if(forward(controller,frames,true)!==old||forward(workflow,workflowFrames,true)!==oldWorkflow)throw Error("Expected executable inverse mismatch");
 return {controller:{content:controller,pin:H(controller),frames},workflow:{content:workflow,pin:H(workflow),frames:workflowFrames},baseline_controller:H(old),baseline_workflow:H(oldWorkflow),production_invocations:0};
}

function reviewControls(i,H,regions){
 const out=[],add=(name,value)=>out.push({name,pass:!!value}),run=(name,fn)=>{try{add(name,fn());}catch(e){out.push({name,pass:false,error:String(e.message||e)});}};
 const j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,B=i.baseline;
 const scope=j(F["scope.json"]),contract=j(F["CONTROL_REVIEW_CONTRACT.json"]),d=j(C["CONTROL_DELTA.json"]),fb=j(C["FUNCTION_BINDINGS.json"]),project=j(C["PROJECT_CLOSURE.json"]),bp=j(B.roles.project_closure),peer=j(B.peer),ready=j(F["READINESS.json"]);
 const control=C["prepare_affine_nine_consumers_gate.py"].content,old=B.roles.controller.content,wf=C["research-serotine95-affine-nine-consumers.yml.txt"].content,owf=B.roles.workflow.content;
 const modules=scope.targets.map(t=>t.module),eps=scope.targets.flatMap(t=>t.endpoints);
 for(const [name,r] of [...Object.entries(C).map(([k,v])=>["current/"+k,v]),...Object.entries(F).map(([k,v])=>["final/"+k,v]),...Object.entries(B.roles).map(([k,v])=>["baseline/"+k,v]),["baseline/peer",B.peer],["baseline/scope",B.scope],["baseline/types",B.types],["baseline/contract",B.contract],["prior/result",i.prior_result]]){
  run("complete authenticated text "+name,()=>pin(H(r.content),r.pin)&&H(r.content).git_blob===r.sha);
 }
 add("exact three module order",same(modules,i.expected_targets.map(x=>x.module)));
 add("exact independently reconstructed targets",same(scope.targets,i.expected_targets));
 add("exact 1/1/1 full endpoint partition",same(scope.targets.map(t=>t.endpoints.length),[1,1,1])&&eps.length===3&&new Set(eps).size===3);
 add("whole target descriptor",H(stable(scope.targets)).sha256===c.descriptor&&assignment(control,"TARGET_DESCRIPTOR_SHA")===c.descriptor);
 add("controller complete modules",same(assignment(control,"EXPECTED_MODULES"),modules));
 add("controller complete endpoints",same(assignment(control,"EXPECTED_ENDPOINTS"),eps));
 add("scope and contract exact 3/3/9/6",Object.entries(c.expected_counts).every(([k,v])=>scope[k]===v&&contract[k]===v));
 add("standard schema and required status",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 add("immutable reviewed/source binding",contract.reviewed_commit===c.core&&contract.source_snapshot===c.core&&scope.source_commit===c.core&&ready.source_commit===c.core);
 add("core documentary fields previously pending",j(C["CONTROL_REVIEW_CONTRACT.json"]).reviewed_commit===null&&j(C["CONTROL_REVIEW_CONTRACT.json"]).source_snapshot===null&&j(C["scope.json"]).source_commit===null);
 add("scope inactive and approvals null",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&ready.activation_allowed===false&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null);
 add("no accepted proof reruns or collateral work",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false&&scope.pending119_dependencies.length===0);
 add("same reserved branch",scope.activation_branch===j(B.scope).activation_branch&&assignment(control,"BRANCH")===assignment(old,"BRANCH"));
 add("source review preservation contract",contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0&&scope.target_sources_unchanged===true);
 add("actual genuine baseline identity",B.peer.commit===c.baseline_peer&&peer.reviewed_commit===c.baseline_core&&peer.final_documentary_commit===c.baseline_final&&peer.schema===contract.required_schema&&peer.status===contract.required_status&&peer.checks_failed===0&&peer.blockers.length===0);
 add("actual baseline report whole pin",pin(H(B.peer.content),d.baseline.genuine_peer)&&d.baseline.genuine_peer.commit===c.baseline_peer);
 add("exact nineteen controller and three workflow frames",d.controller.patches.length===19&&d.workflow.patches.length===3);
 for(const [kind,baselineText,currentText]of [["controller",old,control],["workflow",owf,wf]]){
  const expected=i.expected_executable[kind];
  run(kind+" independent complete reconstruction",()=>forward(baselineText,expected.frames)===expected.content&&expected.content===currentText&&pin(H(expected.content),expected.pin));
  run(kind+" independent complete inverse",()=>forward(currentText,expected.frames,true)===baselineText);
  add(kind+" all actual frames equal independent required semantics",same(d[kind].patches.map(x=>[x.before,x.after]),expected.frames.map(x=>[x.before,x.after])));
 }
 for(const [kind,a,b] of [["controller",old,control],["workflow",owf,wf]]){
  run(kind+" complete forward",()=>forward(a,d[kind].patches)===b);
  run(kind+" complete inverse",()=>forward(b,d[kind].patches,true)===a);
  add(kind+" complete actual pin claims",pin(H(a),d[kind].before)&&pin(H(b),d[kind].after));
  for(let n=0;n<d[kind].patches.length;n++)add(kind+" actual patch occurrence "+n,a.includes(d[kind].patches[n].before)&&b.includes(d[kind].patches[n].after));
 }
 add("workflow executable lines unchanged",wf.split("\n").filter(x=>!x.trimStart().startsWith("name:")&&!x.trimStart().startsWith("- name:")).join("\n")===owf.split("\n").filter(x=>!x.trimStart().startsWith("name:")&&!x.trimStart().startsWith("- name:")).join("\n"));
 const br=regions(old),cr=regions(control);
 add("exact thirty-five regions",br.length===35&&cr.length===35&&same(br.map(x=>[x.name,x.kind]),cr.map(x=>[x.name,x.kind]))&&same(cr.map(x=>[x.name,x.kind]),fb.controller.regions.map(x=>[x.name,x.kind])));
 for(let n=0;n<cr.length;n++){const a=br[n],b=cr[n],cl=fb.controller.regions[n];add("complete region "+b.name,pin(H(a.body),cl.before)&&pin(H(b.body),cl.after)&&(a.body===b.body)===cl.unchanged);}
 const callables=cr.filter(x=>x.kind==="def"&&!x.name.startsWith("NativeGate.stage.")),closures=cr.filter(x=>x.name.startsWith("NativeGate.stage.")),changed=callables.filter(x=>br.find(b=>b.name===x.name).body!==x.body).map(x=>x.name);
 add("only five count-bound callable changes",same(changed,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
 add("twenty-seven of thirty-two callables unchanged",callables.length===32&&changed.length===5&&fb.callables===32&&fb.unchanged_callables===27);
 add("both cleanup closures unchanged",closures.length===2&&closures.every(x=>br.find(b=>b.name===x.name).body===x.body)&&fb.all_nested_closures_unchanged===true);
 for(const name of ["native_limits","child_limits","observed_axioms","NativeGate.stage","NativeGate.require_integrity","NativeGate.sources","NativeGate.objects","NativeGate.direct_dependencies","restore_original_imports","prepare","execute"]){
  add("hardened region preserved "+name,cr.find(x=>x.name===name).body===br.find(x=>x.name===name).body);
 }
 run("every callable difference is the recorded binding/count edit",()=>cr.filter(x=>x.kind==="def").every(x=>{const a=br.find(b=>b.name===x.name).body;return forward(a,d.controller.patches.filter(p=>a.includes(p.before)))===x.body;}));
 const pins=assignment(control,"INPUT_PINS"),opins=assignment(old,"INPUT_PINS");
 add("only project and full-type executable pins change",same(Object.keys(pins),Object.keys(opins))&&Object.keys(pins).filter(k=>!same(pins[k],opins[k])).sort().join("|")==="FULL_TYPE_INVENTORY.json|PROJECT_CLOSURE.json");
 for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"])add("current full input hash "+name,pins[name].bytes===H(C[name].content).bytes&&pins[name].sha256===H(C[name].content).sha256);
 const oldPeers=j(B.scope).targets.map(t=>t.original_source_review.local_file),newPeers=scope.targets.map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const now=assignment(control,name),before=assignment(old,name),first=before.indexOf(oldPeers[0]);const wanted=before.slice(0,first).concat(newPeers,before.slice(first+oldPeers.length));add(name+" whole protected file list exact outside genuine peers",first>=0&&same(before.slice(first,first+oldPeers.length),oldPeers)&&same(now,wanted)&&new Set(now).size===now.length);add(name+" all three genuine peers included exactly once",newPeers.length===3&&newPeers.every(p=>now.filter(x=>x===p).length===1));}
 const ex=cr.find(x=>x.name==="NativeGate.execute").body,co=cr.find(x=>x.name==="collect").body;
 add("truthful accepted 3/3/9 receipt summary",ex.includes("assert len(self.receipts)==9 and len(self.accepted)==3")&&ex.includes('"endpoint_count":3,"explicit_imported_types":3')&&ex.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9')&&ex.includes("self.receipts[-3:]"));
 add("all three imported audit sources collected",co.includes("for index in range(1,4):")&&!co.includes("range(1,6)"));
 add("strict flags and resource limits unchanged",["FLAGS=","CAP=","BUDGET=","ALLOWED="].every(prefix=>control.split("\n").find(x=>x.startsWith(prefix))===old.split("\n").find(x=>x.startsWith(prefix)))&&control.includes("warningAsError=true")&&control.includes("Elab.async=false"));
 const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
 add("exact eight roles",same(Object.keys(contract.roles).sort(),Object.keys(roles).sort()));
 for(const [role,name] of Object.entries(roles)){
  const r=C[name]||B.roles[role],h=H(r.content),m=i.current.directory.find(x=>x.name===name),bm=B.directory.find(x=>x.name===name);
  add("current role complete hash and Git metadata "+role,pin(h,contract.roles[role])&&contract.roles[role].path===c.prefix+"/"+name&&m?.sha===h.git_blob&&m?.size===h.bytes);
  add("baseline role authentic peer binding "+role,pin(H(B.roles[role].content),peer[role])&&bm?.sha===H(B.roles[role].content).git_blob);
  if(!["controller","workflow","project_closure"].includes(role))add("unchanged role "+role,m?.sha===bm?.sha&&m?.size===bm?.size);
 }
 const grafts=j(B.roles.original_graft_bindings).grafts,sub=i.current.directory.find(x=>x.name==="original-members"),osub=B.directory.find(x=>x.name==="original-members");
 add("111 unchanged full graft declarations",grafts.length===111&&new Set(grafts.map(x=>x.path)).size===111&&contract.roles.original_graft_bindings.git_blob===peer.original_graft_bindings.git_blob);
 add("actual original member subtree unchanged",sub?.sha===osub?.sha&&sub?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 for(const g of grafts.filter(x=>!x.path.startsWith("original-members/"))){const m=i.current.directory.find(x=>x.name===g.path),bm=B.directory.find(x=>x.name===g.path);add("actual original root graft "+g.path,!!m&&!!bm&&m.sha===g.git_blob&&bm.sha===g.git_blob&&m.size===g.bytes&&bm.size===g.bytes);}
 const rd=j(C["RESTORATION_DELTA.json"]);
 add("restoration no substitution/intake/replay",rd.substitutions.length===0&&rd.whole_source_unchanged===true&&rd.all_six_original_bindings_unchanged===true&&rd.grafts_unchanged===111&&rd.new_intake===0&&rd.new_old_native_calls===0);
 add("old six complete dependency records unchanged",same(project.old_modules,bp.old_modules)&&project.old_module_count===6&&same(project.old_modules.map(x=>x.module),assignment(control,"EXPECTED_OLD_MODULES")));
 add("exact new project closure",same(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&project.new_module_count===3&&project.new_endpoint_count===3&&project.new_native_stages===9);
 add("old six then new three and no unselected dependency",same(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 add("all new imports topologically bound",scope.targets.every(t=>same(project.project_edges[t.module],t.imports)&&t.imports.every(d=>project.project_order.indexOf(d)>=0&&project.project_order.indexOf(d)<project.project_order.indexOf(t.module))));
 add("all old import edges preserved",project.old_modules.every(t=>same(project.project_edges[t.module],bp.project_edges[t.module])));
 return {checks:out,changed_callables:changed};
}

function reviewSources(i,H,parse){
 const out=[],add=(name,value)=>out.push({name,pass:!!value}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,scope=j(F["scope.json"]),iv=j(C["FULL_TYPE_INVENTORY.json"]),api=j(C["SOURCE_API_BINDINGS.json"]),project=j(C["PROJECT_CLOSURE.json"]);
 const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},explicit_argument_counts:{}},details=[];
 add("three inventory and source-API records",iv.new_module_count===3&&iv.new_endpoint_count===3&&iv.modules.length===3&&api.targets.length===3);
 for(let n=0;n<3;n++){
  const t=scope.targets[n],r=i.selected[n],p=j(r.peer),full=fullAudit(r.source.content,r.audit.content,t.module,parse),v=iv.modules[n],a=api.targets[n],name=t.module.split(".").pop();
  for(const role of ["source","audit","peer","peer_origin"])add(name+" complete authenticated "+role,pin(H(r[role].content),r[role].pin)&&H(r[role].content).git_blob===r[role].sha);
  for(const role of ["source","audit"]){
   const h=H(r[role].content),origin=p[role];
   add(name+" "+role+" exact genuine origin and current copy",h.bytes===t[role+"_bytes"]&&h.sha256===t[role+"_sha256"]&&h.git_blob===t[role+"_git_blob"]&&pin(h,origin)&&origin.commit===t[role+"_origin_commit"]&&origin.path===t[role+"_origin_path"]&&r[role].path===t[role+"_path"]);
   add(name+" "+role+" explicit API origin",pin(h,a[role+"_origin"])&&a[role+"_origin"].commit===origin.commit&&a[role+"_origin"].path===origin.path);
  }
  const q=t.original_source_review;
  add(name+" genuine report at exact immutable origin",r.peer.content===r.peer_origin.content&&r.peer_origin.commit===q.commit&&r.peer_origin.path===q.path&&pin(H(r.peer.content),q)&&same(q,a.source_review));
  add(name+" exact source-review schema and paired scope",p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.reviewed_commit===t.source_origin_commit&&t.audit_origin_commit===t.source_origin_commit&&p.module===t.module&&same(p.endpoints,t.endpoints));
  add(name+" genuine no-blocker source status with native pending",p.checks_failed===0&&p.blockers.length===0&&p.native_acceptance===false&&p.full_expanded_audit_matches_public_type_byte_for_byte===true);
  add(name+" source and audit unedited by preparer",t.source_or_audit_edited===false);
  const imports=[...r.source.content.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),aimps=[...r.audit.content.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  add(name+" direct import closure",same(imports,t.imports)&&imports.every(x=>project.old_modules.some(y=>y.module===x)||scope.targets.slice(0,n).some(y=>y.module===x)));
  add(name+" audit imports only current target",same(aimps,[t.module]));
  add(name+" source options and no source escape",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>r.source.content.includes("set_option "+x))&&!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(r.source.content));
  const sp=[...r.source.content.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]),ap=[...r.audit.content.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]);
  add(name+" exact source and audit axiom commands",same(sp,t.source_axiom_commands)&&same(ap,t.endpoints)&&same(t.audit_axiom_commands,ap)&&same(sp.map(x=>x.includes(".")?x:t.module+"."+x),t.endpoints));
  add(name+" source axiom namespace placement",r.source.content.includes("namespace "+t.module)&&r.source.content.lastIndexOf("#print axioms")<r.source.content.lastIndexOf("end "+t.module)&&t.source_axiom_namespace===t.module&&same(t.source_axiom_resolved_endpoints,t.endpoints));
  add(name+" full endpoint inventory order",v.module===t.module&&a.module===t.module&&same(v.endpoints,t.endpoints)&&same(a.endpoints,t.endpoints)&&same(full.map(x=>x.endpoint),t.endpoints)&&t.explicit_imported_types===t.endpoints.length);
  for(const x of full){
   const ep=x.endpoint;maps.raw_public_types[ep]=x.raw_public_type;maps.raw_expanded_types[ep]=x.raw_audit_type;maps.full_public_types[ep]=x.raw_public_type.trim();maps.full_expanded_types[ep]=x.raw_audit_type.trim();maps.explicit_argument_counts[ep]=x.arguments.length;
   add(ep+" complete public and audit trimmed type equality",x.raw_public_type.trim()===x.raw_audit_type.trim());
   add(ep+" exact full explicit audit application",x.application.split(/\s+/).join(" ")===[ep,...x.arguments].join(" "));
   add(ep+" genuine exact caller count",p.explicit_argument_counts[ep]===x.arguments.length);
   if(p.argument_order)add(ep+" genuine explicit argument order",same(p.argument_order[ep],x.arguments));
   for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add(ep+" literal "+k+" equals inventory API and genuine peer",maps[k][ep]===v[k][ep]&&maps[k][ep]===a[k][ep]&&maps[k][ep]===p[k][ep]);
   details.push({module:t.module,endpoint:ep,argument_count:x.arguments.length,arguments:x.arguments,raw_source_bytes:H(x.raw_public_type).bytes,raw_audit_bytes:H(x.raw_audit_type).bytes,trimmed_type_bytes:H(x.raw_public_type.trim()).bytes,audit_application:x.application});
  }
 }
 add("exact three ordered whole type maps",Object.keys(maps.full_public_types).length===3&&same(Object.keys(maps.full_public_types),scope.targets.flatMap(x=>x.endpoints)));
 add("all three source authors disclosed",api.authorship.source_authors.length===3&&same(api.authorship.source_authors.map(x=>x.module),scope.targets.map(t=>t.module))&&api.authorship.source_authors.every(x=>typeof x.author==="string"&&x.author.length>0));
 add("all three actual assigned genuine peers retained",i.selected.every((x,n)=>x.peer_origin.commit===i.expected_sources[n].peer_origin.commit&&x.peer_origin.path===i.expected_sources[n].peer_origin.path&&x.peer_origin.content===i.expected_sources[n].peer_origin.content));
 add("no source-mathematical reapproval by control preparer",api.mathematical_review_reexecution===false&&api.preparer_source_edit===false&&api.authorship.mathematical_review_reexecution===false&&api.authorship.no_source_author_is_substituted_for_the_selected_genuine_source_peer===true);
 return {checks:out,type_details:details,...maps};
}

function reviewSelectedDependencies(i,H,parse){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),scope=JSON.parse(i.publication.files["scope.json"].content),project=JSON.parse(i.current.files["PROJECT_CLOSURE.json"].content);
 const expected=["P196.Actual196NongrowthAdjacency.TenFourFiveAffineIncomingProfile","P196.Actual196NongrowthAdjacency.NineFourteenZeroObstruction","P196.Actual196NongrowthAdjacency.TenFourFiveNonzeroGrowingIncomingProfile"];
 add("current three-module topological order",same(scope.targets.map(t=>t.module),expected));
 add("consumer imports exactly both prior new providers",same(scope.targets[2].imports,expected.slice(0,2)));
 add("both providers directly import only Foundation",scope.targets.slice(0,2).every(t=>same(t.imports,["P196.Foundations.LychrelDigitSums"])));
 const balanced=s=>{const stack=[],match={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==match[c])return false;}return stack.length===0;};
 for(let n=0;n<3;n++){
  const r=i.selected[n],full=fullAudit(r.source.content,r.audit.content,expected[n],parse),p=JSON.parse(r.peer.content);
  add("balanced current full source and audit type "+n,full.length===1&&balanced(full[0].raw_public_type)&&balanced(full[0].raw_audit_type));
  add("exact current explicit caller count "+n,full.length===1&&full[0].arguments.length===[13,9,13][n]);
  add("actual current peer complete direct imports "+n,same(p.direct_imports||p.imports,scope.targets[n].imports));
 }
 add("no selected dependency precedes its providers",project.project_order.indexOf(expected[2])>project.project_order.indexOf(expected[0])&&project.project_order.indexOf(expected[2])>project.project_order.indexOf(expected[1]));
 add("accepted previous five modules excluded from current targets",i.prior_result&&JSON.parse(i.prior_result.content).accepted.every(m=>!expected.includes(m.module)));
 const rs=new Function(i.helpers.python_regions+"\nreturn pythonRegions;")()(i.current.files["prepare_affine_nine_consumers_gate.py"].content),by=n=>rs.find(x=>x.name===n).body;
 const dd=by("NativeGate.direct_dependencies"),ex=by("NativeGate.execute"),stage=by("NativeGate.stage"),integrity=by("NativeGate.require_integrity");
 add("new provider import requires completed expanded audit",dd.includes('assert module in self.accepted, "new import has not completed its own expanded audit"')&&dd.indexOf("assert module in self.accepted")<dd.indexOf("result[module]=self.produced[module]"));
 add("each stage binds direct dependencies before child process",stage.indexOf("direct=self.direct_dependencies(target)")>=0&&stage.indexOf("direct=self.direct_dependencies(target)")<stage.indexOf("subprocess.Popen"));
 add("provider accepted map follows compile replay audit and integrity",ex.indexOf('self.stage(index,"compile",target)')<ex.indexOf('self.stage(index,"replay",target)')&&ex.indexOf('self.stage(index,"replay",target)')<ex.indexOf('self.stage(index,"audit",target)')&&ex.indexOf('self.stage(index,"audit",target)')<ex.indexOf("self.require_integrity()")&&ex.indexOf("self.require_integrity()")<ex.indexOf("self.accepted[module]=accepted"));
 add("produced provider object hashes remain checked",integrity.includes("for module,pin in self.produced.items():")&&integrity.includes('check(CONTEXT/module_path(module,".olean"),pin["sha256"],pin["bytes"])'));
 return {checks};
}
function reviewCoreMetadata(i,H,parse){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,B=i.baseline,scope=j(C["scope.json"]),manifest=j(C["PREPARATION_MANIFEST.json"]),bb=j(C["BASELINE_BINDINGS.json"]),md=j(C["METADATA_DELTA.json"]),lineage=j(C["NATIVE_ATTEMPT_LINEAGE.json"]),prior=j(i.prior_result),reach=j(C["REACHABILITY_REQUIREMENTS.json"]),obs=j(C["PRESERVED_PREPARER_OBSERVATIONS.json"]),counts={new_modules:3,new_endpoints:3,new_stages:9,old_imports:6};
 add("actual immutable core tree and ordered four parents",i.current.metadata.sha===c.core&&i.current.metadata.tree.sha===c.core_tree&&same(i.current.metadata.parents.map(x=>x.sha),c.core_parents)&&c.core_parents.length===4);
 add("actual successful FIVE inactive base is first parent",c.core_parents[0]===c.base&&i.prior_result.commit===c.base&&manifest.preparation_evidence_base===c.base&&bb.actual_base===c.base&&i.ancestry_metadata[c.base].tree.sha===manifest.preparation_evidence_tree);
 const ancestry=(descendant,ancestor)=>{const seen=new Set(),todo=[descendant];while(todo.length){const x=todo.pop();if(x===ancestor)return true;if(seen.has(x))continue;seen.add(x);for(const p of i.ancestry_metadata[x]?.parents||[])todo.push(p.sha);}return false;};
 const finals=["5c11cff5a48af9d22382f8699f5b65e08028eb7f","62f8f688e1d0a423abc957ad3b3fdda1ce951586","911f86e960d5cf6cf68be9d6833bd0a14c49fca0"];
 add("all three genuine source finals are actual direct parents",same(c.core_parents.slice(1),finals));
 for(let n=0;n<3;n++){add("actual source report reachable through final "+n,ancestry(c.core,i.expected_sources[n].peer_origin.commit));add("actual current paired source reachable transitively "+n,ancestry(c.core,i.expected_sources[n].source.commit));}
 add("failed seven-parent plan is distinguishable from actual four-parent publication",reach.planned_additional_core_parents.length===6&&manifest.additional_ancestry.length===6&&!same(manifest.additional_ancestry,c.core_parents.slice(1))&&reach.independently_observed_source_ancestry.explicit_source_pair_parents_required.length===3);
 add("both future current control reviews required as activation ancestors",reach.activation_policy.require_both_current_control_reviews_as_ancestors===true&&reach.current_control_review_commits_pending===true&&manifest.actual_control_ancestry_required_before_activation===true);
 add("executed baseline and both genuine controls correctly bound",manifest.baseline_core===c.baseline_core&&manifest.baseline_final===c.baseline_final&&bb.reviewed_core===c.baseline_core&&bb.documentary_final===c.baseline_final&&pin(H(B.peer.content),bb.genuine_control)&&pin(H(B.root_peer.content),bb.genuine_root_control)&&j(B.root_peer).reviewed_commit===c.baseline_core&&j(B.root_peer).checks_failed===0);
 const bindings=j(C["three-ten-nine-consumer-baseline/EXECUTED_SOURCE_AND_CONTROL_BINDINGS.json"]),executed=j(C["three-ten-nine-consumer-baseline/EXECUTED_SCOPE.json"]),saved=j(C["three-ten-nine-consumer-baseline/SAVED_SUCCESS_SCOPE.json"]);
 add("actual executed scope and type records preserved",bindings.core===c.baseline_core&&bindings.final===c.baseline_final&&same(bindings.scope,executed)&&same(bindings.full_types,j(B.types)));
 add("saved actual scope compact hash verified without rerunning parser",H(JSON.stringify(executed)).sha256===prior.supplied_scope_compact_json_sha256);
 add("saved actual complete-type compact hash verified without rerunning parser",H(JSON.stringify(bindings.full_types)).sha256===prior.supplied_full_types_compact_json_sha256);
 add("executed scope selects exact reviewed prior five targets",same(executed.targets,j(B.scope).targets)&&executed.source_commit===c.baseline_core&&executed.new_module_count===5&&executed.new_endpoint_count===9&&executed.new_native_stages===15&&executed.old_module_count===6);
 add("executed prior source and control review pins match genuine reports",executed.root_control_review.commit===bb.genuine_root_control.commit&&executed.independent_control_review.commit===bb.genuine_control.commit&&pin(H(B.root_peer.content),executed.root_control_review)&&pin(H(B.peer.content),executed.independent_control_review));
 add("exact saved original run head job attempt",same(prior.identity,{head:"e85edc08c3d53786d1a8d8bfe6e9f0383862a930",run_id:52008764955,job_id:160805931608,run_attempt:1}));
 add("actual531/0 full5 full9 fifteen-stage success",prior.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&prior.checks_passed===531&&prior.checks_failed===0&&prior.full_cohort_native_acceptance===true&&prior.accepted_module_count===5&&prior.accepted_endpoint_count===9&&prior.native_stage_count===15&&prior.blockers.length===0);
 add("complete accepted prior partition has no failure or unattempted member",same(prior.partition,{accepted:j(B.scope).targets.map(x=>x.module),failed:[],incomplete_unaccepted:[],unattempted:[]}));
 for(let n=0;n<5;n++){const m=prior.accepted[n],t=j(B.scope).targets[n];add("saved accepted member exact source and complete endpoint binding "+n,m.module===t.module&&m.source_sha256===t.source_sha256&&m.source_bytes===t.source_bytes&&same(m.endpoints,t.endpoints)&&m.explicit_imported_types===t.endpoints.length&&m.source_commit===prior.identity.head&&m.original_source_packet_commit===c.baseline_core);add("saved accepted member all three stages and unchanged old context "+n,m.status==="STANDALONE_ACCEPTED_MODULE"&&m.stage_receipts.length===3&&m.stage_receipts.every(x=>x.status==="PASS")&&m.old_module_builds===0&&m.old_module_replays===0&&m.canonical_verifier_invoked===false&&m.ledger_written===false);}
 add("whole saved original receipt and lineage provenance pinned",pin(H(i.prior_result.content),bb.saved_original_acceptance)&&bb.saved_original_acceptance.commit===c.base&&bb.saved_original_acceptance.path===i.prior_result.path&&pin(H(i.prior_result.content),lineage.prior)&&lineage.prior.commit===c.base&&lineage.prior.path===i.prior_result.path);
 add("complete original success data retained in lineage",same(lineage.prior.identity,prior.identity)&&same(lineage.prior.partition,prior.partition)&&same(lineage.prior.accepted,prior.accepted)&&lineage.prior.full_cohort_native_acceptance===true&&lineage.prior.checks_passed===531&&lineage.prior.checks_failed===0);
 add("separate saved-success summary no fabricated diagnostic",pin(H(i.prior_result.content),saved.saved_result)&&saved.status===prior.status&&saved.checks_passed===531&&saved.checks_failed===0&&same(saved.partition,prior.partition)&&saved.actual_accepted_module_count===5&&saved.actual_accepted_endpoint_count===9&&saved.native_stage_count===15&&saved.source_error_excerpt_present===false);
 add("all39 accepted exclusions are exact and disjoint",same(lineage.known_accepted_targets_excluded,i.expected_accepted)&&i.expected_accepted.length===39&&new Set(i.expected_accepted).size===39&&i.expected_accepted.every(x=>!scope.targets.some(t=>t.module===x)));
 add("only actual newly accepted five added to prior34 exclusions",same(i.expected_accepted.slice(0,34),j(B.core_files["NATIVE_ATTEMPT_LINEAGE.json"]).known_accepted_targets_excluded)&&same(i.expected_accepted.slice(34),prior.partition.accepted));
 add("successor exact order counts and paired origins",same(lineage.successor.modules,scope.targets.map(x=>x.module))&&same(lineage.successor.counts,counts)&&same(lineage.successor.source_pairs,scope.targets.map(x=>({module:x.module,source:x.source_origin_commit,audit:x.audit_origin_commit})))&&lineage.successor.native_status==="UNATTEMPTED");
 add("no acquisition or accepted proof replay credited",lineage.accepted_proof_reexecutions===0&&lineage.original_requests===0&&lineage.native_actions===0);
 add("manifest original partition and39 exclusions actual",manifest.known_accepted_targets_excluded===39&&manifest.actual_prior_accepted_modules===5&&manifest.actual_prior_accepted_endpoints===9&&same(manifest.actual_prior_failed,[])&&same(manifest.actual_prior_unattempted,[]));
 add("manifest exact counts unchanged original imports grafts and peers",same(manifest.counts,counts)&&manifest.old_imports===6&&manifest.old_grafts===111&&manifest.source_review_count===3&&same(manifest.genuine_source_reports,scope.targets.map(t=>t.original_source_review)));
 const before={"scope.json":B.scope,"CONTROL_REVIEW_CONTRACT.json":B.contract,"PROJECT_CLOSURE.json":B.roles.project_closure,"FULL_TYPE_INVENTORY.json":B.types,"SOURCE_API_BINDINGS.json":B.core_files["SOURCE_API_BINDINGS.json"],"NATIVE_ATTEMPT_LINEAGE.json":B.core_files["NATIVE_ATTEMPT_LINEAGE.json"]};
 add("six whole preparation metadata replacement frames",md.frames.length===6&&same(md.frames.map(x=>x.path.slice(c.prefix.length+1)).sort(),Object.keys(before).sort()));
 for(const f of md.frames){const n=f.path.slice(c.prefix.length+1);add("actual complete metadata forward inverse "+n,f.before===before[n].content&&f.after===C[n].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin)&&f.full_forward_replacement===true&&f.full_inverse_replacement===true);}
 for(const r of bb.actual_base_equalities){const m=i.current.base_directory.find(x=>x.name===r.name);add("actual inactive base metadata "+r.name,r.current_inactive_commit===c.base&&r.exact===true&&m?.sha===r.git_blob&&m?.size===r.bytes);}
 add("fourteen exact baseline metadata equalities",bb.actual_base_equalities.length===14&&bb.original_member_subtree_unchanged==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&bb.unchanged_grafts===111);
 const metadata=[...i.current.directory,...Object.values(i.current.subdirectories).flat()],records=[...Object.values(C),...i.selected.flatMap(r=>[r.source,r.audit,r.peer])],lookup=new Map(records.map(r=>[r.path,r]));
 add("actual core delta precisely24 modifications and39 additions",i.current.base_to_core.files.length===63&&i.current.base_to_core.files.filter(x=>x.status==="modified").length===24&&i.current.base_to_core.files.filter(x=>x.status==="added").length===39);
 for(const f of i.current.base_to_core.files){const r=lookup.get(f.filename),m=metadata.find(x=>x.path===f.filename);add("complete actual changed text "+f.filename.slice(c.prefix.length+1),f.filename.startsWith(c.prefix+"/")&&!!r&&pin(H(r.content),r.pin)&&m?.sha===r.pin.git_blob&&m?.size===r.pin.bytes);}
 add("no active workflow or unrelated source path mutated",i.current.base_to_core.files.every(f=>f.filename.startsWith(c.prefix+"/")&&!f.filename.startsWith(".github/")));
 const copies={"COMBINED_CONTROL_REVIEW.json":B.peer,"ROOT_CONTROL_REVIEW.json":B.root_peer,"CONTROL_REVIEW_CONTRACT.json":B.contract,"FULL_TYPE_INVENTORY.json":B.types,"PROJECT_CLOSURE.json":B.roles.project_closure,"prepare_affine_nine_consumers_gate.py":B.roles.controller,"research-serotine95-affine-nine-consumers.yml.txt":B.roles.workflow,"scope.json":B.scope,"ORIGINAL_ACCEPTANCE.json":i.prior_result};
 for(const [name,r]of Object.entries(copies))add("complete baseline copy exact "+name,C[c.baseline_subdirectory+"/"+name].content===r.content);
 add("prior unadvertised-report ancestry review preserved",pin(H(C[c.baseline_subdirectory+"/ANCESTRY_CONTROL_REVIEW.json"].content),bb.current_ancestry_review)&&bb.current_ancestry_review.commit==="ad4e19601adf5054784f4a852f459171bf040310"&&same(reach.previous_ancestry_review,bb.current_ancestry_review));
 add("conservative publication failure observations retained",obs.superseded_old_provider_pair==="53d296e9c92cee368cd59ed8de22092559aba526"&&obs.corrected_provider_pair===scope.targets[0].source_origin_commit&&obs.earlier_stage_caller_scanner.initial_failed===1&&obs.earlier_stage_caller_scanner.corrected_failed===0&&obs.earlier_stage_caller_scanner.current_source_unchanged_by_this_scanner===true&&obs.runtime_digest_projection.first_matches===false&&obs.runtime_digest_projection.other_projection.scope_binding_equal===true&&obs.runtime_digest_projection.source_proof_or_runtime_execution===false);
 const author=j(C["AUTHOR_CHECKS.json"]),serial=j(C["preparation/SERIALIZED_REPRODUCTION.json"]);
 add("actual335 author checks recorded separately without credit duplication",author.passed===335&&author.failed===0&&author.checks.length===335&&author.checks.every(x=>x.pass===true)&&manifest.author_checks.passed===335&&manifest.author_checks.failed===0);
 add("author thirteen-part reconstruction retained without production",serial.parts===13&&serial.exact_complete_files===39&&serial.checks_passed===335&&serial.checks_failed===0&&serial.checks_byte_equal===true&&serial.complete_generated_files_byte_equal===true&&serial.descriptor===c.descriptor&&Object.values(serial.operations).every(x=>x===0));
 add("manifest fixed region count bounds",manifest.controller_substitutions===19&&manifest.workflow_substitutions===3&&manifest.total_regions===35&&manifest.unchanged_regions===29&&manifest.whole_callables===32&&manifest.unchanged_callables===27&&manifest.nested_closures===2&&manifest.unchanged_nested_closures===2);
 add("all preparation operations zero and approvals unavailable",Object.values(manifest.operations).every(x=>x===0)&&Object.values(author.operations).every(x=>x===0)&&manifest.activation_allowed===false&&manifest.current_controls.root===null&&manifest.current_controls.independent===null);
 return {checks,accepted_targets_excluded:i.expected_accepted,source_frames:0,metadata_frames:6,actual_core_changed_paths:63};
}
function reviewFinalPublication(i,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,fd=j(F["FINAL_BINDING_DELTA.json"]),am=j(F["PUBLICATION_ANCESTRY_AMENDMENT.json"]),cr=j(F["CORE_READBACK_RECEIPT.json"]),receipt=j(F["PUBLICATION_READBACK.json"]),scope=j(F["scope.json"]),contract=j(F["CONTROL_REVIEW_CONTRACT.json"]),manifest=j(F["PREPARATION_MANIFEST.json"]),reach=j(F["REACHABILITY_REQUIREMENTS.json"]);
 add("actual binding commit tree sole core parent",i.publication.binding_metadata.sha===c.binding&&i.publication.binding_metadata.tree.sha===c.binding_tree&&same(i.publication.binding_metadata.parents.map(x=>x.sha),[c.core]));
 add("actual final commit tree sole binding parent",i.publication.final_metadata.sha===c.final&&i.publication.final_metadata.tree.sha===c.final_tree&&same(i.publication.final_metadata.parents.map(x=>x.sha),[c.binding]));
 const expectedPaths=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","REACHABILITY_REQUIREMENTS.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PUBLICATION_ANCESTRY_AMENDMENT.json"].map(n=>c.prefix+"/"+n).sort();
 add("actual binding exactly seven modifications and one documentary addition",i.publication.core_to_binding.files.length===8&&i.publication.core_to_binding.files.filter(x=>x.status==="modified").length===7&&i.publication.core_to_binding.files.filter(x=>x.status==="added").length===1&&same(i.publication.core_to_binding.files.map(x=>x.filename).sort(),expectedPaths)&&same(fd.expected_core_to_binding_paths.slice().sort(),expectedPaths));
 add("actual final only receipt replacement",i.publication.binding_to_final.files.length===1&&i.publication.binding_to_final.files[0].filename===c.prefix+"/PUBLICATION_READBACK.json"&&i.publication.binding_to_final.files[0].status==="modified"&&receipt.final_child_scope.only_changed_path===c.prefix+"/PUBLICATION_READBACK.json"&&receipt.final_child_scope.source_controller_workflow_audit_review_changes===0);
 add("final receipt actual immutable path hash",i.publication.final_directory.find(x=>x.name==="PUBLICATION_READBACK.json").sha===H(F["PUBLICATION_READBACK.json"].content).git_blob&&F["PUBLICATION_READBACK.json"].path_metadata_bound===true);
 const primary=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","REACHABILITY_REQUIREMENTS.json"];
 const whitelist={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit","additional_ancestry","publication_plan_amendment","original_additional_ancestry_plan","actual_source_pair_ancestry_paths"],"REACHABILITY_REQUIREMENTS.json":["independently_observed_source_ancestry.explicit_source_pair_parents_required","independently_observed_source_ancestry.qualification","independently_observed_source_ancestry.actual_source_pair_ancestry_paths","planned_additional_core_parents","activation_policy.source_pair_direct_parents_required","activation_policy.source_pair_ancestors_required","actual_core_commit","actual_core_tree","actual_parent_order","publication_plan_amendment"]};
 function differences(a,b,path=[],hasA=true,hasB=true){if(hasA===hasB&&same(a,b))return [];if(hasA&&hasB&&a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b))return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>differences(a[k],b[k],path.concat(k),Object.prototype.hasOwnProperty.call(a,k),Object.prototype.hasOwnProperty.call(b,k)));return [{path,before_present:hasA,after_present:hasB,before:hasA?a:null,after:hasB?b:null}];}
 function applyChanges(value,changes,reverse=false){const out=JSON.parse(JSON.stringify(value));for(const x of changes){const p=x.path.slice(),key=p.pop();let parent=out;for(const k of p)parent=parent[k];const present=reverse?x.before_present:x.after_present;if(present)parent[key]=reverse?x.before:x.after;else delete parent[key];}return out;}
 add("five complete frames twenty presence-aware leaves",fd.primary_documentary_files===5&&fd.changed_json_leaves===20&&fd.frames.length===5&&same(fd.frames.map(x=>x.path.slice(c.prefix.length+1)),primary));
 let leaves=0;
 for(const f of fd.frames){
  const n=f.path.slice(c.prefix.length+1),a=JSON.parse(f.before),b=JSON.parse(f.after),changes=differences(a,b);leaves+=changes.length;
  add("literal complete before and after frame "+n,f.before===C[n].content&&f.after===F[n].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin));
  add("only authorized named documentary leaves "+n,same(changes,f.changes)&&same(changes.map(x=>x.path.join(".")),whitelist[n]));
  add("complete JSON forward and inverse "+n,JSON.stringify(applyChanges(a,changes),null,2)+"\n"===f.after&&JSON.stringify(applyChanges(b,changes,true),null,2)+"\n"===f.before&&f.full_forward_exact===true&&f.full_inverse_exact===true);
 }
 add("actual changed leaf sum exactly twenty",leaves===20);
 add("all six null-to-core snapshot bindings exact",scope.source_commit===c.core&&contract.reviewed_commit===c.core&&contract.source_snapshot===c.core&&j(F["READINESS.json"]).source_commit===c.core&&manifest.source_commit===c.core&&manifest.reviewed_commit===c.core);
 add("two inherited receipt complete replacements retained",fd.receipt_file_replacements.length===2&&same(fd.receipt_file_replacements.map(x=>x.path.slice(c.prefix.length+1)).sort(),["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].sort()));
 for(const r of fd.receipt_file_replacements){const n=r.path.slice(c.prefix.length+1);add("whole inherited receipt before bytes and origin "+n,r.core_origin===c.core&&C[n].commit===c.core&&C[n].path===r.path&&r.before_text===C[n].content&&pin(H(r.before_text),r.before_pin));}
 add("new amendment and core receipt pins exact",pin(H(F["PUBLICATION_ANCESTRY_AMENDMENT.json"].content),fd.new_ancestry_amendment_pin)&&pin(H(F["CORE_READBACK_RECEIPT.json"].content),fd.new_core_readback_receipt_pin)&&pin(H(F["PUBLICATION_ANCESTRY_AMENDMENT.json"].content),receipt.publication_amendment));
 add("no runtime source or review byte edits in final amendment",fd.source_audit_review_controller_workflow_changes===0&&am.runtime_and_source_bytes_changed===false&&am.ref_actions===0);
 add("actual four-parent plan is truthful rather than claimed seven-parent completion",am.original_seven_parent_plan_fulfilled===false&&am.actual_required_source_and_review_ancestry_fulfilled===true&&am.prior_direct_seven_parent_plan.length===7&&same(am.actual_parent_order,c.core_parents)&&same(receipt.actual_core_metadata.parents.map(x=>x.sha),c.core_parents)&&receipt.source_pair_direct_parent_plan_fulfilled===false&&receipt.source_pair_and_review_ancestry_fulfilled===true);
 const chains=am.actual_parent_chains;
 add("three actual source-to-review parent paths preserve exact endpoints",chains.length===3&&chains.every((path,n)=>path[0]===c.core_parents[n+1]&&path[1]===i.expected_sources[n].peer_origin.commit&&path.at(-1)===i.expected_sources[n].source.commit));
 for(const path of chains)for(let n=0;n+1<path.length;n++)add("independently observed actual ancestry edge "+path[n]+" -> "+path[n+1],i.ancestry_metadata[path[n]]?.parents.some(p=>p.sha===path[n+1]));
 add("twelve complete actual commit records bound",am.git_commit_metadata.length===12&&new Set(am.git_commit_metadata.map(x=>x.commit)).size===12);
 for(const x of am.git_commit_metadata){const m=i.ancestry_metadata[x.commit];add("complete amendment Git metadata "+x.commit,!!m&&same(x.metadata,m));}
 add("manifest and reachability explicitly replace direct parents with verified ancestry",same(manifest.additional_ancestry,c.core_parents.slice(1))&&same(manifest.original_additional_ancestry_plan,am.prior_direct_seven_parent_plan.slice(1))&&same(manifest.actual_source_pair_ancestry_paths,chains)&&same(reach.independently_observed_source_ancestry.actual_source_pair_ancestry_paths,chains)&&same(reach.independently_observed_source_ancestry.explicit_source_pair_parents_required,[])&&reach.activation_policy.source_pair_direct_parents_required===false&&reach.activation_policy.source_pair_ancestors_required===true);
 add("current binding identifies actual core tree and parent order",reach.actual_core_commit===c.core&&reach.actual_core_tree===c.core_tree&&same(reach.actual_parent_order,c.core_parents)&&manifest.publication_plan_amendment==="PUBLICATION_ANCESTRY_AMENDMENT.json"&&reach.publication_plan_amendment==="PUBLICATION_ANCESTRY_AMENDMENT.json");
 add("both new current control review finals still required before activation",am.current_control_review_approvals_still_pending===true&&am.current_control_review_finals_must_be_actual_activation_ancestors===true&&reach.activation_policy.require_both_current_control_reviews_as_ancestors===true&&reach.current_control_review_commits_pending===true);
 add("failed publication requests retained without returned commit",am.publication_history.observations.length===4&&am.publication_history.observations.every(x=>x.returned_commit===null)&&am.publication_history.original_plan_fulfilled===false&&am.publication_history.authorized_amendment.actor==="Root"&&am.publication_history.authorized_amendment.source_and_executable_tree_unchanged===true&&am.publication_history.actual_core===c.core&&am.publication_history.ref_actions===0);
 for(const f of am.complete_documentary_frames){const n=f.path.slice(c.prefix.length+1),frame=fd.frames.find(x=>x.path===f.path);add("amendment complete policy frame "+n,!!frame&&f.before===frame.before&&f.after===frame.after&&same(f.changes,frame.changes));}
 const inputManifest=j(C["preparation/THREE_TEN_NINE_INPUTS_MANIFEST.json"]),texts=inputManifest.parts.map(p=>C["preparation/"+p.file].content),whole=texts.join(""),authorInput=JSON.parse(whole);
 add("all thirteen actual serialized author input parts complete",inputManifest.parts.length===13&&inputManifest.parts.every((p,n)=>pin(H(texts[n]),p)&&p.character_end-p.character_start===texts[n].length&&(n===0?p.character_start===0:p.character_start===inputManifest.parts[n-1].character_end)));
 add("complete author input remains pinned historical plan",pin(H(whole),inputManifest.whole)&&pin(H(whole),am.core_serialized_inputs_preserved_as_historical_prepublication_plan)&&same(authorInput.identity.additional_publication_parents,am.prior_direct_seven_parent_plan.slice(1))&&authorInput.activation_ancestry_policy.source_pair_direct_parents_required===true);
 const policySources={"Complete core input: identity.additional_publication_parents":authorInput.identity.additional_publication_parents,"Complete core input: source_ancestry_evidence.explicit_source_pair_parents_required":authorInput.source_ancestry_evidence.explicit_source_pair_parents_required,"Complete core input: activation_ancestry_policy.source_pair_direct_parents_required":authorInput.activation_ancestry_policy.source_pair_direct_parents_required,"Complete core input: source_ancestry_evidence.qualification":authorInput.source_ancestry_evidence.qualification};
 add("all four superseded serialized policy fields preserved exactly",am.explicit_policy_fields_superseded.length===4&&am.explicit_policy_fields_superseded.every(x=>Object.prototype.hasOwnProperty.call(policySources,x.location)&&same(x.before,policySources[x.location])));
 add("core complete read receipt binds actual source/tree",cr.source_core===c.core&&cr.source_core_tree===c.core_tree&&cr.complete_read_count===64&&cr.complete_text_reads.length===64&&cr.all_complete_texts_exact===true);
 const coreByPath=new Map([...Object.values(C),...i.selected.flatMap(s=>[s.source,s.audit,s.peer])].map(r=>[r.path,r])),coreMeta=[...i.current.directory,...Object.values(i.current.subdirectories).flat()];
 for(const r of cr.complete_text_reads){const x=coreByPath.get(r.path),m=coreMeta.find(x=>x.path===r.path);add("author declared complete core version actually bound "+r.path.slice(c.prefix.length+1),r.commit===c.core&&!!x&&pin(H(x.content),r)&&m?.sha===r.git_blob&&m?.size===r.bytes&&r.complete_text_equal===true&&r.pins_equal===true&&r.path_metadata_bound===true);}
 add("final receipt exact64 core and8 binding versions",receipt.core_full_reads===64&&receipt.binding_full_reads===8&&receipt.complete_file_version_read_count===72&&receipt.complete_file_version_reads.length===72&&receipt.all_complete_readbacks_exact===true);
 add("same64 complete core receipts preserved",cr.complete_text_reads.every(r=>r.path===c.prefix+"/"+r.relative_path)&&same(receipt.complete_file_version_reads.filter(r=>r.commit===c.core),cr.complete_text_reads.map(({relative_path,...r})=>r)));
 for(const r of receipt.complete_file_version_reads.filter(r=>r.commit===c.binding)){const n=r.path.slice(c.prefix.length+1),x=F[n],m=i.publication.binding_directory.find(x=>x.path===r.path);add("actual complete binding version "+n,!!x&&pin(H(x.content),r)&&m?.sha===r.git_blob&&m?.size===r.bytes&&r.complete_text_equal===true&&r.pins_equal===true&&r.path_metadata_bound===true);}
 add("final receipt actual core binding identities",receipt.required_reviewed_commit===c.core&&receipt.source_snapshot===c.core&&receipt.core_tree===c.core_tree&&receipt.documentary_binding===c.binding&&receipt.documentary_binding_tree===c.binding_tree);
 add("final receipt actual contract and fixed scope",pin(H(F["CONTROL_REVIEW_CONTRACT.json"].content),receipt.current_contract)&&same(receipt.counts,{new_modules:3,new_endpoints:3,new_native_stages:9,old_modules:6,old_grafts:111,accepted_exclusions:39})&&receipt.target_descriptor_sha256===c.descriptor);
 add("final all34 documentary author checks preserve original30",fd.documentary_checks.length===30&&fd.documentary_checks.every(x=>x.pass===true)&&receipt.final_documentary_checks.passed===34&&receipt.final_documentary_checks.failed===0&&receipt.final_documentary_checks.checks.length===34&&receipt.final_documentary_checks.checks.every(x=>x.pass===true));
 add("returned-text reproduction separate335 author checks",cr.returned_text_reproduction.checks_passed===335&&cr.returned_text_reproduction.checks_failed===0&&cr.returned_text_reproduction.full_readbacks===64&&cr.returned_text_reproduction.production_controller_executed===false&&same(cr.returned_text_reproduction,receipt.returned_text_reproduction));
 add("exact core path count and no payload reads",receipt.actual_core_path_count===63&&cr.metadata_checks.exact_gate_delta.changed_files===63&&cr.metadata_checks.exact_gate_delta.original_members_unchanged===true&&cr.original_graft_payloads_read===0&&cr.source_and_audit_edited===false&&cr.production_controller_executed===false);
 add("final package inactive with all approvals and base unset",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&receipt.status_scope==="UNFROZEN"&&receipt.activation_base===null&&receipt.activation_allowed===false&&receipt.current_controls.root===null&&receipt.current_controls.independent===null&&fd.root_control_review===null&&fd.independent_control_review===null&&fd.activation_base===null&&Object.values(receipt.operations).every(x=>x===0)&&Object.values(cr.operations).every(x=>x===0));
 return {checks,final_documentary_frames:5,final_snapshot_and_ancestry_leaves:20,actual_core_parents:c.core_parents,source_pair_ancestry_paths:chains};
}

function verifyCurrentControl(i,H,parse,regions){
 const observed=i.config, reconstructed=constructExpectedThree(i.expected_sources,i.baseline.roles.project_closure.content,observed.prefix,H,parse,stable,fullAudit);
 const oldTargets=JSON.parse(i.baseline.scope.content).targets;
 const executable=reconstructExpectedThreeExecutable(i.baseline.roles.controller.content,i.baseline.roles.workflow.content,oldTargets,reconstructed,H,assignment,forward);
 const reconstruction=[],add=(name,pass)=>reconstruction.push({name,pass:!!pass});
 add("independent actual source descriptor reproduction",reconstructed.descriptor===observed.descriptor&&same(reconstructed.targets,i.expected_targets));
 add("complete independently reconstructed type inventory",reconstructed.inventory.content===i.current.files["FULL_TYPE_INVENTORY.json"].content&&same(reconstructed.inventory,i.expected_inventory));
 add("complete independently reconstructed project closure",reconstructed.project.content===i.current.files["PROJECT_CLOSURE.json"].content&&same(reconstructed.project,i.expected_project)&&reconstructed.topological);
 add("complete independently reconstructed controller",executable.controller.content===i.current.files["prepare_affine_nine_consumers_gate.py"].content&&same(executable.controller,i.expected_executable.controller));
 add("complete independently reconstructed workflow",executable.workflow.content===i.current.files["research-serotine95-affine-nine-consumers.yml.txt"].content&&same(executable.workflow,i.expected_executable.workflow));
 add("exact independently derived fixed counts",same(reconstructed.counts,observed.expected_counts));
 const v={...i,expected_targets:reconstructed.targets,expected_inventory:reconstructed.inventory,expected_project:reconstructed.project,expected_executable:executable};
 const controls=reviewControls(v,H,regions),sources=reviewSources(v,H,parse),dependencies=reviewSelectedDependencies(v,H,parse),metadata=reviewCoreMetadata(v,H,parse),publication=reviewFinalPublication(v,H);
 const sections=[["independent_reconstruction",{checks:reconstruction}],["controls",controls],["source_api",sources],["selected_dependency_order",dependencies],["core_metadata",metadata],["final_publication",publication]];
 const all=sections.flatMap(([section,r])=>r.checks.map(x=>({section,...x})));
 return {
  checks_passed:all.filter(x=>x.pass).length,checks_failed:all.filter(x=>!x.pass).length,checks:all,
  parts:Object.fromEntries(sections.map(([name,r])=>[name,{passed:r.checks.filter(x=>x.pass).length,failed:r.checks.filter(x=>!x.pass).length}])),
  changed_callables:controls.changed_callables,type_details:sources.type_details,
  full_public_types:sources.full_public_types,full_expanded_types:sources.full_expanded_types,
  raw_public_types:sources.raw_public_types,raw_expanded_types:sources.raw_expanded_types,
  explicit_argument_counts:sources.explicit_argument_counts,accepted_targets_excluded:metadata.accepted_targets_excluded,
  source_frames:metadata.source_frames,metadata_frames:metadata.metadata_frames,
  final_documentary_frames:publication.final_documentary_frames,final_snapshot_and_ancestry_leaves:publication.final_snapshot_and_ancestry_leaves,
  actual_core_parents:publication.actual_core_parents,source_pair_ancestry_paths:publication.source_pair_ancestry_paths,
  controller_frames:executable.controller.frames.length,workflow_frames:executable.workflow.frames.length,
  production_invocations:0,native_actions:0,original_actions:0,ref_actions:0,binary_reads:0
 };
}
