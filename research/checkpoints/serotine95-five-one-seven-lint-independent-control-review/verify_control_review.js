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


function reconstructFive(i,H,parse){
 const oldScope=JSON.parse(i.baseline.scope.content),targets=JSON.parse(JSON.stringify(oldScope.targets.slice(1)));
 const r=i.expected_sources[0],p=JSON.parse(r.peer_origin.content),t=targets[0];
 for(const role of ["source","audit"]){const z=p[role],h=H(r[role].content);t[role+"_origin_commit"]=z.commit;t[role+"_origin_path"]=z.path;t[role+"_bytes"]=h.bytes;t[role+"_sha256"]=h.sha256;t[role+"_git_blob"]=h.git_blob;}
 t.original_source_review={commit:r.peer_origin.commit,path:r.peer_origin.path,...H(r.peer_origin.content),local_file:t.original_source_review.local_file};
 targets.forEach((t,n)=>{t.audit_path=i.config.prefix+"/sources/ImportedAudit"+(n+1)+".lean.txt";});
 const descriptor=H(stable(targets)).sha256,modules=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints);
 const inventory={schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:5,new_endpoint_count:9,modules:targets.map((t,n)=>{
  const full=fullAudit(i.expected_sources[n].source.content,i.expected_sources[n].audit.content,t.module,parse),v={module:t.module,endpoints:t.endpoints,full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}};
  for(const x of full){v.full_public_types[x.endpoint]=x.raw_public_type.trim();v.full_expanded_types[x.endpoint]=x.raw_audit_type.trim();v.raw_public_types[x.endpoint]=x.raw_public_type;v.raw_expanded_types[x.endpoint]=x.raw_audit_type;}return v;
 })};
 const inventoryText=JSON.stringify(inventory,null,2)+"\n",project=JSON.parse(i.baseline.roles.project_closure.content),oldModules=project.new_modules.map(x=>x.module);
 project.new_module_count=5;project.new_endpoint_count=9;project.new_native_stages=15;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(modules);
 const edges={};for(const [name,value]of Object.entries(project.project_edges))if(!oldModules.includes(name))edges[name]=value;for(const t of targets)edges[t.module]=t.imports;project.project_edges=edges;
 const projectText=JSON.stringify(project,null,2)+"\n";
 const old=i.baseline.roles.controller.content,oldWorkflow=i.baseline.roles.workflow.content,frames=[];
 const add=(reason,before,after)=>frames.push({reason,before,after}),literal=(name,value)=>name+"="+JSON.stringify(value,null,1);
 add("fixed current module and endpoint description",'"""Inactive six new modules/full-ten successor with six original import-only modules."""','"""Inactive five new modules/full-nine successor with six original import-only modules."""');
 add("fixed current scope schema",'assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-six-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-five-scope-v1"');
 add("remove newly accepted Fourteen module",literal("EXPECTED_MODULES",assignment(old,"EXPECTED_MODULES")),literal("EXPECTED_MODULES",modules));
 add("remove newly accepted Fourteen endpoint",literal("EXPECTED_ENDPOINTS",assignment(old,"EXPECTED_ENDPOINTS")),literal("EXPECTED_ENDPOINTS",endpoints));
 add("exact current descriptor",literal("TARGET_DESCRIPTOR_SHA",assignment(old,"TARGET_DESCRIPTOR_SHA")),literal("TARGET_DESCRIPTOR_SHA",descriptor));
 const beforePins=assignment(old,"INPUT_PINS"),afterPins=JSON.parse(JSON.stringify(beforePins));
 for(const [name,txt]of [["PROJECT_CLOSURE.json",projectText],["FULL_TYPE_INVENTORY.json",inventoryText]]){const h=H(txt);afterPins[name]={bytes:h.bytes,sha256:h.sha256};}
 add("only new closure and complete-type pins",literal("INPUT_PINS",beforePins),literal("INPUT_PINS",afterPins));
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const before=assignment(old,name),removed=oldScope.targets[0].original_source_review.local_file;add("remove accepted source review from "+name,literal(name,before),literal(name,before.filter(x=>x!==removed)));}
 const counts=[
 ['assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==10','assert scope["new_module_count"]==5 and scope["new_endpoint_count"]==9'],
 ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==18','assert scope["old_module_count"]==6 and scope["new_native_stages"]==15'],
 ['assert review["new_module_count"]==6 and review["new_endpoint_count"]==10','assert review["new_module_count"]==5 and review["new_endpoint_count"]==9'],
 ['assert review["old_module_count"]==6 and review["new_native_stages"]==18','assert review["old_module_count"]==6 and review["new_native_stages"]==15'],
 ['assert project["old_module_count"]==6 and project["new_module_count"]==6','assert project["old_module_count"]==6 and project["new_module_count"]==5'],
 ['assert project["new_endpoint_count"]==10 and project["new_native_stages"]==18','assert project["new_endpoint_count"]==9 and project["new_native_stages"]==15'],
 ['assert index in (0,1,2,3,4,5)','assert index in (0,1,2,3,4)'],
 ['assert len(self.receipts)==18 and len(self.accepted)==6','assert len(self.receipts)==15 and len(self.accepted)==5'],
 ['"modules":self.accepted,"endpoint_count":10,"explicit_imported_types":10','"modules":self.accepted,"endpoint_count":9,"explicit_imported_types":9'],
 ['"strict_compilations":6,"official_same_object_replays":6,"native_processes":18','"strict_compilations":5,"official_same_object_replays":5,"native_processes":15'],
 ['for index in range(1,7):','for index in range(1,6):']
 ];counts.forEach(([before,after],n)=>add("exact 5/9/15 count binding "+n,before,after));
 const workflowFrames=[
 {reason:"workflow display title",before:"name: Verify Serotine95 six new affine consumers with ten complete endpoints",after:"name: Verify Serotine95 five new affine consumers with nine complete endpoints"},
 {reason:"workflow display review step",before:"Check six reviewed modules, ten endpoints and six original imports",after:"Check five reviewed modules, nine endpoints and six original imports"},
 {reason:"workflow display audit step",before:"Six strict compiles, official same-object replays and ten-type imported audits",after:"Five strict compiles, official same-object replays and nine-type imported audits"}
 ];
 const controller=forward(old,frames),workflow=forward(oldWorkflow,workflowFrames);
 return {targets,descriptor,inventory:{content:inventoryText,pin:H(inventoryText)},project:{content:projectText,pin:H(projectText)},executable:{baseline_core:i.config.baseline_core,controller:{content:controller,pin:H(controller),frames},workflow:{content:workflow,pin:H(workflow),frames:workflowFrames},template_note:"Only three workflow display labels differ."}};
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
 add("exact five module order",same(modules,i.expected_targets.map(x=>x.module)));
 add("exact independently reconstructed targets",same(scope.targets,i.expected_targets));
 add("exact 1/1/3/3/1 full endpoint partition",same(scope.targets.map(t=>t.endpoints.length),[1,1,3,3,1])&&eps.length===9&&new Set(eps).size===9);
 add("whole target descriptor",H(stable(scope.targets)).sha256===c.descriptor&&assignment(control,"TARGET_DESCRIPTOR_SHA")===c.descriptor);
 add("controller complete modules",same(assignment(control,"EXPECTED_MODULES"),modules));
 add("controller complete endpoints",same(assignment(control,"EXPECTED_ENDPOINTS"),eps));
 add("scope and contract exact 5/9/15/6",Object.entries(c.expected_counts).every(([k,v])=>scope[k]===v&&contract[k]===v));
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
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const now=assignment(control,name),before=assignment(old,name),first=before.indexOf(oldPeers[0]);const wanted=before.slice(0,first).concat(newPeers,before.slice(first+oldPeers.length));add(name+" whole protected file list exact outside genuine peers",first>=0&&same(before.slice(first,first+oldPeers.length),oldPeers)&&same(now,wanted)&&new Set(now).size===now.length);add(name+" all five genuine peers included exactly once",newPeers.length===5&&newPeers.every(p=>now.filter(x=>x===p).length===1));}
 const ex=cr.find(x=>x.name==="NativeGate.execute").body,co=cr.find(x=>x.name==="collect").body;
 add("truthful accepted 5/9/15 receipt summary",ex.includes("assert len(self.receipts)==15 and len(self.accepted)==5")&&ex.includes('"endpoint_count":9,"explicit_imported_types":9')&&ex.includes('"strict_compilations":5,"official_same_object_replays":5,"native_processes":15')&&ex.includes("self.receipts[-3:]"));
 add("all five imported audit sources collected",co.includes("for index in range(1,6):")&&!co.includes("range(1,4)"));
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
 add("exact new project closure",same(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&project.new_module_count===5&&project.new_endpoint_count===9&&project.new_native_stages===15);
 add("old six then new five and no unselected dependency",same(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 add("all new imports topologically bound",scope.targets.every(t=>same(project.project_edges[t.module],t.imports)&&t.imports.every(d=>project.project_order.indexOf(d)>=0&&project.project_order.indexOf(d)<project.project_order.indexOf(t.module))));
 add("all old import edges preserved",project.old_modules.every(t=>same(project.project_edges[t.module],bp.project_edges[t.module])));
 return {checks:out,changed_callables:changed};
}


function reviewSources(i,H,parse){
 const out=[],add=(name,value)=>out.push({name,pass:!!value}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,scope=j(F["scope.json"]),iv=j(C["FULL_TYPE_INVENTORY.json"]),api=j(C["SOURCE_API_BINDINGS.json"]),project=j(C["PROJECT_CLOSURE.json"]);
 const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},explicit_argument_counts:{}},details=[];
 add("five inventory and source-API records",iv.new_module_count===5&&iv.new_endpoint_count===9&&iv.modules.length===5&&api.targets.length===5);
 for(let n=0;n<5;n++){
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
  add(name+" direct import closure",same(imports,t.imports)&&imports.every(x=>project.old_modules.some(y=>y.module===x)));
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
 add("exact nine ordered whole type maps",Object.keys(maps.full_public_types).length===9&&same(Object.keys(maps.full_public_types),scope.targets.flatMap(x=>x.endpoints)));
 add("all five source authors disclosed",api.authorship.source_authors.length===5&&same(api.authorship.source_authors.map(x=>x.module),scope.targets.map(t=>t.module))&&api.authorship.source_authors.every(x=>typeof x.author==="string"&&x.author.length>0));
 add("all five actual assigned genuine peers retained",i.selected.every((x,n)=>x.peer_origin.commit===i.expected_sources[n].peer_origin.commit&&x.peer_origin.path===i.expected_sources[n].peer_origin.path&&x.peer_origin.content===i.expected_sources[n].peer_origin.content));
 add("no source-mathematical reapproval by control preparer",api.mathematical_review_reexecution===false&&api.preparer_source_edit===false&&api.authorship.mathematical_review_reexecution===false&&api.authorship.no_source_author_is_substituted_for_the_selected_genuine_source_peer===true);
 return {checks:out,type_details:details,...maps};
}


function reviewBinding(i,H,parse){
 const checks=[],add=(name,value)=>checks.push({name,pass:!!value}),run=(name,fn)=>{try{add(name,fn());}catch(e){checks.push({name,pass:false,error:String(e.message||e)});}};
 const j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,B=i.baseline,scope=j(F["scope.json"]),contract=j(F["CONTROL_REVIEW_CONTRACT.json"]),md=j(C["METADATA_DELTA.json"]),fd=j(F["FINAL_BINDING_DELTA.json"]),receipt=j(F["PUBLICATION_READBACK.json"]),cr=j(F["CORE_READBACK_RECEIPT.json"]),lineage=j(C["NATIVE_ATTEMPT_LINEAGE.json"]),prior=j(i.prior_result),repair=j(C["ONE_SEVEN_UNUSED_BINDER_REPAIR_BINDING.json"]),manifest=j(F["PREPARATION_MANIFEST.json"]),bb=j(C["BASELINE_BINDINGS.json"]);
 const counts={new_modules:5,new_endpoints:9,new_stages:15,old_imports:6},r0=i.selected[0];
 add("current core actual tree and full parent list",i.current.metadata.sha===c.core&&i.current.metadata.tree.sha===c.core_tree&&same(i.current.metadata.parents.map(x=>x.sha),c.core_parents));
 add("actual inactive b725 evidence parent",c.core_parents[0]===c.base&&i.prior_result.commit===c.base&&manifest.preparation_evidence_base===c.base&&bb.actual_base===c.base);
 add("executed ab773 baseline and genuine report retained",manifest.baseline_core===c.baseline_core&&manifest.baseline_final===c.baseline_final&&bb.reviewed_core===c.baseline_core&&bb.documentary_final===c.baseline_final&&pin(H(B.peer.content),bb.genuine_control)&&bb.genuine_control.commit===c.baseline_peer);
 add("complete genuine baseline root report copied",pin(H(B.root_peer.content),bb.genuine_root_control)&&j(B.root_peer).reviewed_commit===c.baseline_core&&j(B.root_peer).checks_failed===0);
 add("binding actual parent is reviewed core",i.publication.binding_metadata.sha===c.binding&&i.publication.binding_metadata.tree.sha===c.binding_tree&&i.publication.binding_metadata.parents[0].sha===c.core);
 add("receipt-only final actual parent and tree",i.publication.final_metadata.sha===c.final&&i.publication.final_metadata.tree.sha===c.final_tree&&same(i.publication.final_metadata.parents.map(x=>x.sha),[c.binding]));
 const calc=reconstructFive(i,H,parse);
 add("independent current descriptor reproducible",calc.descriptor===c.descriptor&&same(calc.targets,i.expected_targets));
 add("complete independently reconstructed full9 inventory",calc.inventory.content===C["FULL_TYPE_INVENTORY.json"].content&&calc.inventory.content===i.expected_inventory.content);
 add("complete independently reconstructed project closure",calc.project.content===C["PROJECT_CLOSURE.json"].content&&calc.project.content===i.expected_project.content);
 add("complete independent executable reconstruction",calc.executable.controller.content===C["prepare_affine_nine_consumers_gate.py"].content&&calc.executable.workflow.content===C["research-serotine95-affine-nine-consumers.yml.txt"].content);
 for(let n=0;n<5;n++)for(const role of ["source","audit"])add("exact actual selected paired file "+n+" "+role,i.selected[n][role].content===i.expected_sources[n][role].content);
 add("both current OneSeven origins equal actual paired1b5",repair.paired_source.commit==="1b5edc0520ff46bbb78056f43a3601fc9b119048"&&repair.paired_audit.commit===repair.paired_source.commit&&repair.paired_source.commit===scope.targets[0].source_origin_commit&&repair.paired_audit.commit===scope.targets[0].audit_origin_commit&&pin(H(r0.source.content),repair.paired_source)&&pin(H(r0.audit.content),repair.paired_audit));
 add("independent current R134 repair source review retained",repair.genuine_source_peer.commit==="9251e231f634aa15a9006c4ae115f43ee37cfec9"&&repair.genuine_source_peer.commit===r0.peer_origin.commit&&repair.genuine_source_peer.path===r0.peer_origin.path&&pin(H(r0.peer_origin.content),repair.genuine_source_peer)&&j(r0.peer).reviewer!=="/root/incoming_repair_gate");
 run("one complete private header forward inverse",()=>forward(i.repair_baseline.source.content,[repair.complete_private_header_frame])===r0.source.content&&forward(r0.source.content,[repair.complete_private_header_frame],true)===i.repair_baseline.source.content);
 run("one underscore raw author frame forward inverse",()=>forward(i.repair_baseline.source.content,[repair.author_delta.exact_forward_inverse_frame])===r0.source.content&&forward(r0.source.content,[repair.author_delta.exact_forward_inverse_frame],true)===i.repair_baseline.source.content);
 add("one byte only and all hypotheses retained",H(r0.source.content).bytes-H(i.repair_baseline.source.content).bytes===1&&repair.bytes_delta===1&&repair.complete_private_header_frame.after===repair.complete_private_header_frame.before.replace("(hx : x ≤ 18)","(_hx : x ≤ 18)"));
 add("full OneSeven audit unaltered",r0.audit.content===i.repair_baseline.audit.content);
 const pd=parse(i.repair_baseline.source.content),nd=parse(r0.source.content);
 add("all twelve source declaration names and order unchanged",pd.length===12&&nd.length===12&&same(pd.map(x=>[x.name,x.kind,x.private]),nd.map(x=>[x.name,x.kind,x.private])));
 add("other eleven complete declarations exact",nd.filter(x=>x.name!=="one_seven_second_scalar").every(x=>x.text===pd.find(y=>y.name===x.name).text));
 add("all complete public declarations and raw types preserved",same(pd.filter(x=>!x.private),nd.filter(x=>!x.private)));
 add("selected source edit is independently reviewed not reauthored by preparer",repair.native_acceptance===false&&repair.source_changed_by_preparer===false&&j(C["SOURCE_API_BINDINGS.json"]).authorship.source_authors[0].author.includes("Incoming")&&j(C["SOURCE_API_BINDINGS.json"]).authorship.source_authors[0].reviewer==="R134 /root/verification_access");
 add("complete author delta object preserved under actual pin",pin(H(JSON.stringify(repair.author_delta,null,2)+"\n"),repair.author_delta_pin)&&repair.author_delta_pin.commit==="d6fd55399507bf692e4fc6c40783bf79a597cd74");
 add("saved failure and diagnostics complete authentic pins",pin(H(i.prior_result.content),repair.actual_saved_failure)&&repair.actual_saved_failure.commit===c.base&&pin(H(i.diagnostic.content),repair.diagnostic)&&repair.diagnostic.commit===c.base);
 add("exact measured private unused binder diagnostic",i.diagnostic.content.includes("OneSevenSixCarryPortIncomingProfile.lean:115:19: error: unused variable `hx`")&&!/sorryAx|omega/.test(i.diagnostic.content));
 add("saved original run job attempt and activated head",same(prior.identity,{head:"5516874301f792bbc505349ecf2e1aed9a750829",run_id:52002580912,job_id:160786071035,run_attempt:1}));
 add("actual199/0 partial acceptance full1",prior.checks_passed===199&&prior.checks_failed===0&&prior.accepted_module_count===1&&prior.accepted_endpoint_count===1&&prior.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
 const partition={accepted:["P196.Actual196NongrowthAdjacency.FourteenThirteenNineIncomingProfile"],failed:["P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile"],incomplete_unaccepted:[],unattempted:scope.targets.slice(1).map(x=>x.module)};
 add("actual accepted failed and all four unattempted targets",same(prior.partition,partition));
 add("accepted Fourteen exact original three successful stages",prior.accepted.length===1&&prior.accepted[0].module===partition.accepted[0]&&prior.accepted[0].stage_receipts.length===3&&prior.accepted[0].stage_receipts.every(x=>x.status==="PASS")&&prior.accepted[0].explicit_imported_types===1&&prior.accepted[0].object.bytes===695496&&prior.accepted[0].object.sha256==="e45e3f783359fb8361e8e021062be519bbb72b92fc38395332f2eec3dcce9431");
 add("accepted source exact former selected first target",prior.accepted[0].source_sha256===JSON.parse(B.scope.content).targets[0].source_sha256&&prior.accepted[0].source_bytes===JSON.parse(B.scope.content).targets[0].source_bytes);
 add("actual full prior partition carried into lineage",pin(H(i.prior_result.content),lineage.prior)&&lineage.prior.commit===c.base&&same(lineage.prior.identity,prior.identity)&&same(lineage.prior.partition,prior.partition)&&same(lineage.prior.accepted,prior.accepted)&&lineage.prior.full_cohort_native_acceptance===false);
 add("exact34 accepted exclusions disjoint from selected targets",lineage.known_accepted_targets_excluded.length===34&&same(lineage.known_accepted_targets_excluded,i.expected_accepted)&&new Set(i.expected_accepted).size===34&&i.expected_accepted.every(x=>!scope.targets.some(t=>t.module===x)));
 add("only newly accepted Fourteen added to prior33 exclusions",same(i.expected_accepted.slice(0,-1),j(B.core_files["NATIVE_ATTEMPT_LINEAGE.json"]).known_accepted_targets_excluded)&&i.expected_accepted.at(-1)===partition.accepted[0]);
 add("successor order and paired sources exact",same(lineage.successor.modules,scope.targets.map(x=>x.module))&&same(lineage.successor.source_pairs,scope.targets.map(x=>({module:x.module,source:x.source_origin_commit,audit:x.audit_origin_commit})))&&same(lineage.successor.counts,counts));
 add("lineage has no new acquisition replay or native action",lineage.accepted_proof_reexecutions===0&&lineage.original_requests===0&&lineage.native_actions===0&&lineage.successor.native_status==="UNATTEMPTED");
 add("manifest current saved prior partition",manifest.actual_prior_accepted_modules===1&&manifest.actual_prior_accepted_endpoints===1&&same(manifest.actual_prior_failed,prior.partition.failed)&&same(manifest.actual_prior_unattempted,prior.partition.unattempted)&&manifest.known_accepted_targets_excluded===34);
 add("manifest exact5/full9/15 old6/111 and five genuine reviews",same(manifest.counts,counts)&&manifest.old_imports===6&&manifest.old_grafts===111&&manifest.source_review_count===5&&same(manifest.genuine_source_reports,scope.targets.map(x=>x.original_source_review)));
 const before={"scope.json":B.scope,"CONTROL_REVIEW_CONTRACT.json":B.contract,"PROJECT_CLOSURE.json":B.roles.project_closure,"FULL_TYPE_INVENTORY.json":B.types,"SOURCE_API_BINDINGS.json":B.core_files["SOURCE_API_BINDINGS.json"],"NATIVE_ATTEMPT_LINEAGE.json":B.core_files["NATIVE_ATTEMPT_LINEAGE.json"]};
 add("six complete preparation metadata frames",md.frames.length===6&&same(md.frames.map(x=>x.path.slice(c.prefix.length+1)).sort(),Object.keys(before).sort()));
 for(const f of md.frames){const n=f.path.slice(c.prefix.length+1);add("full metadata forward inverse "+n,f.before===before[n].content&&f.after===C[n].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin)&&f.full_forward_replacement===true&&f.full_inverse_replacement===true);}
 const primary=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json"],leaves={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]};
 add("four final complete frames six null-to-core leaves",fd.primary_documentary_files===4&&fd.changed_json_leaves===6&&fd.frames.length===4&&same(fd.frames.map(x=>x.path.slice(c.prefix.length+1)).sort(),primary.slice().sort()));
 for(const f of fd.frames){
  const n=f.path.slice(c.prefix.length+1),a=JSON.parse(f.before),b=JSON.parse(f.after),changes=semanticChanges(a,b);
  add("actual complete documentary frame "+n,f.before===C[n].content&&f.after===F[n].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin));
  add("only literal null-to-core snapshot leaves "+n,same(changes,f.changes)&&same(changes.map(x=>x.path.join(".")),leaves[n])&&changes.every(x=>x.path.length===1&&x.before===null&&x.after===c.core));
  for(const x of changes){a[x.path[0]]=x.after;b[x.path[0]]=x.before;}
  add("full documentary forward inverse "+n,JSON.stringify(a,null,2)+"\n"===f.after&&JSON.stringify(b,null,2)+"\n"===f.before&&f.full_forward_exact===true&&f.full_inverse_exact===true);
 }
 add("two full inherited receipt replacements",fd.receipt_file_replacements.length===2&&same(fd.receipt_file_replacements.map(x=>x.path.slice(c.prefix.length+1)).sort(),["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].sort()));
 for(const r of fd.receipt_file_replacements){const n=r.path.slice(c.prefix.length+1);add("actual inherited receipt complete bytes "+n,r.core_origin.commit===c.core&&r.core_origin.path===r.path&&r.before_text===C[n].content&&pin(H(r.before_text),r.before_pin)&&i.current.directory.find(x=>x.name===n).sha===H(r.before_text).git_blob);}
 add("new full core receipt pin matches bound declaration",pin(H(F["CORE_READBACK_RECEIPT.json"].content),fd.new_core_readback_receipt_pin));
 const expectedPaths=primary.concat(["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"]).map(n=>c.prefix+"/"+n).sort();
 add("actual Git comparison exactly six documentary modifications",i.publication.core_to_binding.files.length===6&&i.publication.core_to_binding.files.every(x=>x.status==="modified")&&same(i.publication.core_to_binding.files.map(x=>x.filename).sort(),expectedPaths)&&same(fd.expected_core_to_binding_paths.slice().sort(),expectedPaths));
 add("actual Git comparison final receipt-only replacement",i.publication.binding_to_final.files.length===1&&i.publication.binding_to_final.files[0].filename===c.prefix+"/PUBLICATION_READBACK.json"&&i.publication.binding_to_final.files[0].status==="modified"&&receipt.receipt_only_child===true);
 add("no production or source changes after executable core",fd.source_audit_review_controller_workflow_changes===0&&receipt.no_source_audit_review_or_executable_change_after_core===true);
 add("core and final receipt exact immutable identities",cr.source_core===c.core&&cr.source_core_tree===c.core_tree&&receipt.source_core===c.core&&receipt.source_core_tree===c.core_tree&&receipt.documentary_binding===c.binding&&receipt.binding_tree===c.binding_tree&&receipt.required_reviewed_commit===c.core&&receipt.required_source_snapshot===c.core);
 add("63 core plus six binding complete versions before final receipt",cr.complete_read_count===63&&cr.complete_text_reads.length===63&&receipt.core_complete_readbacks.length===63&&same(receipt.core_complete_readbacks,cr.complete_text_reads)&&receipt.binding_complete_readbacks.length===6&&receipt.complete_read_count_before_receipt===69);
 add("all declared complete read flags true",cr.all_complete_texts_exact===true&&cr.complete_text_reads.every(x=>x.exact&&x.complete)&&receipt.all_file_versions_exact===true&&receipt.binding_complete_readbacks.every(x=>x.exact&&x.complete));
 const meta=[...i.current.directory,...Object.values(i.current.subdirectories).flat()],byPath=new Map([...Object.values(C),...i.selected.flatMap(x=>[x.source,x.audit,x.peer])].map(r=>[r.path,r]));
 const copies={"COMBINED_CONTROL_REVIEW.json":B.peer,"ROOT_CONTROL_REVIEW.json":B.root_peer,"CONTROL_REVIEW_CONTRACT.json":B.contract,"FULL_TYPE_INVENTORY.json":B.types,"PROJECT_CLOSURE.json":B.roles.project_closure,"prepare_affine_nine_consumers_gate.py":B.roles.controller,"research-serotine95-affine-nine-consumers.yml.txt":B.roles.workflow,"scope.json":B.scope,"ORIGINAL_ACCEPTANCE.json":i.prior_result,"LEAN_ERRORS.txt":i.diagnostic};
 for(const [n,r]of Object.entries(copies))byPath.set(c.prefix+"/"+c.baseline_subdirectory+"/"+n,r);
 for(const r of cr.complete_text_reads){const a=byPath.get(r.path),m=meta.find(x=>x.path===r.path);add("author complete core receipt independently bound "+r.path.slice(c.prefix.length+1),r.commit===c.core&&(a?pin(H(a.content),r):!!m&&m.sha===r.git_blob&&m.size===r.bytes));}
 for(const r of receipt.binding_complete_readbacks){const n=r.path.slice(c.prefix.length+1);add("actual bound receipt full text "+n,r.commit===c.binding&&!!F[n]&&pin(H(F[n].content),r));}
 for(const r of bb.actual_base_equalities){const m=i.current.base_directory.find(x=>x.name===r.name);add("actual inactive base Git equality "+r.name,r.current_inactive_commit===c.base&&r.exact===true&&m?.sha===r.git_blob&&m?.size===r.bytes);}
 add("all fourteen baseline metadata equalities accounted",bb.actual_base_equalities.length===14);
 add("same six original imports and111 grafts in final receipt",receipt.old_original_imports===6&&receipt.old_original_grafts===111&&receipt.original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&receipt.original_graft_payloads_read===false&&cr.original_graft_payloads_read===false&&receipt.known_accepted_targets_excluded===34);
 add("final receipt current counts descriptor and exact contract",same(receipt.counts,counts)&&receipt.target_descriptor_sha256===c.descriptor&&pin(H(F["CONTROL_REVIEW_CONTRACT.json"].content),receipt.current_contract));
 add("final actual saved original partition truthfully stated",receipt.actual_prior_result.inactive_evidence===c.base&&receipt.actual_prior_result.parser_checks_passed===199&&receipt.actual_prior_result.parser_checks_failed===0&&same(receipt.actual_prior_result.accepted,partition.accepted)&&same(receipt.actual_prior_result.failed,partition.failed)&&same(receipt.actual_prior_result.unattempted,partition.unattempted)&&receipt.actual_prior_result.original_terminal_closed===true);
 add("literal19/3 and exact35/27/2 manifest and receipt",manifest.controller_substitutions===19&&manifest.workflow_substitutions===3&&manifest.total_regions===35&&manifest.unchanged_regions===29&&manifest.whole_callables===32&&manifest.unchanged_callables===27&&manifest.nested_closures===2&&manifest.unchanged_nested_closures===2&&receipt.controller_substitutions===19&&receipt.workflow_label_substitutions===3&&receipt.whole_callables===32&&receipt.unchanged_callables===27&&receipt.unchanged_nested_closures===2);
 const author=j(C["AUTHOR_CHECKS.json"]),serialized=j(C["preparation/SERIALIZED_REPRODUCTION.json"]),failure=j(C["preparation/AUTHOR_CHECK_FAILURE_HISTORY.json"]),draft=j(C["preparation/DRAFT_CORRECTIONS.json"]);
 add("author343 actual checks preserved separately",author.passed===343&&author.failed===0&&author.production_controller_executed===false&&author.source_math_reexecuted===false&&receipt.author_checks_passed===343&&receipt.author_checks_failed===0&&cr.author_checks===343&&cr.production_controller_executed===false);
 add("author current serialized reconstruction report bound",same(serialized,receipt.serialized_reproduction)&&serialized.status==="PASS"&&serialized.parts===9&&serialized.generated_files===41&&serialized.checks_passed===343&&serialized.checks_failed===0&&serialized.production_controller_executed===false&&serialized.native_calls===0&&serialized.descriptor===c.descriptor);
 add("actual author31/1 pin-order failure transparently retained",failure.attempts.length===1&&failure.attempts[0].pass===31&&failure.attempts[0].fail===1&&failure.actual_failed_checks.filter(x=>!x.pass).length===1&&failure.source_and_audit_unchanged===true&&receipt.author_pin_order_failure_preserved===true);
 add("author closure-filter correction does not change candidate",draft.length===1&&draft[0].scope==="author checker only"&&draft[0].candidate_source_or_controller_changed===false&&draft[0].after.includes("NativeGate.stage.kill_group")&&draft[0].after.includes("NativeGate.stage.interrupt"));
 add("packaging inverse history and read recovery remain explicit",receipt.packaging_inverse_occurrence_assumption_preserved===true&&receipt.all_missing_texts_recovered===true&&receipt.only_known_text_blobs_read_for_recovery===true&&cr.all_missing_texts_resolved===true);
 add("separate preserved intake draft is not selected or invoked",receipt.preserved_intake_draft.commit===c.core_parents[1]&&receipt.preserved_intake_draft.production_invocations===0&&receipt.preserved_intake_draft.status==="SOURCE_DRAFT_CONTRACT_AND_GENUINE_CONTROLS_PENDING"&&same(receipt.preserved_intake_draft,manifest.preserved_intake_draft));
 add("final candidate inactive with no approvals or action",receipt.activation_status==="UNFROZEN"&&receipt.native_acceptance===false&&receipt.root_control_review===null&&receipt.independent_control_review===null&&receipt.activation_base===null&&receipt.expected_current_native_head===null&&fd.root_control_review===null&&fd.independent_control_review===null&&fd.activation_base===null&&Object.values(receipt.operations).every(x=>x===0)&&Object.values(cr.operations).every(x=>x===0)&&Object.values(manifest.operations).every(x=>x===0));
 return {checks,accepted_targets_excluded:i.expected_accepted,source_frames:1,metadata_frames:6,final_documentary_frames:4,final_snapshot_leaves:6};
}


function verifyCurrentControl(i,H,parse,regions){
 const controls=reviewControls(i,H,regions),sources=reviewSources(i,H,parse),binding=reviewBinding(i,H,parse);
 const all=[...controls.checks.map(x=>({section:"controls",...x})),...sources.checks.map(x=>({section:"source_api",...x})),...binding.checks.map(x=>({section:"publication",...x}))];
 return {
  checks_passed:all.filter(x=>x.pass).length,checks_failed:all.filter(x=>!x.pass).length,checks:all,
  parts:Object.fromEntries([["controls",controls],["source_api",sources],["publication",binding]].map(([k,v])=>[k,{passed:v.checks.filter(x=>x.pass).length,failed:v.checks.filter(x=>!x.pass).length}])),
  changed_callables:controls.changed_callables,type_details:sources.type_details,
  full_public_types:sources.full_public_types,full_expanded_types:sources.full_expanded_types,
  raw_public_types:sources.raw_public_types,raw_expanded_types:sources.raw_expanded_types,
  explicit_argument_counts:sources.explicit_argument_counts,accepted_targets_excluded:binding.accepted_targets_excluded,
  source_frames:binding.source_frames,metadata_frames:binding.metadata_frames,
  final_documentary_frames:binding.final_documentary_frames,final_snapshot_leaves:binding.final_snapshot_leaves
 };
}
