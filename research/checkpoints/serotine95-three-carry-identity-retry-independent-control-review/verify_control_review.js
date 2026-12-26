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
 add("exact three module order",same(modules,["TwoNineAffineUpperIncomingProfile","FourteenThirteenNineIncomingProfile","OneSevenSixCarryPortIncomingProfile"].map(x=>"P196.Actual196NongrowthAdjacency."+x)));
 add("exact 2/1/1 full endpoint partition",same(scope.targets.map(t=>t.endpoints.length),[2,1,1])&&eps.length===4&&new Set(eps).size===4);
 add("whole target descriptor",H(stable(scope.targets)).sha256===c.descriptor&&assignment(control,"TARGET_DESCRIPTOR_SHA")===c.descriptor);
 add("controller complete modules",same(assignment(control,"EXPECTED_MODULES"),modules));
 add("controller complete endpoints",same(assignment(control,"EXPECTED_ENDPOINTS"),eps));
 add("scope and contract exact 3/4/9/6",Object.entries(c.expected_counts).every(([k,v])=>scope[k]===v&&contract[k]===v));
 add("standard schema and required status",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 add("immutable reviewed/source binding",contract.reviewed_commit===c.core&&contract.source_snapshot===c.core&&scope.source_commit===c.core&&ready.source_commit===c.core);
 add("core documentary fields previously pending",j(C["CONTROL_REVIEW_CONTRACT.json"]).reviewed_commit===null&&j(C["CONTROL_REVIEW_CONTRACT.json"]).source_snapshot===null&&j(C["scope.json"]).source_commit===null);
 add("scope inactive and approvals null",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&ready.activation_allowed===false&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null);
 add("no accepted proof reruns or collateral work",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false&&scope.pending119_dependencies.length===0);
 add("same reserved branch",scope.activation_branch===j(B.scope).activation_branch&&assignment(control,"BRANCH")===assignment(old,"BRANCH"));
 add("source review preservation contract",contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0&&scope.target_sources_unchanged===true);
 add("actual genuine baseline identity",B.peer.commit===c.baseline_peer&&peer.reviewed_commit===c.baseline_core&&peer.final_documentary_commit===c.baseline_final&&peer.schema===contract.required_schema&&peer.status===contract.required_status&&peer.checks_failed===0&&peer.blockers.length===0);
 add("actual baseline report whole pin",pin(H(B.peer.content),d.baseline.genuine_peer)&&d.baseline.genuine_peer.commit===c.baseline_peer);
 add("exact one descriptor controller frame and zero workflow frames",d.controller.patches.length===1&&d.workflow.patches.length===0&&d.controller.patches[0].before.startsWith("TARGET_DESCRIPTOR_SHA=")&&d.controller.patches[0].after.startsWith("TARGET_DESCRIPTOR_SHA="));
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
 add("no changed callable body",changed.length===0);
 add("all thirty-two callables unchanged",callables.length===32&&changed.length===0&&fb.callables===32&&fb.unchanged_callables===32);
 add("both cleanup closures unchanged",closures.length===2&&closures.every(x=>br.find(b=>b.name===x.name).body===x.body)&&fb.all_nested_closures_unchanged===true);
 for(const name of ["native_limits","child_limits","observed_axioms","NativeGate.stage","NativeGate.require_integrity","NativeGate.sources","NativeGate.objects","NativeGate.direct_dependencies","restore_original_imports","prepare","execute"]){
  add("hardened region preserved "+name,cr.find(x=>x.name===name).body===br.find(x=>x.name===name).body);
 }
 run("every callable difference is the recorded binding/count edit",()=>cr.filter(x=>x.kind==="def").every(x=>{const a=br.find(b=>b.name===x.name).body;return forward(a,d.controller.patches.filter(p=>a.includes(p.before)))===x.body;}));
 const pins=assignment(control,"INPUT_PINS"),opins=assignment(old,"INPUT_PINS");
 add("all executable input pins unchanged",same(pins,opins));
 for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"])add("current full input hash "+name,pins[name].bytes===H(C[name].content).bytes&&pins[name].sha256===H(C[name].content).sha256);
 const oldPeers=j(B.scope).targets.map(t=>t.original_source_review.local_file),newPeers=scope.targets.map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const now=assignment(control,name),before=assignment(old,name);add(name+" whole protected file list unchanged",same(now,before)&&same(newPeers,oldPeers)&&new Set(now).size===now.length);add(name+" all three genuine peers included exactly once",newPeers.every(p=>now.filter(x=>x===p).length===1));}
 const ex=cr.find(x=>x.name==="NativeGate.execute").body,co=cr.find(x=>x.name==="collect").body;
 add("truthful accepted 3/4/9 receipt summary",ex.includes("assert len(self.receipts)==9 and len(self.accepted)==3")&&ex.includes('"endpoint_count":4,"explicit_imported_types":4')&&ex.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 add("all three imported audit sources collected",co.includes("for index in range(1,4):")&&!co.includes("range(1,7)"));
 add("strict flags and resource limits unchanged",["FLAGS=","CAP=","BUDGET=","ALLOWED="].every(prefix=>control.split("\n").find(x=>x.startsWith(prefix))===old.split("\n").find(x=>x.startsWith(prefix)))&&control.includes("warningAsError=true")&&control.includes("Elab.async=false"));
 const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
 add("exact eight roles",same(Object.keys(contract.roles).sort(),Object.keys(roles).sort()));
 for(const [role,name] of Object.entries(roles)){
  const r=C[name]||B.roles[role],h=H(r.content),m=i.current.directory.find(x=>x.name===name),bm=B.directory.find(x=>x.name===name);
  add("current role complete hash and Git metadata "+role,pin(h,contract.roles[role])&&contract.roles[role].path===c.prefix+"/"+name&&m?.sha===h.git_blob&&m?.size===h.bytes);
  add("baseline role authentic peer binding "+role,pin(H(B.roles[role].content),peer[role])&&bm?.sha===H(B.roles[role].content).git_blob);
  if(role!=="controller")add("unchanged role "+role,m?.sha===bm?.sha&&m?.size===bm?.size);
 }
 const grafts=j(B.roles.original_graft_bindings).grafts,sub=i.current.directory.find(x=>x.name==="original-members"),osub=B.directory.find(x=>x.name==="original-members");
 add("111 unchanged full graft declarations",grafts.length===111&&new Set(grafts.map(x=>x.path)).size===111&&contract.roles.original_graft_bindings.git_blob===peer.original_graft_bindings.git_blob);
 add("actual original member subtree unchanged",sub?.sha===osub?.sha&&sub?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 for(const g of grafts.filter(x=>!x.path.startsWith("original-members/"))){const m=i.current.directory.find(x=>x.name===g.path),bm=B.directory.find(x=>x.name===g.path);add("actual original root graft "+g.path,!!m&&!!bm&&m.sha===g.git_blob&&bm.sha===g.git_blob&&m.size===g.bytes&&bm.size===g.bytes);}
 const rd=j(C["RESTORATION_DELTA.json"]);
 add("restoration no substitution/intake/replay",rd.substitutions.length===0&&rd.whole_source_unchanged===true&&rd.all_six_original_bindings_unchanged===true&&rd.grafts_unchanged===111&&rd.new_intake===0&&rd.new_old_native_calls===0);
 add("old six complete dependency records unchanged",same(project.old_modules,bp.old_modules)&&project.old_module_count===6&&same(project.old_modules.map(x=>x.module),assignment(control,"EXPECTED_OLD_MODULES")));
 add("exact new project closure",same(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&project.new_module_count===3&&project.new_endpoint_count===4&&project.new_native_stages===9);
 add("old six then new three and no unselected dependency",same(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 add("all new imports topologically bound",scope.targets.every(t=>same(project.project_edges[t.module],t.imports)&&t.imports.every(d=>project.project_order.indexOf(d)>=0&&project.project_order.indexOf(d)<project.project_order.indexOf(t.module))));
 add("all old import edges preserved",project.old_modules.every(t=>same(project.project_edges[t.module],bp.project_edges[t.module])));
 return {checks:out,changed_callables:changed};
}

function reviewSources(i,H,parse){
 const out=[],add=(name,value)=>out.push({name,pass:!!value}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,scope=j(F["scope.json"]),iv=j(C["FULL_TYPE_INVENTORY.json"]),api=j(C["SOURCE_API_BINDINGS.json"]),project=j(C["PROJECT_CLOSURE.json"]);
 const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},explicit_argument_counts:{}},details=[];
 add("three inventory and source-API records",iv.new_module_count===3&&iv.new_endpoint_count===4&&iv.modules.length===3&&api.targets.length===3);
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
  add(name+" direct import closure",same(imports,t.imports)&&imports.every(x=>project.old_modules.some(y=>y.module===x)));
  add(name+" audit imports only current target",same(aimps,[t.module]));
  add(name+" source options and no source escape",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>r.source.content.includes("set_option "+x))&&!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(r.source.content));
  const sp=[...r.source.content.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]),ap=[...r.audit.content.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]);
  add(name+" exact source and audit axiom commands",same(sp,t.endpoints)&&same(ap,t.endpoints)&&same(t.source_axiom_commands,sp)&&same(t.audit_axiom_commands,ap));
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
 add("exact four ordered whole type maps",Object.keys(maps.full_public_types).length===4&&same(Object.keys(maps.full_public_types),scope.targets.flatMap(x=>x.endpoints)));
 add("Incoming TwoNine source contribution retains actual R126 peer",i.selected[0].peer_origin.commit==="3fe27e9c0575c27cf992ffdf6e07131d3483741f"&&same(api.authorship.source_authors.filter(x=>x.author==="Incoming /root/incoming_repair_gate").map(x=>x.module),[scope.targets[0].module]));
 add("R126 two source contributions retain actual separate Root and R134 peers",i.selected[1].peer_origin.commit==="3d73ee78d08816f86d6267bf8de591f7f2e215ea"&&i.selected[2].peer_origin.commit==="7fbb07107cebcd7ff3c22b3b4cf5dab09ac1adb6"&&same(api.authorship.source_authors.filter(x=>x.author==="R126 /root/earlier_witness_source").map(x=>x.module),scope.targets.slice(1).map(t=>t.module)));
 add("no source-mathematical reapproval by control preparer",api.mathematical_review_reexecution===false&&api.preparer_source_edit===false&&api.authorship.mathematical_review_reexecution===false&&api.authorship.no_source_author_is_substituted_for_the_selected_genuine_source_peer===true);
 return {checks:out,type_details:details,...maps};
}

function reviewBinding(i,H,parse){
 const checks=[],add=(name,v)=>checks.push({name,pass:!!v}),run=(name,f)=>{try{add(name,f());}catch(e){checks.push({name,pass:false,error:String(e.message||e)});}},j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,B=i.baseline,scope=j(F["scope.json"]),oldScope=j(B.scope),md=j(C["METADATA_DELTA.json"]),fd=j(F["FINAL_BINDING_DELTA.json"]),receipt=j(F["PUBLICATION_READBACK.json"]),cr=j(F["CORE_READBACK_RECEIPT.json"]),lineage=j(C["NATIVE_ATTEMPT_LINEAGE.json"]),oldLineage=j(i.baseline_files["NATIVE_ATTEMPT_LINEAGE.json"]),prior=j(i.prior_result),repair=j(C["TWO_NINE_WIDTH_REPAIR_BINDING.json"]),authorDelta=j(i.repair_delta);
 add("actual core tree and failed-evidence first parent",i.current.metadata.sha===c.core&&i.current.metadata.tree.sha===c.core_tree&&i.current.metadata.parents[0].sha===c.base);
 add("binding first parent is current core",i.publication.binding_metadata.sha===c.binding&&i.publication.binding_metadata.parents[0].sha===c.core);
 add("receipt-only final actual parent and tree",i.publication.final_metadata.sha===c.final&&i.publication.final_metadata.tree.sha===c.final_tree&&same(i.publication.final_metadata.parents.map(x=>x.sha),[c.binding]));
 add("unchanged complete project and full-type inventory",C["PROJECT_CLOSURE.json"].content===B.roles.project_closure.content&&C["FULL_TYPE_INVENTORY.json"].content===B.types.content);
 add("second and third target descriptors entirely unchanged",same(scope.targets.slice(1),oldScope.targets.slice(1)));
 const allowed=["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","original_source_review.commit","original_source_review.path","original_source_review.bytes","original_source_review.sha256","original_source_review.git_blob"].sort();
 add("first descriptor has only actual paired-origin and peer pin changes",same(semanticChanges(oldScope.targets[0],scope.targets[0]).map(x=>x.path.join(".")).sort(),allowed));
 for(let n=1;n<3;n++)for(const role of ["source","audit","peer"])add("unchanged complete target "+n+" "+role,i.selected[n][role].content===i.baseline_selected[n][role].content);
 add("paired first audit content remains exact",i.selected[0].audit.content===i.baseline_selected[0].audit.content);
 run("two exact source frames reconstruct current source",()=>repair.independent_complete_frames.length===2&&forward(i.baseline_selected[0].source.content,repair.independent_complete_frames)===i.selected[0].source.content);
 run("two exact source frames invert to failed source",()=>forward(i.selected[0].source.content,repair.independent_complete_frames,true)===i.baseline_selected[0].source.content);
 add("author complete delta authentically bound",pin(H(i.repair_delta.content),repair.author_delta)&&i.repair_delta.commit===repair.author_delta.commit&&i.repair_delta.path===repair.author_delta.path);
 run("author inverse agrees with actual selected bytes",()=>forward(i.baseline_selected[0].source.content,authorDelta.forward_substitutions)===i.selected[0].source.content&&forward(i.selected[0].source.content,authorDelta.forward_substitutions,true)===i.baseline_selected[0].source.content);
 const beforeDecls=parse(i.baseline_selected[0].source.content),afterDecls=parse(i.selected[0].source.content);
 add("source change keeps all21 signatures",beforeDecls.length===21&&afterDecls.length===21&&beforeDecls.every((x,n)=>x.name===afterDecls[n].name&&x.raw_type===afterDecls[n].raw_type));
 add("source change only the named private body",same(afterDecls.filter((x,n)=>x.text!==beforeDecls[n].text).map(x=>x.name),["nongrowing_two_nine_affine_upper_profile"]));
 add("both whole public declarations unchanged",same(beforeDecls.filter(x=>!x.private).map(x=>x.text),afterDecls.filter(x=>!x.private).map(x=>x.text)));
 add("source author is not substituted for genuine repair peer",repair.source_review.commit==="3fe27e9c0575c27cf992ffdf6e07131d3483741f"&&same(repair.source_review,scope.targets[0].original_source_review)&&repair.paired_source_commit==="fdb0fdfc79fcffb03950beb52ebed7c32b68de6d"&&repair.native_acceptance===false&&repair.source_preparer_edits===false);
 add("actual saved original identity",prior.identity.head==="a55cf8ef403cf37b04b4409330233a7049176a2e"&&prior.identity.run_id===51992277603&&prior.identity.job_id===160753048334&&prior.identity.run_attempt===1);
 add("saved original75 checks and zero acceptance",prior.checks_passed===75&&prior.checks_failed===0&&prior.accepted_module_count===0&&prior.accepted_endpoint_count===0&&prior.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE");
 add("actual failed first and two unattempted partition",same(prior.partition.failed,[scope.targets[0].module])&&same(prior.partition.unattempted,scope.targets.slice(1).map(x=>x.module))&&prior.partition.accepted.length===0&&prior.partition.incomplete_unaccepted.length===0);
 add("failed error-recovery sorryAx never accepted",prior.failed_stage_axiom_diagnostics.every(x=>x.accepted===false&&x.contains_unapproved_axioms===true)&&prior.failed_stage_axiom_diagnostics.some(x=>Object.values(x.observed_axioms).some(a=>a.includes("sorryAx"))));
 add("actual saved failed receipt in lineage and source binding",pin(H(i.prior_result.content),lineage.prior)&&lineage.prior.commit===c.base&&same(lineage.prior.identity,prior.identity)&&same(lineage.prior.partition,prior.partition)&&pin(H(i.prior_result.content),repair.actual_saved_failure)&&repair.actual_saved_failure.commit===c.base);
 add("all32 accepted exclusions exactly retained",lineage.known_accepted_targets_excluded.length===32&&same(lineage.known_accepted_targets_excluded,oldLineage.known_accepted_targets_excluded)&&lineage.known_accepted_targets_excluded.every(x=>!scope.targets.some(t=>t.module===x)));
 add("successor module order and paired origins exact",same(lineage.successor.modules,scope.targets.map(x=>x.module))&&same(lineage.successor.source_pairs,scope.targets.map(x=>({module:x.module,source:x.source_origin_commit,audit:x.audit_origin_commit}))));
 add("no old replay or acquisition in lineage",lineage.accepted_proof_reexecutions===0&&lineage.original_requests===0&&lineage.native_actions===0);

 const priorByName={"scope.json":B.scope,"CONTROL_REVIEW_CONTRACT.json":B.contract,"PROJECT_CLOSURE.json":B.roles.project_closure,"FULL_TYPE_INVENTORY.json":B.types,"SOURCE_API_BINDINGS.json":i.baseline_files["SOURCE_API_BINDINGS.json"],"NATIVE_ATTEMPT_LINEAGE.json":i.baseline_files["NATIVE_ATTEMPT_LINEAGE.json"]};
 add("six complete preparatory metadata frames",md.frames.length===6&&same(md.frames.map(x=>x.path.slice(c.prefix.length+1)).sort(),Object.keys(priorByName).sort()));
 for(const f of md.frames){const n=f.path.slice(c.prefix.length+1);run("complete metadata before and forward "+n,()=>f.before===priorByName[n].content&&f.after===C[n].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin)&&f.full_forward_replacement===true);add("complete metadata inverse "+n,f.after===C[n].content&&f.before===priorByName[n].content&&f.full_inverse_replacement===true);}
 const wanted=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json"],expectedLeaves={"scope.json":["/source_commit"],"CONTROL_REVIEW_CONTRACT.json":["/reviewed_commit","/source_snapshot"],"READINESS.json":["/source_commit"],"PREPARATION_MANIFEST.json":["/source_commit","/reviewed_commit"]};
 add("four current documentary frames and six leaves",fd.frames.length===4&&fd.primary_documentary_files===4&&fd.changed_json_leaves===6&&same(fd.frames.map(x=>x.path.slice(c.prefix.length+1)).sort(),wanted.slice().sort()));
 for(const f of fd.frames){
  const n=f.path.slice(c.prefix.length+1),a=JSON.parse(f.before_text),b=JSON.parse(f.after_text),changes=semanticChanges(a,b).map(x=>({json_pointer:"/"+x.path.map(s=>s.replace(/~/g,"~0").replace(/\//g,"~1")).join("/"),before:x.before,after:x.after}));
  add("actual raw core/final frame "+n,f.before_text===C[n].content&&f.after_text===F[n].content&&pin(H(f.before_text),f.before_pin)&&pin(H(f.after_text),f.after_pin));
  add("exact only null-to-core leaves "+n,same(changes,f.changes)&&same(changes.map(x=>x.json_pointer),expectedLeaves[n])&&changes.every(x=>x.before===null&&x.after===c.core)&&f.changed_json_leaves===changes.length);
  const forwardObject=JSON.parse(f.before_text),inverseObject=JSON.parse(f.after_text);for(const x of f.changes){const key=x.json_pointer.slice(1);forwardObject[key]=x.after;inverseObject[key]=x.before;}
  add("full forward documentary substitution "+n,JSON.stringify(forwardObject,null,2)+"\n"===f.after_text&&f.forward_exact===true);
  add("full inverse documentary substitution "+n,JSON.stringify(inverseObject,null,2)+"\n"===f.before_text&&f.inverse_exact===true);
 }
 add("two complete inherited receipt replacements",fd.receipt_file_replacements.length===2&&same(fd.receipt_file_replacements.map(x=>x.path.slice(c.prefix.length+1)).sort(),["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].sort()));
 for(const f of fd.receipt_file_replacements){const n=f.path.slice(c.prefix.length+1);add("actual whole inherited receipt inverse "+n,f.core_origin===c.core&&f.before_text===C[n].content&&pin(H(f.before_text),f.before_pin)&&i.current.directory.find(x=>x.name===n)?.sha===H(f.before_text).git_blob);}
 add("new core receipt and final delta bound by whole pins",pin(H(F["CORE_READBACK_RECEIPT.json"].content),fd.new_core_readback_receipt_pin)&&pin(H(F["FINAL_BINDING_DELTA.json"].content),receipt.complete_final_binding_delta));
 const changed=i.publication.core_to_binding.files,expected=wanted.concat(["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"]).map(n=>c.prefix+"/"+n).sort();
 add("actual six documentary modifications only",changed.length===6&&changed.every(x=>x.status==="modified")&&same(changed.map(x=>x.filename).sort(),expected)&&same(fd.expected_core_to_binding_paths.slice().sort(),expected));
 add("actual final changes only publication receipt",i.publication.binding_to_final.files.length===1&&i.publication.binding_to_final.files[0].filename===c.prefix+"/PUBLICATION_READBACK.json"&&i.publication.binding_to_final.files[0].status==="modified");
 add("no source audit peer executable edit after core",fd.source_audit_review_controller_workflow_changes===false&&receipt.source_or_audit_edit_after_core===false&&receipt.executable_edit_after_core===false);
 add("unchanged entire prior publication receipt retained",receipt.previous_publication_receipt.commit===c.core&&receipt.previous_publication_receipt.before_text===C["PUBLICATION_READBACK.json"].content&&pin(H(C["PUBLICATION_READBACK.json"].content),receipt.previous_publication_receipt));
 add("core and final identities exact in receipts",cr.core_commit===c.core&&cr.core_tree===c.core_tree&&receipt.core_commit===c.core&&receipt.binding_commit===c.binding&&receipt.required_reviewed_commit===c.core&&receipt.source_snapshot===c.core);
 add("all58 pre-receipt versions consistently accounted",receipt.core_full_readbacks.length===49&&receipt.inherited_receipt_full_readbacks.length===3&&receipt.binding_full_readbacks.length===6&&receipt.complete_text_versions_before_this_receipt===58&&cr.files.length===52&&cr.complete_text_versions===52);
 add("all declared complete readback flags true",cr.files.every(x=>x.exact===true)&&receipt.core_full_readbacks.every(x=>x.exact===true)&&receipt.inherited_receipt_full_readbacks.every(x=>x.exact===true)&&receipt.binding_full_readbacks.every(x=>x.exact===true));

 const metadata=[...i.current.directory,...Object.values(i.current.subdirectories).flat()],actualTexts=[...Object.values(C),...i.selected.flatMap(x=>[x.source,x.audit,x.peer])],byPath=new Map(actualTexts.map(x=>[x.path,x]));
 const baselineCopies={"COMBINED_CONTROL_REVIEW.json":B.peer,"CONTROL_REVIEW_CONTRACT.json":B.contract,"FULL_TYPE_INVENTORY.json":B.types,"PROJECT_CLOSURE.json":B.roles.project_closure,"prepare_affine_nine_consumers_gate.py":B.roles.controller,"research-serotine95-affine-nine-consumers.yml.txt":B.roles.workflow,"scope.json":B.scope,"ORIGINAL_ACCEPTANCE.json":i.prior_result};
 for(const [n,r]of Object.entries(baselineCopies))byPath.set(c.prefix+"/three-carry-ports-repair1-baseline/"+n,r);
 for(const r of cr.files){const actual=byPath.get(r.path),meta=metadata.find(x=>x.path===r.path);run("core receipt authentic text or Git metadata "+r.path.slice(c.prefix.length+1),()=>r.commit===c.core&&(actual?pin(H(actual.content),r):!!meta&&meta.sha===(r.git_blob||r.git_blob_sha1)&&meta.size===r.bytes));}
 for(const r of receipt.binding_full_readbacks){const n=r.path.slice(c.prefix.length+1);add("whole bound documentary receipt "+n,r.commit===c.binding&&!!F[n]&&pin(H(F[n].content),r));}
 add("current contract/controller whole receipt pins",pin(H(F["CONTROL_REVIEW_CONTRACT.json"].content),receipt.current_contract)&&pin(H(C["prepare_affine_nine_consumers_gate.py"].content),receipt.controller));
 add("literal1/0 and whole35/32/2 receipts correct",receipt.native_controller_changes===1&&receipt.workflow_changes===0&&receipt.unchanged_python_regions===35&&receipt.unchanged_whole_callables===32&&receipt.unchanged_nested_closures===2);
 add("old6 and111 preserved without binary reads",receipt.original_grafts===111&&receipt.unchanged_original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&receipt.original_binary_contents_read===false&&receipt.accepted_targets_excluded===32&&receipt.prior_run_accepted_modules===0);
 add("author reproduction attribution and no production invocation",receipt.serialized_reproduction.preparation_checks===217&&receipt.serialized_reproduction.production_controller_executed===false&&receipt.serialized_reproduction.exact_serialized_reproduction===true);
 add("final scope remains unarmed",receipt.scope_status==="UNFROZEN"&&receipt.root_control_review===null&&receipt.independent_control_review===null&&receipt.activation_base===null&&fd.root_control_review===null&&fd.independent_control_review===null&&fd.activation_base===null&&Object.values(receipt.operations).every(x=>x===0));
 return {checks,accepted_targets_excluded:lineage.known_accepted_targets_excluded,source_frames:2,metadata_frames:6,final_documentary_frames:4,final_snapshot_leaves:6};
}

function verifyCurrentControl(i,H,parse,regions){const controls=reviewControls(i,H,regions),sources=reviewSources(i,H,parse),binding=reviewBinding(i,H,parse);const all=[...controls.checks.map(x=>({section:"controls",...x})),...sources.checks.map(x=>({section:"source_api",...x})),...binding.checks.map(x=>({section:"publication",...x}))];return {checks_passed:all.filter(x=>x.pass).length,checks_failed:all.filter(x=>!x.pass).length,checks:all,parts:{controls:{passed:controls.checks.filter(x=>x.pass).length,failed:controls.checks.filter(x=>!x.pass).length},source_api:{passed:sources.checks.filter(x=>x.pass).length,failed:sources.checks.filter(x=>!x.pass).length},publication:{passed:binding.checks.filter(x=>x.pass).length,failed:binding.checks.filter(x=>!x.pass).length}},changed_callables:controls.changed_callables,type_details:sources.type_details,full_public_types:sources.full_public_types,full_expanded_types:sources.full_expanded_types,raw_public_types:sources.raw_public_types,raw_expanded_types:sources.raw_expanded_types,explicit_argument_counts:sources.explicit_argument_counts,accepted_targets_excluded:binding.accepted_targets_excluded,source_frames:binding.source_frames,metadata_frames:binding.metadata_frames,final_documentary_frames:binding.final_documentary_frames,final_snapshot_leaves:binding.final_snapshot_leaves};}
