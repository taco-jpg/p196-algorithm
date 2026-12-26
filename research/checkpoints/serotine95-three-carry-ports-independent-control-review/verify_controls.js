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
 add("exact nineteen controller and three workflow frames",d.controller.patches.length===19&&d.workflow.patches.length===3);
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
 add("exact five changed callable names",same(changed,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
 add("twenty-seven of thirty-two callables unchanged",callables.length===32&&32-changed.length===27&&fb.callables===32&&fb.unchanged_callables===27);
 add("both cleanup closures unchanged",closures.length===2&&closures.every(x=>br.find(b=>b.name===x.name).body===x.body)&&fb.all_nested_closures_unchanged===true);
 for(const name of ["native_limits","child_limits","observed_axioms","NativeGate.stage","NativeGate.require_integrity","NativeGate.sources","NativeGate.objects","NativeGate.direct_dependencies","restore_original_imports","prepare","execute"]){
  add("hardened region preserved "+name,cr.find(x=>x.name===name).body===br.find(x=>x.name===name).body);
 }
 run("every callable difference is the recorded binding/count edit",()=>cr.filter(x=>x.kind==="def").every(x=>{const a=br.find(b=>b.name===x.name).body;return forward(a,d.controller.patches.filter(p=>a.includes(p.before)))===x.body;}));
 const pins=assignment(control,"INPUT_PINS"),opins=assignment(old,"INPUT_PINS");
 add("only project and type input pins change",same(Object.keys(pins),Object.keys(opins))&&Object.keys(pins).filter(k=>!same(pins[k],opins[k])).join("|")==="PROJECT_CLOSURE.json|FULL_TYPE_INVENTORY.json");
 for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"])add("current full input hash "+name,pins[name].bytes===H(C[name].content).bytes&&pins[name].sha256===H(C[name].content).sha256);
 const oldPeers=j(B.scope).targets.map(t=>t.original_source_review.local_file),newPeers=scope.targets.map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const now=assignment(control,name),before=assignment(old,name);add(name+" exactly replace six genuine peers by three",same(now.filter(x=>!before.includes(x)),newPeers)&&same(before.filter(x=>!now.includes(x)),oldPeers)&&same(now.filter(x=>!newPeers.includes(x)),before.filter(x=>!oldPeers.includes(x)))&&new Set(now).size===now.length);add(name+" all three genuine peers included exactly once",newPeers.every(p=>now.filter(x=>x===p).length===1));}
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
  if(!["controller","workflow","project_closure"].includes(role))add("unchanged role "+role,m?.sha===bm?.sha&&m?.size===bm?.size);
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
 add("Incoming TwoNine source contribution retains actual R126 peer",i.selected[0].peer_origin.commit==="27826db8a58dd68e91e5b1dcc43826d9217a7b65"&&same(api.authorship.source_authors.filter(x=>x.author==="Incoming /root/incoming_repair_gate").map(x=>x.module),[scope.targets[0].module]));
 add("R126 two source contributions retain actual separate Root and R134 peers",i.selected[1].peer_origin.commit==="3d73ee78d08816f86d6267bf8de591f7f2e215ea"&&i.selected[2].peer_origin.commit==="7fbb07107cebcd7ff3c22b3b4cf5dab09ac1adb6"&&same(api.authorship.source_authors.filter(x=>x.author==="R126 /root/earlier_witness_source").map(x=>x.module),scope.targets.slice(1).map(t=>t.module)));
 add("no source-mathematical reapproval by control preparer",api.mathematical_review_reexecution===false&&api.preparer_source_edit===false&&api.authorship.mathematical_review_reexecution===false&&api.authorship.no_source_author_is_substituted_for_the_selected_genuine_source_peer===true);
 return {checks:out,type_details:details,...maps};
}

function reviewPublication(i,H){
 const out=[],add=(name,v)=>out.push({name,pass:!!v}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,B=i.baseline,scope=j(F["scope.json"]),manifest=j(F["PREPARATION_MANIFEST.json"]),ready=j(F["READINESS.json"]),lineage=j(C["NATIVE_ATTEMPT_LINEAGE.json"]),prior=j(i.prior_result),peer=j(B.peer),project=j(C["PROJECT_CLOSURE.json"]),modules=scope.targets.map(x=>x.module);
 const expectedCounts={new_modules:3,new_endpoints:4,new_stages:9,old_imports:6},excluded=manifest.known_accepted_targets_excluded;
 add("all thirty-two accepted targets excluded exactly",excluded.length===32&&new Set(excluded).size===32&&same(excluded,peer.accepted_targets_excluded.concat(prior.partition.accepted))&&same(excluded,lineage.known_accepted_targets_excluded)&&excluded.every(x=>!modules.includes(x)));
 add("actual previous full result source pin",pin(H(i.prior_result.content),lineage.prior)&&i.prior_result.commit===lineage.prior.commit&&i.prior_result.path===lineage.prior.path);
 add("previous six/full10 all18 stages accepted",prior.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&prior.checks_passed===633&&prior.checks_failed===0&&prior.accepted_module_count===6&&prior.accepted_endpoint_count===10&&prior.native_stage_count===18&&prior.full_cohort_native_acceptance===true);
 add("previous accepted module order is exact successful baseline",same(prior.partition.accepted,j(B.scope).targets.map(t=>t.module))&&same(prior.partition.failed,[])&&same(prior.partition.unattempted,[])&&same(prior.partition.incomplete_unaccepted,[]));
 add("full prior partition and identity retained",same(prior.identity,lineage.prior.identity)&&same(prior.partition,lineage.prior.partition)&&lineage.prior.native_acceptance===true&&lineage.prior.accepted_module_count===6&&lineage.prior.accepted_endpoint_count===10);
 add("lineage current source pairs and unattempted status",same(lineage.successor.modules,modules)&&same(lineage.successor.counts,expectedCounts)&&lineage.successor.native_status==="UNATTEMPTED"&&lineage.successor.source_pairs.every((x,n)=>x.module===modules[n]&&x.source===scope.targets[n].source_origin_commit&&x.audit===scope.targets[n].audit_origin_commit));
 add("actual previous result is first preparation parent",i.current.metadata.parents[0].sha===c.base&&lineage.prior.commit===c.base&&manifest.actual_base===c.base&&manifest.actual_base_tree==="09c336e361059d40c4f84219ad2a6eca3f9e9f21");
 add("actual complete additional preparation parents",same(i.current.metadata.parents.slice(1).map(x=>x.sha),manifest.additional_parents));
 add("no unrelated UNKNOWN intake prerequisite",ready.original_intake_required===false&&ready.old_original_imports===6&&ready.old_original_grafts===111&&ready.new_native_calls===0&&!project.old_modules.some(x=>/TwelveSevenNine|FourteenThreeEight/.test(x.module)));
 add("ready full4 bound to exact descriptor",same(ready.counts,expectedCounts)&&ready.source_review_count===3&&ready.complete_public_type_count===4&&ready.target_descriptor_sha256===c.descriptor&&ready.status==="SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING");
 add("lineage forbids repeated original/native/accepted work",lineage.accepted_proof_reexecutions===0&&lineage.original_requests===0&&lineage.native_actions===0);
 const d=j(F["FINAL_BINDING_DELTA.json"]);
 add("four complete primary frames and six identity leaves",d.frames.length===4&&d.primary_documentary_files===4&&d.changed_json_leaves===6&&d.source_core===c.core&&d.source_core_tree===i.current.metadata.tree.sha);
 let count=0;
 const expectedLeaves={"scope.json":["/source_commit"],"CONTROL_REVIEW_CONTRACT.json":["/reviewed_commit","/source_snapshot"],"READINESS.json":["/source_commit"],"PREPARATION_MANIFEST.json":["/reviewed_commit","/source_snapshot"]};
 for(const f of d.frames){
  const name=f.path.slice(c.prefix.length+1),before=C[name]?.content,after=F[name]?.content;
  add("actual whole primary before and after "+name,before===f.before_text&&after===f.after_text&&pin(H(before),f.before_pin)&&pin(H(after),f.after_pin));
  const changes=semanticChanges(JSON.parse(before),JSON.parse(after)).map(x=>({json_pointer:"/"+x.path.map(y=>String(y).replace(/~/g,"~0").replace(/\//g,"~1")).join("/"),before:x.before,after:x.after}));
  add("exact actual semantic list "+name,same([...changes].sort((a,b)=>a.json_pointer.localeCompare(b.json_pointer)),[...f.changes].sort((a,b)=>a.json_pointer.localeCompare(b.json_pointer)))&&changes.length===f.changed_json_leaves&&same(changes.map(x=>x.json_pointer).sort(),[...expectedLeaves[name]].sort())&&changes.every(x=>x.before===null&&x.after===c.core));
  const a=JSON.parse(before),b=JSON.parse(after);
  for(const x of changes){const keys=x.json_pointer.slice(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));let aa=a,bb=b;for(const k of keys.slice(0,-1)){aa=aa[k];bb=bb[k];}aa[keys.at(-1)]=x.after;bb[keys.at(-1)]=x.before;}
  add("whole raw JSON forward and inverse "+name,JSON.stringify(a,null,2)+"\n"===after&&JSON.stringify(b,null,2)+"\n"===before&&f.forward_exact===true&&f.inverse_exact===true);
  count+=changes.length;
 }
 add("six identity leaves leave all executable/source bytes alone",count===6&&same(d.source_audit_review_controller_workflow_changes,[])&&d.scope_stays_unfrozen===true&&d.root_control_review===null&&d.independent_control_review===null&&d.activation_base===null&&d.native_or_original_actions===0);
 add("two inherited documentary replacements explicit",d.receipt_file_replacements.length===2&&same(d.receipt_file_replacements.map(x=>x.path),["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].map(x=>c.prefix+"/"+x)));
 for(const f of d.receipt_file_replacements){
  const name=f.path.slice(c.prefix.length+1),r=i.publication.inherited_receipts[name],meta=i.current.directory.find(x=>x.name===name);
  add("authenticated whole inherited before "+name,r.commit===c.core&&r.path===f.path&&r.content===f.before_text&&pin(H(r.content),f.before_pin)&&r.sha===H(r.content).git_blob&&meta.sha===r.sha&&meta.size===H(r.content).bytes&&f.core_origin===c.core);
 }
 add("current core receipt pin bound without circular self pin",pin(H(F["CORE_READBACK_RECEIPT.json"].content),d.new_core_readback_receipt_pin)&&typeof d.self_pin_binding==="string");
 const paths=d.frames.map(x=>x.path).concat(c.prefix+"/FINAL_BINDING_DELTA.json",c.prefix+"/CORE_READBACK_RECEIPT.json").sort(),comp=i.publication.core_to_binding;
 add("actual six-path documentary-only child",comp.base===c.core&&comp.head===c.binding&&comp.ahead_by===1&&comp.behind_by===0&&comp.total_commits===1&&same(comp.files.map(x=>x.filename).sort(),paths)&&comp.files.every(x=>x.status==="modified")&&same([...d.expected_core_to_binding_paths].sort(),paths));
 const end=i.publication.binding_to_final;
 add("actual final is receipt-only",end.base===c.binding&&end.head===c.final&&end.files.length===1&&end.files[0].filename===c.prefix+"/PUBLICATION_READBACK.json"&&end.files[0].status==="modified"&&end.ahead_by===1&&end.behind_by===0&&end.total_commits===1);
 add("binding and final actual sole-parent ancestry",i.publication.binding_metadata.parents.length===1&&i.publication.binding_metadata.parents[0].sha===c.core&&i.publication.final_metadata.parents.length===1&&i.publication.final_metadata.parents[0].sha===c.binding);
 add("final manifest core and count identities",manifest.source_snapshot===c.core&&manifest.reviewed_commit===c.core&&manifest.target_descriptor_sha256===c.descriptor&&same(manifest.counts,expectedCounts));
 add("manifest source and approval boundaries",manifest.source_or_audit_edits===0&&manifest.native_or_original_actions===0&&same(manifest.scope_approval,{status:"UNFROZEN",root_control_review:null,independent_control_review:null,activation_base:null})&&manifest.file_pin_scope.includes("immutable executable core"));
 add("manifest exact 45 unique core file pins",manifest.files.length===45&&new Set(manifest.files.map(x=>x.path)).size===45);
 const receipt=j(F["PUBLICATION_READBACK.json"]),rr=j(F["CORE_READBACK_RECEIPT.json"]),records=new Map(Object.values(C).map(r=>[r.path,r]));
 for(const t of i.selected)for(const role of ["source","audit","peer"])records.set(t[role].path,t[role]);
 const baselineFiles={"prepare_affine_nine_consumers_gate.py":B.roles.controller,"research-serotine95-affine-nine-consumers.yml.txt":B.roles.workflow,"scope.json":B.scope,"PROJECT_CLOSURE.json":B.roles.project_closure,"FULL_TYPE_INVENTORY.json":B.types,"CONTROL_REVIEW_CONTRACT.json":B.contract,"COMBINED_CONTROL_REVIEW.json":B.peer,"ORIGINAL_ACCEPTANCE.json":i.prior_result};
 for(const [name,r] of Object.entries(baselineFiles))records.set(c.prefix+"/three-carry-ports-baseline/"+name,r);
 const metadata=[...i.current.directory,...Object.values(i.current.subdirectories).flat()];
 for(const claim of manifest.files){
  const r=records.get(claim.path),meta=metadata.find(x=>x.path===claim.path),declared=rr.files.find(x=>x.path===claim.path);
  add("immutable core pin "+claim.path.slice(c.prefix.length+1),!!declared&&declared.commit===c.core&&pin({bytes:declared.bytes,sha256:declared.sha256,git_blob:declared.git_blob_sha1},claim)&&(!r||pin(H(r.content),claim))&&(!meta||(meta.sha===claim.git_blob&&meta.size===claim.bytes))&&(!!r||!!meta));
 }
 for(const [name,r] of Object.entries(baselineFiles)){
  const meta=i.current.subdirectories["three-carry-ports-baseline"].find(x=>x.name===name);
  add("actual baseline copy "+name,!!meta&&meta.sha===H(r.content).git_blob&&meta.size===H(r.content).bytes);
 }
 add("final receipt immutable identities and trees",receipt.executable_core===c.core&&receipt.required_reviewed_commit===c.core&&receipt.required_source_snapshot===c.core&&receipt.documentary_binding===c.binding&&receipt.executable_core_tree===i.current.metadata.tree.sha&&receipt.documentary_binding_tree===i.publication.binding_metadata.tree.sha);
 add("final receipt complete scope and zero action counters",same(receipt.counts,{...expectedCounts,old_original_grafts:111,known_accepted_targets_excluded:32})&&receipt.scope_status==="UNFROZEN"&&receipt.current_root_control_review===null&&receipt.current_independent_control_review===null&&receipt.target_descriptor_sha256===c.descriptor&&receipt.original_binary_reads===0&&receipt.native_or_original_actions===0&&receipt.ref_mutations===0);
 add("47 current core reads and six binding reads declared",receipt.core_complete_text_versions===47&&receipt.binding_complete_text_versions===6&&receipt.total_current_packet_versions_before_this_receipt===53&&receipt.core_reads.length===47&&receipt.binding_reads.length===6&&receipt.inherited_documentary_versions_read===3);
 add("current core receipt complete and truthful attribution",rr.core_commit===c.core&&rr.core_tree===i.current.metadata.tree.sha&&rr.actual_base===c.base&&rr.complete_text_versions===47&&rr.files.length===47&&same(rr.files,receipt.core_reads)&&rr.files.every(x=>x.commit===c.core&&x.complete_read===true&&x.exact===true&&x.git_blob_sha1===x.api_git_blob));
 add("six actual bound documentary readback pins",receipt.binding_reads.every(x=>{const name=x.path.slice(c.prefix.length+1),r=F[name];return r&&x.commit===c.binding&&x.complete_read===true&&x.exact===true&&x.git_blob_sha1===x.api_git_blob&&pin(H(r.content),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob_sha1});}));
 add("receipt metadata comparison matches fetched comparison",same(receipt.actual_binding_verification.actual_changed_paths,comp.files.map(x=>x.filename))&&receipt.actual_binding_verification.complete_reads===6&&receipt.actual_binding_verification.primary_files===4&&receipt.actual_binding_verification.changed_leaves===6&&receipt.actual_binding_verification.receipt_files===2&&receipt.actual_binding_verification.source_audit_reviews_controller_workflow_unchanged===true&&receipt.actual_binding_verification.scope_unfrozen===true&&receipt.actual_binding_verification.approval_fields_null===true);
 const previous=i.publication.inherited_receipts["PUBLICATION_READBACK.json"],fs=receipt.final_step;
 add("complete previous publication receipt retained",previous.commit===c.core&&previous.content===fs.prior_complete_receipt_text&&pin(H(previous.content),fs.prior_complete_receipt_pin)&&previous.sha===H(previous.content).git_blob&&fs.prior_complete_receipt_origin===c.core&&fs.sole_parent===c.binding&&fs.only_replaced_path===c.prefix+"/PUBLICATION_READBACK.json"&&same(fs.expected_source_audit_review_controller_workflow_changes,[]));
 add("final contract and delta whole pins",pin(H(F["CONTROL_REVIEW_CONTRACT.json"].content),receipt.current_contract)&&pin(H(F["FINAL_BINDING_DELTA.json"].content),receipt.final_delta));
 add("author271 count attributed not added to reviewer credit",receipt.static_preparation_checks.passed===271&&receipt.static_preparation_checks.failed===0&&rr.static_reconstruction.checks_passed===271&&rr.static_reconstruction.checks_failed===0&&rr.static_reconstruction.production_controller_executed===false&&rr.static_reconstruction.original_or_native_actions===0);
 add("author source and review counts",rr.static_reconstruction.source_files===6&&rr.static_reconstruction.review_files===3&&rr.static_reconstruction.reproduced_generated_files===31&&rr.static_reconstruction.files===47);
 add("author 128 metadata assertions preserved as author claims",rr.metadata_checks.length===128&&rr.metadata_checks.every(x=>x.pass===true)&&rr.original_member_subtree===manifest.original_member_subtree&&rr.original_grafts===111&&rr.original_binary_contents_read===false&&rr.current_control_approval===false&&rr.native_or_original_actions===0);
 add("receipt truthful authorship matches current source binding",same(receipt.source_authorship_disclosure,manifest.source_authorship_disclosure)&&same(manifest.source_authorship_disclosure,j(C["SOURCE_API_BINDINGS.json"]).authorship));
 const hc=j(C["preparation/PREPARATION_HARNESS_CORRECTION.json"]);
 add("preparation-only missing initialization failure retained",hc.kind==="PREPARATION_ONLY_HARNESS_CORRECTION"&&hc.observed_error==="ReferenceError: workflow is not defined"&&typeof hc.before==="string"&&typeof hc.after==="string"&&hc.before!==hc.after);
 add("preparation-only correction did not invoke native controller",hc.production_controller_executed===false&&hc.native_actions===0&&hc.restored_workflow_initialization===true&&hc.reinstated_exact_controller_count_patches===12&&rr.preparation_failure_preserved==="preparation/PREPARATION_HARNESS_CORRECTION.json");
 return {checks:out};
}


function review(i,H,parse,regions){
 const a=reviewControls(i,H,regions),b=reviewSources(i,H,parse),c=reviewPublication(i,H),checks=[...a.checks,...b.checks,...c.checks];
 return {schema:"p196-incoming-three-carry-ports-control-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,changed_callables:a.changed_callables,type_details:b.type_details,full_public_types:b.full_public_types,full_expanded_types:b.full_expanded_types,raw_public_types:b.raw_public_types,raw_expanded_types:b.raw_expanded_types,explicit_argument_counts:b.explicit_argument_counts,controller_substitutions:19,workflow_substitutions:3,regions:35,callables:32,unchanged_callables:27,nested_closures:2};
}
