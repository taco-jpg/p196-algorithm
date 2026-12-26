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
 add("exact six module order",same(modules,["SixteenNineSmallFivePredecessorProfile","TenNineOneIncomingProfile","FiveNineSmallIncomingProfile","SevenSixElevenAffineIncomingProfile","FiveNineUpperSmallIncomingProfile","FourteenFourThreeSelectedPredecessor"].map(x=>"P196.Actual196NongrowthAdjacency."+x)));
 add("exact 1/1/2/2/2/2 full endpoint partition",same(scope.targets.map(t=>t.endpoints.length),[1,1,2,2,2,2])&&eps.length===10&&new Set(eps).size===10);
 add("whole target descriptor",H(stable(scope.targets)).sha256===c.descriptor&&assignment(control,"TARGET_DESCRIPTOR_SHA")===c.descriptor);
 add("controller complete modules",same(assignment(control,"EXPECTED_MODULES"),modules));
 add("controller complete endpoints",same(assignment(control,"EXPECTED_ENDPOINTS"),eps));
 add("scope and contract exact 6/10/18/6",Object.entries(c.expected_counts).every(([k,v])=>scope[k]===v&&contract[k]===v));
 add("standard schema and required status",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 add("immutable reviewed/source binding",contract.reviewed_commit===c.core&&contract.source_snapshot===c.core&&scope.source_commit===c.core&&ready.source_commit===c.core);
 add("core documentary fields previously pending",j(C["CONTROL_REVIEW_CONTRACT.json"]).reviewed_commit===null&&j(C["CONTROL_REVIEW_CONTRACT.json"]).source_snapshot===null&&j(C["scope.json"]).source_commit===null);
 add("scope inactive and approvals null",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&ready.activation_allowed===false&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null);
 add("no accepted proof reruns or collateral work",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false&&scope.pending119_dependencies.length===0);
 add("same reserved branch",scope.activation_branch===j(B.scope).activation_branch&&assignment(control,"BRANCH")===assignment(old,"BRANCH"));
 add("source review preservation contract",contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0&&scope.target_sources_unchanged===true);
 add("actual genuine baseline identity",B.peer.commit===c.baseline_peer&&peer.reviewed_commit===c.baseline_core&&peer.final_documentary_commit===c.baseline_final&&peer.schema===contract.required_schema&&peer.status===contract.required_status&&peer.checks_failed===0&&peer.blockers.length===0);
 add("actual baseline report whole pin",pin(H(B.peer.content),d.baseline.genuine_peer)&&d.baseline.genuine_peer.commit===c.baseline_peer);
 add("exact eighteen controller and three workflow frames",d.controller.patches.length===18&&d.workflow.patches.length===3);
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
 const additions=scope.targets.slice(4).map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const now=assignment(control,name),before=assignment(old,name);add(name+" only two actual peer additions",same(now.filter(x=>!before.includes(x)),additions)&&before.every(x=>now.includes(x))&&new Set(now).size===now.length);add(name+" all six genuine peers included",scope.targets.every(t=>now.includes(t.original_source_review.local_file)));}
 const ex=cr.find(x=>x.name==="NativeGate.execute").body,co=cr.find(x=>x.name==="collect").body;
 add("truthful accepted 6/10/18 receipt summary",ex.includes("assert len(self.receipts)==18 and len(self.accepted)==6")&&ex.includes('"endpoint_count":10,"explicit_imported_types":10')&&ex.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18'));
 add("all six imported audit sources collected",co.includes("for index in range(1,7):")&&!co.includes("range(1,5)"));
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
 add("exact new project closure",same(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&project.new_module_count===6&&project.new_endpoint_count===10&&project.new_native_stages===18);
 add("old six then new six and no unselected dependency",same(project.project_order,project.old_modules.map(x=>x.module).concat(modules))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 add("all new imports topologically bound",scope.targets.every(t=>same(project.project_edges[t.module],t.imports)&&t.imports.every(d=>project.project_order.indexOf(d)>=0&&project.project_order.indexOf(d)<project.project_order.indexOf(t.module))));
 add("all old import edges preserved",project.old_modules.every(t=>same(project.project_edges[t.module],bp.project_edges[t.module])));
 return {checks:out,changed_callables:changed};
}

function reviewSources(i,H,parse){
 const out=[],add=(name,value)=>out.push({name,pass:!!value}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,scope=j(F["scope.json"]),iv=j(C["FULL_TYPE_INVENTORY.json"]),api=j(C["SOURCE_API_BINDINGS.json"]),project=j(C["PROJECT_CLOSURE.json"]);
 const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},explicit_argument_counts:{}},details=[];
 add("six inventory and source-API records",iv.new_module_count===6&&iv.new_endpoint_count===10&&iv.modules.length===6&&api.targets.length===6);
 for(let n=0;n<6;n++){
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
 add("exact ten ordered whole type maps",Object.keys(maps.full_public_types).length===10&&same(Object.keys(maps.full_public_types),scope.targets.flatMap(x=>x.endpoints)));
 add("Incoming two source contributions retain actual R126 peers",i.selected[1].peer_origin.commit==="eb080acb25c017fcfb687f39e4df5ee314bc80eb"&&i.selected[3].peer_origin.commit==="8aec9f2137ac6a17e3dafcd8e632a833a69c59a5"&&same(api.authorship.source_authors.filter(x=>x.author==="Incoming").map(x=>x.module),[scope.targets[1].module,scope.targets[3].module]));
 add("R134 sixth source retains separate actual Root peer",i.selected[5].peer_origin.commit==="852324eef679cd8313a3dc3785dac89c4aa8203b");
 add("no source-mathematical reapproval by control preparer",api.mathematical_review_reexecution===false&&api.preparer_source_edit===false&&api.authorship.mathematical_review_reexecution===false&&api.authorship.no_source_author_is_substituted_for_the_selected_genuine_source_peer===true);
 return {checks:out,type_details:details,...maps};
}

function reviewPublication(i,H){
 const out=[],add=(name,v)=>out.push({name,pass:!!v}),j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,scope=j(F["scope.json"]),manifest=j(F["PREPARATION_MANIFEST.json"]),ready=j(F["READINESS.json"]),lineage=j(C["NATIVE_ATTEMPT_LINEAGE.json"]),prior=j(i.prior_result),peer=j(i.baseline.peer),project=j(C["PROJECT_CLOSURE.json"]),modules=scope.targets.map(x=>x.module);
 const excluded=manifest.known_accepted_targets_excluded;
 add("all twenty-six accepted targets excluded exactly",excluded.length===26&&new Set(excluded).size===26&&same(excluded,peer.accepted_targets_excluded)&&same(excluded,lineage.known_accepted_targets_excluded)&&excluded.every(x=>!modules.includes(x)));
 add("actual prior original result full binding",pin(H(i.prior_result.content),lineage.prior)&&i.prior_result.commit===lineage.prior.commit&&i.prior_result.path===lineage.prior.path);
 add("actual prior zero acceptance is preserved",prior.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&prior.checks_passed===86&&prior.checks_failed===0&&prior.accepted_module_count===0&&prior.accepted_endpoint_count===0&&prior.full_cohort_native_acceptance===false);
 add("actual prior identity and failed/unattempted partition",same(prior.identity,lineage.prior.identity)&&same(prior.partition,lineage.prior.partition)&&same(prior.partition.failed,[modules[0]])&&same(prior.partition.unattempted,modules.slice(1,4))&&prior.partition.accepted.length===0);
 add("actual inactive evidence remains core parent",i.current.metadata.parents.some(x=>x.sha===c.base)&&lineage.prior.commit===c.base&&manifest.actual_base===c.base);
 add("unrelated UNKNOWN SixProfiles intake is not a prerequisite",ready.original_intake_required===false&&ready.old_original_imports===6&&ready.old_original_grafts===111&&ready.new_native_calls===0&&!project.old_modules.some(x=>/TwelveSevenNine|FourteenThreeEight/.test(x.module)));
 const d=j(F["FINAL_BINDING_DELTA.json"]);
 add("four complete raw final binding frames",d.frames.length===4&&d.exact_changed_document_count===4&&d.semantic_change_count===15&&d.reviewed_commit===c.core&&d.source_snapshot===c.core);
 let count=0;
 for(const f of d.frames){
  const name=f.path.slice(c.prefix.length+1),before=C[name]?.content,after=F[name]?.content;
  add("actual full before/after document "+name,before===f.before&&after===f.after&&pin(H(before),f.before_pin)&&pin(H(after),f.after_pin));
  const changes=semanticChanges(JSON.parse(before),JSON.parse(after));
  add("exact semantic change list "+name,same(changes,f.semantic_changes));
  const a=JSON.parse(before),b=JSON.parse(after);
  for(const x of changes){let aa=a,bb=b;for(const k of x.path.slice(0,-1)){aa=aa[k];bb=bb[k];}aa[x.path.at(-1)]=x.after;bb[x.path.at(-1)]=x.before;}
  add("whole document semantic forward and inverse "+name,same(a,JSON.parse(after))&&same(b,JSON.parse(before)));
  count+=changes.length;
 }
 add("fifteen semantic leaves with no executable changes",count===15&&d.executable_source_audit_review_changes===0&&d.scope_status==="UNFROZEN"&&d.root_control_review===null&&d.independent_control_review===null&&d.activation_base===null);
 const paths=d.frames.map(x=>x.path).concat(c.prefix+"/FINAL_BINDING_DELTA.json",c.prefix+"/CORE_READBACK_RECEIPT.json").sort(),comp=i.publication.core_to_binding;
 add("actual six-path documentary child",comp.base===c.core&&comp.head===c.binding&&comp.ahead_by===1&&comp.behind_by===0&&same(comp.files.map(x=>x.filename).sort(),paths)&&comp.files.every(x=>x.status==="modified"));
 const end=i.publication.binding_to_final;
 add("receipt-only final actual comparison",end.base===c.binding&&end.head===c.final&&end.files.length===1&&end.files[0].filename===c.prefix+"/PUBLICATION_READBACK.json"&&end.files[0].status==="modified"&&end.ahead_by===1);
 add("binding and final exact sole-parent ancestry",i.publication.binding_metadata.parents.length===1&&i.publication.binding_metadata.parents[0].sha===c.core&&i.publication.final_metadata.parents.length===1&&i.publication.final_metadata.parents[0].sha===c.binding);
 add("final manifest exact core and untouched source status",manifest.source_snapshot===c.core&&manifest.reviewed_commit===c.core&&manifest.target_descriptor_sha256===c.descriptor&&manifest.source_or_audit_edits===false&&manifest.native_or_original_actions===0&&manifest.scope_approval===null);
 for(const [name,r] of Object.entries(C)){const actual=F[name]||r,claim=manifest.files[name];if(claim)add("final manifest whole pin "+name,pin(H(actual.content),claim));}
 for(let n=0;n<6;n++)for(const role of ["source","audit","peer"]){const r=i.selected[n][role],name=r.path.slice(c.prefix.length+1);add("manifest selected full pin "+name,pin(H(r.content),manifest.files[name]));}
 const receipt=j(F["PUBLICATION_READBACK.json"]),rr=j(F["CORE_READBACK_RECEIPT.json"]);
 add("receipt immutable identities and actual trees",receipt.required_reviewed_commit===c.core&&receipt.source_snapshot===c.core&&receipt.documentary_binding===c.binding&&receipt.core_tree===i.current.metadata.tree.sha&&receipt.documentary_tree===i.publication.binding_metadata.tree.sha&&receipt.actual_inactive_base===c.base);
 add("receipt exact inactive scope",receipt.scope_status==="UNFROZEN"&&receipt.root_control_review===null&&receipt.independent_control_review===null&&receipt.activation_base===null&&receipt.target_descriptor_sha256===c.descriptor&&receipt.old_imports===6&&receipt.original_graft_count===111&&receipt.complete_raw_document_frames===4&&receipt.semantic_binding_changes===15&&receipt.source_audit_review_controller_workflow_changes_after_core===0);
 add("52 author core readbacks fully declared",rr.core===c.core&&rr.complete_read_count===52&&rr.full_text_readbacks.length===52&&rr.full_text_readbacks.every(x=>x.complete_text_equal===true&&x.git_blob===x.reported_git));
 add("six exact author documentary readbacks",receipt.documentary_full_text_readbacks.length===6&&receipt.documentary_full_text_readbacks.every(x=>x.complete_text_equal===true&&x.git_blob===x.reported_git));
 add("author count is attributed, not reviewer credit",receipt.author_static_checks===341&&receipt.static_failures===0&&receipt.serialized_reproduction.exact_serialized_file_reproduction===true);
 add("all author forbidden operation counters remain zero",Object.values(receipt.operations).every(x=>x===0)&&Object.values(rr.forbidden_operations).every(x=>x===0));
 return {checks:out};
}

function review(i,H,parse,regions){
 const a=reviewControls(i,H,regions),b=reviewSources(i,H,parse),c=reviewPublication(i,H),checks=[...a.checks,...b.checks,...c.checks];
 return {schema:"p196-incoming-six-width-upper-control-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,changed_callables:a.changed_callables,type_details:b.type_details,full_public_types:b.full_public_types,full_expanded_types:b.full_expanded_types,raw_public_types:b.raw_public_types,raw_expanded_types:b.raw_expanded_types,explicit_argument_counts:b.explicit_argument_counts,controller_substitutions:18,workflow_substitutions:3,regions:35,callables:32,unchanged_callables:27,nested_closures:2};
}
