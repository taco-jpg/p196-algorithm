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
 add("exact six module order",same(modules,i.expected_targets.map(x=>x.module)));
 add("exact independently reconstructed targets",same(scope.targets,i.expected_targets));
 add("exact 1/1/1/3/3/1 full endpoint partition",same(scope.targets.map(t=>t.endpoints.length),[1,1,1,3,3,1])&&eps.length===10&&new Set(eps).size===10);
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
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const now=assignment(control,name),before=assignment(old,name),first=before.indexOf(oldPeers[0]);const wanted=before.slice(0,first).concat(newPeers,before.slice(first+oldPeers.length));add(name+" whole protected file list exact outside genuine peers",first>=0&&same(before.slice(first,first+oldPeers.length),oldPeers)&&same(now,wanted)&&new Set(now).size===now.length);add(name+" all six genuine peers included exactly once",newPeers.length===6&&newPeers.every(p=>now.filter(x=>x===p).length===1));}
 const ex=cr.find(x=>x.name==="NativeGate.execute").body,co=cr.find(x=>x.name==="collect").body;
 add("truthful accepted 6/10/18 receipt summary",ex.includes("assert len(self.receipts)==18 and len(self.accepted)==6")&&ex.includes('"endpoint_count":10,"explicit_imported_types":10')&&ex.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18')&&ex.includes("self.receipts[-3:]"));
 add("all six imported audit sources collected",co.includes("for index in range(1,7):")&&!co.includes("range(1,4)"));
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
 add("exact ten ordered whole type maps",Object.keys(maps.full_public_types).length===10&&same(Object.keys(maps.full_public_types),scope.targets.flatMap(x=>x.endpoints)));
 add("all six source authors disclosed",api.authorship.source_authors.length===6&&same(api.authorship.source_authors.map(x=>x.module),scope.targets.map(t=>t.module))&&api.authorship.source_authors.every(x=>typeof x.author==="string"&&x.author.length>0));
 add("all six actual assigned genuine peers retained",i.selected.every((x,n)=>x.peer_origin.commit===i.expected_sources[n].peer_origin.commit&&x.peer_origin.path===i.expected_sources[n].peer_origin.path&&x.peer_origin.content===i.expected_sources[n].peer_origin.content));
 add("no source-mathematical reapproval by control preparer",api.mathematical_review_reexecution===false&&api.preparer_source_edit===false&&api.authorship.mathematical_review_reexecution===false&&api.authorship.no_source_author_is_substituted_for_the_selected_genuine_source_peer===true);
 return {checks:out,type_details:details,...maps};
}

function reviewBinding(i,H,parse){
 const checks=[],add=(name,v)=>checks.push({name,pass:!!v}),run=(name,f)=>{try{add(name,f());}catch(e){checks.push({name,pass:false,error:String(e.message||e)});}},j=r=>JSON.parse(r.content),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,C=i.current.files,F=i.publication.files,B=i.baseline,scope=j(F["scope.json"]),md=j(C["METADATA_DELTA.json"]),fd=j(F["FINAL_BINDING_DELTA.json"]),receipt=j(F["PUBLICATION_READBACK.json"]),cr=j(F["CORE_READBACK_RECEIPT.json"]),lineage=j(C["NATIVE_ATTEMPT_LINEAGE.json"]),prior=j(i.prior_result),repair=j(C["FOURTEEN_WIDTH_REPAIR_BINDING.json"]),manifest=j(F["PREPARATION_MANIFEST.json"]),baselineBinding=j(C["BASELINE_BINDINGS.json"]);
 add("actual current core tree and stated parent list",i.current.metadata.sha===c.core&&i.current.metadata.tree.sha===c.core_tree&&same(i.current.metadata.parents.map(x=>x.sha),c.core_parents));
 add("actual preparation evidence remains saved d7aa",manifest.preparation_evidence_base===i.prior_result.commit&&baselineBinding.actual_base===i.prior_result.commit&&i.prior_result.commit==="d7aa18b74129eaa223f64cc120df4d5a817a7c8d");
 add("actual successful engine baseline remains39dd/5ef",manifest.baseline_core===c.baseline_core&&manifest.baseline_final===c.baseline_final&&baselineBinding.reviewed_core===c.baseline_core&&baselineBinding.documentary_final===c.baseline_final);
 add("FIVE remains an unapproved inactive intermediate",i.superseded.status==="SUPERSEDED_INACTIVE_PREPARATION_NO_GENUINE_CONTROL_REPORT"&&i.superseded.no_current_approval===true&&i.superseded.core!==c.core&&i.superseded.selection.modules===5&&i.superseded.successor_required_counts.new_module_count===6);
 add("binding first parent is current executable core",i.publication.binding_metadata.sha===c.binding&&i.publication.binding_metadata.parents[0].sha===c.core);
 add("receipt-only final actual parent and tree",i.publication.final_metadata.sha===c.final&&i.publication.final_metadata.tree.sha===c.final_tree&&same(i.publication.final_metadata.parents.map(x=>x.sha),[c.binding]));
 add("independently reconstructed complete project",C["PROJECT_CLOSURE.json"].content===i.expected_project.content);
 add("independently reconstructed complete full-type inventory",C["FULL_TYPE_INVENTORY.json"].content===i.expected_inventory.content);
 for(let n=0;n<6;n++)for(const role of ["source","audit"])add("unaltered actual selected source pair "+n+" "+role,i.selected[n][role].content===i.expected_sources[n][role].content);
 add("actual first source repair peer preserved",repair.genuine_source_peer.commit===i.expected_sources[0].peer_origin.commit&&repair.genuine_source_peer.path===i.expected_sources[0].peer_origin.path&&pin(H(i.selected[0].peer.content),repair.genuine_source_peer));
 add("both first repaired origins bound",repair.paired_source.commit===scope.targets[0].source_origin_commit&&repair.paired_audit.commit===scope.targets[0].audit_origin_commit&&pin(H(i.selected[0].source.content),repair.paired_source)&&pin(H(i.selected[0].audit.content),repair.paired_audit));
 run("single exact Fourteen repair forward",()=>repair.complete_delta.frames.length===1&&forward(i.repair_baseline.source.content,repair.complete_delta.frames)===i.selected[0].source.content);
 run("single exact Fourteen repair inverse",()=>forward(i.selected[0].source.content,repair.complete_delta.frames,true)===i.repair_baseline.source.content);
 add("Fourteen audit remains exact",i.selected[0].audit.content===i.repair_baseline.audit.content);
 add("Fourteen repair is source-only and unchanged by preparer",repair.native_acceptance===false&&repair.source_changed_by_preparer===false);
 add("actual saved native identity preserved",prior.identity.head==="2b034f5e9e8dc074f0a14c8799ee7e9bc4708d62"&&prior.identity.run_id===51996101172&&prior.identity.job_id===160765217074&&prior.identity.run_attempt===1);
 add("actual166 checks with partial1/full2 acceptance",prior.checks_passed===166&&prior.checks_failed===0&&prior.accepted_module_count===1&&prior.accepted_endpoint_count===2&&prior.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
 add("actual accepted failed and unattempted partition",same(prior.partition,{accepted:["P196.Actual196NongrowthAdjacency.TwoNineAffineUpperIncomingProfile"],failed:["P196.Actual196NongrowthAdjacency.FourteenThirteenNineIncomingProfile"],incomplete_unaccepted:[],unattempted:["P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile"]}));
 add("accepted TwoNine has three successful original receipts",prior.accepted.length===1&&prior.accepted[0].stage_receipts.length===3&&prior.accepted[0].stage_receipts.every(x=>x.status==="PASS"));
 add("actual full prior result preserved in lineage",pin(H(i.prior_result.content),lineage.prior)&&lineage.prior.commit===i.prior_result.commit&&same(lineage.prior.identity,prior.identity)&&same(lineage.prior.partition,prior.partition)&&same(lineage.prior.accepted,prior.accepted)&&lineage.prior.full_cohort_native_acceptance===false);
 add("actual failure bound in repair provenance",pin(H(i.prior_result.content),repair.actual_saved_failure)&&repair.actual_saved_failure.commit===i.prior_result.commit);
 add("all33 accepted exclusions exact and disjoint",lineage.known_accepted_targets_excluded.length===33&&same(lineage.known_accepted_targets_excluded,i.expected_accepted)&&new Set(lineage.known_accepted_targets_excluded).size===33&&lineage.known_accepted_targets_excluded.every(x=>!scope.targets.some(t=>t.module===x)));
 add("six current module order and paired origins exact",same(lineage.successor.modules,scope.targets.map(x=>x.module))&&same(lineage.successor.source_pairs,scope.targets.map(x=>({module:x.module,source:x.source_origin_commit,audit:x.audit_origin_commit}))));
 add("no accepted replay original acquisition or native action in lineage",lineage.accepted_proof_reexecutions===0&&lineage.original_requests===0&&lineage.native_actions===0);
 add("manifest reflects actual prior partition",manifest.actual_prior_accepted_modules===1&&manifest.actual_prior_accepted_endpoints===2&&same(manifest.actual_prior_failed,prior.partition.failed)&&same(manifest.actual_prior_unattempted,prior.partition.unattempted)&&manifest.known_accepted_targets_excluded===33);
 add("manifest exact current scope",same(manifest.counts,{new_modules:6,new_endpoints:10,new_stages:18,old_imports:6})&&manifest.old_imports===6&&manifest.old_grafts===111&&manifest.source_review_count===6);
 add("all exact genuine report origins in manifest",same(manifest.genuine_source_reports,scope.targets.map(x=>x.original_source_review)));
 const priorByName={"scope.json":B.scope,"CONTROL_REVIEW_CONTRACT.json":B.contract,"PROJECT_CLOSURE.json":B.roles.project_closure,"FULL_TYPE_INVENTORY.json":B.types,"SOURCE_API_BINDINGS.json":B.core_files["SOURCE_API_BINDINGS.json"],"NATIVE_ATTEMPT_LINEAGE.json":B.core_files["NATIVE_ATTEMPT_LINEAGE.json"]};
 add("six complete actual preparatory metadata frames",md.frames.length===6&&same(md.frames.map(x=>x.path.slice(c.prefix.length+1)).sort(),Object.keys(priorByName).sort()));
 for(const f of md.frames){const n=f.path.slice(c.prefix.length+1);run("whole metadata before and forward "+n,()=>f.before===priorByName[n].content&&f.after===C[n].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin)&&f.full_forward_replacement===true);add("whole metadata inverse "+n,f.after===C[n].content&&f.before===priorByName[n].content&&f.full_inverse_replacement===true);}
 const wanted=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json"],expectedLeaves={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]};
 add("four actual documentary frames and six leaves",fd.frames.length===4&&fd.primary_documentary_files===4&&fd.changed_json_leaves===6&&same(fd.frames.map(x=>x.path.slice(c.prefix.length+1)).sort(),wanted.slice().sort()));
 for(const f of fd.frames){
  const n=f.path.slice(c.prefix.length+1),a=JSON.parse(f.before_text),b=JSON.parse(f.after_text),changes=semanticChanges(a,b);
  add("actual raw core and bound frame "+n,f.before_text===C[n].content&&f.after_text===F[n].content&&pin(H(f.before_text),f.before_pin)&&pin(H(f.after_text),f.after_pin));
  add("exact only null-to-core path-array leaves "+n,same(changes,f.changes)&&same(changes.map(x=>x.path.join(".")),expectedLeaves[n])&&changes.every(x=>x.path.length===1&&x.before===null&&x.after===c.core)&&f.changed_json_leaves===changes.length);
  const fo=JSON.parse(f.before_text),io=JSON.parse(f.after_text);for(const x of f.changes){fo[x.path[0]]=x.after;io[x.path[0]]=x.before;}
  add("full forward documentary substitution "+n,JSON.stringify(fo,null,2)+"\n"===f.after_text&&f.forward_exact===true);
  add("full inverse documentary substitution "+n,JSON.stringify(io,null,2)+"\n"===f.before_text&&f.inverse_exact===true);
 }
 add("two complete inherited receipt replacements",fd.receipt_file_replacements.length===2&&same(fd.receipt_file_replacements.map(x=>x.path.slice(c.prefix.length+1)).sort(),["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].sort()));
 for(const f of fd.receipt_file_replacements){const n=f.path.slice(c.prefix.length+1);add("actual inherited receipt inverse "+n,f.core_origin===c.core&&f.before_text===C[n].content&&pin(H(f.before_text),f.before_pin)&&i.current.directory.find(x=>x.name===n)?.sha===H(f.before_text).git_blob);}
 add("new complete core receipt pin",pin(H(F["CORE_READBACK_RECEIPT.json"].content),fd.new_core_readback_receipt_pin));
 const changed=i.publication.core_to_binding.files,expected=wanted.concat(["CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"]).map(n=>c.prefix+"/"+n).sort();
 add("actual six documentary modifications only",changed.length===6&&changed.every(x=>x.status==="modified")&&same(changed.map(x=>x.filename).sort(),expected)&&same(fd.expected_core_to_binding_paths.slice().sort(),expected)&&same(receipt.core_to_binding_exact_paths.slice().sort(),expected));
 add("actual final changes only publication receipt",i.publication.binding_to_final.files.length===1&&i.publication.binding_to_final.files[0].filename===c.prefix+"/PUBLICATION_READBACK.json"&&i.publication.binding_to_final.files[0].status==="modified"&&receipt.receipt_only_child===true);
 add("no source audit peer executable edit after core",fd.source_audit_review_controller_workflow_changes===false&&receipt.executable_source_audit_review_changes_after_core===false);
 add("prior publication receipt bound by actual complete bytes",receipt.prior_publication_receipt.commit===c.core&&receipt.prior_publication_receipt.path===C["PUBLICATION_READBACK.json"].path&&pin(H(C["PUBLICATION_READBACK.json"].content),receipt.prior_publication_receipt)&&receipt.prior_publication_receipt.current_core_metadata_exact===true);
 add("core binding and final identities exact in receipts",cr.core_commit===c.core&&cr.core_tree===c.core_tree&&receipt.source_core===c.core&&receipt.source_core_tree===c.core_tree&&receipt.binding_commit===c.binding&&receipt.binding_tree===c.binding_tree&&receipt.required_reviewed_commit===c.core&&receipt.required_source_snapshot===c.core);
 const coreReads=receipt.full_text_readbacks.filter(x=>x.commit===c.core),bindingReads=receipt.full_text_readbacks.filter(x=>x.commit===c.binding);
 add("actual75 core and six bound complete versions accounted",cr.files.length===75&&cr.complete_text_versions===75&&same(coreReads,cr.files)&&bindingReads.length===6&&receipt.full_text_readbacks.length===81&&receipt.complete_text_versions_before_this_receipt===81);
 add("all declared complete readback flags true",cr.files.every(x=>x.exact===true)&&receipt.full_text_readbacks.every(x=>x.exact===true));
 const metadata=[...i.current.directory,...Object.values(i.current.subdirectories).flat()],actualTexts=[...Object.values(C),...i.selected.flatMap(x=>[x.source,x.audit,x.peer])],byPath=new Map(actualTexts.map(x=>[x.path,x]));
 const baselineCopies={"COMBINED_CONTROL_REVIEW.json":B.peer,"CONTROL_REVIEW_CONTRACT.json":B.contract,"FULL_TYPE_INVENTORY.json":B.types,"PROJECT_CLOSURE.json":B.roles.project_closure,"prepare_affine_nine_consumers_gate.py":B.roles.controller,"research-serotine95-affine-nine-consumers.yml.txt":B.roles.workflow,"scope.json":B.scope,"ORIGINAL_ACCEPTANCE.json":i.prior_result};
 for(const [n,r]of Object.entries(baselineCopies))byPath.set(c.prefix+"/"+c.baseline_subdirectory+"/"+n,r);
 for(const r of cr.files){const actual=byPath.get(r.path),meta=metadata.find(x=>x.path===r.path);run("core receipt actual text or Git metadata "+r.path.slice(c.prefix.length+1),()=>r.commit===c.core&&(actual?pin(H(actual.content),r):!!meta&&meta.sha===(r.git_blob||r.git_blob_sha1)&&meta.size===r.bytes));}
 for(const r of bindingReads){const n=r.path.slice(c.prefix.length+1);add("whole bound documentary receipt "+n,r.commit===c.binding&&!!F[n]&&pin(H(F[n].content),r));}
 add("receipt exact current scope and descriptor",same(receipt.counts,{new_modules:6,new_endpoints:10,new_stages:18,old_imports:6})&&receipt.target_descriptor_sha256===c.descriptor&&receipt.binding_four_primary_frames_six_changed_leaves===true);
 add("literal19/3 and complete35/27/2 manifest claims",manifest.controller_substitutions===19&&manifest.workflow_substitutions===3&&manifest.total_regions===35&&manifest.unchanged_regions===29&&manifest.whole_callables===32&&manifest.unchanged_callables===27&&manifest.nested_closures===2&&manifest.unchanged_nested_closures===2);
 add("old6 and111 preserved without binary reads",receipt.original_imports===6&&receipt.original_grafts===111&&receipt.original_binary_reads===0&&cr.original_binary_reads===0&&receipt.accepted_targets_excluded===33);
 for(const r of receipt.original_metadata_checks){const actual=i.current.directory.find(x=>x.name===r.name),old=B.directory.find(x=>x.name===r.name);add("receipt original metadata exact "+r.name,r.kind==="metadata_only"&&r.pass===true&&actual?.sha===r.actual_git&&old?.sha===r.expected_git&&r.actual_git===r.expected_git);}
 add("six original metadata roles explicitly checked",same(receipt.original_metadata_checks.map(x=>x.name).sort(),["ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","restore_original_members.py","original_provider.py","INTAKE.json","original-members"].sort()));
 const author=j(C["AUTHOR_CHECKS.json"]),serialized=j(C["preparation/SERIALIZED_REPRODUCTION.json"]);
 add("author427 checks preserved separately",author.checks_passed===427&&author.checks_failed===0&&author.production_controller_executed===false&&receipt.author_checks.passed===427&&receipt.author_checks.failed===0&&cr.author_checks===427);
 add("actual author serialized reproduction report bound",same(serialized,receipt.serialized_reproduction)&&same(serialized,cr.serialized_reproduction)&&serialized.status==="PASS"&&serialized.checks_passed===427&&serialized.checks_failed===0&&serialized.production_controller_executed===false&&serialized.native_calls===0&&serialized.descriptor===c.descriptor);
 const sup=j(C["SUPERSESSION_FROM_FIVE.json"]);
 add("actual superseded FIVE provenance retained",sup.preserved_five.core===i.superseded.core&&sup.preserved_five.binding===i.superseded.binding&&sup.preserved_five.final===i.superseded.final&&sup.preserved_five.control_approval===false&&sup.preserved_five.native_activation===false&&same(sup.preserved_five,receipt.preserved_unactivated_five));
 add("actual supersession preserves genuine engine baseline",sup.genuine_engine_baseline.core===c.baseline_core&&sup.genuine_engine_baseline.final===c.baseline_final&&pin(H(B.peer.content),sup.genuine_engine_baseline.peer));
 add("only actual wrap added after historical FIVE",sup.first_five_targets_and_types_unchanged===true&&sup.sole_added_module===scope.targets[5].module&&same(scope.targets.slice(0,5),i.expected_targets.slice(0,5))&&same(sup.current_counts,receipt.counts)&&sup.FIVE_control_approval_claimed===false&&sup.FIVE_activation_claimed===false&&sup.current_activation_claimed===false);
 for(const role of ["source","audit"])add("actual added wrap "+role+" bound",pin(H(i.selected[5][role].content),sup.sole_added_source_pair[role])&&sup.sole_added_source_pair[role].commit===scope.targets[5][role+"_origin_commit"]);
 add("added wrap actual genuine peer bound",pin(H(i.selected[5].peer_origin.content),sup.sole_added_source_pair.genuine_peer)&&sup.sole_added_source_pair.genuine_peer.commit===i.selected[5].peer_origin.commit);
 const fh=j(C["preparation/REPORT_FIELD_FAILURE_HISTORY.json"]),initial=fh.actual_initial_failure;
 add("actual175/1 documentary failure preserved",initial.counts.passed===175&&initial.counts.failed===1&&initial.checks.filter(x=>!x.pass).length===1&&initial.checks.find(x=>!x.pass).id==="required complete-type match flag wrap"&&initial.source_mathematics_not_rejected===true);
 add("actual failure resolved through genuine report only",fh.source_and_audit_unchanged===true&&fh.production_contract_unchanged===true&&pin(H(i.selected[5].peer_origin.content),fh.current_selected_genuine_report)&&fh.current_selected_genuine_report.commit===i.selected[5].peer_origin.commit&&receipt.prior_report_contract_failure.resolved_by_genuine_report_commit===i.selected[5].peer_origin.commit&&receipt.prior_report_contract_failure.source_audit_controller_parser_changes===false);
 add("published receipt preserves prior175/1 history",receipt.prior_report_contract_failure.passed===175&&receipt.prior_report_contract_failure.failed===1&&same(cr.prior_report_failed_checks,initial.counts)&&receipt.prior_report_contract_failure.exact_failure_history_path==="preparation/REPORT_FIELD_FAILURE_HISTORY.json");
 add("final scope remains unarmed",receipt.scope_status==="UNFROZEN"&&receipt.selection_status==="CURRENT_DISTINCT_SIX_CONTROLS_PENDING"&&receipt.current_native_acceptance===false&&receipt.root_control_review===null&&receipt.independent_control_review===null&&receipt.activation_base===null&&receipt.expected_current_native_head===null&&fd.root_control_review===null&&fd.independent_control_review===null&&fd.activation_base===null&&Object.values(receipt.operations).every(x=>x===0)&&Object.values(cr.operations).every(x=>x===0));
 return {checks,accepted_targets_excluded:lineage.known_accepted_targets_excluded,source_frames:1,metadata_frames:6,final_documentary_frames:4,final_snapshot_leaves:6};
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
