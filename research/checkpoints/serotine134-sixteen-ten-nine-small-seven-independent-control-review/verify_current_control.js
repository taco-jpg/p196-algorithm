function verifyCurrentControl(I,H,P,R){
const checks=[],full_public_types={},full_expanded_types={},raw_public_types={},raw_expanded_types={},argument_counts={};
const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
const text=k=>I.inputs[k].content,json=k=>JSON.parse(text(k)),base=k=>I.baseline[k].content;
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const stable=x=>JSON.stringify(canonical(x));
const pinMatches=(raw,p)=>{const q=H(raw);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob||p.git_blob_sha1||p.api_git_blob);};
const constant=(body,name)=>{
 const re=new RegExp("^"+name+"\\s*=\\s*","m"),m=re.exec(body);if(!m)throw Error("Missing constant "+name);
 const start=m.index+m[0].length,first=body[start];let depth=0,quote=null,escape=false;
 if(first==='"'){let end=start+1;for(;end<body.length;end++){if(body[end]==='"'&&body[end-1]!=="\\")break;}return JSON.parse(body.slice(start,end+1));}
 for(let i=start;i<body.length;i++){const c=body[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==='"'||c==="'"){quote=c;continue;}if("[{(".includes(c))depth++;if("]})".includes(c)){depth--;if(depth===0)return JSON.parse(body.slice(start,i+1));}}
 throw Error("Unclosed constant "+name);
};
const scope=json("scope.json"),finalScope=json("final:scope.json"),contract=json("final:CONTROL_REVIEW_CONTRACT.json"),project=json("PROJECT_CLOSURE.json"),inventory=json("FULL_TYPE_INVENTORY.json"),api=json("SOURCE_API_BINDINGS.json"),delta=json("CONTROL_DELTA.json"),functions=json("FUNCTION_BINDINGS.json"),manifest=json("final:PREPARATION_MANIFEST.json"),controller=text("prepare_affine_nine_consumers_gate.py"),workflow=text("research-serotine95-affine-nine-consumers.yml.txt"),baselinePeer=json(I.baseline_review_key);


for(const [key,v] of Object.entries(I.inputs))check("actual text identity "+key,pinMatches(v.content,v.pin)&&(!v.reported_git||v.reported_git===v.pin.git_blob));
for(const [key,v] of Object.entries(I.baseline))check("cached authenticated baseline "+key,pinMatches(v.content,v.pin));
check("actual core is fixed",I.identity.core==="ad52a2481050b721fe01fc4d425d3e136bb40485"&&I.identity.tree==="51766240d6062eb889721e8778ed30e09bcdb9f6");
check("baseline genuine report exact advertised pin",pinMatches(text(I.baseline_review_key),delta.baseline.genuine_peer));
check("baseline genuine control identity",baselinePeer.schema===contract.required_schema&&baselinePeer.status===contract.required_status&&baselinePeer.reviewed_commit===I.identity.baseline_core&&baselinePeer.checks_failed===0&&eq(baselinePeer.blockers,[]));
check("baseline scope4/full5/12/old6",baselinePeer.new_module_count===4&&baselinePeer.new_endpoint_count===5&&baselinePeer.new_native_stages===12&&baselinePeer.old_module_count===6);
check("current scope4/full6/12/old6",scope.new_module_count===4&&scope.new_endpoint_count===6&&scope.new_native_stages===12&&scope.old_module_count===6);
check("core remains unarmed",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
check("final remains unarmed",finalScope.status==="UNFROZEN"&&finalScope.activation_base===null&&finalScope.root_control_review===null&&finalScope.independent_control_review===null);
check("no old work or new traces",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false);
check("fixed branch preserved",scope.activation_branch===json("actual-base:scope.json").activation_branch);
const patchProofs={};
for(const [kind,old,current,count] of [["controller",base("prepare_affine_nine_consumers_gate.py"),controller,11],["workflow",base("research-serotine95-affine-nine-consumers.yml.txt"),workflow,3]]){
 const item=delta[kind];check(kind+" exact patch count",item.patches.length===count);
 check(kind+" baseline whole identity",pinMatches(old,item.before));
 check(kind+" current whole identity",pinMatches(current,item.after));
 let forward=old;
 for(let p=0;p<item.patches.length;p++){const x=item.patches[p];check(kind+" unique forward frame"+p,forward.split(x.before).length-1===1);forward=forward.replace(x.before,x.after);}
 check(kind+" whole forward reconstruction",forward===current);
 let inverse=current;
 for(let p=item.patches.length-1;p>=0;p--){const x=item.patches[p];check(kind+" unique inverse frame"+p,inverse.split(x.after).length-1===1);inverse=inverse.replace(x.after,x.before);}
 check(kind+" whole inverse reconstruction",inverse===old);patchProofs[kind]={patch_count:count,whole_forward:forward===current,whole_inverse:inverse===old};
}


const oldRegions=R(base("prepare_affine_nine_consumers_gate.py")),newRegions=R(controller);
check("same35 executable regions",oldRegions.length===35&&newRegions.length===35&&eq(oldRegions.map(x=>[x.name,x.kind]),newRegions.map(x=>[x.name,x.kind])));
const names=functions.controller.regions;
check("author region inventory exactly matches actual spans",names.length===35&&eq(names.map(x=>[x.name,x.kind]),newRegions.map(x=>[x.name,x.kind])));
for(let n=0;n<newRegions.length;n++){
 const before=oldRegions[n],after=newRegions[n],claimed=names[n];
 check("whole region binding "+after.name,pinMatches(before.body,claimed.before)&&pinMatches(after.body,claimed.after)&&claimed.unchanged===(before.body===after.body));
}
const whole=oldRegions.filter(x=>x.kind==="def"&&x.name.split(".").length<=2),changed=whole.filter(x=>x.body!==newRegions.find(y=>y.name===x.name).body);
check("32 callables28 unchanged",whole.length===32&&changed.length===4&&functions.callables===32&&functions.unchanged_callables===28);
check("only four fixed-count callable changes",eq(changed.map(x=>x.name),["load_scope","bind_control_review","preflight","NativeGate.execute"]));
const edits={
 load_scope:['scope["new_endpoint_count"]==5','scope["new_endpoint_count"]==6'],
 bind_control_review:['review["new_endpoint_count"]==5','review["new_endpoint_count"]==6'],
 preflight:['project["new_endpoint_count"]==5','project["new_endpoint_count"]==6'],
 "NativeGate.execute":['"endpoint_count":5,"explicit_imported_types":5','"endpoint_count":6,"explicit_imported_types":6']
};
for(const [name,[before,after]] of Object.entries(edits)){const o=oldRegions.find(x=>x.name===name).body,n=newRegions.find(x=>x.name===name).body;check("only literal count change in "+name,o.split(before).length-1===1&&o.replace(before,after)===n);}
const closures=newRegions.filter(x=>x.name.split(".").length===3);
check("two nested closures exact",closures.length===2&&closures.every(x=>x.body===oldRegions.find(y=>y.name===x.name).body)&&functions.all_nested_closures_unchanged===true);
for(const name of ["native_limits","child_limits","observed_axioms","restore_original_imports","prepare","NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","execute","collect","main"])check("reused runtime/parser/resource primitive "+name,newRegions.find(x=>x.name===name).body===oldRegions.find(x=>x.name===name).body);
check("summary count4/4/12 unchanged",newRegions.find(x=>x.name==="NativeGate.execute").body.includes('"strict_compilations":4,"official_same_object_replays":4,"native_processes":12'));
check("collector stays four-target bounded",newRegions.find(x=>x.name==="collect").body.includes("for index in range(1,5):"));
check("workflow changes display labels only",delta.workflow.patches.every(x=>!x.before.includes("\n")&&!x.after.includes("\n")&&x.before.replace(/\bfive\b/g,"six")===x.after));


const modules=scope.targets.map(x=>x.module),endpoints=scope.targets.flatMap(x=>x.endpoints),descriptor=H(stable(scope.targets)).sha256;
check("ordered current module constants exact",eq(constant(controller,"EXPECTED_MODULES"),modules));
check("ordered full-six endpoint constants exact",eq(constant(controller,"EXPECTED_ENDPOINTS"),endpoints)&&endpoints.length===6&&new Set(endpoints).size===6);
check("target descriptor canonical hash exact",descriptor==="7abd206bd3d9f9f0cf166e943db9236cfa457ca9c8dbda2faf7e70a77cf39097"&&constant(controller,"TARGET_DESCRIPTOR_SHA")===descriptor&&contract.target_descriptor_sha256===descriptor);
check("old six module constants unchanged",eq(constant(controller,"EXPECTED_OLD_MODULES"),constant(base("prepare_affine_nine_consumers_gate.py"),"EXPECTED_OLD_MODULES")));
const oldPins=constant(base("prepare_affine_nine_consumers_gate.py"),"INPUT_PINS"),newPins=constant(controller,"INPUT_PINS"),changedPins=Object.keys(newPins).filter(k=>!eq(newPins[k],oldPins[k]));
check("only project/full-type input pins changed",eq(Object.keys(newPins),Object.keys(oldPins))&&eq(changedPins,["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]));
for(const name of changedPins){const p=H(text(name));check("current input pin "+name,newPins[name].bytes===p.bytes&&newPins[name].sha256===p.sha256);}
for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
 const oldList=constant(base("prepare_affine_nine_consumers_gate.py"),name),newList=constant(controller,name),isReview=x=>x.startsWith("reviews/");
 check(name+" replaces only selected review paths",eq(oldList.filter(x=>!isReview(x)),newList.filter(x=>!isReview(x)))&&eq(newList.filter(isReview),scope.targets.map(x=>x.original_source_review.local_file)));
}
for(const [role,pin] of Object.entries(contract.roles)){
 const short=pin.path.slice(I.identity.prefix.length+1),entry=I.inputs[short]||I.inputs["role:"+role];
 check("current contract role "+role,!!entry&&pin.path===entry.path&&pinMatches(entry.content,pin));
 if(!["controller","workflow","project_closure"].includes(role))check("unchanged inherited role "+role,pin.bytes===baselinePeer[role].bytes&&pin.sha256===baselinePeer[role].sha256&&pin.git_blob===baselinePeer[role].git_blob);
}
check("exactly eight current roles",Object.keys(contract.roles).length===8);
check("full inventory fixed counts",inventory.new_module_count===4&&inventory.new_endpoint_count===6&&inventory.modules.length===4);
check("scope full1+1+2+2 order",eq(scope.targets.map(x=>x.explicit_imported_types),[1,1,2,2]));


check("inventory and API module order",eq(inventory.modules.map(x=>x.module),modules)&&eq(api.targets.map(x=>x.module),modules));
for(let index=0;index<scope.targets.length;index++){
 const t=scope.targets[index],src=text("source:"+t.module),aud=text("audit:"+t.module),peerText=text("peer-copy:"+t.module),peer=JSON.parse(peerText),origin=text("peer-origin:"+t.module);
 const sp={bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},ap={bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob};
 check("target"+index+" actual selected source identity",pinMatches(src,sp));
 check("target"+index+" actual selected audit identity",pinMatches(aud,ap));
 check("target"+index+" genuine peer origin equals selected copy",peerText===origin&&pinMatches(peerText,t.original_source_review));
 check("target"+index+" peer schema/status/no blocker",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&eq(peer.blockers,[])&&peer.native_acceptance===false);
 check("target"+index+" paired source/audit origins",t.source_origin_commit===t.audit_origin_commit&&peer.reviewed_commit===t.source_origin_commit&&peer.source.commit===t.source_origin_commit&&peer.audit.commit===t.audit_origin_commit);
 check("target"+index+" peer binds exact original paths and bytes",peer.source.path===t.source_origin_path&&peer.audit.path===t.audit_origin_path&&pinMatches(src,peer.source)&&pinMatches(aud,peer.audit));
 check("target"+index+" genuine mathematical reviewer differs from author",typeof peer.reviewer==="string"&&typeof peer.source_author==="string"&&peer.reviewer!==peer.source_author);
 check("target"+index+" declared imports exact",eq(Array.from(src.matchAll(/^import (.+)$/gm),m=>m[1]),t.imports));
 check("target"+index+" audit imports selected module",eq(Array.from(aud.matchAll(/^import (.+)$/gm),m=>m[1]),[t.module]));
 check("target"+index+" axiom commands exact",eq(Array.from(src.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),t.source_axiom_commands)&&eq(Array.from(aud.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),t.audit_axiom_commands));
 check("target"+index+" source prints stay inside namespace",src.includes("namespace "+t.module)&&src.lastIndexOf("#print axioms ")<src.lastIndexOf("end "+t.module));
 const decl=P.declarations(src),examples=P.auditExamples(aud),iv=inventory.modules[index],ab=api.targets[index];
 check("target"+index+" full audit endpoint order",examples.length===t.endpoints.length&&eq(iv.endpoints,t.endpoints)&&eq(ab.endpoints,t.endpoints));
 for(let e=0;e<t.endpoints.length;e++){
  const name=t.endpoints[e],publicDecl=decl.find(x=>x.name===name.split(".").pop());
  check(name+" exists as a public theorem",!!publicDecl&&!publicDecl.private&&publicDecl.kind==="theorem");
  if(!publicDecl||!examples[e])throw Error("Missing full API "+name);
  const raw=publicDecl.raw_type,expanded=examples[e].raw_type,trim=raw.trim(),auditTrim=expanded.trim(),argc=P.explicitArguments(raw).length;
  check(name+" actual source/audit full types equal",trim===auditTrim);
  check(name+" exact raw inventory maps",iv.raw_public_types[name]===raw&&iv.raw_expanded_types[name]===expanded);
  check(name+" exact complete inventory and API maps",iv.full_public_types[name]===trim&&iv.full_expanded_types[name]===auditTrim&&ab.full_public_types[name]===trim&&ab.full_expanded_types[name]===auditTrim&&ab.raw_public_types[name]===raw&&ab.raw_expanded_types[name]===expanded);
  check(name+" genuine peer complete type maps",peer.full_public_types[name]===trim&&peer.full_expanded_types[name]===auditTrim);
  const expectedCount=peer.explicit_argument_counts?.[name]??(Array.isArray(peer.public_argument_counts)?peer.public_argument_counts[e]:peer.public_argument_counts?.[name]);
  check(name+" complete caller count and order",expectedCount===argc&&eq(P.explicitArguments(raw),P.explicitArguments(expanded)));
  full_public_types[name]=trim;full_expanded_types[name]=auditTrim;raw_public_types[name]=raw;raw_expanded_types[name]=expanded;argument_counts[name]=argc;
 }
 check("target"+index+" source peer remains unedited",t.source_or_audit_edited===false);
}


const oldProject=JSON.parse(base("PROJECT_CLOSURE.json")),oldModules=project.old_modules.map(x=>x.module);
check("same six accepted old-module descriptors",project.old_module_count===6&&eq(project.old_modules,oldProject.old_modules));
check("old accepted modules never receive native work",project.native_reexecution_of_old===0&&project.old_modules.every(x=>x.new_native_calls===0));
check("project ordered closure6+4",eq(project.project_order,[...oldModules,...modules])&&new Set(project.project_order).size===10);
check("project counts4/full6/12",project.new_module_count===4&&project.new_endpoint_count===6&&project.new_native_stages===12);
check("four actual new project rows",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
const allRows=[...project.old_modules,...project.new_modules],standard=project.standard_modules;
check("same standard imports",eq(standard,oldProject.standard_modules));
for(const row of allRows){
 const deps=row.imports.filter(x=>!standard.includes(x));
 check("exact ordered dependency edges "+row.module,eq(project.project_edges[row.module],deps)&&deps.every(x=>project.project_order.indexOf(x)>=0&&project.project_order.indexOf(x)<project.project_order.indexOf(row.module)));
}
for(const [role,file] of [["additional_original_restorer","restore_original_members.py"],["additional_original_imports","ADDITIONAL_ORIGINAL_IMPORTS.json"],["original_graft_bindings","ORIGINAL_GIT_BINDINGS.json"]])check("whole inherited original component "+file,text("role:"+role)===base(file));
const grafts=json("role:original_graft_bindings"),additional=json("role:additional_original_imports"),rest=json("RESTORATION_DELTA.json");
check("same111 original graft identities",grafts.grafts.length===111&&eq(grafts,JSON.parse(base("ORIGINAL_GIT_BINDINGS.json"))));
check("five additional imports retain exact custody",additional.modules.length===5&&additional.new_original_acquisitions===0&&additional.new_intake_invocations===0&&additional.new_proof_commands===0&&eq(additional,JSON.parse(base("ADDITIONAL_ORIGINAL_IMPORTS.json"))));
check("restoration has no substitution or new intake",eq(rest.substitutions,[])&&rest.whole_source_unchanged&&rest.all_six_original_bindings_unchanged&&rest.grafts_unchanged===111&&rest.new_intake===0&&rest.new_old_native_calls===0);
check("original member subtree identity retained",manifest.original_member_subtree==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&manifest.unchanged_original_grafts===111);
const coreDiff=I.compares.core;
check("actual core diff is complete and prefix-scoped",!coreDiff.too_large&&coreDiff.files.every(x=>x.filename.startsWith(I.identity.prefix+"/")&&["modified","added"].includes(x.status)));
check("no inherited original graft changed in core",grafts.grafts.every(g=>!coreDiff.files.some(x=>x.filename===I.identity.prefix+"/"+g.path)));
const saved=JSON.parse(I.saved_preceding_acceptance.content);
check("saved preceding acceptance exact identity",pinMatches(I.saved_preceding_acceptance.content,I.saved_preceding_acceptance.pin)&&I.saved_preceding_acceptance.commit===I.identity.base);
check("preceding four/full5 result accepted",saved.full_cohort_native_acceptance===true&&saved.accepted_module_count===4&&saved.accepted_endpoint_count===5&&saved.checks_failed===0&&eq(saved.blockers,[]));
const excluded=[...I.old_accepted_exclusion_list,...saved.accepted.map(x=>x.module)];
check("all26 accepted targets explicitly excluded",excluded.length===26&&new Set(excluded).size===26&&eq(manifest.known_accepted_targets_excluded,excluded));
for(const module of modules)check("selected target is new "+module,!excluded.includes(module)&&!oldModules.includes(module));


const metadata=json("METADATA_DELTA.json");
check("six complete metadata frames",metadata.frames.length===6);
for(const f of metadata.frames){
 const name=f.path.slice(I.identity.prefix.length+1);
 check("actual before/after metadata "+name,f.before===text("actual-base:"+name)&&f.after===text(name));
 check("whole metadata hashes and inverse "+name,pinMatches(f.before,f.before_pin)&&pinMatches(f.after,f.after_pin)&&f.full_forward_replacement===true&&f.full_inverse_replacement===true);
}
const finalDelta=json("final:FINAL_BINDING_DELTA.json");
check("four final documentary frames",finalDelta.frames.length===4);
function leafDiff(before,after,path=[]){
 if(stable(before)===stable(after))return [];
 if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){
  return Array.from(new Set([...Object.keys(before),...Object.keys(after)])).flatMap(k=>leafDiff(before[k],after[k],[...path,k]));
 }
 return [{path,before,after}];
}
let leafCount=0;
for(const f of finalDelta.frames){
 const name=f.path.slice(I.identity.prefix.length+1),leaves=leafDiff(JSON.parse(f.before),JSON.parse(f.after));
 check("actual final before/after "+name,f.before===text(name)&&f.after===text("final:"+name));
 check("final whole hash bindings "+name,pinMatches(f.before,f.before_pin)&&pinMatches(f.after,f.after_pin));
 check("final complete forward/inverse "+name,eq(f.forward,{from:f.before,to:f.after})&&eq(f.inverse,{from:f.after,to:f.before}));
 const ordered=x=>x.map(y=>({path:y.path,before:y.before,after:y.after})).sort((a,b)=>JSON.stringify(a.path).localeCompare(JSON.stringify(b.path)));
 check("actual semantic changes "+name,eq(ordered(leaves),ordered(f.semantic_changes)));
 leafCount+=leaves.length;
}
check("exact15 final semantic leaves",leafCount===15&&finalDelta.semantic_change_count===15);
const bindingNames=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","READINESS.json","scope.json"].sort();
check("actual core-to-binding only six documentary paths",!I.compares.binding.too_large&&eq(I.compares.binding.files.map(x=>x.filename.slice(I.identity.prefix.length+1)).sort(),bindingNames)&&I.compares.binding.files.every(x=>x.status==="modified"));
check("actual final is receipt-only",!I.compares.final.too_large&&I.compares.final.files.length===1&&I.compares.final.files[0].filename===I.identity.prefix+"/PUBLICATION_READBACK.json"&&I.compares.final.files[0].status==="modified");
check("final source/core identity exact",finalScope.source_commit===I.identity.core&&contract.reviewed_commit===I.identity.core&&contract.source_snapshot===I.identity.core&&manifest.source_snapshot===I.identity.core&&manifest.reviewed_commit===I.identity.core&&finalDelta.reviewed_core===I.identity.core);
check("final source/audit/peer/roles untouched",finalDelta.executable_source_audit_review_unchanged===true&&finalDelta.roles_unchanged===true&&eq(contract.roles,json("CONTROL_REVIEW_CONTRACT.json").roles)&&eq(finalScope.targets,scope.targets));
const ready=json("final:READINESS.json");
check("final readiness retains current unarmed scope",ready.activation_allowed===false&&ready.root_control_review===null&&ready.independent_control_review===null&&ready.activation_base===null&&ready.new_native_calls===0&&ready.source_commit===I.identity.core&&eq(ready.counts,{new_modules:4,new_endpoints:6,new_stages:12,old_imports:6}));
for(const name of ["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json"])check("manifest current final file pin "+name,pinMatches(text("final:"+name),manifest.files[name]));
check("no forbidden review operations",Object.values(I.operations).every(x=>x===0));
return {schema:"p196-independent-incremental-control-check-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,patch_proofs:patchProofs,changed_callables:changed.map(x=>x.name),callable_count:whole.length,unchanged_callables:whole.length-changed.length,closures:closures.map(x=>x.name),full_public_types,full_expanded_types,raw_public_types,raw_expanded_types,public_argument_counts:argument_counts,descriptor,original_import_count:oldModules.length,original_graft_count:grafts.grafts.length,accepted_targets_excluded:excluded,final_semantic_leaves:leafCount,native_acceptance:false,operations:I.operations};
}

