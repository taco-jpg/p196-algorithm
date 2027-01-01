return function proposalBuilder(H,specRaw,sourceByModule,currentTreeRaw,lexSource,mode="proposal"){
const S=JSON.parse(specRaw),D=JSON.parse(currentTreeRaw),lex=new Function("return "+lexSource)(),checks=[];
function ck(code,value,detail){checks.push({code,pass:!!value,...(detail===undefined?{}:{detail})});if(!value)throw Error(code);}
const names=Object.keys(S.mapping).sort(),sourceNames=Object.keys(S.sources).sort();
ck("SPEC_SCHEMA",S.schema==="p196.six-active-canonical-proposal.spec.v1"&&S.selection==="UNSELECTED_SOURCE_PROPOSAL");
ck("EXACT_SOURCE_DOMAIN",names.length===33&&JSON.stringify(names)===JSON.stringify(sourceNames)&&JSON.stringify(Object.keys(sourceByModule).sort())===JSON.stringify(names));
ck("SIX_ROOTS",S.roots.length===6&&new Set(S.roots).size===6&&S.roots.every(n=>names.includes(n)));
ck("BASE_TREE",D.sha===S.base.lean_tree&&D.truncated===false&&Array.isArray(D.tree));
const current=new Map(D.tree.filter(e=>e.type==="blob").map(e=>["lean/"+e.path,e])),existingBodies=new Set([...current.values()].map(e=>e.sha));
ck("BASE_LEAN_CENSUS",[...current.keys()].filter(x=>x.startsWith("lean/P196/")&&x.endsWith(".lean")).length===7492);
const V=S.source_version_selection;
const samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
ck("EXPLICIT_VERSION_SCHEMA",V?.schema==="p196.six-active.explicit-published-source-selection.v1"&&V.status==="PROPOSED_VERSION_SELECTION_NOT_ROOT_ADOPTED");
ck("VERSION_AUTHORITY_NULL",V.root_selection===null&&V.current_canonical_acceptance===null&&V.separate_official_replay_for_selected_new_canonical_objects===null&&V.historical_accepted_objects_reused===false);
ck("VERSION_REQUESTED_DOMAIN",V.requested_original_sources.length===6&&new Set(V.requested_original_sources.map(x=>x.module)).size===6&&V.requested_original_sources.every(x=>S.roots.includes(x.module)));
ck("VERSION_SELECTED_DOMAIN",V.selected_root_sources.length===6&&new Set(V.selected_root_sources.map(x=>x.module)).size===6&&V.selected_root_sources.every(x=>S.roots.includes(x.module)&&samePin(x.source,S.sources[x.module].pin)&&x.classification==="HISTORICAL_WHOLE_SOURCE_AND_EXACT_IMPORTED_TYPES_PASS"&&x.separate_official_object_checker===false));
const fixedReplacements=[["P196.CarrySwitchMaximalCatalogue","a7f4b79505d2f1e890231da441592c3abbc48319","40bf1604264d2b2453235d20b1b3357c02d6b562"],["P196.OriginalArithmeticGuard.BoundedStockDeletion","47fc40f4583221285b16323a96bb438d5bda28a6","78063b4e9720f7b66c2478bc00d833915a8d9cd0"]];
ck("EXACT_TWO_PUBLISHED_REPLACEMENTS",V.replacements.length===2&&fixedReplacements.every(([m,b,a])=>V.replacements.some(x=>x.module===m&&x.requested_original.module===m&&x.requested_original.source.git_blob===b&&x.requested_original.original_status==="REJECTED"&&x.proposed_source.module===m&&x.proposed_source.source.git_blob===a&&x.proposed_source.guard===22&&samePin(x.proposed_source.source,S.sources[m].pin))));
for(const x of V.requested_original_sources){const selected=V.selected_root_sources.find(y=>y.module===x.module),replacement=V.replacements.find(y=>y.module===x.module);ck("EXPLICIT_ROOT_VERSION:"+x.module,replacement?samePin(x.source,replacement.requested_original.source)&&samePin(selected.source,replacement.proposed_source.source):samePin(x.source,selected.source));}
ck("UNCHANGED_27_SUPPLIER_PINS",V.unchanged_supplier_sources.length===27&&new Set(V.unchanged_supplier_sources.map(x=>x.module)).size===27&&V.unchanged_supplier_sources.every(x=>names.includes(x.module)&&!S.roots.includes(x.module)&&samePin(x.pin,S.sources[x.module].pin)));
ck("EXACT_LATER_SCALAR_STATUS",V.later_exact_supplier_status.module==="P196.OriginalArithmeticGuard.OriginalScalarInterior"&&V.later_exact_supplier_status.guard===19&&samePin(V.later_exact_supplier_status.source,S.sources[V.later_exact_supplier_status.module].pin)&&V.later_exact_supplier_status.separate_official_object_checker===false&&V.prior_disabled_supplier_record_retained===true);
const mapping={...S.mapping,...S.boundaries},destinations=new Set(),pairs=[],afterImages={},inventory=[],imports={},projectByOld={},endpointOwners=new Map();
for(const pr of S.projects){
 ck("PROJECT_ID:"+pr.id,typeof pr.id==="string"&&pr.old_modules.length>0&&typeof pr.scope==="string");
 for(const old of pr.old_modules){ck("ONE_PROJECT_OWNER:"+old,names.includes(old)&&!projectByOld[old]);projectByOld[old]=pr.id;}
}
ck("PROJECT_COVERAGE",Object.keys(projectByOld).length===33);
for(const [old,now] of Object.entries(S.boundaries)){
 if(now==="Std"){ck("PINNED_TOOLCHAIN_BOUNDARY",old==="Std"&&S.resource_contract.toolchain==="leanprover/lean4:v4.19.0");continue;}
 const path="lean/"+now.replaceAll(".","/")+".lean",leaf=current.get(path);
 ck("CURRENT_BOUNDARY:"+old,!!leaf&&leaf.type==="blob"&&leaf.mode==="100644",{path,git_blob:leaf?.sha,bytes:leaf?.size});
}
for(const old of names){
 const raw=sourceByModule[old],pin=H.pin(raw),expected=S.sources[old],now=S.mapping[old],path="lean/"+now.replaceAll(".","/")+".lean";
 ck("WHOLE_SOURCE:"+old,JSON.stringify(pin)===JSON.stringify(expected.pin));
 ck("CANONICAL_PATH:"+old,/^lean\/P196\/(?:DigitCarry|Automata|Dynamics)\/[A-Za-z0-9/]+\.lean$/.test(path)&&!/(?:^|\/)(?:Agent|Root|Researcher)\d|\/Drafts\/|\/Sprint\//i.test(path));
 ck("NEW_PATH:"+old,!current.has(path)&&!destinations.has(path));destinations.add(path);
 const clean=lex(raw),im=[...clean.matchAll(/^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)],ns=[...clean.matchAll(/^namespace[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(m=>m[1]);
 ck("PUBLIC_NAMESPACE:"+old,ns.length===1&&ns[0]===expected.namespace);
 const decls=[...clean.matchAll(/^[ \t]*(?:(private|protected)\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{]+)/gm)].map(m=>({private:m[1]==="private",protected:m[1]==="protected",kind:m[2],name:m[3],line:clean.slice(0,m.index).split("\n").length}));
 ck("DECLARATION_DOMAIN:"+old,decls.length>0&&decls.every(d=>d.kind!=="instance"));
 ck("SOURCE_POLICY_SCAN:"+old,!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac|run_cmd)\b/.test(clean));
 ck("NO_EXPLICIT_PRIVATE_IDENTITY:"+old,!/\b(?:Lean\.PrivateName|_private)\b/.test(clean));
 const spans=[];let out="",pos=0;
 for(const m of im){
  const from=m[1],to=mapping[from];ck("IMPORT_RESOLVED:"+old+":"+from,typeof to==="string");
  const start=m.index+m[0].indexOf(from),end=start+from.length;
  ck("EXACT_IMPORT_TOKEN:"+old+":"+from,raw.slice(start,end)===from);
  if(from!==to){out+=raw.slice(pos,start);const newStart=out.length;out+=to;spans.push({kind:"import_module",old_start:start,old_end:end,new_start:newStart,new_end:out.length,before:from,after:to});pos=end;}
 }
 out+=raw.slice(pos);
 let inverse="",last=0;
 for(const s of spans){ck("AFTER_SPAN:"+old+":"+s.old_start,out.slice(s.new_start,s.new_end)===s.after);inverse+=out.slice(last,s.new_start)+s.before;last=s.new_end;}inverse+=out.slice(last);
 ck("WHOLE_INVERSE:"+old,inverse===raw);
 ck("LINE_DOMAIN_LITERAL:"+old,out.split("\n").length===raw.split("\n").length);
 const outClean=lex(out),afterImports=[...outClean.matchAll(/^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(m=>m[1]);
 ck("EXACT_IMPORT_IMAGE:"+old,JSON.stringify(afterImports)===JSON.stringify(im.map(m=>mapping[m[1]])));
 const afterDecls=[...outClean.matchAll(/^[ \t]*(?:(private|protected)\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{]+)/gm)].map(m=>({private:m[1]==="private",protected:m[1]==="protected",kind:m[2],name:m[3],line:outClean.slice(0,m.index).split("\n").length}));
 ck("DECLARATIONS_LITERAL:"+old,JSON.stringify(decls)===JSON.stringify(afterDecls));
 const afterPin=H.pin(out);ck("NO_CURRENT_BODY_DUPLICATE:"+old,!existingBodies.has(afterPin.git_blob));
 const publicDecls=decls.filter(d=>!d.private).map(d=>({...d,qualified_name:ns[0]+"."+d.name}));
 for(const d of publicDecls){ck("UNIQUE_PROPOSED_PUBLIC_DECLARATION:"+d.qualified_name,!endpointOwners.has(d.qualified_name));endpointOwners.set(d.qualified_name,now);}
 const prints=[...clean.matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z0-9_.']+)/gm)].map(m=>m[1]);
 inventory.push({original_module:old,canonical_module:now,namespace:ns[0],declarations:decls,public_declarations:publicDecls,original_print_axioms:prints,private_count:decls.filter(d=>d.private).length,original_markers:[...raw.matchAll(/SOURCE_ONLY_NOT_COMPILED|Source-only[^\n]*|Source.only[^\n]*/g)].map(m=>m[0])});
 imports[old]=im.map(m=>m[1]);
 pairs.push({original_module:old,canonical_module:now,declared_original_module_path:"lean/"+old.replaceAll(".","/")+".lean",canonical_path:path,before:pin,after:afterPin,before_complete_utf8:raw,after_complete_utf8:out,spans,whole_inverse:true,proof_declaration_namespace_bytes_outside_import_spans:"LITERAL",current_compilation:null});
 afterImages[path]=out;
}
ck("NO_PROPOSED_BODY_DUPLICATES",new Set(pairs.map(p=>p.after.git_blob)).size===33);
const color={},order=[];function visit(old){if(S.boundaries[old])return;ck("CYCLE_GUARD:"+old,color[old]!==1);if(color[old]===2)return;color[old]=1;for(const d of imports[old])visit(d);color[old]=2;order.push(old);}
for(const old of S.roots)visit(old);
ck("REACHABLE_CLOSURE",order.length===33&&new Set(order).size===33);
const registry=[];
for(const pr of S.projects){
 const entries=inventory.filter(x=>pr.old_modules.includes(x.original_module)),endpoints=entries.flatMap(x=>x.public_declarations.map(d=>d.qualified_name)),endpointModules=Object.fromEntries(entries.flatMap(x=>x.public_declarations.map(d=>[d.qualified_name,x.canonical_module])));
 const project={id:pr.id,title:pr.title,modules:entries.map(x=>x.canonical_module).sort(),roots:entries.map(x=>x.canonical_module).sort(),endpoints:endpoints.sort(),endpoint_modules:Object.fromEntries(Object.entries(endpointModules).sort(([a],[b])=>a.localeCompare(b))),scope:pr.scope};
 ck("REGISTRY_NEW_PATH:"+pr.id,!current.has(pr.path)&&!destinations.has(pr.path));destinations.add(pr.path);
 ck("REGISTRY_NEW_BASENAME:"+pr.id,![...current.keys()].some(x=>x.endsWith("/"+pr.path.split("/").at(-1))));
 ck("REGISTRY_ENDPOINT_OWNER:"+pr.id,endpoints.length===Object.keys(endpointModules).length&&endpoints.every(x=>project.modules.includes(endpointModules[x])));
 const raw=JSON.stringify({[pr.id]:project},null,2)+"\n";afterImages[pr.path]=raw;registry.push({path:pr.path,pin:H.pin(raw),complete_utf8:raw,project:pr.id,modules:project.modules.length,explicit_named_endpoints:endpoints.length});
}
const operations=Object.entries(afterImages).sort(([a],[b])=>a.localeCompare(b)).map(([path,raw])=>({operation:"A",path,before:null,after:{mode:"100644",type:"blob",...H.pin(raw)}}));
ck("EXACT_ADDITIVE_DOMAIN",operations.length===36&&pairs.length===33&&registry.length===3);
ck("PRIVATE_DECLARATION_SCOPE",inventory.reduce((n,x)=>n+x.private_count,0)===107);
ck("PUBLIC_DECLARATION_SCOPE",inventory.reduce((n,x)=>n+x.public_declarations.length,0)===266);
const proposal={schema:"p196.six-active-canonical-proposal.v1",status:"SOURCE_ONLY_UNSELECTED",base:S.base,original_interval:S.original_interval,original_root_modules:S.roots,source_version_selection:S.source_version_selection,source_only_counts:{new_lean_modules:33,preserved_supplier_modules:27,new_registry_fragments:3,operations:36,projected_lean_modules:7525,projected_files:S.base.files+36,explicit_public_declarations:266,explicit_private_declarations:107,original_print_axioms:inventory.reduce((n,x)=>n+x.original_print_axioms.length,0)},operations,pairs,registry,inventory,dependency_edges:Object.entries(imports).flatMap(([from,ds])=>ds.map(to=>({original_from:from,original_to:to,canonical_from:S.mapping[from],canonical_to:mapping[to],kind:S.mapping[to]?"proposed_source":"current_or_toolchain_boundary"}))),topological_order:order.map(x=>S.mapping[x]),current_boundaries:Object.entries(S.boundaries).map(([old,now])=>({original_module:old,canonical_module:now,...(now==="Std"?{toolchain:S.resource_contract.toolchain}:{current_path:"lean/"+now.replaceAll(".","/")+".lean",current_leaf:current.get("lean/"+now.replaceAll(".","/")+".lean")})})),unchanged_controls:S.unchanged_controls,resource_contract:S.resource_contract,actual:S.actual,qualifications:["No native compiler, official checker, type audit, axiom audit, registry loader, current import-graph execution, CI or ref operation was run by this constructor.","The 7,492 existing Lean bodies and registry files are not edited. Future current-identity verification must cover every added module and its private declarations.","Original module-path descriptions for preserved suppliers come from the exact source/cache identity graph; no absent original repository path is invented.","Whole immutable original source bytes remain in the paired evidence. Only exact import-token spans differ in each proposed afterimage.","Registry global key and declaration-environment compatibility remain mandatory actual checks. The named endpoint inventory does not replace Lean's generated declaration or kernel closure."]};
const result={schema:"p196.six-active-canonical-proposal.source-check.v1",status:"PASS_SOURCE_TRANSFORMATION_ONLY",checks,counts:proposal.source_only_counts,check_count:checks.length,all_pass:checks.every(x=>x.pass),pair_count:pairs.length,span_count:pairs.reduce((n,x)=>n+x.spans.length,0),edge_count:proposal.dependency_edges.length,native_execution:false,proposal_pin:H.pin(JSON.stringify(proposal,null,2)+"\n")};
if(mode==="proposal")return JSON.stringify(proposal,null,2)+"\n";
if(mode==="check")return JSON.stringify(result,null,2)+"\n";
if(mode==="images")return afterImages;
throw Error("MODE");
};
