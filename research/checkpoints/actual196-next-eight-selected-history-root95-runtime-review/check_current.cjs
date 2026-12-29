"use strict";
function literal(s,n){const m=new RegExp("^"+n+"\\s*=\\s*","m").exec(s);if(!m)throw Error("missing "+n);let i=m.index+m[0].length,start=i,stack=[],q=false,esc=false;for(;i<s.length;i++){const c=s[i];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')q=false;continue;}if(c==='"'){q=true;continue;}if(c==="["||c==="{")stack.push(c);else if(c==="]"||c==="}"){const a=stack.pop();if((a==="["&&c!=="]")||(a==="{"&&c!=="}"))throw Error("literal balance");if(stack.length===0)return JSON.parse(s.slice(start,i+1));}}throw Error("literal eof");}
function canon(x){if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";}
function check(I,H){
 const rows=[];const ck=(id,p)=>rows.push({id,pass:!!p}),eq=(a,b)=>canon(a)===canon(b),pin=(body,p)=>{const h=H(body);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
 const F=I.files,S=JSON.parse(F.scope),P=JSON.parse(F.project),T=JSON.parse(F.types),C=JSON.parse(F.contract),B=JSON.parse(F.binding),D=JSON.parse(F.delta),A=JSON.parse(F.allow),V=JSON.parse(F.manifest),O=JSON.parse(F.old_manifest),R=JSON.parse(F.baseline_review),Q=JSON.parse(F.old_contract),U=JSON.parse(F.union141),BP=JSON.parse(F.old_project),BS=JSON.parse(F.old_scope),X=JSON.parse(F.current_inputs);
 const prefix=I.prefix,rel=p=>p.startsWith(prefix+"/")?p.slice(prefix.length+1):p;
 const tree=new Map(I.current_tree.tree.map(x=>[x.path,x])),oldtree=new Map(I.baseline_tree.tree.map(x=>[x.path,x]));
 const at=(path,p)=>{const a=tree.get(rel(path));return a&&a.type==="blob"&&a.mode==="100644"&&a.sha===(p.git_blob||p.git_blob_sha1)&&a.size===p.bytes;};
 ck("source actual commit and root tree",I.source_meta.sha===I.core&&I.source_meta.tree.sha===B.source_tree&&B.source_commit===I.core&&B.reviewed_commit===I.core);
 ck("source prefix actual tree",I.current_prefix_leaf.sha===I.current_tree.sha&&I.current_tree.sha===B.preparation_tree&&!I.current_tree.truncated&&!I.baseline_tree.truncated);
 ck("binding actual child",I.binding_meta.parents.length===1&&I.binding_meta.parents[0].sha===I.core&&I.binding_meta.sha===I.binding_commit);
 ck("baseline established current control",R.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&R.reviewed_commit===D.baseline.commit&&R.checks_failed===0&&R.checks_passed>0);
 ck("fixed current counts",S.targets.length===8&&S.new_module_count===8&&S.new_endpoint_count===19&&S.new_native_stages===24&&S.old_module_count===141&&S.provider_union_count===141);
 ck("unfrozen source identity",S.status==="PREPARED"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
 ck("allowed freeze fields literal",eq(C.freeze_fields,Q.freeze_fields)&&eq(B.allowed_scope_freeze_fields,C.freeze_fields));
 ck("source author distinct from control reviewers",C.excluded_runtime_author_agent==="/root/m191_runtime"&&C.author_disclosure.includes("Root95")&&B.author.includes("/root/m191_runtime")&&B.author_independent_approval===false);
 ck("current report schema",C.schema==="p196-next-eight-selected-history-control-review-contract-v1"&&C.required_report_schema==="p196-next-eight-selected-history-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("counts in binding and contract",C.new_module_count===8&&C.new_endpoint_count===19&&C.old_module_count===141&&C.new_native_stages===24&&B.scope.new_modules===8&&B.scope.new_endpoints===19&&B.scope.new_native_stages===24);
 ck("literal report obligations",eq(C.required_literals,Q.required_literals)&&eq(C.required_positive_fields,Q.required_positive_fields)&&eq(C.required_nonempty_fields,Q.required_nonempty_fields));
 const changedRoles=[];for(const[k,p]of Object.entries(C.roles)){ck("current role actual leaf/"+k,at(p.path,p));ck("current role binding/"+k,eq(p,B.roles[k]));if(!eq(p,Q.roles[k]))changedRoles.push(k);else ck("reused role established/"+k,eq(R[k],p));}
 const expectedRoles=["controller","workflow","project_closure","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist","full_type_inventory"].sort();
 ck("only eight role changes",eq(changedRoles.sort(),expectedRoles));
 const bodyRoles={controller:F.controller,workflow:F.workflow,project_closure:F.project,origin_cache_adapter:F.cache_program,origin_cache_binding:F.cache_binding,origin_cache_manifest:F.manifest,source_review_schema_allowlist:F.allow,full_type_inventory:F.types};
 for(const[k,body]of Object.entries(bodyRoles))ck("complete changed role bytes/"+k,pin(body,C.roles[k]));
 const actualPins=literal(F.controller,"INPUT_PINS"),oldPins=literal(F.old_controller,"INPUT_PINS"),changedPins=Object.keys(actualPins).filter(k=>!eq(actualPins[k],oldPins[k]));
 ck("exact six changed input pins",eq(changedPins.sort(),["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","GIT_ORIGIN_CACHE_MANIFEST.json","ORIGIN_CACHE_BINDING.json","git_origin_cache.py"].sort()));
 ck("99 pinned input paths",Object.keys(actualPins).length===99&&eq(actualPins,B.input_pins));
 ck("every input leaf exact",Object.entries(actualPins).every(([p,h])=>at(p,h)));
 for(const n of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const a=literal(F.controller,n),old=literal(F.old_controller,n),oldTarget=new Set(BS.targets.flatMap(t=>[rel(t.source_path),rel(t.audit_path),t.original_source_review.local_file])),newTarget=S.targets.flatMap(t=>[rel(t.source_path),rel(t.audit_path),t.original_source_review.local_file]);ck(n+"/literal non-target paths",eq(a.filter(x=>!newTarget.includes(x)),old.filter(x=>!oldTarget.has(x))));ck(n+"/unique actual leaves",new Set(a).size===a.length&&a.every(p=>tree.get(p)?.type==="blob"));ck(n+"/current targets each once",newTarget.every(p=>a.filter(x=>x===p).length===1));ck(n+"/count",a.length===(n==="CONTROL_FILES"?138:129));}
 function reverse(s,frames){for(const f of [...frames].reverse()){if(s.slice(f.start_utf16,f.start_utf16+f.new.length)!==f.new)throw Error("inverse mismatch");s=s.slice(0,f.start_utf16)+f.old+s.slice(f.start_utf16+f.new.length);}return s;}
 ck("22 whole controller frames exact",D.controller_frames.length===22&&reverse(F.controller,D.controller_frames)===F.old_controller);
 ck("3 workflow display frames exact",D.workflow_frames.length===3&&reverse(F.workflow,D.workflow_frames)===F.old_workflow);
 ck("one cache count line exact",F.cache_program.split(D.cache_adapter_frame.new).length===2&&F.cache_program.replace(D.cache_adapter_frame.new,D.cache_adapter_frame.old)===F.old_cache_program);
 ck("baseline controller pin",pin(F.old_controller,D.baseline.controller));ck("baseline workflow pin",pin(F.old_workflow,D.baseline.workflow));ck("baseline cache pin",pin(F.old_cache_program,D.baseline.cache_adapter));
 const specificLabels=["current description","constant/EXPECTED_MODULES","constant/EXPECTED_ENDPOINTS","constant/INPUT_PINS","constant/CONTROL_FILES","constant/EXECUTABLE_INPUT_FILES","complete target descriptor","scope schema","control schema","project schema","scope endpoints","scope stages","scope diagnostic","control endpoints","control stages","project modules","project endpoints and stages","inventory counts","target ordinal cap","accepted result counts","accepted endpoint counts","accepted process counts"];
 ck("exact allowed controller frames",eq(D.controller_frames.map(x=>x.label),specificLabels));
 ck("target module and endpoint constants",eq(literal(F.controller,"EXPECTED_MODULES"),S.targets.map(t=>t.module))&&eq(literal(F.controller,"EXPECTED_ENDPOINTS"),S.targets.flatMap(t=>t.endpoints)));
 const descriptor=H(canon(S.targets).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))).sha256;
 ck("complete target descriptor",C.target_descriptor_sha256===descriptor&&F.controller.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"'));
 ck("review helper exact literal",pin(F.source_helper,C.roles.source_review_contract)&&eq(C.roles.source_review_contract,Q.roles.source_review_contract));
 ck("eight allowlist maps structural schema",A.schema==="p196-next-six-source-review-schema-allowlist-v1"&&Object.keys(A.per_module).length===8&&eq(A.allowed,["p196-independent-source-api-review-v1"]));
 ck("literal141 provider list",U.order.length===141&&eq(P.old_modules,BP.old_modules)&&eq(P.project_order.slice(0,141),U.order)&&eq(P.provider_union_pin,BP.provider_union_pin)&&pin(F.union141,C.roles.complete_provider_union));
 ck("literal141 graph edges",U.order.every(n=>eq(P.project_edges[n],BP.project_edges[n])));
 ck("project149 nodes and294 edges",P.project_order.length===149&&new Set(P.project_order).size===149&&Object.keys(P.project_edges).length===149&&Object.values(P.project_edges).reduce((n,e)=>n+e.length,0)===294);
 ck("exact eight project suffix",eq(P.project_order.slice(141),S.targets.map(t=>t.module)));
 const seen=new Set(U.order);let total=0,sourceBytes=0,auditBytes=0;
 for(let i=0;i<S.targets.length;i++){
  const t=S.targets[i],x=X.targets[i],g=JSON.parse(x.review_text),n=t.module.split(".").at(-1),fi=T.modules[i];total+=t.endpoints.length;
  for(const role of ["source","audit"]){const body=x[role+"_text"],h={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};ck(n+"/"+role+" complete unedited actual bytes",pin(body,h)&&at(t[role+"_path"],h)&&g[role].bytes===h.bytes&&g[role].sha256===h.sha256&&(g[role].git_blob||g[role].git_blob_sha1)===h.git_blob);if(role==="source")sourceBytes+=h.bytes;else auditBytes+=h.bytes;}
  ck(n+"/current genuine source identity",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.checks_failed===0&&eq(g.blockers,[])&&g.reviewed_commit===t.source_origin_commit&&g.module===t.module&&eq(g.endpoints,t.endpoints));
  ck(n+"/whole genuine actual address",pin(x.review_text,t.original_source_review)&&at(t.original_source_review.local_file,t.original_source_review)&&x.review_commit===t.original_source_review.commit&&x.review_path===t.original_source_review.path);
  ck(n+"/current genuine differs from author",typeof g.reviewer==="string"&&g.reviewer.length>0&&g.reviewer!==g.source_author);
  ck(n+"/allowlist exact schemas",A.per_module[t.module]===g.schema&&g.schema===t.source_review_schema&&A.reviewed_snapshot_commit_per_module[t.module]===g.reviewed_commit&&A.representation_per_module[t.module]===t.source_review_representation);
  ck(n+"/exact full inventory",fi.module===t.module&&eq(fi.endpoints,t.endpoints)&&eq(fi.full_public_types,g.full_public_types)&&eq(fi.full_expanded_types,g.full_expanded_types)&&eq(fi.argument_order,t.argument_order)&&eq(fi.explicit_argument_counts,t.explicit_argument_counts));
  const ds=[...x.source_text.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],es=[...x.audit_text.matchAll(/^example\b/gm)];
  ck(n+"/public declaration and example inventory",eq(ds.map(a=>t.module+"."+a[1]),t.endpoints)&&es.length===t.endpoints.length);
  ck(n+"/all complete raw and expanded types",ds.length===es.length&&ds.every((a,j)=>{const b=es[j],e=t.endpoints[j],ps=x.source_text.slice(a.index+a[0].length,x.source_text.indexOf(":=",a.index+a[0].length)),as=x.audit_text.slice(b.index+b[0].length,x.audit_text.indexOf(":=",b.index+b[0].length));return ps.trim()===as.trim()&&ps.trim()===fi.full_public_types[e]&&as.trim()===fi.full_expanded_types[e]&&(!fi.raw_public_types||fi.raw_public_types[e]===ps)&&(!fi.raw_expanded_types||fi.raw_expanded_types[e]===as);}));
  const imports=(x.source_text.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),edges=imports.filter(x=>x.startsWith("P196."));
  ck(n+"/same direct imports and graph edges",eq(imports,t.imports)&&eq(edges,P.project_edges[t.module]));
  ck(n+"/topological retained or prior target imports",edges.every(n=>seen.has(n)));
  ck(n+"/all complete caller vectors",t.endpoints.every(e=>Array.isArray(t.argument_order[e])&&t.argument_order[e].length===t.explicit_argument_counts[e]&&eq(t.argument_order[e],typeof g.argument_order[e]==="string"?g.argument_order[e].split(/\s+/):g.argument_order[e])));
  ck(n+"/no forbidden proof placeholder tokens",!/\b(sorry|admit|axiom)\b/.test(x.source_text.replace(/--[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));
  seen.add(t.module);
 }
 ck("all nineteen complete endpoints",total===19&&T.new_module_count===8&&T.new_endpoint_count===19);
 ck("exact target bytes",sourceBytes===189217&&auditBytes===41277);
 ck("separate accepted3 outside current closure",S.current_fixed_eight_basis.separately_accepted_unimported_modules.every(n=>!seen.has(n)));
 ck("740 inherited cache rows literal",V.entries.length===757&&eq(V.entries.slice(0,740),O.entries));
 ck("191 historical origin metadata literal",Object.keys(O.original_api_commits).length===191&&Object.entries(O.original_api_commits).every(([k,v])=>eq(v,V.original_api_commits[k])));
 ck("757 unique addresses203 origins63 opaque",new Set(V.entries.map(e=>e.original_commit+":"+e.original_path)).size===757&&Object.keys(V.original_api_commits).length===203&&V.entries.filter(e=>e.content_kind==="opaque_binary").length===63);
 ck("all757 cache actual leaves",V.entries.every(e=>at(e.cache_path,e.expected)));
 ck("all17 new ordinary entries",V.entries.slice(740).length===17&&V.entries.slice(740).every(e=>e.content_kind==="utf8"));
 for(const e of V.entries.slice(740)){const id=e.original_commit+":"+e.original_path,meta=I.origin_metas[e.original_commit];ck("new origin actual commit/"+id,meta?.sha===e.original_commit&&meta.tree.sha===e.original_root_tree&&eq(meta,V.original_api_commits[e.original_commit]));ck("new origin complete actual tree chain/"+id,e.original_path_chain.every(r=>{const t=I.origin_trees[r.parent_tree_sha],l=t?.tree.find(x=>x.path===r.path);return !t?.truncated&&l?.sha===r.sha&&l.type===r.type&&l.mode===r.mode&&(r.type!=="blob"||l.size===e.expected.bytes);}));
 }
 const bodies=new Map();for(let i=0;i<S.targets.length;i++){const t=S.targets[i],x=X.targets[i];bodies.set(t.source_origin_commit+":"+t.source_origin_path,x.source_text);bodies.set(t.audit_origin_commit+":"+t.audit_origin_path,x.audit_text);bodies.set(t.original_source_review.commit+":"+t.original_source_review.path,x.review_text);}
 ck("all24 current source audit review cached pins",bodies.size===24&&[...bodies].every(([id,body])=>{const e=V.entries.find(x=>x.original_commit+":"+x.original_path===id);return e&&pin(body,e.expected);}));
 const binding=JSON.parse(F.cache_binding);ck("actual cache snapshot binding",binding.snapshot_commit===B.cache.snapshot_commit||JSON.stringify(binding).includes(B.cache.snapshot_commit));
 ck("all unchanged baseline control roles survive",Object.entries(Q.roles).filter(([k])=>!changedRoles.includes(k)).every(([k,p])=>at(p.path,p)&&eq(C.roles[k],p)));
 ck("all inherited baseline leaves remain present",I.baseline_tree.tree.filter(x=>x.type==="blob").every(x=>tree.has(x.path)));
 ck("all legacy unchanged blobs preserved",I.baseline_tree.tree.filter(x=>x.type==="blob"&&(/legacy|graft/.test(x.path))).every(x=>tree.get(x.path)?.sha===x.sha));
 ck("literal workflow timeout and one-thread limits",F.workflow.includes("timeout-minutes: 40")&&F.workflow.includes('LEAN_NUM_THREADS: "1"')&&F.workflow.includes("ulimit -v 8388608")&&F.workflow.includes("ulimit -t 1200"));
 return{schema:"p196-next-eight-selected-history-root95-delta-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,target_descriptor_sha256:descriptor,changed_roles:changedRoles,source_bytes:sourceBytes,audit_bytes:auditBytes,operations:{native_processes:0,accepted_proof_replays:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0},qualification:"New current-cohort and immutable literal-delta checks only; established historical source controls are reused by exact identity. This is not Lean acceptance."};
}
module.exports={check};
