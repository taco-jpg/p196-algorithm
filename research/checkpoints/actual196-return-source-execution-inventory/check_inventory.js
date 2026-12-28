function explicitHeaderArguments(raw){
 let i=0,out=[];
 while(i<raw.length){
  while(/\s/.test(raw[i]??"")&&i<raw.length)i++;
  if(raw[i]===":")break;
  const open=raw[i],close=open==="("?")":open==="{"?"}":null;
  if(!close)throw Error("Unexpected theorem binder "+raw.slice(i,i+30));
  const start=++i;let depth=1;
  while(i<raw.length&&depth){if(raw[i]===open)depth++;if(raw[i]===close)depth--;i++;}
  if(depth)throw Error("Unclosed theorem binder");
  const block=raw.slice(start,i-1),colon=block.indexOf(":");if(colon<0)throw Error("Untyped theorem binder");
  if(open==="(")out.push(...block.slice(0,colon).trim().split(/\s+/));
 }
 return out;
}
function buildInventoryNode(spec,H){
 const S=spec.source_text,A=spec.audit_text,P=spec.api_text?JSON.parse(spec.api_text):null,G=spec.review_text?JSON.parse(spec.review_text):null;
 const module=(S.match(/^namespace ([^\n]+)/m)||[])[1];if(!module||module!==spec.module)throw Error("module "+spec.module);
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const lookup=(o,k,fq,i)=>Array.isArray(o?.[k])?o[k][i]:o?.[k]?.[fq];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},args={},counts={};
 const pubs=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)],audits=[...A.matchAll(/^example([\s\S]*?):=/gm)];
 add("public/audit endpoint count",pubs.length===audits.length&&pubs.length>0);
 for(let j=0;j<pubs.length;j++){
  const m=pubs[j],fq=module+"."+m[1],start=m.index+m[0].length,proof=S.indexOf(":= by",start);
  if(proof<0)throw Error("source proof delimiter "+fq);
  const raw=S.slice(start,proof),ar=audits[j]?.[1];
  rawPublic[fq]=raw;rawExpanded[fq]=ar;fullPublic[fq]=raw.trim();fullExpanded[fq]=ar?.trim();
  add(fq+" complete source/audit type",raw===ar);
  const provider=lookup(P,"argument_order",fq,j)?P:lookup(G,"argument_order",fq,j)?G:null;
  if(!provider)throw Error("caller authority "+fq);
  const ao=lookup(provider,"argument_order",fq,j);args[fq]=typeof ao==="string"?ao.trim().split(/\s+/):ao;counts[fq]=lookup(provider,"explicit_argument_counts",fq,j);
  add(fq+" complete caller count",Array.isArray(args[fq])&&args[fq].length===counts[fq]);
  const sourceArgs=explicitHeaderArguments(raw);
  add(fq+" exact source explicit arguments",JSON.stringify(sourceArgs)===JSON.stringify(args[fq]));
  const auditEnd=audits[j].index+audits[j][0].length,nextAudit=audits[j+1]?.index??A.length;
  const auditApplication=A.slice(auditEnd,nextAudit).trim().split(/\n\s*\n|^\s*#|^end\b/m)[0].trim().replace(/^by\s+exact\s+/,"").replace(/\s+/g," ");
  add(fq+" actual complete audit application",auditApplication===fq+" "+args[fq].join(" "));

  const maps=lookup(G,"raw_public_types",fq,j)?G:lookup(P,"raw_public_types",fq,j)?P:null;
  if(maps){add(fq+" supplied raw public map",lookup(maps,"raw_public_types",fq,j)===raw);add(fq+" supplied raw expanded map",lookup(maps,"raw_expanded_types",fq,j)===ar);add(fq+" supplied full maps",lookup(maps,"full_public_types",fq,j).trim()===raw.trim()&&lookup(maps,"full_expanded_types",fq,j).trim()===ar.trim());}
 }
 const sh=H(S),ah=H(A);
 for(const [kind,hash,origin]of[["source",sh,spec.source],["audit",ah,spec.audit]])add(kind+" complete expected pin",(!origin.bytes||origin.bytes===hash.bytes)&&(!origin.git_blob||origin.git_blob===hash.git_blob)&&(!origin.sha256||origin.sha256===hash.sha256));
 add("source cannot bypass proof",!(/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(S)));
 if(G){add("held review standard source-only status",G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false);add("held review binds current source",G.source.git_blob===sh.git_blob&&G.source.sha256===sh.sha256);add("held review binds current audit",G.audit.git_blob===ah.git_blob&&G.audit.sha256===ah.sha256);}
 const direct_imports=S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 const review=G?{...spec.review,hash:H(spec.review_text),schema:G.schema,status:G.status,checks_passed:G.checks_passed,checks_failed:G.checks_failed,findings:G.findings_count??G.mathematical_findings_count??G.mathematical_findings?.length??null,full_module_scope:true,native_acceptance:false,review_reexecuted_here:false}:null;
 return{node:{module,task:spec.task??null,role:spec.role??"TRANSITIVE_UNACCEPTED_IMPORT",source:{...spec.source,...sh},audit:{...spec.audit,...ah},api_document:spec.api?{...spec.api,hash:H(spec.api_text)}:null,author_final:spec.author_final??null,source_status:"SOURCE_ONLY_UNCOMPILED",native_acceptance:false,direct_imports,endpoints:Object.keys(rawPublic),full_type_count:pubs.length,explicit_imported_types:audits.length,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,full_public_types:fullPublic,full_expanded_types:fullExpanded,argument_order:args,explicit_argument_counts:counts,raw_public_type_pins:Object.fromEntries(Object.entries(rawPublic).map(([k,v])=>[k,H(v)])),review,review_gap:review?null:(spec.review_gap??"No held whole-module genuine source/API review"),limitations:spec.limitations??[]},checks};
}

function checkInventory(B,H0){
 const memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,H0(s));return memo.get(s);};
 const checks=[],add=(name,pass,scope="inventory")=>checks.push({scope,name,pass:!!pass});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEqual=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const M=JSON.parse(B.files["INVENTORY.json"]),U=JSON.parse(B.files["PROVIDER_UNION122.json"]);
 const X=JSON.parse(B.files["EXECUTION_SLICES.json"]),E=JSON.parse(B.files["EXCLUDED_RESEARCH.json"]);
 const R=JSON.parse(B.files["ACTUAL_BINDINGS.json"]),boundary=JSON.parse(B.files["ACCEPTED_INTERFACE_BOUNDARY.json"]);
 const nodes={},specs={},referenceInputs=new Map();
 function origin(origin,text,role,module){
  if(!origin||typeof text!=="string")return;
  const commit=origin.commit||origin.ref,key=commit+":"+origin.path,pin=H(text),prior=referenceInputs.get(key);
  add("complete origin present: "+role,!!commit&&!!origin.path,module);
  if(prior)add("deduplicated origin body agreement: "+role,pinEqual(prior.hash,pin),module);
  else referenceInputs.set(key,{commit,path:origin.path,hash:pin});
 }
 function moduleInput(entry,isCandidate){
  const raw=B.files[entry.path],packed=JSON.parse(raw),s=packed.inputs;
  add("complete module file hash "+entry.path,pinEqual(H(raw),entry.hash),s.module);
  add("module file schema "+entry.path,packed.schema==="p196-complete-source-inventory-module-v1",s.module);
  const result=buildInventoryNode(s,H);
  for(const c of result.checks)checks.push({scope:s.module,...c});
  add("complete reconstructed node equals saved node",equal(result.node,packed.inventory),s.module);
  add("entry names exact module",entry.module===s.module&&s.module===result.node.module,s.module);
  add("no compiled acceptance inferred",result.node.native_acceptance===false&&result.node.source_status==="SOURCE_ONLY_UNCOMPILED",s.module);
  origin(s.source,s.source_text,"source",s.module);origin(s.audit,s.audit_text,"audit",s.module);
  origin(s.api,s.api_text,"api",s.module);origin(s.review,s.review_text,"genuine_review",s.module);
  if(!isCandidate){add("unique backlog module",!nodes[s.module],s.module);nodes[s.module]=result.node;specs[s.module]=s;}
  return result.node;
 }
 for(const e of M.modules)moduleInput(e,false);
 const C=moduleInput(M.additional_candidate,true);
 origin(M.accepted_union,B.files["PROVIDER_UNION122.json"],"accepted_union","accepted");
 add("accepted union complete file pin",pinEqual(H(B.files["PROVIDER_UNION122.json"]),M.accepted_union));
 add("accepted provider count",U.provider_count===122&&U.providers.length===122&&U.order.length===122);
 const accepted=new Map(U.providers.map(p=>[p.module,p]));
 add("accepted modules unique",accepted.size===122&&new Set(U.order).size===122);
 add("accepted order names exact providers",U.order.every(m=>accepted.has(m)));
 const standard=new Set(U.standard_modules),acceptedIndex=new Map(U.order.map((m,i)=>[m,i]));
 for(const p of U.providers)add("accepted import metadata order "+p.module,p.imports.every(d=>standard.has(d)||(accepted.has(d)&&acceptedIndex.get(d)<acceptedIndex.get(p.module))),"accepted");
 const names=Object.keys(nodes),endpoints=names.reduce((a,m)=>a+nodes[m].full_type_count,0);
 add("backlog exact module count",names.length===M.module_count&&names.length===31);
 add("backlog exact complete endpoint count",endpoints===M.endpoint_count&&endpoints===76);
 add("candidate separate from backlog",!nodes[C.module]&&C.full_type_count===4&&C.task===33);
 const roots=names.filter(m=>nodes[m].role==="REQUESTED_UNACCEPTED_TASK");
 add("complete requested root set",equal(roots,M.root_modules)&&roots.length===15);
 add("failed Task18 excluded from root set",!names.some(m=>nodes[m].task===18));
 const unknown=[],seen=new Set();
 function visit(m){
  if(accepted.has(m)||standard.has(m)||seen.has(m))return;
  if(!nodes[m]){unknown.push(m);return;}
  seen.add(m);nodes[m].direct_imports.forEach(visit);
 }
 roots.forEach(visit);
 add("complete unaccepted transitive import closure",unknown.length===0&&seen.size===names.length&&names.every(m=>seen.has(m)));
 const pending=new Set(names),levels=[],order=[];
 while(pending.size){
  const level=[...pending].filter(m=>nodes[m].direct_imports.every(d=>!pending.has(d))).sort();
  if(!level.length)break;
  levels.push(level);for(const m of level){pending.delete(m);order.push(m);}
 }
 add("acyclic unaccepted imports",pending.size===0);
 add("exact topological order",equal(order,M.topological_order)&&equal(order,X.full_requested_backlog.topological_order));
 add("exact dependency levels",equal(levels,X.full_requested_backlog.parallel_dependency_levels));
 const directAccepted=[...new Set(names.flatMap(m=>nodes[m].direct_imports).filter(m=>accepted.has(m)))].sort();
 add("exact immediate accepted boundary",equal(directAccepted,X.full_requested_backlog.direct_accepted_imports));
 const neededAccepted=new Set(),acceptedUnknown=[];
 function acceptedVisit(m){
  if(standard.has(m)||neededAccepted.has(m))return;
  if(!accepted.has(m)){acceptedUnknown.push(m);return;}
  neededAccepted.add(m);accepted.get(m).imports.forEach(acceptedVisit);
 }
 directAccepted.forEach(acceptedVisit);
 const acceptedOrder=U.order.filter(m=>neededAccepted.has(m));
 add("accepted metadata closure complete",acceptedUnknown.length===0);
 add("exact accepted reuse closure",equal(acceptedOrder,X.full_requested_backlog.accepted_transitive_order)&&neededAccepted.size===105);
 const gaps=names.filter(m=>!nodes[m].review);
 add("held genuine gaps exact",equal(gaps,M.genuine_review_gaps.map(g=>g.module))&&equal(M.genuine_review_gaps,X.full_requested_backlog.genuine_review_gaps));
 for(const m of names)add("unaccepted module distinct from accepted union "+m,!accepted.has(m),m);
 const frozen=X.current_frozen_scope.new_modules;
 add("frozen current two-target batch retained",frozen.length===2&&X.current_frozen_scope.endpoint_count===3&&X.current_frozen_scope.modified_by_this_inventory===false);
 add("backlog and candidate outside frozen batch",!names.concat(C.module).some(m=>frozen.includes(m)));

 const minimal=X.minimal_return_obstruction,minimalSuppliers=C.direct_imports.filter(m=>!accepted.has(m)&&!standard.has(m));
 add("candidate full imports determine minimal suppliers",equal(minimalSuppliers,minimal.supplier_modules)&&minimalSuppliers.length===2&&minimalSuppliers.every(m=>!!nodes[m]));
 const smallAccepted=new Set();
 function smallVisit(m){
  if(standard.has(m)||smallAccepted.has(m))return;
  if(!accepted.has(m))throw Error("Unexpected minimal accepted import "+m);
  smallAccepted.add(m);accepted.get(m).imports.forEach(smallVisit);
 }
 for(const m of minimalSuppliers)for(const d of nodes[m].direct_imports)smallVisit(d);
 for(const d of C.direct_imports)if(accepted.has(d))smallVisit(d);
 add("minimal slice exact accepted boundary",equal([...smallAccepted].sort(),minimal.required_accepted_modules.slice().sort())&&smallAccepted.size===2);
 add("minimal source order and endpoint count",equal(minimal.unaccepted_order,[...minimalSuppliers,C.module])&&minimal.unaccepted_module_count===3&&minimal.endpoint_count===7&&minimalSuppliers.reduce((a,m)=>a+nodes[m].full_type_count,0)===3);
 add("copied donors are excluded from imports",minimal.copied_donors_are_not_added_as_imports===true);
 add("candidate no native approval",C.native_acceptance===false&&minimal.consumer_native_acceptance===false);
 const bindings=new Map(R.bindings.map(b=>[b.commit+":"+b.path,b]));
 add("all complete ordinary references bound",bindings.size===referenceInputs.size&&bindings.size===M.actual_reference_count&&R.reference_count===bindings.size);
 for(const [key,input]of referenceInputs){
  const b=bindings.get(key),c=b&&R.commits[b.commit];
  add("whole ordinary text pin "+key,pinEqual(input.hash,b?.hash),"origins");
  add("actual commit/tree root "+key,!!c&&c.sha===b.commit&&c.tree.sha===b.route[0]?.tree,"origins");
  const route=b?.route??[];
  add("full actual tree route "+key,route.length>0&&route.every((r,i)=>i+1===route.length?r.entry.type==="blob"&&r.entry.sha===input.hash.git_blob&&(r.entry.size===undefined||r.entry.size===input.hash.bytes):r.entry.type==="tree"&&r.entry.sha===route[i+1].tree),"origins");
  add("bound path segments "+key,route.map(r=>r.entry.path).join("/")===input.path,"origins");
 }
 const sel=accepted.get(boundary.module);
 add("accepted historical interface boundary",!!sel&&pinEqual(sel.member_origins.audit,boundary.current_accepted_audit)&&pinEqual(boundary.current_accepted_audit,boundary.historical_source_api_audit)&&boundary.complete_audit_identity_equal===true);
 add("accepted proof not replayed",boundary.source_body_replayed===false&&boundary.accepted_objects_acquired===false);
 add("failed draft remains excluded",E.entries.some(e=>e.task===18&&e.status==="FAILED_DRAFT_EXCLUDED")&&!names.includes("P196.Actual196NongrowthAdjacency.FiveSevenNongrowingObstruction"));
 add("corrected Task19 selected",nodes["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions"].source.commit==="2d06f1e02e00d5baf74dbf5e2ee0f155f152b2e9");
 add("inventory performs no native or external custody action",Object.values(X.actions).every(v=>v===0)&&R.original_archive_or_object_acquisitions===0&&R.opaque_payload_acquisitions===0);
 const diagnostics=Object.values(specs).flatMap(s=>[...s.source_text.matchAll(/\b(norm_num|linarith|aesop)\b/g)].map(m=>({module:s.module,token:m[0]})));
 add("current sources contain no unavailable Mathlib tactic tokens",diagnostics.length===0);
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-source-inventory-check-results-v1",status:failed.length?"FAIL":"SOURCE_INVENTORY_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,backlog_modules:names.length,backlog_endpoints:endpoints,additional_candidate_modules:1,additional_candidate_endpoints:C.full_type_count,ordinary_references:bindings.size,accepted_union_count:accepted.size,required_accepted_backlog_count:neededAccepted.size,minimal_unaccepted_modules:3,minimal_endpoints:7,minimal_accepted_modules:smallAccepted.size,held_genuine_gap_count:gaps.length,topological_order:order,genuine_gaps:gaps,diagnostics,mathematical_proof_checks_performed:0,lean_compilation_performed:false,native_acceptance:false,checks};
}
