function verifyNextNineInventoryBase(input) {
  "use strict";
  const U=Function(input.byte_utility+";return P196RawDataBytes;")();
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=s=>{const x=U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));return {git_blob:x.computed_git_blob,bytes:x.bytes,sha256:x.sha256};};
  const shortIdentity=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const occur=(s,p)=>p.length?s.split(p).length-1:0;
  const parsed={};for(const [key,f] of Object.entries(input.files)){
    add("record-identity:"+key,same(identity(f.content),shortIdentity(f)));
    if(f.content.trimStart().startsWith("{"))parsed[key]=JSON.parse(f.content);
  }
  const inv=parsed.inventory,api=parsed.api,types=parsed.types,dag=parsed.dag,overlay=parsed.overlay,defs=parsed.definitions,supplier=parsed.supplierStatus,originals=parsed.originalInterfaces,registry=parsed.registry[inv.project];
  const targetModules=inv.ordered_targets.map(t=>t.module),endpointNames=types.endpoints.map(e=>e.name);
  const expectedArities=[10,9,13,24,13,24,13,11,13,13];
  add("scope-nine-unique-roots",targetModules.length===9&&new Set(targetModules).size===9);
  add("scope-ten-complete-endpoints",endpointNames.length===10&&new Set(endpointNames).size===10);
  add("scope143-arity",same(types.endpoints.map(e=>e.explicit_arguments),expectedArities)&&expectedArities.reduce((a,b)=>a+b,0)===143);
  add("registry-roots-modules",same(registry.roots,targetModules)&&same(registry.modules,targetModules));
  add("registry-endpoints",same(registry.endpoints,endpointNames));
  add("registry-endpoint-owner-map",same(registry.endpoint_modules,Object.fromEntries(types.endpoints.map(e=>[e.name,e.module]))));
  add("api-targets",same(api.modules,inv.ordered_targets));
  add("api-endpoint-order",same(api.full_endpoint_order,endpointNames));
  add("counts-common",same(inv.counts,api.counts)&&same(inv.counts,types.counts)&&same(inv.counts,dag.counts));
  for(const [field,key] of [["full_types","types"],["api","api"],["registry","registry"],["closure","dag"],["supplier_status","supplierStatus"],["original_interfaces","originalInterfaces"],["namespace_definitions","definitions"],["supplier_selection_overlay","overlay"]])
    add("inventory-record-link:"+field,same(inv[field],shortIdentity(input.files[key])));
  for(const [field,key] of [["full_types","types"],["source_closure","dag"],["original_interfaces","originalInterfaces"],["namespaces_and_support","definitions"],["dependency_selection_overlay","overlay"]])
    add("api-record-link:"+field,same(api[field],shortIdentity(input.files[key])));
  const sourceModules=Object.keys(input.selected_sources).sort(),nodeModules=dag.nodes.map(n=>n.module);
  add("closure39-exact-module-set",sourceModules.length===39&&same(sourceModules,[...nodeModules].sort()));
  add("closure-source-order",same(inv.ordered_sources,dag.nodes));
  add("topological39-no-duplicates",dag.topological_order.length===39&&new Set(dag.topological_order).size===39);
  const edges=[],external=new Set();
  for(const n of dag.nodes){
    const source=input.selected_sources[n.module];
    add("source-identity:"+n.module,same(identity(source),n.source));
    const imports=Array.from(source.matchAll(/^import\s+([^\n]+)/gm),m=>m[1].trim()).flatMap(s=>s.split(/\s+/));
    add("source-imports:"+n.module,same(imports,n.imports)&&same(imports.filter(x=>x.startsWith("P196.")),n.project_imports));
    add("canonical-path:"+n.module,n.canonical_path==="lean/"+n.module.replace(/\./g,"/")+".lean");
    for(const to of imports)if(to.startsWith("P196."))edges.push({from:n.module,to});else external.add(to);
    const historical=input.held_historical_sources[n.module];
    add("historical-body-selection:"+n.module,n.module===overlay.module?historical===overlay.before_body&&source===overlay.after_body:source===historical);
  }
  const sortedEdges=xs=>xs.map(e=>e.from+" -> "+e.to).sort();
  add("closure57-complete-edges",edges.length===57&&same(sortedEdges(edges),sortedEdges(dag.edges)));
  add("closure-only-external-Std",same([...external].sort(),["Std"]));
  add("topological-every-edge",edges.every(e=>dag.topological_order.indexOf(e.to)>=0&&dag.topological_order.indexOf(e.to)<dag.topological_order.indexOf(e.from)));
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const e of edges)if(e.from===m)visit(e.to);}targetModules.forEach(visit);
  add("closure-all-and-only-root-dependencies",same([...reached].sort(),sourceModules));
  add("partition13-historical17-pending9-new",same(["historically_accepted_prerequisite","fixed22_prerequisite_pending","new_followon_target"].map(role=>dag.nodes.filter(n=>n.role===role).length),[13,17,9]));
  function splitHeader(h){
    const initial=h.match(/^(?:theorem\s+\S+|example)/);if(!initial)throw new Error("invalid literal header");
    let i=initial[0].length;const names=[];
    for(;;){
      while(i<h.length&&/\s/.test(h[i]))i++;if(h[i]!=="(")break;
      const begin=i++;let d=1;while(i<h.length&&d){if(h[i]==="(")d++;if(h[i]===")")d--;i++;}if(d)throw new Error("unbalanced binder");
      const g=h.slice(begin+1,i-1);let level=0,colon=-1;
      for(let j=0;j<g.length;j++){if("([{".includes(g[j]))level++;else if(")]}".includes(g[j]))level--;else if(g[j]===":"&&level===0){colon=j;break;}}
      if(colon<0)throw new Error("missing binder type");names.push(...g.slice(0,colon).trim().split(/\s+/));
    }
    if(h[i]!==":")throw new Error("missing public result");
    return {names,caller:h.slice(initial[0].length,i+1),result:h.slice(i+1)};
  }
  for(const t of inv.ordered_targets){
    const source=input.selected_sources[t.module],audit=input.audits[t.audit.git_blob];
    add("target-original-source:"+t.module,same(identity(source),t.source));
    add("target-original-audit:"+t.module,typeof audit==="string"&&same(identity(audit),t.audit));
    add("target-public-namespace:"+t.module,source.includes("\nnamespace "+t.module+"\n")&&source.includes("\nend "+t.module));
    add("target-status:"+t.module,t.native_status==="SOURCE_ONLY_NATIVE_PENDING");
    add("target-endpoint-coverage:"+t.module,same(t.endpoints,types.endpoints.filter(e=>e.module===t.module).map(e=>e.name)));
  }
  const publicSupports=new Map(defs.public_definitions.map(d=>[d.name,d]));
  for(const e of types.endpoints){
    const source=input.selected_sources[e.module],audit=input.audits[e.audit.git_blob],p=splitHeader(e.full_source_header),a=splitHeader(e.full_imported_header);
    const key=e.local_name;
    add("header-source-once:"+key,occur(source,e.full_source_header+e.source_header_delimiter)===1);
    add("header-audit-once:"+key,occur(audit,e.full_imported_header+e.imported_header_delimiter)===1);
    add("header-explicit-arity:"+key,p.names.length===e.explicit_arguments&&same(p.names,e.argument_names)&&same(a.names,p.names));
    add("header-complete-caller:"+key,p.caller===e.full_caller_prefix);
    add("header-complete-result:"+key,p.result===e.full_result_type);
    add("source-audit-type-correspondence:"+key,p.caller.replace(/\s+/g," ").trim()===a.caller.replace(/\s+/g," ").trim()&&p.result.replace(/\s+/g," ").trim()===a.result.replace(/\s+/g," ").trim());
    const mark=e.full_imported_header+e.imported_header_delimiter,tail=audit.slice(audit.indexOf(mark)+mark.length),body=tail.split(/\n\s*\n(?=example\b|#print\b|end\b)/)[0].trim();
    const tokens=body.replace(/^exact\s+@?/,"").trim().split(/\s+/);
    add("audit-full-application:"+key,/^exact\s/.test(body)&&(tokens[0]===e.local_name||tokens[0]===e.name)&&same(tokens.slice(1),p.names));
    add("header-support-resolution:"+key,e.support_definitions.every(n=>publicSupports.has(n)));
    const target=inv.ordered_targets.find(t=>t.module===e.module);
    add("header-source-audit-pins:"+key,same(e.source,target.source)&&same(e.audit,target.audit)&&e.source_copy===target.source_copy&&e.audit_copy===target.audit_copy);
  }
  add("support12-public",defs.public_definitions.length===12&&publicSupports.size===12);
  add("support2-new",defs.public_definitions.filter(d=>targetModules.includes(d.module)).length===2);
  add("support1-private-unexposed",defs.private_internal_definitions.length===1&&defs.private_internal_definitions[0].publicly_callable_name===null);
  for(const d of [...defs.public_definitions,...defs.private_internal_definitions]){
    const source=input.selected_sources[d.module];
    add("support-literal:"+d.module+"."+d.local_name,occur(source,d.declaration)===1);
    add("support-source:"+d.module+"."+d.local_name,identity(source).git_blob===d.source_blob);
  }
  add("original5-packet-selection",same(originals.families.map(f=>f.author_index),input.original_packet_author_pins));
  add("original5-peer-selection",same(originals.families.map(f=>f.independent_source_peer),input.original_packet_peer_pins));
  add("target-peer-selection",same(inv.source_peer_indexes.map(p=>p.index),input.original_packet_peer_pins));
  add("no-selected-new-Lean-edits",same(inv.new_lean_changes,[])&&same(overlay.selected_nine_source_changes,[])&&same(inv.fixed22_original_packet_changes,[]));
  add("overlay-one-full-pair",overlay.before_body===input.held_historical_sources[overlay.module]&&overlay.after_body===input.selected_sources[overlay.module]&&same(identity(overlay.before_body),overlay.before)&&same(identity(overlay.after_body),overlay.after));
  function applyStages(body,stages){
    for(const s of stages){if(occur(body,s.before)!==s.occurrences||body.slice(s.offset,s.offset+s.before.length)!==s.before)throw new Error("invalid exact overlay span");body=body.split(s.before).join(s.after);}return body;
  }
  add("overlay-forward",applyStages(overlay.before_body,overlay.forward_stages)===overlay.after_body);
  add("overlay-inverse",applyStages(overlay.after_body,overlay.inverse_stages)===overlay.before_body);
  add("overlay-exact-qualifier-only",overlay.forward_stages.length===1&&overlay.forward_stages[0].before==="NormalizationBridge.outer_large_overflow"&&overlay.forward_stages[0].after==="OverflowNormalizationNine.outer_large_overflow"&&overlay.forward_stages[0].occurrences===1);
  add("overlay-selected-d109",overlay.before.git_blob==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d"&&overlay.after.git_blob==="d109976d9f33b38c40453a4758911400c616c729");
  add("overlay-repair95-peer",overlay.independent_repair_peer.git_blob==="175d907e4d3f6806f2343069c99dc06e1dae8f65"&&inv.repair_peer.git_blob===overlay.independent_repair_peer.git_blob);
  for(const s of supplier.sources){
    const n=dag.nodes.find(n=>n.module===s.module);
    add("supplier-state:"+s.module,!!n&&s.status===n.status&&same(s.source,n.source)&&s.selected_current_accepted_object===null);
  }
  add("supplier285-no-new-acceptance",supplier.fixed22_attempt_status.status==="FAILED_BUILD_WITH_NO_NEW_ACCEPTANCE"&&supplier.fixed22_attempt_status.phase_status.build==="failed"&&supplier.fixed22_attempt_status.kernel_replay_phase_present===false&&supplier.fixed22_attempt_status.full_axiom_audit_phase_present===false);
  for(const key of ["inventory","api","types","dag","overlay","supplierStatus","originalInterfaces","definitions"])add("runtime-authority-null:"+key,Object.values(parsed[key].runtime).every(x=>x===null));
  add("review-no-source-or-runtime-actions",Object.entries(input.operations).every(([k,v])=>k==="pure_js_source_checks"?v===true:v===false));
  add("prior-authorship-disclosed",input.disclosure.reviewer_authored_prior_sources.length===6&&input.disclosure.no_native_verification===true);
  return {schema:"p196-next-nine-independent-source-inventory-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,counts:{modules:targetModules.length,endpoints:endpointNames.length,explicit_arguments:143,source_nodes:sourceModules.length,direct_edges:edges.length},execution:"Pure-JS literal source/interface checks; no Lean or Python execution."};
}

function verifyNextNineInventory(input) {
  const b=verifyNextNineInventoryBase(input),checks=[...b.checks];
  const U=Function(input.byte_utility+";return P196RawDataBytes;")(),same=(a,c)=>JSON.stringify(a)===JSON.stringify(c),short=r=>({git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256});
  const id=s=>{const r=U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));return {git_blob:r.computed_git_blob,bytes:r.bytes,sha256:r.sha256};};
  const add=(name,pass)=>checks.push({name,pass:!!pass});
  const A=JSON.parse(input.author_files.input.content),F=A.files,J=JSON.parse(A.complete_inverse_raw),idx=JSON.parse(input.selected_index.content),C=JSON.parse(input.author_contract.content),cor=JSON.parse(input.attribution_correction.content);
  const inv=JSON.parse(F["Inventory.json"]),dag=JSON.parse(F["SourceClosure.json"]),O=JSON.parse(F["SupplierSelectionOverlay.json"]),orig=JSON.parse(F["OriginalInterfaces.json"]),T=JSON.parse(F["FullPublicTypes.json"]);
  const paths={inventory:"Inventory.json",api:"PublicAPI.json",types:"FullPublicTypes.json",dag:"SourceClosure.json",overlay:"SupplierSelectionOverlay.json",registry:"Registry.json",supplierStatus:"SupplierStatus.json",originalInterfaces:"OriginalInterfaces.json",definitions:"NamespaceDefinitions.json"};
  for(const [key,path]of Object.entries(paths))add("final-assembly-document:"+path,F[path]===input.files[key].content);
  add("inverse84-exact-path-set",J.files.length===84&&Object.keys(F).length===84&&same(J.files.map(r=>r.relative_path).sort(),Object.keys(F).sort()));
  add("inverse85-pool-hashes",Object.keys(J.source_pool).length===85&&Object.entries(J.source_pool).every(([p,s])=>id(s).git_blob===p));
  add("inverse74-copies10-metadata",J.files.filter(r=>r.kind==="byte_exact_donor_copy").length===74&&J.files.filter(r=>r.kind==="authored_metadata_creation").length===10);
  for(const r of J.files){
    const before=J.source_pool[r.before_ref],after=J.source_pool[r.after_ref],s=r.stages[0],v=r.inverse[0];
    add("complete-pair:"+r.relative_path,before===""&&after===F[r.relative_path]&&same(id(after),r.after_identity)&&r.stages.length===1&&r.inverse.length===1&&s.operation==="create_from_exact_pool"&&s.offset===0&&s.before_ref===r.before_ref&&s.after_ref===r.after_ref&&v.operation==="remove_if_exact_pool"&&v.offset===0&&v.before_ref===r.after_ref&&v.after_ref===r.before_ref&&(r.kind!=="byte_exact_donor_copy"||same(id(after),r.donor))&&r.destination===inv.directory+"/"+r.relative_path&&!r.relative_path.startsWith("/")&&!r.relative_path.split("/").includes(".."));
  }
  for(const n of dag.nodes)add("selected-full-source-copy:"+n.module,F[n.relative_copy]===input.selected_sources[n.module]);
  for(const t of inv.ordered_targets)add("selected-full-audit-copy:"+t.module,F[t.audit_copy]===input.audits[t.audit.git_blob]);
  add("exact-nine-audit-inputs",Object.keys(input.audits).length===9);
  for(const f of orig.families){
    const p="origins/"+f.family+"/",eps=T.endpoints.filter(e=>e.family===f.family);
    add("five-original-packet-peer-copies:"+f.family,id(F[p+"AuthorIndex.json"]).git_blob===f.author_index&&id(F[p+"IndependentSourcePeer.json"]).git_blob===f.independent_source_peer);
    add("five-original-interface-copies:"+f.family,id(F[p+"PublicAPI.json"]).git_blob===f.original_api&&id(F[p+"FullPublicTypes.json"]).git_blob===f.original_full_types&&id(F[p+"SourceClosure.json"]).git_blob===f.original_closure);
    add("five-original-full-header-boundaries:"+f.family,f.original_headers.length===eps.length&&f.original_headers.every(h=>eps.some(e=>e.name===h.name&&e.full_source_header===h.assembled_exact_header&&h.original_header.trimEnd()===h.assembled_exact_header.trimEnd())));
  }
  add("two-original-checkers-remain-absent",orig.families.filter(f=>["zero_prefix","mirror8"].includes(f.family)).every(f=>f.author_checker===null));
  add("historical22264-full-body",F["history/ZeroGapActualSource35NextGrowingOutput-before285.lean.txt"]===O.before_body);
  add("one-supplier-delta-correspondence",J.supplier_selection_correspondence.before_ref===O.before.git_blob&&J.supplier_selection_correspondence.after_ref===O.after.git_blob&&same(J.supplier_selection_correspondence.forward,O.forward_stages)&&same(J.supplier_selection_correspondence.inverse,O.inverse_stages));
  add("repair-correct-authorship",J.supplier_selection_correspondence.owner==="Root-owned repair authored by /root/strip_states_review; this assembly records only the exact supplier selection.");
  const old=JSON.parse(A.original_fixed22_author_index_raw),ac=JSON.parse(A.original279_acceptance_peer_raw),raw=JSON.parse(A.raw285_report),peer=JSON.parse(A.source_repair_peer_raw),fresh=new Map(old.selected_fresh_sources.map(x=>[x.module,x.git_blob])),hist=new Map([...old.source_dependencies.accepted,...old.source_dependencies.conditional].map(x=>[x.module,x.source_git_blob]));
  add("fixed22-historical-source-index",id(A.original_fixed22_author_index_raw).git_blob==="f24198ad9565e148c9fbc547089f721815c69455");
  add("original279-scoped-source-authority",id(A.original279_acceptance_peer_raw).git_blob==="1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c"&&ac.failed===0&&ac.scope.mathematical_import_closure===13&&ac.scope.complete_imported_examples===5);
  for(const n of dag.nodes.filter(n=>n.role!=="new_followon_target"))add("historical-authority-map:"+n.module,n.role==="historically_accepted_prerequisite"?hist.get(n.module)===n.source.git_blob&&n.acceptance_authority==="1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c":fresh.get(n.module)===(n.module===O.module?O.before.git_blob:n.source.git_blob)&&n.acceptance_authority===null);
  add("saved285-report-old-source-only",id(A.raw285_report).git_blob==="e0f4c7b44be2f2d25fcbdc1d4a33be8117fa5fe2"&&raw.source_modules_sha256[O.module]===O.before.sha256&&same(Object.keys(raw.phases).sort(),["build","rules"])&&raw.phases.build.status==="failed"&&raw.phases.rules.status==="passed");
  add("repair95-peer-full13",id(A.source_repair_peer_raw).git_blob==="175d907e4d3f6806f2343069c99dc06e1dae8f65"&&peer.source.git_blob===O.after.git_blob&&peer.scope.full_actual_inputs===13&&peer.scope.independent_checks===95);
  add("no-host-or-activation",!Object.keys(F).some(p=>/\.(?:py|ya?ml)$/.test(p)||/candidate-inputs|activation\.json/.test(p)));
  for(const [key,f]of Object.entries({...input.author_files,selected_index:input.selected_index,contract:input.author_contract,review:input.author_review,correction:input.attribution_correction}))add("final-author-record:"+key,same(id(f.content),short(f)));
  const bodies={...F,"WholeAssemblyInverse.json":A.complete_inverse_raw,"AuthorVerifier.js":input.author_files.verifier.content,"AuthorInput.json":input.author_files.input.content,"AuthorChecks.json":input.author_files.checks.content,"Contract.json":input.author_contract.content,"AuthorReview.json":input.author_review.content,"AttributionCorrection.json":input.attribution_correction.content};
  add("final91-publication-set",idx.publication.length===91&&same(idx.publication.map(p=>p.relative_path).sort(),Object.keys(bodies).sort())&&idx.publication_file_count_including_index===92);
  for(const p of idx.publication)add("final-publication-pin:"+p.relative_path,typeof bodies[p.relative_path]==="string"&&same(id(bodies[p.relative_path]),short(p))&&p.path===idx.directory+"/"+p.relative_path);
  add("final-index-selection",same(idx.scope,inv.counts)&&same(idx.selected_new_sources,inv.ordered_targets)&&same(idx.complete_dependency_order,inv.ordered_sources.map(r=>({module:r.module,canonical_path:r.canonical_path,relative_copy:r.relative_copy,source:r.source,role:r.role,status:r.status,imports:r.project_imports}))));
  add("final-index-null-runtime",Object.values(idx.runtime).every(x=>x===null)&&Object.values(C.runtime).every(x=>x===null));
  add("final-assembly-inverse-pin",same(id(A.complete_inverse_raw),short(idx.complete_inverse))&&same(C.assembly_inverse,idx.complete_inverse));
  const current={inverse:A.complete_inverse_raw,author_input:input.author_files.input.content,contract:input.author_contract.content,author_review:input.author_review.content};
  function stages(s,steps){for(const h of steps){const p=h.offset_utf16;if(s.slice(p,p+h.before.length)!==h.before)throw new Error("correction exact span");s=s.slice(0,p)+h.after+s.slice(p+h.before.length);}return s;}
  for(const p of cor.pairs){
    const after=current[p.key],before=stages(after,p.inverse);
    add("authorship-correction-pair:"+p.key,same(id(after),short(p.after))&&same(id(before),short(p.before))&&stages(before,p.forward)===after&&(typeof p.complete_before_body!=="string"||p.complete_before_body===before)&&(typeof p.complete_after_body!=="string"||p.complete_after_body===after));
  }
  add("authorship-only-four-record-correction",cor.pairs.length===4&&cor.scope.new_lean_changes===0&&cor.scope.new_audit_changes===0&&cor.scope.new_api_changes===0);
  const author=Function(input.author_files.verifier.content+";return verifyFollowonNineAssembly;")()(A),authorText=JSON.stringify(author,null,2)+"\n";
  add("author840-exact-reproduction",author.passed===840&&author.failed===0&&authorText===input.author_files.checks.content);
  for(const [key,f]of Object.entries(input.bridge_comparison))if(f&&typeof f==="object"&&typeof f.content==="string")add("bridge-comparison-identity:"+key,same(id(f.content),short(f)));
  add("bridge-context-gap-not-hidden",input.bridge_comparison.peer_boundary.original13_attachment_verified===false&&input.mathematical_opportunity.status==="SOURCE_REASONING_ONLY_NO_NEW_LEAN_PROOF");
  add("original13-no-new-bridge-premise",T.endpoints.filter(e=>e.local_name.startsWith("actual196_")).every(e=>e.explicit_arguments===13&&!/110\s*≤\s*T|DonorRows/.test(e.full_caller_prefix)));
  return {schema:"p196-next-nine-complete-independent-inventory-checks-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,counts:b.counts,assembly:{file_pairs:84,donor_copies:74,metadata_creations:10,source_selection_spans:1,final_publication_files:92},author_reproduction:{passed:author.passed,failed:author.failed,exact:authorText===input.author_files.checks.content},qualifications:["Source inventory/interface/full-copy/inverse review; mathematical source peers reused with prior authorship disclosed.","No Lean, Python, controller, original-provider, ref, workflow, or fresh proof action.","The d109 supplier and nine new targets remain native-pending; source authority does not admit current objects.","Original13 donor attachment is separately authorized after this peer and excluded from the nine-module scope."],checks};
}
