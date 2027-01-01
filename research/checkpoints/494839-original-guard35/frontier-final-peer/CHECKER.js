function checkGuard35FinalInverse(input,readText,textPin,applyDelta){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>checks.push({name,pass:!!pass}),raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),ser=o=>JSON.stringify(o,null,2)+"\n";
function edit(s,r,reverse=false){const a=reverse?r.after:r.before,b=reverse?r.before:r.after;if(s.slice(r.start_utf16,r.start_utf16+a.length)!==a)throw Error("Region mismatch "+r.label);return s.slice(0,r.start_utf16)+b+s.slice(r.start_utf16+a.length);}
const I=doc(input.interface),N=doc(input.narrow_inverse),A=I.artifacts,D=doc(A.data_inverse);
check("exact narrow region counts",eq(N.code.map(x=>[x.name,x.regions.length]),[["validate",5],["controller",7],["workflow",1]]));
for(const x of N.code){const a=raw(x.before),b=raw(x.after);check(x.name+" exact before",eq(textPin(a),x.before));check(x.name+" exact after",eq(textPin(b),x.after));let v=a;for(const r of x.regions)v=edit(v,r);check(x.name+" full narrow forward",v===b);for(const r of [...x.regions].reverse())v=edit(v,r,true);check(x.name+" full narrow reverse",v===a);}
check("only five validator byte constants",N.code[0].regions.every(r=>r.before==="232165"&&r.after==="232310"));
check("only two controller pins plus five constants",N.code[1].regions[0].after==="MANIFEST_PIN="+JSON.stringify(A.manifest)&&N.code[1].regions[1].after==="AUTHORITY_PIN="+JSON.stringify(A.authority)&&N.code[1].regions.slice(2).every(r=>r.before==="232165"&&r.after==="232310"));
check("only workflow controller pin",N.code[2].regions[0].after===JSON.stringify(A.controller));
for(const x of N.data){const a=raw(x.before),b=raw(x.after);check(x.name+" narrow before identity",eq(textPin(a),x.before));check(x.name+" narrow after identity",eq(textPin(b),x.after));check(x.name+" narrow data forward",ser(applyDelta(JSON.parse(a),x.patch))===b);check(x.name+" narrow data reverse",ser(applyDelta(JSON.parse(b),x.patch,true))===a);check(x.name+" current interface identity",eq(A[x.name],x.after));}
for(const x of D.documents){const p=doc(x.inverse),a=raw(x.before),b=raw(x.after);check(x.name+" full inverse identity",eq(textPin(raw(x.inverse)),x.inverse));check(x.name+" full parent/current binding",eq(p.before,x.before)&&eq(p.after,x.after));check(x.name+" actual parent bytes",eq(textPin(a),x.before));check(x.name+" actual current bytes",eq(textPin(b),x.after));check(x.name+" full data forward",ser(applyDelta(JSON.parse(a),p.patch))===b);check(x.name+" full data reverse",ser(applyDelta(JSON.parse(b),p.patch,true))===a);}
for(const name of ["controller","workflow","validate"]){const p=doc(A[name+"_inverse"]);check(name+" full parent before",eq(textPin(p.before_utf8),p.before));check(name+" full parent after",eq(textPin(p.after_utf8),p.after));check(name+" full current binding",p.after_utf8===raw(A[name]));let v=p.before_utf8;for(const r of p.regions)v=edit(v,r);check(name+" full parent forward",v===p.after_utf8);for(const r of [...p.regions].reverse())v=edit(v,r,true);check(name+" full parent reverse",v===p.before_utf8);}
return checks;
}

function checkGuard35FinalData(input,readText){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>checks.push({name,pass:!!pass}),raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),get=(o,p)=>p.reduce((v,k)=>v?.[k],o);
const omit=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k))),changed=(a,b)=>[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!eq(a[k],b[k])).sort(),rowChanges=(a,b)=>b.flatMap((r,i)=>eq(r,a[i])?[]:[i]);
const I=doc(input.interface),N=doc(input.narrow_inverse),A=I.artifacts,old={},now={};for(const r of N.data){old[r.name]=doc(r.before);now[r.name]=doc(r.after);}
const top={manifest:["build_order","counts","source_bundle","public_types","current_dependency_bindings","source_reviews","current_owner_qualification","selection"],selection:["build_order","counts","source_bundle","public_types","current_dependency_bindings","source_reviews","current_owner_qualification"],authority:["manifest","selection","counts","source_bundle","public_types","current_dependency_bindings","source_reviews","source_ids","new_guard_source_ids","current_owner_qualification"],bundle:["rows","source_bytes"],types:["modules","rows","counts"],graph:["current_owner_qualification","selected","root_current_graph","root_current_qualification"],owner:["current_owners","root_exact_targets","current_source_qualification","current_review_binding_projection","current77_source_graph","preentry_cast_source_rebind"]};
for(const k of Object.keys(top))check(k+" exact changed top fields",eq(changed(old[k],now[k]),top[k].sort()));
const M=now.manifest,S=now.selection,U=now.authority,B=now.bundle,T=now.types,G=now.graph,O=now.owner,targets=doc(input.root_targets),ctx=doc(input.current960);
check("exact nineteen source and object scope",M.counts.new_guard_sources===19&&M.counts.source_bytes===232310&&M.counts.driver_bytes===99038&&M.counts.new_public_types===75&&M.counts.total_source_ordered_axioms===61&&M.counts.restored_qualified_objects===58&&M.counts.restored_object_bytes===38653904);
check("all count copies exact",eq(S.counts,M.counts)&&eq(U.counts,M.counts)&&eq(I.counts,M.counts));
for(const name of ["manifest","selection","authority"]){const a=old[name],b=now[name];check(name+" source byte count only",eq(changed(a.counts,b.counts),["source_bytes"]));check(name+" source review fields bounded",eq(changed(a.source_reviews,b.source_reviews),["current58_source_qualification","current77_source_graph","current_owner_qualification","subjects"]));check(name+" three source-review rows only",eq(rowChanges(a.source_reviews.subjects,b.source_reviews.subjects),[4,5,6]));check(name+" exact current source review owner graph",eq(b.source_reviews.current_owner_qualification,A.owner)&&eq(b.source_reviews.current77_source_graph,input.root_graph)&&eq(b.source_reviews.current58_source_qualification,input.root_owner));check(name+" current data links",eq(b.source_bundle,A.bundle)&&eq(b.public_types,A.types)&&eq(b.current_dependency_bindings,A.graph)&&eq(b.current_owner_qualification,A.owner));check(name+" all other inherited data exact",eq(omit(a,top[name]),omit(b,top[name])));}
for(const name of ["manifest","selection"]){check(name+" only three build-order changes",eq(rowChanges(old[name].build_order,now[name].build_order),[4,5,6]));check(name+" immutable current960 and runtime",eq(now[name].current_consumption_context,input.current960)&&eq(now[name].runtime,old[name].runtime)&&eq(now[name].limits,old[name].limits));}
check("exact cross primary data pins",eq(M.selection,A.selection)&&eq(U.manifest,A.manifest)&&eq(U.selection,A.selection));
check("three bundle changes only",eq(rowChanges(old.bundle.rows,B.rows),[4,5,6]));
check("all complete drivers literal",B.rows.every((r,i)=>r.full_driver===old.bundle.rows[i].full_driver&&eq(r.driver,old.bundle.rows[i].driver)));
check("full source total232310",B.source_bytes===232310&&B.rows.reduce((n,r)=>n+r.source.bytes,0)===232310);
check("full driver total99038",B.driver_bytes===99038&&B.rows.reduce((n,r)=>n+r.driver.source.bytes,0)===99038);
check("three type module changes only",eq(rowChanges(old.types.modules,T.modules),[4,5,6]));
check("twelve type row owner/extent changes only",eq(rowChanges(old.types.rows,T.rows),Array.from({length:12},(_,i)=>i+12)));
check("all75 complete public types and examples literal",T.rows.length===75&&T.rows.every((r,i)=>["complete_source_header","complete_source_type","complete_imported_example","source_header_identity","imported_example_identity","driver_example_start_utf16","driver_example_end_utf16"].every(k=>eq(r[k],old.types.rows[i][k]))));
check("all19 ordered audits remain literal",T.modules.every((r,i)=>["source_literal_audits","driver_literal_audits","ordered_qualified_audits","driver"].every(k=>eq(r[k],old.types.modules[i][k]))));
check("all58 provider rows and topology literal",eq(G.providers,old.graph.providers)&&eq(G.module_order,old.graph.module_order));
check("three selected graph sources only",eq(rowChanges(old.graph.selected,G.selected),[4,5,6]));
check("three current-owner rows only",eq(rowChanges(old.owner.current_owners,O.current_owners),[62,63,64]));
check("current Root owner graph targets exact",eq(O.root_exact_targets,input.root_targets)&&eq(O.current_source_qualification,input.root_owner)&&eq(O.current77_source_graph,input.root_graph)&&eq(I.root_independent_target_binding,input.root_targets)&&eq(I.root_current77_qualification,input.root_owner));
check("completed cast source peer exact",eq(O.preentry_cast_source_rebind.peer,input.cast_peer));
check("nineteen distinct fresh identities under960",new Set(M.build_order.map(r=>r.source.git_blob)).size===19&&M.build_order.every(r=>!ctx.excluded_source_ids.includes(r.source.git_blob)));
check("authority source arrays exact",eq(U.source_ids,M.build_order.map(r=>r.source.git_blob))&&eq(U.new_guard_source_ids,M.build_order.map(r=>r.source.git_blob)));
for(let i=0;i<19;i++){const r=M.build_order[i],target=targets[i],br=B.rows[i],tm=T.modules[i];check("target"+i+" module/source/driver",r.index===i&&r.module===target.module&&eq(r.source,target.source)&&eq(r.public_type_audit.source,target.driver));check("target"+i+" API/peer/imports/audits",eq(r.author_api,target.API)&&eq(r.independent_peer,target.peer)&&eq(r.imports,target.imports)&&eq(r.audits,target.ordered_audits)&&r.public_type_count===target.public_types);check("target"+i+" bundle/type binding",eq(br.source,r.source)&&eq(br.driver.source,r.public_type_audit.source)&&eq(tm.source,r.source)&&eq(tm.driver,br.driver.source));if([4,5,6].includes(i)){check("target"+i+" unchanged remaining build fields",eq(omit(r,["source","author_api","independent_peer","source_authority_binding","driver_authority"]),omit(old.manifest.build_order[i],["source","author_api","independent_peer","source_authority_binding","driver_authority"])));const api=doc(r.author_api),peer=doc(r.independent_peer);check("target"+i+" current API locators",eq(get(api,r.source_authority_binding.api_source_path),r.source)&&eq(get(api,r.driver_authority.api_driver_path),br.driver.source));check("target"+i+" closed peer locators",eq(get(peer,r.source_authority_binding.peer_source_path),r.source)&&eq(get(peer,r.driver_authority.peer_driver_path),br.driver.source)&&peer.status===r.source_authority_binding.peer_status);check("target"+i+" exact complete source and driver",raw(r.source)===br.full_source&&raw(br.driver.source)===br.full_driver);}}
for(const r of T.rows.filter(r=>[4,5,6].includes(r.source_index))){const a=doc(r.api),d=get(a,r.source_declaration_path),t=get(a,r.type_contract_path),source=raw(r.source),driver=raw(r.driver),tag=r.qualified_name;check(tag+" full current declaration locator",d?.[r.source_declaration_name_key]===r.source_declaration_name&&d?.[r.source_declaration_text_key]===r.complete_source_declaration);check(tag+" full public type/example",t?.[r.type_header_key]===r.complete_source_header&&(r.type_header_key==="complete_source_header"?t?.complete_source_type:t?.full_type)===r.complete_source_type&&(r.type_header_key==="complete_source_header"?t?.complete_imported_example:t?.full_imported_example)===r.complete_imported_example);check(tag+" exact source and driver extents",source.slice(r.source_header_start_utf16,r.source_header_end_utf16)===r.complete_source_header&&driver.slice(r.driver_example_start_utf16,r.driver_example_end_utf16)===r.complete_imported_example);check(tag+" source/API identities",eq(d.source,r.source)&&eq(t.source,r.source)&&eq(r.type_api,r.api));}
return checks;
}

function checkGuard35FinalFreeze(input,readText,textPin){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>checks.push({name,pass:!!pass}),raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p));
const I=doc(input.interface),N=doc(input.narrow_inverse),A=I.artifacts,F=doc(input.freeze),base=raw(N.code.find(x=>x.name==="controller").before),current=raw(A.controller);
for(const name of ["main","finalizer"])check(name+" entire unchanged section",eq(A[name],N.unchanged[name])&&current.includes(raw(A[name]))&&base.includes(raw(A[name])));
for(const [k,p]of Object.entries(N.unchanged).filter(([k,p])=>p&&typeof p==="object"&&p.git_blob))check(k+" unchanged exact bytes",eq(textPin(raw(p)),p));
check("ordered prior955 plus entered5 predicate literal",raw(A.validate).includes('consumed["excluded_source_ids"]==previous["excluded_source_ids"]+\n            [r["source"]["git_blob"] for r in entered]'));
check("validator only current total232310",!raw(A.validate).includes("232165")&&(raw(A.validate).match(/232310/g)||[]).length===5);
check("freeze original disabled identities",F.files.every(x=>eq(x.before,A[x.name])));
check("exact five permitted fields",eq(F.permitted_fields,I.root_freeze.permitted_fields));
check("freeze current interface manifest selection and rebind",eq(F.interface,input.interface)&&eq(F.manifest,A.manifest)&&eq(F.selection,A.selection)&&eq(F.source_rebind,input.narrow_inverse));
check("freeze current Root owner scope",eq(F.current_owner,input.root_owner)&&eq(F.current_targets,input.root_targets)&&eq(F.current_graph,input.root_graph)&&eq(F.current960,input.current960));
check("freeze remains unactivated",F.activation===false&&F.native_execution===0);
check("three files five edits only",eq(F.files.map(x=>[x.name,x.edits.length]),[["authority",2],["controller",2],["workflow",1]]));
for(const x of F.files){check("freeze "+x.name+" exact whole before",eq(textPin(x.whole_before),x.before)&&x.whole_before===raw(x.before));check("freeze "+x.name+" exact whole after",eq(textPin(x.whole_after),x.after)&&x.whole_after===raw(x.after));let v=x.whole_before;for(const [a,b]of x.edits){if(v.split(a).length!==2)throw Error("Freeze forward multiplicity");v=v.replace(a,b);}check("freeze "+x.name+" complete forward",v===x.whole_after);for(const [a,b]of [...x.edits].reverse()){if(v.split(b).length!==2)throw Error("Freeze reverse multiplicity");v=v.replace(b,a);}check("freeze "+x.name+" complete reverse",v===x.whole_before);}
const files=Object.fromEntries(F.files.map(x=>[x.name,x])),C=files.controller.whole_after,W=files.workflow.whole_after,U=JSON.parse(files.authority.whole_after);
check("current status authorized only by Root freeze",U.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"&&U.execution_authorized===true&&C.includes('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'));
check("final authority controller pins exact",C.includes("AUTHORITY_PIN="+JSON.stringify(files.authority.after))&&W.includes("CONTROLLER_PIN="+JSON.stringify(files.controller.after)));
check("frozen manifest selection exact",C.includes("MANIFEST_PIN="+JSON.stringify(A.manifest))&&eq(U.manifest,A.manifest)&&eq(U.selection,A.selection));
check("active temp35 reader/writer exact",C.includes('"original-guard35-ACTIVATE.json"')&&W.includes("original-guard35-ACTIVATE.json")&&!C.includes('"original-guard34-ACTIVATE.json"')&&!W.includes("original-guard34-ACTIVATE.json"));
check("uppercase staged controller path exact",I.primary_paths.controller==="research/checkpoints/494839-original-guard35/CONTROLLER.py"&&C.includes('CHECKPOINT_ROOT="research/checkpoints/494839-original-guard35"')&&C.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));
check("unchanged CP623 publisher and exact inverse",eq(I.activation_publisher.source,input.publisher)&&eq(I.activation_publisher.whole_inverse,input.publisher_inverse)&&I.activation_publisher.stage_required==="CP623");
return checks;
}

function checkGuard35FinalDelivery(input,readText,readback){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>checks.push({name,pass:!!pass}),doc=p=>JSON.parse(readText(p.git_blob)),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const I=doc(input.interface),API=doc(input.author_API),IX=doc(input.author_INDEX),M=doc(input.author_MAP),P=doc(input.author_APPEND),F=doc(input.freeze),C=doc(input.author_CHECKS),A=I.artifacts;
check("complete final API interface",eq(API.interface,input.interface));
check("complete final API artifacts",eq(API.artifacts,A));
check("API current counts exact",eq(API.counts,I.counts)&&eq(IX.counts,I.counts));
check("API source order exact",eq(API.fixed_source_order,I.source_order));
check("API current owner targets",eq(API.root_independent_target_binding,input.root_targets)&&eq(API.root_current77_qualification,input.root_owner));
check("API source rebind exact",eq(API.preentry_cast_source_rebind.inverse,input.narrow_inverse));
check("API prescribed five fields exact",eq(API.root_freeze.permitted_fields,F.permitted_fields));
check("INDEX exact current API interface",eq(IX.API,input.author_API)&&eq(IX.interface,input.interface));
for(const k of ["controller","authority","workflow","manifest","selection"])check("INDEX "+k+" exact",eq(IX[k],A[k]));
check("INDEX source peer exact",eq(IX.current_source_peer,input.cast_peer));
check("INDEX final Root freeze exact",IX.current_Root_freeze===input.freeze.git_blob);
check("INDEX current Root targets graph qualification",eq(IX.root_current_targets,input.root_targets)&&eq(IX.root_current_graph,input.root_graph)&&eq(IX.root_current_qualification,input.root_owner));
check("INDEX closed nineteen source peers",IX.closed_source_peers===19);
check("author static result preserved without rerun",C.comparisons===2293&&C.findings.length===0&&eq(IX.static.checks,input.author_CHECKS));
check("author map current Root freeze",M.current_Root_freeze===input.freeze.git_blob);
check("map exact distinct paths",M.files.length===53&&new Set(M.files.map(x=>x.path)).size===53);
check("map no activation entry",!M.files.some(x=>x.path.endsWith("/ACTIVATE.json")));
check("append exact base map",eq(P.map,input.author_MAP)&&P.files.length===3);
check("all56 author placements independently whole-read/hash exact",readback.paths===56&&readback.findings.length===0&&readback.rows.every(x=>x.exact&&x.whole_saved_text_read));
for(const k of ["controller","authority","workflow","manifest","selection"]){const path=I.primary_paths[k],r=M.files.find(x=>x.path===path);check("author canonical "+k+" disabled base",!!r&&eq(pin(r),A[k]));}
check("frozen-only canonical override explicitly documented",M.canonical_override_policy.includes("five-field freeze")&&M.canonical_override_policy.includes("disabled aliases remain unchanged"));
check("five-field Root overlay replaces only three primaries",eq(F.files.map(x=>x.name),["authority","controller","workflow"]));
check("source data identity remains after freeze",eq(F.manifest,A.manifest)&&eq(F.selection,A.selection));
check("final source total and driver totals",API.counts.source_bytes===232310&&API.counts.driver_bytes===99038);
check("real prior defect remains linked",API.preentry_correction.finding.git_blob==="d578cd60d5e328d5551d6e12bbce791e1a3ea0a1"&&IX.preentry_correction.prior_state==="HELD_NEVER_ENTERED");
check("superseded pre-cast freeze remains held",IX.preentry_cast_source_rebind.held_prior_Root_freeze==="2545bf7c7282ea44ffe604bd1a6f83842d512cae");
return checks;
}

function checkGuard35Final(input, readText, textPin, applyDelta, readback) {
 const checks=[...checkGuard35FinalInverse(input,readText,textPin,applyDelta),...checkGuard35FinalData(input,readText),...checkGuard35FinalFreeze(input,readText,textPin),...checkGuard35FinalDelivery(input,readText,readback)];
 return {comparisons:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass),checks};
}
