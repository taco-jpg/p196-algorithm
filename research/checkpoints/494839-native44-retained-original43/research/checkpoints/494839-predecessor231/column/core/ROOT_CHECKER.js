function reviewColumnCore(H, oldC, newC, ci, oldR, newR, ri, api, contract) {
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("old controller pin",same(H.pin(oldC),ci.baseline));ck("new controller pin",same(H.pin(newC),ci.current));
 let forward=oldC;for(const op of ci.operations){ck("single old region:"+op.label,forward.split(op.before).length===2);forward=forward.replace(op.before,op.after);}ck("complete controller forward",forward===newC);
 let inverse=newC;for(const op of [...ci.operations].reverse()){ck("single new region:"+op.label,inverse.split(op.after).length===2);inverse=inverse.replace(op.after,op.before);}ck("complete controller inverse",inverse===oldC);
 const blocks=[...newC.matchAll(/^(def|class) ([A-Za-z_][A-Za-z_0-9]*)/gm)].map(x=>x[2]);
 ck("33 complete API blocks",blocks.length===33&&same(blocks,api.records.map(x=>x.name)));
 for(const r of api.records){for(const side of ["before","after"]){const rec=r[side],text=side==="before"?oldC:newC;ck("API:"+side+":"+r.name,same(H.pin(rec.full),rec.pin)&&text.includes(rec.full));}ck("unchanged flag:"+r.name,r.unchanged===(r.before.full===r.after.full));}
 ck("28 unchanged blocks",api.records.filter(r=>r.unchanged).length===28);
 ck("old restoration pin",same(H.pin(oldR),ri.baseline));ck("new restoration pin",same(H.pin(newR),ri.current));
 const old=JSON.parse(oldR),now=JSON.parse(newR),back=structuredCopy(now);
 function structuredCopy(x){return JSON.parse(JSON.stringify(x));}
 for(const op of [...ri.operations].reverse()){ck("current metadata field:"+op.field,op.after_present===Object.hasOwn(back,op.field)&&(!op.after_present||same(back[op.field],op.after)));if(op.before_present)back[op.field]=op.before;else delete back[op.field];}
 const ordered={};for(const key of ri.baseline_key_order)ordered[key]=back[key];
 ck("whole metadata inverse",JSON.stringify(ordered,null,2)+"\n"===oldR);
 ck("same original history",same(now.prior_official,old.prior_official));
 ck("same authentication basis",same(now.official_success_authentication_basis,old.official_success_authentication_basis));
 ck("same limits",same(now.limits,old.limits)&&same(now.limits,contract.limits));
 ck("same full archive except selected",same({...now.foundation_bundle,selected:old.foundation_bundle.selected},old.foundation_bundle));
 for(const row of now.foundation_bundle.selected)ck("accepted original exact:"+row.module,same(row,old.foundation_bundle.selected.find(x=>x.module===row.module)));
 ck("exact Spec Tail selection",same(now.foundation_bundle.selected.map(x=>x.module),["P196.W20ScalarT240.Spec","P196.W20ScalarT240.Tail"]));
 ck("one subject",now.subjects.length===1&&same(now.subjects,contract.subjects));
 ck("no other originals",now.original_objects.length===0&&now.selected_official_modules.length===0);
 ck("scope contract",same(now.scope,contract.scope)&&now.scope.subjects===1&&now.scope.original_dependencies===2&&now.scope.total_modules===3&&now.scope.new_source_axiom_commands===14);
 ck("three-node imports",same(now.imports,contract.imports)&&Object.keys(now.imports).length===3);
 ck("source exact",same(now.subjects[0].source,contract.source)&&now.subjects[0].source.git_blob==="cfdebe634cd209b4b2d14224c280c69b395cac4c");
 ck("fourteen audits",now.subjects[0].axiom_commands.length===14&&new Set(now.subjects[0].axiom_commands).size===14);
 ck("35 fixtures",contract.required_synthetic_cases===35&&now.required_synthetic_cases===35);
 ck("inert metadata",contract.ready===false&&now.ready===false);
 ck("no adoption",now.scope.ledger_adoption===false&&now.scope.canonical_acceptance===false&&now.scope.old_source_compiles===0&&now.scope.old_proof_replays===0);
 ck("exact original order",same(now.original_order,contract.original_order)&&same(now.dependency_order,contract.dependency_order));
 ck("routes",same(now.runtime_routes,{branch:contract.branch,workflow:contract.workflow,owned_prefix:contract.owned_prefix,protocol_prefix:contract.protocol_prefix}));
 const main=api.records.find(x=>x.name==="main").after.full;
 ck("restore before compile",main.indexOf("restore_foundation(")<main.indexOf('process = run_process([str(lean)'));
 ck("unchanged raw gate helpers",["read_foundation_tar","copy_original","run_process","audit_axioms","validate_activation"].every(n=>api.records.find(x=>x.name===n)?.unchanged));
 return {schema:"p196-column-core-root-comparison-v1",checks,failures:checks.filter(x=>!x.pass),controller_regions:ci.operations.length,metadata_fields:ri.operations.length,scope:now.scope,execution:"NO_CONTROLLER_FIXTURE_NATIVE_OR_ORIGINAL_ENDPOINT_INVOKED"};
}
