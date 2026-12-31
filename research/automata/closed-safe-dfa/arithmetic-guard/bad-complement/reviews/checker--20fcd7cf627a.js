function checkCurrentBad(input,H){
const rows=[],ck=(id,p,d)=>rows.push({id,pass:!!p,...(p?{}:{details:d})}),eq=(id,a,b)=>ck(id,H.equal(a,b),{actual:a,expected:b}),norm=s=>s.replace(/\s+/g," ").trim();
const {api,source,driver,closure,inverse,oldSource,oldDeclarations,providers}=input;
eq("source.identity",H.textPin(source),api.source);eq("source.embedded",source,api.source_text);eq("driver.identity",H.textPin(driver),api.driver.source);eq("driver.embedded",driver,api.driver.source_text);
eq("own.count",api.own_declarations.length,25);eq("public.count",api.public_declarations.length,4);
eq("imports",[...source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),api.imports);
eq("options",[...source.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),api.options);
ck("source.no_admission_or_eval",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b|^#eval\b/m.test(source.replace(/\/-[\s\S]*?-\//g,"")));
const audits=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1].includes(".")?m[1]:api.module+"."+m[1]);
eq("source.audits",audits(source),api.ordered_audits);eq("driver.audits",audits(driver),api.ordered_audits);eq("audits.count",audits(source).length,3);
const examples=[...driver.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*@([\w.]+)/gm)];
eq("driver.types",examples.length,4);eq("driver.targets",examples.map(m=>m[2]),api.public_declarations.map(d=>d.name));
for(let i=0;i<examples.length;i++){const expected=api.public_declarations[i].full_type.replace(/\bWord\b/g,"Agent107.FoldedTransducer.Word");eq("driver.type."+i,norm(examples[i][1]),norm(expected));}
ck("driver.noncomputable",driver.includes("noncomputable section"));ck("driver.child_namespace",driver.includes("namespace "+api.module));
for(let i=0;i<api.own_declarations.length;i++){const d=api.own_declarations[i];eq("own."+i+".interval",source.slice(d.source_start_utf16,d.source_end_utf16),d.complete_declaration);ck("own."+i+".header",d.complete_declaration.startsWith(d.header));eq("own."+i+".source",d.source,api.source);}
let changed=0;for(const d of oldDeclarations){const n=api.own_declarations.find(x=>x.local_name===d.local_name);ck("old."+d.local_name+".retained",!!n);eq("old."+d.local_name+".header",n?.header,d.header);if(n?.complete_declaration!==d.complete_declaration){changed++;eq("old."+d.local_name+".only_bound_transport",d.local_name,"bounded_getD_iff");eq("old."+d.local_name+".exact_correction",n.complete_declaration,d.complete_declaration.replace(api.checkpoint_helper_correction.before,api.checkpoint_helper_correction.after));}}
eq("old.changed_bodies",changed,1);
eq("inverse.before",inverse.before.source_text,oldSource);eq("inverse.after",inverse.after.source_text,source);eq("inverse.old_pin",H.textPin(oldSource),inverse.before.source);
let f=oldSource;for(const [i,o]of inverse.operations.entries()){eq("inverse.forward."+i+".unique",f.split(o.before).length,2);f=f.replace(o.before,o.after);}eq("inverse.forward.result",f,source);
let b=source;for(const [i,o]of inverse.operations.slice().reverse().entries()){eq("inverse.backward."+i+".unique",b.split(o.after).length,2);b=b.replace(o.after,o.before);}eq("inverse.backward.result",b,oldSource);
const modules=new Map(closure.modules.map(u=>[u.module,u]));eq("closure.count",modules.size,9);
const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),edges=[];
for(const u of closure.modules){eq("module."+u.module+".pin",H.textPin(u.source_text),u.source);eq("module."+u.module+".imports",imports(u.source_text),u.imports);for(const p of u.imports)if(p.startsWith("P196.")){ck("edge."+u.module+"."+p+".present",modules.has(p));edges.push({consumer:u.module,provider:p});ck("edge."+u.module+"."+p+".order",closure.topological_order.indexOf(p)<closure.topological_order.indexOf(u.module));}}
eq("closure.edges",edges,closure.project_edges);eq("closure.provider_count",closure.current_providers.length,8);
for(const p of closure.current_providers){const authority=providers.find(a=>a.module===p.module);eq("provider."+p.module+".authority",p,authority);eq("provider."+p.module+".source",p.source,modules.get(p.module).source);ck("provider."+p.module+".actual",p.status==="PASS_COPIED_NO_REENTRY");}
eq("contracts.count",api.direct_contracts.length,18);
for(const [i,d]of api.direct_contracts.entries()){const u=modules.get(d.module);eq("contract."+i+".source",d.source,u?.source);eq("contract."+i+".interval",u.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.complete_declaration);ck("contract."+i+".header",d.complete_declaration.startsWith(d.header));eq("contract."+i+".imports",d.imports,u.imports);}
eq("source_execution",api.source_execution,0);eq("provider_execution",api.provider_execution,0);eq("finite_search",api.numerical_search,0);eq("independent_peer",api.independent_peer,"PENDING_NOT_ASSERTED");
return {schema:"P196_CURRENT_BAD_COMPLEMENT_AUTHOR_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),checks:rows,source_execution:0,provider_execution:0,numerical_evaluation:0};
}