function reviewFifth(d,H){
const checks=[],details={files:[],subjects:[],apis:[],inverses:[],original_records:[],source_imports:[]};
const stable=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
const eq=(a,b)=>stable(a)===stable(b),pins=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
const ck=(name,pass)=>checks.push({name,pass:!!pass});
const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim());
function declaration(r,source,label){
ck(label+"/source_contains_full",source.split(r.full).length===2);
ck(label+"/full_pin",pins(H.pin(r.full),r.full_pin));ck(label+"/type_pin",pins(H.pin(r.type),r.type_pin));
ck(label+"/body_pin",r.body===null?r.body_pin===null:pins(H.pin(r.body),r.body_pin));
let t,b;
if(r.kind==="structure"){t=r.full;b=null;}
else if(r.name==="norm"&&r.kind==="def"){const i=r.full.indexOf("\n  |");t=r.full.slice(0,i);b=r.full.slice(i+1);}
else{const byIndex=r.full.indexOf(" := by");const i=r.kind==="theorem"&&byIndex>=0?byIndex:r.full.indexOf(" :=");ck(label+"/assignment_found",i>=0);t=r.full.slice(0,i).trimEnd();b=r.full.slice(i+4).trimStart();}
ck(label+"/whole_type",t===r.type);ck(label+"/whole_body",b===r.body);ck(label+"/declared_name",r.full.startsWith(r.kind+" "+r.name));
return {...r,matched_source:H.pin(source)};
}
for(const row of d.index.files){const x=d.texts[row.git_blob];ck("file/"+row.path,x!==undefined&&pins(H.pin(x),row));details.files.push(row);}
ck("manifest_exact_siblings",eq(d.manifest.files,d.index.files.filter(x=>x.path!=="MANIFEST.json")));
ck("handoff_manifest",pins(d.handoff.manifest,H.pin(d.manifestText)));ck("handoff_index",pins(d.handoff.index,H.pin(d.indexText)));
let ndecl=0,nprints=0;
for(const row of d.source_index.files){
const s=d.texts[row.source.git_blob],n="subject/"+row.module;
ck(n+"/source_pin",pins(H.pin(s),row.source));ck(n+"/imports",eq(imports(s),row.imports));
ck(n+"/declaration_names",eq([...s.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]),row.declarations.map(x=>x.name)));
const ns=s.match(/^namespace (\S+)$/m)[1];ck(n+"/prints",eq([...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1].includes(".")?x[1]:ns+"."+x[1]),row.axiom_commands));
ck(n+"/status",row.prior_status==="NOT_INVOKED");ck(n+"/no_new_axiom_or_hole",!/(?:^|\s)(?:sorry|admit|unsafe|native_decide)(?:\s|$)/.test(s)&&!/^axiom /m.test(s));
for(const rec of row.declarations){ndecl++;details.subjects.push({module:row.module,...declaration(rec,s,n+"/"+rec.name)});}
nprints+=row.axiom_commands.length;
}
for(const r of d.api.records){const s=d.texts[r.source.git_blob],n="api/"+r.module+"/"+r.name;ck(n+"/source_pin",pins(H.pin(s),r.source));details.apis.push(declaration(r,s,n));}
ck("exact_three_subjects",d.source_index.files.length===3);ck("exact_seven_declarations",ndecl===7);ck("exact_seven_prints",nprints===7);ck("exact32_APIs",d.api.records.length===32);
for(const which of ["finite","actual"]){
const ops=d.lineage.template_transformations[which],a=d.texts[d.lineage["template_"+which].git_blob],b=d.texts[d.lineage["new_"+which].git_blob];let f=a,r=b;
for(const [i,o] of ops.entries()){ck(which+"/forward_count/"+i,f.split(o.before).length-1===o.count);f=f.split(o.before).join(o.after);}
for(const [i,o] of [...ops].reverse().entries()){ck(which+"/inverse_count/"+i,r.split(o.after).length-1===o.count);r=r.split(o.after).join(o.before);}
ck(which+"/whole_forward",f===b);ck(which+"/whole_inverse",r===a);details.inverses.push({which,operations:ops,before:H.pin(a),after:H.pin(b),forward:f===b,inverse:r===a});
}
const byOriginal=new Map([...d.basis.foundation_bundle.selected,...d.basis.original_objects].map(x=>[x.module,x]));
const graph=new Map([...d.graph.original_records,...d.graph.source_records].map(x=>[x.module,x]));
ck("graph97",graph.size===97&&d.graph.topological_order.length===97);ck("original83",d.graph.original_records.length===83);ck("source_records14",d.graph.source_records.length===14);ck("graph_no_missing",d.graph.missing.length===0);
for(const r of d.graph.original_records){
ck("original_record/"+r.module,eq(r.record,byOriginal.get(r.module)));ck("original_imports/"+r.module,eq(r.imports,d.basis.imports[r.module]));
details.original_records.push({module:r.module,record:r.record,imports:r.imports,exact_basis:true});
}
const seen=new Set();
for(const n of d.graph.topological_order){const r=graph.get(n);ck("topology/"+n,!!r&&!seen.has(n)&&r.imports.every(x=>d.graph.toolchain_imports.includes(x)||seen.has(x)));seen.add(n);}
const reachable=new Set(),visit=n=>{if(reachable.has(n))return;const r=graph.get(n);if(!r)return;reachable.add(n);for(const x of r.imports)visit(x);};
for(const root of d.graph.roots)visit(root);ck("reachable_exact97",reachable.size===97);
for(const r of d.graph.source_records){const s=d.texts[r.source.git_blob];ck("source_record_pin/"+r.module,s!==undefined&&pins(H.pin(s),r.source));ck("source_record_imports/"+r.module,eq(imports(s),r.imports));details.source_imports.push({module:r.module,source:r.source,imports:r.imports,status:r.status});}
const recs=new Map(d.api.records.map(x=>[x.name,x]));
const wanted={b0138:"⟨0,0,1,0,0,0,1,0,0,5,8⟩",b0147:"⟨0,0,1,0,0,0,1,0,1,5,8⟩",b0287:"⟨0,0,1,1,0,0,1,0,0,6,8⟩",b0300:"⟨0,0,1,1,0,0,1,0,1,6,8⟩"};
for(const [name,body] of Object.entries(wanted))ck("reused_case/"+name,recs.get(name).body.replace(/\s/g,"")===body);
const seed=d.texts[d.source_index.files[2].source.git_blob],pre=d.texts[d.source_index.files[1].source.git_blob];
for(const [name,needle] of d.obligations)ck("scope/"+name,seed.includes(needle));
for(const r of details.subjects)ck("no_later_premise/"+r.name,!/\bh27\b|\bh36\b|\bpAt\b|\blateSeeds\b/.test(r.type));
ck("no_repeated_cell_decide",!d.source_index.files[2].declarations[0].body.includes("decide")&&["Part04.case0138_closed","Part04.case0147_closed","Part08.case0287_closed","Part09.case0300_closed"].every(x=>seed.includes(x)));
ck("preimage_same_bounds",pre.includes("a d c (by omega) (by omega) (by omega)")&&pre.includes("(carry10.symm.trans hK) (first.trans hx) (second.trans hy)"));
ck("conditional_retains_zero_premise",d.source_index.files[2].declarations[3].type.includes("(h23 : highCarry (b+23) (rows.getD (b+23) []) 12=0)"));
ck("countermodel_qualified",d.countermodel.status==="EXPLICIT_LOCAL_ARITHMETIC_WITNESS_NOT_A_CAP"&&d.countermodel.evaluation.enumerations===0&&d.countermodel.evaluation.Lean_invocations===0);
ck("five_row_dependency_independent_peer",d.actual_peer.subject.git_blob==="46e30e1454945b9efde5fb4a0336cd9649c03ed2"&&d.actual_peer.reviewer==="494839/root");
const bad=checks.filter(x=>!x.pass);
return {schema:"p196-fifth-seed-independent-source-math-api-comparison-v1",status:bad.length?"FAIL":"PASS",counts:{checks:checks.length,passed:checks.length-bad.length,failed:bad.length,subjects:3,declarations:ndecl,prints:nprints,called_APIs:d.api.records.length,files:d.index.files.length,nodes:graph.size,original_records:d.graph.original_records.length},checks,details,qualification:"Only full source/text/API/metadata comparisons. No predicate, transition, model, selector, cell enumeration, Lean, fixture, object or archive was evaluated. Graph statuses are preserved historical source-snapshot labels, not a fresh native-status assertion."};
}
