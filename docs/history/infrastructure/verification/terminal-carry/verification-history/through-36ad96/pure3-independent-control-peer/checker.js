function reviewPure3(inputs, hashes) {
 const parts = [
function(I,H){
const C=[],eq=(id,a,b)=>C.push({id,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(id,p)=>C.push({id,pass:!!p}),pin=(id,s,p)=>{const q=H.textPin(s);eq(id,[q.git_blob,q.bytes,q.sha256],[p.git_blob,p.bytes,p.sha256]);};
const A=I.api,M=I.manifest,U=I.authority,F=I.freeze,R=new Map(I.registry.map(x=>[x.module,x]));
for(const k of ["controller","workflow","manifest","selection","authority"])eq("api."+k,A["whole_"+k],I[k]);
eq("api.types",A.complete_imported_type_contracts,I.types);eq("api.template",A.whole_activation_template,I.template);
for(const k of ["manifest","selection","authority","controller","workflow"])pin("interface."+k,I[k+"Raw"]||I[k],I.interface[k]);
eq("limits",M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});eq("authority.limits",M.limits,U.limits);eq("selection.limits",M.limits,I.selection.limits);
for(const k of ["selection","canonical_registry","canonical_consumption","parallel_native67_selection","current_root_adoption"])eq("authority."+k,M[k],U[k]);
eq("source_selection",M.subjects,I.selection.subjects);
eq("counts",[M.subjects.length,M.subjects.reduce((a,x)=>a+x.source.bytes,0),M.subjects.reduce((a,x)=>a+x.audits.length,0),M.providers.length],[3,185751,40,6]);
eq("canonical",[I.registry.length,I.ledger.count,new Set(I.ledger.consumed_source_ids).size,I.parallel.subjects.length],[1103,800,800,53]);
for(const [k,p]of [["registry","canonical_registry"],["ledger","canonical_consumption"],["parallel","parallel_native67_selection"]])pin("canonical."+k,I[k+"Raw"],M[p]);
const seen=new Set(),old=new Set(I.ledger.consumed_source_ids),pa=new Set(I.parallel.subjects.map(x=>x.source.git_blob));
for(const p of M.providers){
eq("provider."+p.module,p,R.get(p.module));ok("order."+p.module,p.imports.every(x=>["Std","Lean"].includes(x)||seen.has(x)));seen.add(p.module);
const s=A.complete_provider_sources.find(x=>x.module===p.module);pin("provider.source."+p.module,s.full_source,p.source);
eq("provider.imports."+p.module,[...s.full_source.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].split(/\s+/)),p.imports);
eq("provider.destination."+p.module,p.destination,p.module.replace(/\./g,"/")+".olean");
}
eq("provider.authority",M.providers.map(x=>x.module),U.provider_modules);eq("provider.bytes",M.providers.reduce((a,x)=>a+x.object.bytes,0),2880536);
for(const [i,s]of M.subjects.entries()){const raw=A.complete_subject_sources[i].full_source;
pin("subject.pin."+i,raw,s.source);eq("subject.index."+i,s.index,i);eq("subject.plan."+i,s.source,I.minimalPlan.subjects[i].source);
ok("subject.fresh."+i,!old.has(s.source.git_blob)&&!pa.has(s.source.git_blob)&&!I.registry.some(x=>x.source.git_blob===s.source.git_blob));
eq("subject.imports."+i,[...raw.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].split(/\s+/)),s.imports);ok("subject.closure."+i,s.imports.every(x=>seen.has(x)||["Std","Lean"].includes(x)));
eq("subject.path."+i,s.relative_source,s.module.replace(/\./g,"/")+".lean");
eq("subject.options."+i,raw.split("\n").filter(x=>x.startsWith("set_option ")),s.options);
eq("subject.audits."+i,raw.split("\n").filter(x=>x.startsWith("#print axioms ")),s.literal_ordered_audits);
eq("subject.audit_names."+i,s.audits,s.literal_ordered_audits.map(x=>s.namespace+"."+x.slice(14)));
}
const ar=M.legacy_checkout_archive;
eq("legacy.count",I.mapping.members.length,62);eq("legacy.unique",new Set(I.mapping.members.map(x=>x.module)).size,62);
eq("legacy.bytes",I.mapping.members.reduce((n,x)=>n+x.object.bytes,0),25589064);eq("legacy.required",[ar.required_member_count,ar.required_member_bytes],[62,25589064]);
eq("legacy.parts",ar.parts.map(x=>x.index),Array.from({length:26},(_,i)=>i));eq("legacy.part_bytes",ar.parts.reduce((n,x)=>n+x.bytes,0),ar.zip.bytes);
pin("legacy.mapping",I.mappingRaw,ar.equality_map);pin("legacy.cache",I.cacheRaw,ar.cache_manifest);
for(const x of I.mapping.members){const r=R.get(x.module);for(const[a,b]of [["source","source"],["object","object"],["current_provider","provider"],["current_destination","destination"]])eq("legacy."+x.module+"."+a,x[a],r[b]);
eq("legacy.member."+x.module,x.checkout_archive_member,r.provider.member);const c=I.cache.files[x.checkout_archive_member];eq("legacy.cache."+x.module,c,x.checkout_member);eq("legacy.identity."+x.module,[c.archive_type,c.bytes,c.sha256],["regular",r.object.bytes,r.object.sha256]);}
eq("legacy.selected5",M.providers.filter(x=>x.provider.kind==="original_partial_archive_member").length,5);
return C;
},
function(I,H){
const C=[],eq=(id,a,b)=>C.push({id,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(id,p)=>C.push({id,pass:!!p}),pin=(id,s,p)=>{const q=H.textPin(s);eq(id,[q.git_blob,q.bytes,q.sha256],[p.git_blob,p.bytes,p.sha256]);};
const F=I.freeze;
eq("donor.count",I.inverse.inherited_bodies.length,18);
for(const r of I.inverse.inherited_bodies){eq("donor.body."+r.name,I.donor.slice(r.donor_start_utf16,r.donor_start_utf16+r.whole_original_body.length),r.whole_original_body);eq("retained.body."+r.name,I.controller.slice(r.current_start_utf16,r.current_start_utf16+r.whole_original_body.length),r.whole_original_body);pin("retained.identity."+r.name,r.whole_original_body,r.body_identity);}
for(const r of I.inverse.additions){ok("addition.before."+r.path,r.before===null);pin("addition.after."+r.path,r.whole_current_bytes,r.after);}
const names=[...I.controller.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);eq("function.names_unique",names.length,new Set(names).size);
for(const [k,oldraw,newraw]of [["controller",I.controller,I.frozenController],["workflow",I.workflow,I.frozenWorkflow]]){
let f=oldraw;for(const [i,c]of F[k].changes.entries()){eq("freeze.unique."+k+i,f.split(c.old).length-1,1);f=f.replace(c.old,c.new);}eq("freeze.forward."+k,f,newraw);
let r=newraw;for(const [i,c]of [...F[k].changes].reverse().entries()){eq("freeze.reverse_unique."+k+i,r.split(c.new).length-1,1);r=r.replace(c.new,c.old);}eq("freeze.reverse."+k,r,oldraw);pin("freeze.new."+k,newraw,F[k].new);pin("freeze.old."+k,oldraw,F[k].old);
}
const a=JSON.parse(I.authorityRaw);for(const c of F.authority.changes){eq("freeze.authority.before."+c.field,a[c.field],c.old);a[c.field]=c.new;}eq("freeze.authority.forward",a,JSON.parse(I.frozenAuthority));
const b=JSON.parse(I.frozenAuthority);for(const c of F.authority.changes)b[c.field]=c.old;eq("freeze.authority.reverse",b,JSON.parse(I.authorityRaw));pin("freeze.authority.pin",I.frozenAuthority,F.authority.new);
eq("map.count",I.map.entries.length,28);eq("map.unique",new Set(I.map.entries.map(x=>x.path)).size,28);
ok("map.no_live_activation",I.map.entries.every(x=>!x.path.endsWith("/ACTIVATE.json")));
for(const r of I.map.entries){const raw=I.available[r.sha];ok("map.available."+r.path,typeof raw==="string");if(typeof raw==="string")pin("map.pin."+r.path,raw,r.pin);}
ok("order.consume",I.controller.indexOf('save(folder/"SOURCE_CONSUMED.json"')<I.controller.indexOf("process=subprocess.Popen(command,cwd=work"));
ok("order.provider_audit",I.controller.indexOf("provider_audit=import_type_audit")<I.controller.indexOf("original=invoke(target"));
ok("guard.once",I.controller.includes('run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1'));
ok("guard.activation_only",I.controller.includes('len(files)==1 and files[0]["filename"]==ACTIVATION_PATH'));
ok("audit.tokens_removed",I.controller.includes('("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","GITHUB_TOKEN","GH_TOKEN")'));
ok("workflow.no_checkout",!I.workflow.includes("actions/checkout"));ok("workflow.read_only",I.workflow.includes("contents: read")&&I.workflow.includes("actions: read"));ok("workflow.always_artifact",I.workflow.includes("if: always()")&&I.workflow.includes("actions/upload-artifact@v4"));ok("workflow.no_dispatch",!I.workflow.includes("workflow_dispatch"));
ok("controller.no_git_writes",!/\b(?:POST|PATCH|DELETE)\b/.test(I.controller));
ok("controller.no_external_checker",I.controller.includes('"separate_official_object_checker":False'));
return C;
},
function(I,H){
const C=[],eq=(id,a,b)=>C.push({id,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(id,p)=>C.push({id,pass:!!p}),pin=(id,s,p)=>{const q=H.textPin(s);eq(id,[q.git_blob,q.bytes,q.sha256],[p.git_blob,p.bytes,p.sha256]);},norm=s=>s.replace(/\s+/g," ").trim();
const A=I.api,T=I.types,M=I.manifest,groups=[{rows:T.providers,sources:A.complete_provider_sources,driver:A.complete_audit_drivers[0]},...T.subjects.map((x,i)=>({rows:x.rows,sources:[A.complete_subject_sources[i]],driver:A.complete_audit_drivers[i+1]}))];
function wanted(r){const tail=r.full_type.replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|abbrev|theorem|lemma|structure)\s+[^\s(:{]+\s*/,"");let depth=0,p=-1;for(let j=0;j<tail.length;j++){const c=tail[j];if(c===":"&&depth===0){p=j;break;}if("({[".includes(c))depth++;if(")}]".includes(c))depth--;}if(p<0)return "";const b=tail.slice(0,p).trim();return "example : "+(b?"∀ "+b+", ":"")+tail.slice(p+1).trim()+" := @"+r.name;}
for(const [g,x]of groups.entries()){
const d=x.driver,examples=[...d.raw.matchAll(/^example\s*:[\s\S]*? := @([^\s]+)\s*$/gm)],descriptor=[M.provider_public_type_audit,...M.subject_public_type_audits][g];
pin("driver.pin."+g,d.raw,d.source);eq("driver.names."+g,[...examples.map(r=>r[1])].sort(),[...x.rows.map(r=>r.name)].sort());
eq("driver.example_count."+g,(d.raw.match(/^example/gm)||[]).length,x.rows.length+(g===0?10:0));
eq("driver.descriptor."+g,descriptor.source,d.source);eq("driver.audit_names."+g,descriptor.audits,d.ordered_axioms);
eq("driver.literal_audits."+g,[...d.raw.matchAll(/^#print axioms (.+)$/gm)].map(r=>r[1]),descriptor.audits);
eq("driver.type_count."+g,descriptor.public_type_count,x.rows.length);
for(const [j,r]of x.rows.entries()){const s=x.sources.find(q=>q.module===r.module),label=g+"."+j;
ok("type.source_header."+label,s.full_source.slice(r.source_start_utf16).startsWith(r.full_type));
const suffix=s.full_source.slice(r.source_start_utf16+r.full_type.length).trimStart();
ok("type.complete_header."+label,suffix.startsWith(":=")||suffix.startsWith("where")||suffix.startsWith("|"));
eq("type.identity_example."+label,norm(examples.find(e=>e[1]===r.name)?.[0]||""),norm(wanted(r)));
ok("type.public."+label,!r.full_type.startsWith("private "));
}
for(const s of x.sources){const headers=[...s.full_source.matchAll(/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|inductive)\s+([^\s(:{]+)/gm)].filter(r=>r[1]!=="private");
eq("type.complete_set."+s.module,headers.map(r=>r[3]),x.rows.filter(r=>r.module===s.module).map(r=>r.name.split(".").at(-1)));}
}
const outer=A.complete_provider_sources.find(x=>x.module.endsWith("OuterHead")).full_source,block=outer.slice(outer.indexOf("structure HeadData"),outer.indexOf("private theorem reverse_norm_head")),fields=[...block.matchAll(/^  ([a-z_]+) : ([\s\S]*?)(?=^  [a-z_]+ :|$)/gm)];
const names=[...block.matchAll(/^  ([a-z_]+) :/gm)].map(x=>x[1]);eq("HeadData.count",names.length,10);
for(const name of names)ok("HeadData.projection."+name,A.complete_audit_drivers[0].raw.includes(":= h."+name+"\n"));
eq("types.total",[T.providers.length,...T.subjects.map(x=>x.rows.length)],[67,40,41,54]);
return C;
}
 ];
 const checks = parts.flatMap(f => f(inputs, hashes));
 return {comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,no_controller_or_source_evaluation:true};
}
