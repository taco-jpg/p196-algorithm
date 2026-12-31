function qualify69(I,P){
const checks=[];const c=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});const eq=(id,a,b)=>c(id,P.equal(a,b),{actual:a,expected:b});
const s=I.source69.raw,o=I.stdout69.raw,r=I.receipt69.value,k=I.consumed69.value,m=I.executed_manifest.value,a=I.archive_manifest.value,b=I.batch.value;
const row=m.subjects[69],row70=m.subjects[70],namespace=s.match(/^namespace (.+)$/m)[1];
for(const n of ["source69","stdout69","receipt69","consumed69","source70"]){eq("raw.pin."+n,P.textPin(I[n].raw),I[n].identity);c("raw.readback."+n,I[n].readback);}
const member=(name)=>a.members.filter(x=>x.name===name);const identity=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const bindings={"source_69/SOURCE.lean.txt":I.source69.identity,"source_69/STDOUT.txt":I.stdout69.identity,"source_69/RECEIPT.json":I.receipt69.identity,"source_69/SOURCE_CONSUMED.json":I.consumed69.identity,"RESTORE_MANIFEST.json":I.executed_manifest.identity,"RUNTIME.json":I.runtime.identity,"BATCH_RECEIPT.json":I.batch.identity};
for(const [name,p] of Object.entries(bindings)){eq("archive.unique."+name,member(name).length,1);eq("archive.pin."+name,identity(member(name)[0]),p);}
eq("archive.stderr",identity(member("source_69/STDERR.txt")[0]),P.textPin(""));
eq("archive.original_run",a.original_run,52899638109);eq("archive.original_job",a.original_job,163771010839);
eq("archive.original_head",a.original_head,"de643e2ee28598ec1c566d301696a7cda7c55a25");
eq("archive.artifact",a.artifact_id,18302819255);
eq("archive.zip",a.archive,{git_blob:"53fa2d0edde72dfe2a560acc9276f9cff02aa09f",bytes:31382091,sha256:"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"});
eq("archive.batch",a.batch,I.batch.identity);
eq("receipt.raw_batch",r,b.results.find(x=>x.source.git_blob===I.source69.identity.git_blob));
eq("receipt.source",r.source,I.source69.identity);eq("receipt.module",r.module,row.module);
eq("receipt.original_status",r.status,"REJECTED");eq("receipt.original_audit_error",r.audit_error,"Exact ordered audits required");
eq("receipt.original_adoptable_flag",r.adoptable_object,false);eq("receipt.exit",r.exit_code,0);
eq("receipt.original_invocations",r.original_invocations,1);eq("receipt.provider_invocations",r.accepted_provider_invocations,0);
eq("receipt.stdout",{bytes:I.stdout69.identity.bytes,sha256:I.stdout69.identity.sha256},r.stdout);
eq("receipt.stderr",r.stderr,{bytes:0,sha256:P.textPin("").sha256});
eq("limits.receipt",r.limits,m.limits);eq("limits.marker",k.limits,m.limits);
eq("limits.fixed",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
c("receipt.elapsed",Number.isFinite(r.elapsed_seconds)&&r.elapsed_seconds>0&&r.elapsed_seconds<1200);
eq("consumed.status",k.status,"CONSUMED_BEFORE_PROCESS_ENTRY");eq("consumed.reentry",k.reentry_allowed,false);
eq("consumed.preserve_unknown",k.unknown_outcome_requires_preservation,true);eq("consumed.whole_target",k.target,row);
eq("consumed.exact_command",k.command,["/home/runner/work/_temp/native311-runtime-52899638109/lean-4.19.0-linux/bin/lean","-j","1","-o","/home/runner/work/_temp/p196-native311-originals/source_69/Terminal5TenThreeNineFutureAlgebra.olean","P196/W20ScalarT240/Terminal5TenThreeNineFutureAlgebra.lean"]);
eq("runtime.executable",I.runtime.value.executable,m.runtime.executable);eq("runtime.archive",I.runtime.value.archive,m.runtime.archive);eq("runtime.hydration",I.runtime.value.hydration_receipt,m.runtime.hydration_pin);eq("runtime.version",I.runtime.value.version_from_original,m.runtime.version);eq("runtime.version_probes",I.runtime.value.version_probe_invocations,0);
const commands=s.split("\n").filter(x=>x.startsWith("#print axioms "));
const expected=commands.map(x=>namespace+"."+x.slice("#print axioms ".length));
eq("audit.source_commands",commands,row.literal_ordered_audits);eq("audit.count",commands.length,13);
eq("audit.namespace",namespace,"W20ScalarT240.Terminal5TenThreeNineFuture");
eq("audit.original_short_array",row.audits,commands.map(x=>x.slice("#print axioms ".length)));
eq("audit.preexisting_expected_labels",row.audit_records.map(x=>x.expected_printed_name),expected);
eq("audit.preexisting_qualified_names",row.audit_records.map(x=>x.qualified_name),expected);
const parsed=[];
const lines=o.trimEnd().split("\n");
for(const [i,line]of lines.entries()){
 const no=line.match(/^'([^']+)' does not depend on any axioms$/),yes=line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]$/);
 c("stdout.strict_line."+i,!!no||!!yes,line);
 if(no)parsed.push({declaration:no[1],axioms:[]});
 if(yes)parsed.push({declaration:yes[1],axioms:yes[2].split(",").map(x=>x.trim()).filter(Boolean)});
}
eq("stdout.count",parsed.length,13);eq("stdout.exact_order",parsed.map(x=>x.declaration),expected);
for(const [i,x] of parsed.entries()){c("stdout.standard_axioms."+i,x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y)));eq("audit.public."+i,row.audit_records[i].visibility,"public");eq("audit.command."+i,row.audit_records[i].command,commands[i]);}
c("stdout.no_sorry",!o.includes("sorryAx"));c("stdout.no_errors",!o.includes("error:"));c("stdout.no_extra",lines.length===parsed.length);
eq("object.archive_unique",member("source_69/Terminal5TenThreeNineFutureAlgebra.olean").length,1);
eq("object.same_candidate",identity(member("source_69/Terminal5TenThreeNineFutureAlgebra.olean")[0]),r.candidate_object);
eq("object.exact",r.candidate_object,{git_blob:"686ff22d31a565358a19264bee0522759f744305",bytes:1420872,sha256:"d797c4187050270393d2eefdfaaecd1fbc759a2c508e3f46cc2e7dc1330ef4cf"});
c("object.not_replaced",r.candidate_object.git_blob===member("source_69/Terminal5TenThreeNineFutureAlgebra.olean")[0].git_blob);
eq("imports.source",s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),row.imports);
for(const name of row.imports){const p=m.providers.filter(x=>x.module===name);eq("provider.unique."+name,p.length,1);c("provider.full_pins."+name,!!p[0]?.source?.git_blob&&!!p[0]?.object?.git_blob&&!!p[0]?.provider?.receipt?.git_blob);}
const src70=I.source70.raw,ns70=src70.match(/^namespace (.+)$/m)[1],cmd70=src70.split("\n").filter(x=>x.startsWith("#print axioms "));
eq("70.source",row70.source,I.source70.identity);eq("70.count",cmd70.length,6);eq("70.literal_commands",row70.literal_ordered_audits,cmd70);
eq("70.short_array",row70.audits,cmd70.map(x=>x.slice("#print axioms ".length)));
eq("70.expected_labels",row70.audit_records.map(x=>x.expected_printed_name),cmd70.map(x=>ns70+"."+x.slice("#print axioms ".length)));
const blocked=b.blocked.filter(x=>x.source.git_blob===row70.source.git_blob);eq("70.blocked_unique",blocked.length,1);eq("70.original_invocations",blocked[0].original_invocations,0);eq("70.blocked_status",blocked[0].status,"UNINVOKED_MISSING_ACCEPTED_SUPPLIER");
const corrected70={...row70,audits:row70.audit_records.map(x=>x.expected_printed_name)};
const restored70={...corrected70,audits:row70.audits};eq("70.whole_inverse",restored70,row70);
eq("70.other_fields",Object.fromEntries(Object.entries(corrected70).filter(([k])=>k!=="audits")),Object.fromEntries(Object.entries(row70).filter(([k])=>k!=="audits")));
const findings=checks.filter(x=>!x.ok);return{schema:"P196_NATIVE64_SOURCE69_SAME_OBJECT_STATIC_CHECKS_V1",checks,summary:{checks:checks.length,findings:findings.length},findings,parsed_axioms:parsed,corrected69:{...row,audits:expected},corrected70};
}
