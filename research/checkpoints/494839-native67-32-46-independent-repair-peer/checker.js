function reviewSemanticRepairs(inputs, hashes) {
 const base=(function(I,H){
const C=[],ok=(id,p)=>C.push({id,pass:!!p}),eq=(id,a,b)=>ok(id,JSON.stringify(a)===JSON.stringify(b)),pin=(id,s,p)=>{const q=H.textPin(s);eq(id,[q.git_blob,q.bytes,q.sha256],[p.git_blob,p.bytes,p.sha256]);};
function decs(raw){
const ms=[...raw.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|def|abbrev|structure|instance)\s+([A-Za-z0-9_'.]+)/gm)];
return ms.map((m,i)=>{let block=raw.slice(m.index,i+1<ms.length?ms[i+1].index:raw.length).replace(/\n#print axioms[\s\S]*$/,"").trimEnd();while(block.endsWith("-/")){const q=block.lastIndexOf("/-");if(q<0)break;block=block.slice(0,q).trimEnd();}
let at=m[2]==="structure"?block.indexOf(" where"):["theorem","lemma","instance"].includes(m[2])?block.indexOf(":= by"):block.indexOf(":=");
return {name:m[3],kind:m[2],visibility:m[1]||"public",header:(at<0?block:block.slice(0,at)).trimEnd(),body:block};});
}
const A=I.api,V=I.inverse,R=new Map(I.registry.map(x=>[x.module,x])),used=new Set(I.ledger.consumed_source_ids);
for(const r of V.repairs){
const label="source"+r.index,sub=A.subjects.find(x=>x.index===r.index),ev=A.original_evidence.subjects.find(x=>x.index===r.index);
pin(label+".before",r.full_before,r.before);pin(label+".after",r.full_after,r.after);eq(label+".api_source",sub.full_source,r.full_after);eq(label+".pin",sub.source,r.after);
let forward=r.full_before;for(const [i,o]of r.forward.entries()){eq(label+".forward_region."+i,forward.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);forward=forward.slice(0,o.offset_utf16)+o.after+forward.slice(o.offset_utf16+o.before.length);}eq(label+".forward_whole",forward,r.full_after);
let reverse=r.full_after;for(const [i,o]of r.inverse.entries()){eq(label+".inverse_region."+i,reverse.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);reverse=reverse.slice(0,o.offset_utf16)+o.after+reverse.slice(o.offset_utf16+o.before.length);}eq(label+".inverse_whole",reverse,r.full_before);
for(const [k,rx]of [["imports",/^import .*$/gm],["options",/^set_option .*$/gm],["audits",/^#print axioms .*$/gm]])eq(label+"."+k,r.full_before.match(rx)||[],r.full_after.match(rx)||[]);
const old=decs(r.full_before),now=decs(r.full_after),changed=r.index===32?"ninth_certificate":"fourteen_certificate";
eq(label+".old_declarations",old.length,r.index===32?20:28);
for(const x of old){const y=now.find(z=>z.name===x.name&&z.kind===x.kind);eq(label+".header."+x.name,x.header,y?.header);if(x.name!==changed)eq(label+".body."+x.name,x.body,y?.body);}
const added=now.filter(x=>!old.some(z=>z.name===x.name));eq(label+".new_names",added.map(x=>x.name),r.index===32?[]:["incomingPortDecidable","flowDecidable","sourcePortDecidable","gateDecidable","selectedDecidable"]);
ok(label+".all_new_private",added.every(x=>x.visibility==="private"&&x.kind==="instance"));
ok(label+".old_consumed",used.has(r.before.git_blob));ok(label+".fresh_not_consumed",!used.has(r.after.git_blob));
ok(label+".fresh_not_accepted",!I.registry.some(x=>x.source.git_blob===r.after.git_blob));
eq(label+".selection",I.selection.subjects[r.index].source,r.before);
eq(label+".receipt",r.original_receipt_full,ev.receipt.value);eq(label+".old_evidence",ev.full_source,r.full_before);
eq(label+".rejected",[ev.receipt.value.status,ev.receipt.value.exit_code,ev.receipt.value.original_invocations,ev.receipt.value.accepted_provider_invocations,ev.receipt.value.adoptable_object],["REJECTED",1,1,0,false]);
eq(label+".limits",ev.receipt.value.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200});
for(const k of ["stdout","stderr"]){pin(label+"."+k,ev[k].full_text,ev[k].pin);const q=H.textPin(ev[k].full_text);eq(label+"."+k+".receipt",[q.bytes,q.sha256],[ev.receipt.value[k].bytes,ev.receipt.value[k].sha256]);}
pin(label+".consumption",ev.consumed.full_text,ev.consumed.pin);
eq(label+".batch",ev.batch_row,I.batch.results.find(x=>x.module===r.module));
eq(label+".batch_receipt",ev.batch_row,ev.receipt.value);
ok(label+".measured_kernel_message",ev.stdout.full_text.includes("the elaborator is able to reduce the 'Decidable' instance, but the kernel is not able to"));
ok(label+".no_bypass",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(r.full_after));
ok(label+".kernel_preserved",now.find(x=>x.name===changed).body.includes("decide +kernel"));
}
const sources=new Map(A.whole_sources.map(x=>[x.module,x]));
for(const s of A.whole_sources){pin("whole_source."+s.module,s.full_source,s.source);eq("imports."+s.module,[...s.full_source.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].split(/\s+/)),s.imports);if(!A.subjects.some(x=>x.module===s.module))eq("accepted."+s.module,s.source,R.get(s.module)?.source);}
for(const [kind,rows]of [["own",A.own_declarations],["retained",A.retained_defining_contracts],["direct",A.direct_defining_contracts]]){
for(const [i,d]of rows.entries()){const s=sources.get(d.module),id=kind+"."+i;eq(id+".source",d.source,s.source);eq(id+".whole_body",s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);
pin(id+".declaration_pin",d.full_declaration,d.declaration_identity);ok(id+".full_type",d.full_declaration.startsWith(d.full_type));}
}
eq("counts",[A.own_declarations.length,A.original_declarations.length,A.private_instances.length,A.whole_sources.length,A.direct_defining_contracts.length],[53,48,5,23,17]);
eq("graph.nodes",A.dependency_graph.nodes.length,23);eq("graph.no_missing",A.dependency_graph.missing,[]);eq("graph.no_cycles",A.dependency_graph.cycles,[]);
const topo=A.dependency_graph.topological_modules,position=new Map(topo.map((m,i)=>[m,i]));
for(const s of A.whole_sources)for(const m of s.imports)if(m.startsWith("P196."))ok("graph.order."+s.module+"<-"+m,position.get(m)<position.get(s.module));
ok("held_reversion_consumed",used.has("cc4f83bfe8e0e907b6852ffe863ffdb50be669c6"));
ok("held_reversion_excluded",A.subjects.every(x=>x.source.git_blob!=="cc4f83bfe8e0e907b6852ffe863ffdb50be669c6"));
ok("prior66_synthesis_error",I.prior66Stdout.includes("error: failed to synthesize"));
for(const x of A.diagnosis.official_sources)pin("official_source."+x.file,x.full_source,x.source);
return {schema:"P196_NATIVE67_32_46_INDEPENDENT_STATIC_CHECKS_V1",comparisons:C.length,findings:C.filter(x=>!x.pass),checks:C,execution:{lean:0,source:0,certificate:0,provider:0,controller:0}};
})(inputs,hashes);
 const more=(function(I,H){
const C=[],eq=(id,a,b)=>C.push({id,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(id,p)=>C.push({id,pass:!!p}),norm=s=>s.replace(/\s+/g," ").trim();
for(const ev of I.api.original_evidence.subjects){
const id="evidence"+ev.index;
eq(id+".receipt_byte_identity",H.textPin(JSON.stringify(ev.receipt.value,null,2)+"\n"),ev.receipt.pin);
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
eq(id+".whole_consumed_target",canonical(ev.consumed.value.target),canonical(I.selection.subjects[ev.index]));
eq(id+".marker_limits",ev.consumed.value.limits,ev.receipt.value.limits);
eq(id+".no_reentry",[ev.consumed.value.status,ev.consumed.value.reentry_allowed,ev.consumed.value.unknown_outcome_requires_preservation],["CONSUMED_BEFORE_PROCESS_ENTRY",false,true]);
for(const [name,pin]of [["SOURCE.lean.txt",ev.source],["RECEIPT.json",ev.receipt.pin],["SOURCE_CONSUMED.json",ev.consumed.pin],["STDOUT.txt",ev.stdout.pin],["STDERR.txt",ev.stderr.pin]]){
const c=ev.custody_rows.find(x=>x.path==="source_"+ev.index+"/"+name);eq(id+".custody."+name,[c?.git_blob,c?.bytes,c?.sha256],[pin.git_blob,pin.bytes,pin.sha256]);
}
}
const old=I.inverse.repairs.find(x=>x.index===46).full_before;
for(const d of I.api.private_instances){
const name=d.name,at=old.indexOf("  letI "+name),tail=old.slice(at),end=tail.indexOf("    infer_instance")+"    infer_instance".length;
const local=tail.slice(0,end).replace("letI "+name,"private instance "+name);
eq("same_computable_instance."+name,norm(local),norm(d.full_declaration));
}
for(const [k,rows]of [["own",I.api.own_declarations],["original",I.api.original_declarations],["direct",I.api.direct_defining_contracts]]){
for(const [i,d]of rows.entries()){
ok(k+".nonempty_type."+i,d.full_type.length>0);
const suffix=d.full_declaration.slice(d.full_type.length).trimStart();ok(k+".type_delimiter."+i,suffix.startsWith(":=")||suffix.startsWith("where")||suffix.startsWith("|"));
}
}
const g=I.api.dependency_graph;
for(const n of g.nodes)if(n.status==="ACCEPTED1103_RESTORE_ONLY"){const r=I.registry.find(x=>x.module===n.module);eq("graph.accepted_object."+n.module,n.accepted_object,r.object);}
return C;
})(inputs,hashes);
 base.checks.push(...more);base.comparisons=base.checks.length;base.findings=base.checks.filter(x=>!x.pass);return base;
}
