function checkLift45MeasuredCore(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ck=(name,v)=>checks.push({name,pass:!!v});
 const inv=I.inverse;eq("old.source_hash",H.textPin(inv.before_full_source_utf8),inv.before);eq("new.source_hash",H.textPin(I.source.raw),I.source.pin);
 eq("inverse.after",inv.after,I.source.pin);eq("inverse.after_whole",inv.after_full_source_utf8,I.source.raw);eq("inverse.stdout",inv.actual_stdout,I.diagnostic.pin);eq("stdout.hash",H.textPin(I.diagnostic.raw),I.diagnostic.pin);
 let f=inv.before_full_source_utf8;for(let i=0;i<inv.changes.length;i++){const e=inv.changes[i];ck("inverse."+i+".unique_before",f.split(e.old).length===2);f=f.replace(e.old,e.new);}eq("inverse.forward",f,I.source.raw);
 let b=I.source.raw;for(let i=inv.changes.length-1;i>=0;i--){const e=inv.changes[i];ck("inverse."+i+".unique_after",b.split(e.new).length===2);b=b.replace(e.new,e.old);}eq("inverse.backward",b,inv.before_full_source_utf8);
 const old=H.contractDeclarations(inv.before_full_source_utf8),cur=H.contractDeclarations(I.source.raw);
 eq("declaration.names",cur.map(x=>x.name),old.map(x=>x.name));eq("declaration.count",cur.length,26);eq("public.count",cur.filter(x=>!x.private).length,14);eq("private.count",cur.filter(x=>x.private).length,12);
 const changed=[];
 for(let i=0;i<old.length;i++){eq("header."+old[i].name,cur[i].full_header,old[i].full_header);eq("visibility."+old[i].name,cur[i].private,old[i].private);if(cur[i].full_declaration!==old[i].full_declaration)changed.push(cur[i].name);else eq("retained_body."+old[i].name,cur[i].full_declaration,old[i].full_declaration);}
 eq("exact_changed_private_bodies",changed,["value_split","bd_top"]);ck("changed_are_private",changed.every(n=>cur.find(x=>x.name===n).private));
 eq("driver.hash",H.textPin(I.driver.raw),I.driver.pin);eq("driver.literal",I.driver.raw,I.old_API.subject.full_driver_utf8);eq("driver.exact_pin",I.driver.pin,I.old_API.subject.driver);
 const audits=r=>[...r.matchAll(/^#print axioms ([^\r\n]+)/gm)].map(m=>m[1]);
 eq("source_audits_literal",audits(I.source.raw),audits(inv.before_full_source_utf8));eq("driver_audit_count",audits(I.driver.raw).length,14);eq("source_audit_count",audits(I.source.raw).length,14);
 for(const t of I.old_TYPES.types){const d=cur.find(x=>x.name===t.name);eq("public_type_header."+t.name,d.full_header,t.complete_source_type);eq("driver_type_slice."+t.name,I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);}
 ck("diagnostic.value_split",I.diagnostic.raw.includes(":23:8: error: tactic 'rewrite' failed")&&I.diagnostic.raw.includes("value e (a.add b)"));
 ck("diagnostic.bd_top",I.diagnostic.raw.includes(":70:40: error: unsolved goals")&&I.diagnostic.raw.includes("S - 1 + 1 - 1"));
 ck("repair.value_split_explicit_goal",cur.find(x=>x.name==="value_split").full_declaration.includes("change value e (a+b) + e (a+b) * 10^(a+b) ="));
 ck("repair.bd_top_local_calc",cur.find(x=>x.name==="bd_top").full_declaration.includes("(10:Nat)^S = 10^((S-1)+1) := by congr 1; omega"));
 ck("source.no_placeholder",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(H.maskLean(I.source.raw)));
 ck("output.sorryAx_rejection_only",I.diagnostic.raw.includes("sorryAx")&&!I.source.raw.includes("sorryAx"));
 return{schema:"P196_LIFT_NATIVE45_MEASURED_CORE_CHECKS_V1",subject:I.subject,checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass),scope:"Exact two-region measured source repair, retained declarations/complete types/audits and diagnostic linkage. No source execution.",execution:{source_compilers:0,imported_type_compilers:0,native_calls:0,original_endpoint_requests:0}};
}
