function verifyHeldDrivers(i,rs,hash,parser){
const H=Function(hash+";return{textPin};")(),P=Function(parser+";return{contractDeclarations,typeFromHeader};")();
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),pin=(n,a,b)=>{for(const k of ["git_blob","bytes","sha256"])ck(n+"."+k,a?.[k]===b?.[k]);},read=p=>rs[p.git_blob],j=p=>JSON.parse(read(p)),norm=s=>s.replace(/\s+/g," ").trim(),audit=s=>[...s.matchAll(/^#print axioms ([\w.]+)\s*$/gm)].map(m=>m[1]);
for(const d of i.documents)pin(d.name,H.textPin(read(d.pin)),d.pin);
const p=j(i.packet),b=j(i.batch),inv=j(i.inventory),iv=j(i.inverse),pv=j(i.provider_authority),types=[];
for(const [n,o] of [["packet",p.origin],["batch",b],["result",j(i.result)],["inventory",inv]]){ck(n+".run",o.run_id===i.origin.run_id);ck(n+".head",o.head===i.origin.head);}
ck("two_subjects",i.items.length===2&&iv.items.length===2&&p.items.length===2);
const owner=pv.providers[i.pairpath_provider_index],c=i.pairpath_contract,def=read(i.pairpath_source);
ck("exact_namespace",def.includes("namespace P196.OriginalForwardImage\n"));
ck("public_PairPath",c.qualified_name==="P196.OriginalForwardImage.PairPath"&&c.full_header==="inductive PairPath : State → List Nat → List Nat → State → Prop");
ck("whole_defining_declaration",def.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
ck("literal_provider_row",JSON.stringify(owner)===JSON.stringify(i.pairpath_provider));
ck("provider_module",owner.module==="P196.OriginalForwardImage.TransducerLists"&&i.pairpath_provider_index===100);
pin("provider_source",owner.source,i.pairpath_source);
const a="open Agent107.FoldedTransducer\n",z="open P196.OriginalForwardImage\n";
for(const x of i.items){
const n=x.module,k=x.index,src=read(x.source),old=read(x.old_driver),now=read(x.driver),diag=read(x.diagnostic),row=b.results[k],sr=j(x.source_receipt),tr=j(x.type_receipt);
pin(n+".packet_source",p.items[k].source,x.source);pin(n+".packet_old",p.items[k].old_driver,x.old_driver);pin(n+".packet_new",p.items[k].new_driver,x.driver);
ck(n+".forward_inverse",old.replace(a,a+z)===now);ck(n+".reverse_inverse",now.replace(z,"")===old);
ck(n+".one_anchor",old.split(a).length===2);ck(n+".one_new_open",now.split(z).length===2&&!old.includes(z));
ck(n+".31_bytes",x.driver.bytes-x.old_driver.bytes===31);
ck(n+".whole_before",iv.items[k].full_before===old);ck(n+".whole_after",iv.items[k].full_after===now);
ck(n+".exact_import",now.startsWith("import "+n+"\n")&&old.startsWith("import "+n+"\n"));
const pub=P.contractDeclarations(src).filter(d=>!d.private),ex=[...now.matchAll(/example\s*:\s*([\s\S]+?)\s*:=\s*@([\w.]+)/g)],ex0=[...old.matchAll(/example\s*:\s*([\s\S]+?)\s*:=\s*@([\w.]+)/g)];
ck(n+".one_public",pub.length===1);ck(n+".one_example",ex.length===1&&ex0.length===1);
const q=n+"."+pub[0].name,t=P.typeFromHeader(pub[0].full_header);
ck(n+".full_type",norm(t)===norm(ex[0][1]));ck(n+".literal_type",ex[0][1]===ex0[0][1]);ck(n+".exact_endpoint",ex[0][2]===q&&ex0[0][2]===q);
ck(n+".two_PairPaths",(ex[0][1].match(/\bPairPath\b/g)||[]).length===2);
ck(n+".source_header_exact",src.slice(pub[0].source_start_utf16,pub[0].source_start_utf16+pub[0].full_header.length)===pub[0].full_header);
ck(n+".source_uses_namespace",src.includes("open P196.OriginalForwardImage"));
ck(n+".audit_literal",JSON.stringify(audit(old))===JSON.stringify(audit(now)));
ck(n+".audit_full",JSON.stringify(audit(src))===JSON.stringify([q])&&JSON.stringify(audit(now))===JSON.stringify([q]));
ck(n+".measured_PairPath_errors",(diag.match(/error: function expected at\n  PairPath\n/g)||[]).length===2&&(diag.match(/error:/g)||[]).length===2);
ck(n+".source_stdout_clean",!read(x.source_stdout).includes("error:")&&!read(x.source_stdout).includes("sorryAx"));
ck(n+".source_PASS",sr.status==="PASS"&&sr.exit_code===0&&sr.original_invocations===1);
ck(n+".type_REJECTED",tr.status==="REJECTED"&&tr.exit_code===1);
ck(n+".not_admitted",row.status==="IMPORT_TYPE_AUDIT_REJECTED"&&row.usable_fresh_object===false);
ck(n+".source_receipt_literal",JSON.stringify(sr)===JSON.stringify(row.original));
ck(n+".type_receipt_literal",JSON.stringify(tr)===JSON.stringify(row.imported_type_audit));
pin(n+".actual_source",sr.source,x.source);pin(n+".actual_old_driver",tr.source,x.old_driver);pin(n+".diagnostic",tr.stdout,x.diagnostic);pin(n+".held_object",sr.candidate_object,x.retained_object);
ck(n+".axioms",sr.printed_axioms.length===1&&sr.printed_axioms[0].declaration===q&&JSON.stringify(sr.printed_axioms[0].axioms)===JSON.stringify(["propext","Classical.choice","Quot.sound"]));
for(const [label,path,expected] of [["source","SOURCE.lean.txt",x.source],["object",n.split(".").pop()+".olean",x.retained_object]])pin(n+".inventory_"+label,inv.files.find(r=>r.path==="source_"+k+"/"+path)?.pin,expected);
pin(n+".inventory_diagnostic",inv.files.find(r=>r.path==="source_"+k+"_public_types/STDOUT.txt")?.pin,x.diagnostic);
types.push({module:n,source:x.source,driver:x.driver,source_header:pub[0].full_header,complete_type:t,driver_type:ex[0][1],declaration:q,ordered_axiom_audits:audit(now),retained_object:x.retained_object});
}
return{schema:"P196_HELD_PAIRPATH_DRIVER_REPAIR_CHECKS_v1",comparisons:checks.length,checks,complete_types:types,findings:checks.filter(c=>!c.pass),source_compiler_invocations:0,type_compiler_invocations:0,original_endpoint_requests:0,ref_mutations:0};
}