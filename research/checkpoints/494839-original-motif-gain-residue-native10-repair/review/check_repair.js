function checkMeasuredGainRepair(I,H){
 const rows=[],c=(name,ok)=>rows.push({name,ok:!!ok}),eq=H.equal;
 c("measured predecessor source",eq(H.textPin(I.inverse.whole_before_utf8),I.before.subject.source));
 c("fresh source pin",eq(H.textPin(I.source),I.source_pin));
 c("driver pin literal",eq(H.textPin(I.before.complete_public_type_driver.whole_utf8),I.before.subject.driver));
 c("exact two regions",I.inverse.regions.length===2);
 let f=I.inverse.whole_before_utf8;for(const r of I.inverse.regions){c("forward span "+r.label,f.slice(r.start_utf16,r.end_before_utf16)===r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.end_before_utf16);}c("whole forward",f===I.source);
 for(const r of [...I.inverse.regions].reverse()){c("reverse span "+r.label,f.slice(r.start_utf16,r.end_after_utf16)===r.after);f=f.slice(0,r.start_utf16)+r.before+f.slice(r.end_after_utf16);}c("whole inverse",f===I.inverse.whole_before_utf8);
 c("Word namespace exact accepted donor",I.source.includes("open Agent107.FoldedTransducer\n")&&I.donor.full_source_utf8.includes("open Agent107.FoldedTransducer\n"));
 c("missing Word native diagnostic",I.diagnostic.includes("unknown identifier 'Word'"));
 c("closed-goal native diagnostic",I.diagnostic.includes("no goals to be solved"));
 c("rejected receipt",I.receipt.status==="REJECTED"&&I.receipt.exit_code===1&&!I.receipt.adoptable_object);
 c("receipt exact predecessor",eq(I.receipt.source,I.before.subject.source));
 c("receipt exact stdout",I.receipt.stdout.bytes===H.textPin(I.diagnostic).bytes&&I.receipt.stdout.sha256===H.textPin(I.diagnostic).sha256);
 c("16 declarations",I.declarations.declarations.length===16);
 for(const d of I.declarations.declarations){const o=I.before.own_declarations.find(x=>x.name===d.name);c("header literal "+d.name,o.full_header===d.full_header);c("own source "+d.name,eq(d.source,I.source_pin));c("whole extent "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);c("byte start "+d.name,H.textPin(I.source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);c("byte end "+d.name,H.textPin(I.source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);c("header identity "+d.name,eq(H.textPin(d.full_header),d.header_identity));c("declaration identity "+d.name,eq(H.textPin(d.full_declaration),d.declaration_identity));if(d.name!=="pow_two_mod_nine")c("other body literal "+d.name,o.full_declaration===d.full_declaration);}
 c("four types",I.types.types.length===4);c("four audits",eq(I.types.ordered_qualified_audits,I.before.ordered_audits));c("whole driver preserved",I.types.whole_driver_utf8===I.before.complete_public_type_driver.whole_utf8);
 for(const t of I.types.types){const o=I.before.public_types.find(x=>x.name===t.name),d=I.declarations.declarations.find(x=>x.name===t.name);for(const key of ["source_header","complete_source_type","complete_imported_type","driver_example"])c("public literal "+t.name+" "+key,eq(t[key],o[key]));c("type source "+t.name,eq(t.source,I.source_pin));c("type whole extent "+t.name,I.source.slice(t.source_start_utf16,t.source_end_utf16)===t.full_declaration);c("type own row "+t.name,t.full_declaration===d.full_declaration);}
 c("all project contract records literal",eq(I.contracts.contracts,I.old_contracts.contracts));c("all whole suppliers literal",eq(I.contracts.whole_suppliers,I.old_contracts.whole_suppliers));c("contracts current subject",eq(I.contracts.subject.source,I.source_pin));
 c("six literal donor adapters",I.reuse.literal_adapters.length===6);for(const r of I.reuse.literal_adapters){c("donor literal "+r.target.name,r.donor.full_declaration===r.target.full_declaration);c("target current extent "+r.target.name,I.source.slice(r.target.source_start_utf16,r.target.source_end_utf16)===r.target.full_declaration);c("target pin "+r.target.name,eq(r.target.source,I.source_pin));}
 c("29-node closure",I.closure.nodes.length===29);for(const n of I.closure.nodes){const o=I.old_closure.nodes.find(x=>x.module===n.module);if(n.module!==I.before.subject.module)c("unchanged provider or parent "+n.module,eq(n,o));else{c("closure own source",eq(n.source,I.source_pin));c("closure own body",n.full_source_utf8===I.source);c("closure own no object",n.object===null);}}
 c("imports literal",eq(I.source.match(/^import .+$/gm),I.inverse.whole_before_utf8.match(/^import .+$/gm)));
 c("source audit lines literal",eq(I.source.match(/^#print axioms .+$/gm),I.inverse.whole_before_utf8.match(/^#print axioms .+$/gm)));
 c("entry forbidden token gate",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source+"\n"+I.types.whole_driver_utf8));
 return {schema:"P196_GAIN_NATIVE10_REPAIR_STATIC_CHECKS_V1",status:rows.every(r=>r.ok)?"PASS":"FAIL",checks:rows,counts:{comparisons:rows.length,findings:rows.filter(r=>!r.ok).length},scope:"Static exact text/data joins only; no Lean/compiler/provider/native-observer execution.",execution:{source_invocations:0,type_invocations:0,provider_invocations:0}};
}
