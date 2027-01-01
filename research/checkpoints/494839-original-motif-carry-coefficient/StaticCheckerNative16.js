function checkCarryNative16(d,H){
 const checks=[],findings=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ok=(label,value)=>{checks.push({label,pass:!!value});if(!value)findings.push({label});};
 const pin=(label,raw,p)=>ok(label,H.equal(H.textPin(raw),p));
 const old=d.old_source.raw,fresh=d.source.raw,r=d.inverse.regions[0],k=r.start_utf16;
 pin("old_source",old,d.old_source.pin);pin("fresh_source",fresh,d.source.pin);pin("driver",d.driver.raw,d.driver.pin);
 ok("one_region",d.inverse.regions.length===1);ok("old_region",old.slice(k,k+r.before_utf8.length)===r.before_utf8);ok("new_region",fresh.slice(k,k+r.after_utf8.length)===r.after_utf8);
 ok("whole_forward",old.slice(0,k)+r.after_utf8+old.slice(k+r.before_utf8.length)===fresh);
 ok("whole_inverse",fresh.slice(0,k)+r.before_utf8+fresh.slice(k+r.after_utf8.length)===old);
 ok("exact_terminal_change",r.before_utf8==="    terminal := by decide\n"&&r.after_utf8==="    terminal := by\n      change Terminal capFinish (some 0)\n      decide\n");
 ok("driver_literal",d.driver.raw===d.prior_full_types.complete_driver_utf8);
 ok("declarations21",d.declarations.declarations.length===21);
 for(const n of d.declarations.declarations){
  const p=d.prior_declarations.declarations.find(x=>x.name===n.name),q="decl."+n.name;
  ok(q+".same_header",!!p&&p.full_header===n.full_header);
  if(n.name!=="capEdge")ok(q+".same_body",!!p&&p.full_declaration===n.full_declaration);
  ok(q+".current_slice",fresh.slice(n.source_start_utf16,n.source_end_utf16)===n.full_declaration);
  pin(q+".header",n.full_header,n.header_identity);pin(q+".declaration",n.full_declaration,n.declaration_identity);
  ok(q+".start_byte",H.textPin(fresh.slice(0,n.source_start_utf16)).bytes===n.source_start_byte);
  ok(q+".end_byte",H.textPin(fresh.slice(0,n.source_end_utf16)).bytes===n.source_end_byte);
  ok(q+".current_owner",H.equal(n.source,d.source.pin));
 }
 ok("types7",d.full_types.types.length===7);
 for(const t of d.full_types.types){
  const p=d.prior_full_types.types.find(x=>x.qualified_name===t.qualified_name),r=d.declarations.declarations.find(x=>x.qualified_name===t.qualified_name),q="type."+t.name;
  ok(q+".full_source_type_literal",p.complete_source_type===t.complete_source_type&&t.complete_source_type===r.full_header);
  ok(q+".full_import_type_literal",p.complete_imported_type===t.complete_imported_type);
  ok(q+".full_example_literal",p.complete_imported_example===t.complete_imported_example&&d.driver.raw.includes(t.complete_imported_example));
  ok(q+".current_extent",t.source_start_utf16===r.source_start_utf16&&t.source_end_utf16===r.source_end_utf16&&H.equal(t.source,d.source.pin));
  ok(q+".audit_literal",p.axiom_audit===t.axiom_audit);
 }
 const a=x=>x.split("\n").filter(s=>s.startsWith("#print axioms ")).map(s=>s.slice(14).trim());
 ok("audits.source_literal",eq(a(fresh),a(old)));ok("audits.driver_literal",eq(a(fresh),a(d.driver.raw)));ok("audits5",a(fresh).length===5);ok("audits.API_names",eq(a(fresh),d.full_types.ordered_axiom_audits));
 ok("SDK_literal",H.equal(d.SDK.pin,(d.prior_API.standard_library_contracts.document || d.prior_API.standard_library_contracts)));
 const cq=d.header_qualification.corrected;
 for(let i=0;i<d.contracts.contracts.length;i++){
  const c=d.contracts.contracts[i],p=d.prior_contracts.contracts[i],q="contract."+i;
  ok(q+".whole_body_literal",c.full_declaration===p.full_declaration);ok(q+".source_literal",H.equal(c.source,p.source));
  ok(q+".header",c.full_header===(i===30?cq.full_header:p.full_header));
  pin(q+".header_identity",c.full_header,c.header_identity);
  const w=d.contracts.whole_suppliers.find(x=>x.module===c.module);ok(q+".whole_slice",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 }
 ok("37contracts",d.contracts.contracts.length===37);ok("9whole_suppliers",d.contracts.whole_suppliers.length===9);
 for(const w of d.contracts.whole_suppliers)pin("supplier."+w.module,w.full_source_utf8,w.source);
 const ps=JSON.parse(d.providers.raw);
 for(const n of d.closure.nodes){
  if(n.status==="EXACT_CURRENT140_QUALIFIED_PROVIDER"){const i=n.qualification.path[1],p=ps.providers[i];ok("closure."+n.module+".locator",i>=0&&p?.module===n.module&&H.equal(n.qualification.document,d.providers.pin));ok("closure."+n.module+".source_object",p&&H.equal(p.source,n.source)&&H.equal(p.object,n.object));}
  if(n.module==="P196.OriginalMotifCarryCoefficient")ok("closure.fresh_own",H.equal(n.source,d.source.pin)&&n.object===null);
 }
 ok("closure16",d.closure.nodes.length===16);ok("closure14qualified",d.closure.nodes.filter(n=>n.status==="EXACT_CURRENT140_QUALIFIED_PROVIDER").length===14);
 ok("measured.status",d.receipt.status==="REJECTED"&&d.qualified_receipt.status==="REJECTED"&&!d.qualified_receipt.usable_fresh_object);
 ok("measured.old_source",H.equal(d.receipt.source,d.old_source.pin));
 ok("measured.exact_error",d.stdout.raw.includes("258:19: error: expected type must not contain free variables")&&d.stdout.raw.includes("Terminal P196.OriginalMotifCarryCoefficient.capFinish (P196.OriginalMotifCarryCoefficient.capInput R).center"));
 ok("measured.stdout",d.receipt.stdout.bytes===d.stdout.pin.bytes&&d.receipt.stdout.sha256===d.stdout.pin.sha256);
 ok("prior_peer_closed",d.prior_peer.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&d.prior_peer.findings.length===0);
 ok("prior_peer_subject",H.equal(d.prior_peer.subject.source,d.old_source.pin)&&H.equal(d.prior_peer.subject.driver,d.driver.pin));
 for(const f of d.addition.files){pin("addition."+f.kind+".before",f.before.full_utf8,f.before.pin);pin("addition."+f.kind+".after",f.after.full_utf8,f.after.pin);ok("addition."+f.kind+".forward",f.before.full_utf8.slice(0,f.forward.offset)+f.forward.new_text+f.before.full_utf8.slice(f.forward.offset+f.forward.old_text.length)===f.after.full_utf8);ok("addition."+f.kind+".inverse",f.after.full_utf8.slice(0,f.inverse.offset)+f.inverse.new_text+f.after.full_utf8.slice(f.inverse.offset+f.inverse.old_text.length)===f.before.full_utf8);}
 ok("source.no_sorry_admit",!/\b(sorry|admit|native_decide)\b/.test(fresh));
 return{schema:"P196_ORIGINAL_MOTIF_CARRY_COEFFICIENT_NATIVE16_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"MEASURED_ONE_REGION_REPAIR_STATIC_COMPLETE_NATIVE_PENDING",comparisons:checks.length,findings,checks,scope:"Bounded exact measured repair and successor metadata join atop the existing complete distinct f5d6 source/type peer; no Lean, native, source or helper execution."};
}
