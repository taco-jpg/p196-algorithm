function checkStrip42CurrentAPI(A,I,H) {
 const c=[],ck=(name,ok)=>c.push({name,ok:!!ok}),eq=H.equal,pin=H.textPin,B=s=>H.utf8(s).length,D=I.docs;
 const src=I.source.raw,old=I.previous.source.raw,driver=I.driver.raw,ds=H.contractDeclarations(src),os=H.contractDeclarations(old),inv=JSON.parse(I.inverse.raw);
 ck("current complete source",eq(A.subject.source,I.source.pin)&&A.subject.full_source_utf8===src);
 ck("current complete unchanged driver",eq(A.subject.driver,I.driver.pin)&&driver===I.previous.driver.raw&&A.subject.full_driver_utf8===driver);
 ck("retained prior complete peer",eq(A.historical_whole_source_peer,I.previous.peer.pin));
 ck("exact measured source inverse",eq(A.source_inverse,I.inverse.pin)&&inv.before.raw===old&&inv.after.raw===src);
 let forward=old;for(const r of [...inv.regions].reverse()){ck("original region "+r.before_start_utf16,forward.slice(r.before_start_utf16,r.before_start_utf16+r.before.length)===r.before);forward=forward.slice(0,r.before_start_utf16)+r.after+forward.slice(r.before_start_utf16+r.before.length);}
 ck("whole forward reconstruction",forward===src);
 let reverse=src;for(const r of [...inv.regions].reverse()){ck("current region "+r.after_start_utf16,reverse.slice(r.after_start_utf16,r.after_start_utf16+r.after.length)===r.after);reverse=reverse.slice(0,r.after_start_utf16)+r.before+reverse.slice(r.after_start_utf16+r.after.length);}
 ck("whole inverse reconstruction",reverse===old);
 ck("two exact bit-split repairs",inv.regions.length===2&&inv.regions.every(r=>r.before.endsWith("          omega")&&r.after.includes("have hb : b = 0 ∨ b = 1 := by omega")));
 const changed=[];ck("all eighteen declarations",ds.length===18&&os.length===18);
 for(let j=0;j<18;j++){ck(ds[j].name+" exact header",ds[j].name===os[j].name&&ds[j].full_header===os[j].full_header);if(ds[j].full_declaration!==os[j].full_declaration)changed.push(ds[j].name);}
 ck("only exceptional boundary body changed",eq(changed,["scalar_growth_single_stock_boundary"]));
 ck("q6 normalized residues retained",src.includes("change 6 + r' % 10 = 12 at hEmit'")&&src.includes("change 7 + r' % 10 = 12 at hEmit'"));
 ck("q12 normalized residues retained",src.includes("change 2 + (r'+1) % 10 = 6 at hEmit'")&&src.includes("change 3 + (r'+1) % 10 = 6 at hEmit'"));
 ck("ordinary Lean source",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(src)));
 const fields=[["complete_declarations","DECLARATIONS"],["full_type_packet","TYPES"],["used_defining_contracts","CONTRACTS"],["standard_library_contracts","SDK"],["dependency_closure","CLOSURE"],["current_qualification","QUALIFICATION"],["literal_reuse","REUSE"],["whole_addition","ADDITION"],["WORK","WORK"]];
 for(const[k,d]of fields){const x=A[k]?.document||A[k];ck(k+" exact document",eq(x,I.document_pins[d]));}
 ck("complete own declarations",eq(A.own_declarations,D.DECLARATIONS.declarations));
 ck("complete public types",eq(A.public_types,D.TYPES.types));ck("all direct defining contracts",eq(A.direct_defining_contracts.document,I.document_pins.CONTRACTS)&&eq(A.direct_defining_contracts.path,["contracts"]));
 ck("exact driver packet",A.complete_public_type_driver.full_driver_utf8===driver&&eq(A.complete_public_type_driver.source,I.driver.pin));
 const ot=I.previous.types.types;
 for(let j=0;j<A.public_types.length;j++){const t=A.public_types[j],o=ot[j],d=ds.find(x=>x.name===t.name);
  ck(t.name+" literal complete source header",t.complete_source_type===o.complete_source_type&&t.complete_source_type===d.full_header);
  ck(t.name+" literal full imported type",t.complete_imported_type===o.complete_imported_type&&H.typeFromHeader(d.full_header)===t.complete_imported_type);
  ck(t.name+" complete imported example",t.complete_imported_example===o.complete_imported_example&&driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
  ck(t.name+" current source pin",eq(t.source,I.source.pin));
  ck(t.name+" current exact header UTF16",src.slice(t.source_start_utf16,t.source_end_utf16)===d.full_header);
  ck(t.name+" current exact header UTF8",B(src.slice(0,t.source_start_utf16))===t.source_start_byte&&B(src.slice(0,t.source_end_utf16))===t.source_end_byte);
 }
 const audits=src.split("\n").filter(x=>x.startsWith("#print axioms"));
 ck("all five literal audit commands",audits.length===5&&eq(audits,old.split("\n").filter(x=>x.startsWith("#print axioms")))&&eq(audits,driver.split("\n").filter(x=>x.startsWith("#print axioms"))));
 ck("API source audits literal",eq(audits,A.source_axiom_commands));
 const receipt=JSON.parse(I.receipt.raw),dg=pin(I.diagnostic.raw);
 ck("actual source receipt rejected historical fd08",receipt.status==="REJECTED"&&eq(receipt.source,I.previous.source.pin)&&receipt.adoptable_object===false);
 ck("exact original diagnostic",dg.sha256===receipt.stdout.sha256&&dg.bytes===receipt.stdout.bytes);
 const providers=JSON.parse(I.authority_records.providers.raw).providers;
 ck("exact actual211 provider count",providers.length===211&&eq(A.current_authority,I.authority));
 for(const b of D.QUALIFICATION.bindings){const q=b.qualification,p=providers[q.provider_index];
  ck(b.module+" exact provider locator",q.path==="providers["+q.provider_index+"]"&&p?.module===b.module);
  ck(b.module+" whole provider record",eq(b.record,p)&&eq(q.source,p.source)&&eq(q.object,p.object));
 }
 for(const g of D.SDK.generated_declaration_bindings){const r=D.SDK.contracts[g.contract_index];ck(g.name+" exact generated owner",!!r&&(r.name===g.owner||r.qualified_name===g.owner)&&eq(r.source,g.source)&&r.full_header===g.owner_header);}
 ck("old Nat.succ locator correction retained",!!A.SDK_locator_qualification&&A.SDK_locator_qualification.git_blob==="5f5ad5f0285756bc700099a30585aae69e2cabe2");
 ck("all public scope counts retained",A.counts.declarations===18&&A.counts.full_public_types===5&&A.counts.axiom_audits===5&&A.counts.qualified_parents===41&&A.counts.pending_parents===0);
 ck("no source-native qualification claimed",A.status==="SOURCE_ONLY_UNCOMPILED_REVIEW_PACKET_COMPLETE"&&A.native_invocations===0&&A.source_compiler_invocations===0&&A.imported_driver_invocations===0);
 return {schema:"P196_DISTINCT_MEASURED_SOURCE_TYPE_API_JOIN_V1",subject:{module:A.subject.module,source:A.subject.source,driver:A.subject.driver},comparisons:c.length,checks:c,findings:c.filter(x=>!x.ok),execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0}};
}