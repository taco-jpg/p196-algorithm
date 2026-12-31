function checkStockCycleCaller(I,H) {
  const rows=[]; const ck=(name,pass)=>{rows.push({name,pass:!!pass});};
  const A=I.api,O=I.oldAPI,S=I.source,P=I.oldSource,D=I.driver,C=I.closure;
  ck("current source pin",H.equal(H.textPin(S),A.subject.source));
  ck("historical source pin",H.equal(H.textPin(P),O.subject.source));
  ck("driver preserved bytes",D===O.complete_public_type_driver.text);
  ck("driver preserved pin",H.equal(H.textPin(D),O.subject.driver));
  ck("current driver pin",H.equal(A.subject.driver,O.subject.driver));
  ck("exactly nine declarations",A.own_declarations.length===9);
  ck("exactly seven public types",A.public_types.length===7);
  ck("four literal audits",JSON.stringify(S.match(/^#print axioms .+$/gm))===JSON.stringify(P.match(/^#print axioms .+$/gm)));
  ck("audit order metadata",H.equal(A.ordered_audits,O.ordered_audits));
  ck("legacy Guards direct import",S.startsWith("import P196.CarrySwitchStockLineage\nimport P196.PaperAffineDynamics.Guards\n"));
  ck("removed Cycles call",!S.includes("PaperPermutationReturns.periodic_prefix_stride"));
  ck("existing prefixSum_shift call",S.includes("MovingCorridorFlux.prefixSum_shift"));
  ck("existing stride_formula call",S.includes("PaperAffineDynamics.stride_formula"));
  ck("no unchecked proof commands",!/(?:^|\s)(?:sorry|admit|axiom|native_decide)(?:\s|$)/m.test(S));
  let forward=P;
  for(const e of I.inverse.edits) {
    ck("inverse before slice "+e.offset_utf16,forward.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);
    forward=forward.slice(0,e.offset_utf16)+e.after+forward.slice(e.offset_utf16+e.before.length);
  }
  ck("whole forward inverse",forward===S);
  let backward=S;
  for(const e of [...I.inverse.edits].reverse()) {
    ck("inverse after slice "+e.offset_utf16,backward.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);
    backward=backward.slice(0,e.offset_utf16)+e.before+backward.slice(e.offset_utf16+e.after.length);
  }
  ck("whole reverse inverse",backward===P);
  for(let i=0;i<A.own_declarations.length;i++){
    const a=A.own_declarations[i],b=O.own_declarations[i],tag=a.name;
    ck("unchanged header "+tag,a.full_header===b.full_header);
    ck("exact full declaration slice "+tag,S.slice(a.source_start_utf16,a.source_end_utf16)===a.full_declaration);
    ck("declaration identity "+tag,H.equal(H.textPin(a.full_declaration),a.declaration_identity));
    ck("header identity "+tag,H.equal(H.textPin(a.full_header),a.header_identity));
    ck("declaration current owner "+tag,H.equal(a.source,A.subject.source));
    if(tag!=="cycle_prefix_formula")ck("unchanged other declaration "+tag,a.full_declaration===b.full_declaration);
  }
  for(let i=0;i<A.public_types.length;i++){
    const a=A.public_types[i],b=O.public_types[i];
    ck("public row only owner delta "+i,H.equal({...a,source:b.source},b));
    ck("driver full example "+i,D.includes(a.full_example));
    ck("driver exact example slice "+i,D.slice(a.driver_locator.source_start_utf16,a.driver_locator.source_end_utf16)===a.full_example);
    ck("example identity "+i,H.equal(H.textPin(a.full_example),a.example_identity));
  }
  ck("33 complete defining contracts",A.direct_defining_contracts.contracts.length===33);
  for(const d of A.direct_defining_contracts.contracts){
    const s=I.ownerTexts[d.module],tag=d.qualified_name;
    ck("contract owner pin "+tag,typeof s==="string"&&H.equal(H.textPin(s),d.source));
    ck("contract exact slice "+tag,typeof s==="string"&&s.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    ck("contract full header hash "+tag,H.equal(H.textPin(d.full_header),d.header_identity));
    ck("contract full declaration hash "+tag,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  }
  ck("51 unique closure modules",C.modules.length===51&&new Set(C.modules.map(x=>x.module)).size===51);
  const pos=new Map(C.topological_order.map((m,i)=>[m,i]));
  ck("all closure vertices ordered",C.topological_order.length===51);
  ck("68 project edges",C.project_edges.length===68);
  for(const m of C.modules){
    const s=I.ownerTexts[m.module];
    ck("closure source pin "+m.module,typeof s==="string"&&H.equal(H.textPin(s),m.source));
    ck("closure exact imports "+m.module,typeof s==="string"&&H.equal([...s.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),m.imports));
  }
  for(const e of C.project_edges)ck("dependency-first "+e.from+" <- "+e.to,pos.has(e.to)&&pos.get(e.to)<pos.get(e.from));
  ck("original affine cone five",I.affine.length===5);
  ck("four known original object hashes",I.affine.filter(x=>x.object!==null).length===4);
  ck("Guards sole unknown identity",I.affine.filter(x=>x.object===null).map(x=>x.module).join()==="P196.PaperAffineDynamics.Guards");
  for(const x of I.affine){
    const h=I.originalRows.find(y=>y.legacy_module===x.module);
    ck("original affine source "+x.module,H.equal(x.source,h.legacy_reconstructed_source));
    ck("legacy source text "+x.module,x.full_source_utf8===h.import_only_text);
    ck("original accepted kernel key "+x.module,H.equal(x.original_full55,h.official55));
    ck("original ledger "+x.module,H.equal(x.original_ledger,h.legacy_ledger));
    ck("no invented binary carrier "+x.module,x.retained_raw_or_compressed_carrier===null);
  }
  return {schema:"static_caller_composition_checks_v1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),checks:rows,execution:"Static text/data only; no Lean or original provider/endpoint execution."};
}
