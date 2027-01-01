function reviewPre37(input, H) {
  const findings=[], groups={}, summaries=[], derived=[];
  let comparisons=0;
  const check=(group,id,ok,detail)=>{comparisons++;groups[group]=(groups[group]||0)+1;if(!ok)findings.push({group,id,detail:detail||null});};
  const eq=(a,b)=>H.canonical(a)===H.canonical(b);
  const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const checked=new Set();
  const raw=p=>{
    if(!p?.git_blob||typeof input.texts[p.git_blob]!=="string")throw Error("Missing immutable text "+JSON.stringify(p));
    const t=input.texts[p.git_blob];
    if(!checked.has(p.git_blob)){check("identity",p.git_blob,pinEq(H.textPin(t),p));checked.add(p.git_blob);}
    return t;
  };
  const doc=p=>JSON.parse(raw(p));
  const at=(v,path)=>path.reduce((x,k)=>x?.[k],v);
  const imports=t=>Array.from(t.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
  const labels=t=>Array.from(t.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
  const qualify=(n,ns)=>n.startsWith(ns+".")?n:ns+"."+n;
  const overlay=doc(input.shared.overlay),table=doc(input.shared.source_table);
  const actual=doc(input.shared.actual58),base=doc(input.shared.base_graph);
  const actualBy=new Map(actual.providers.map(r=>[r.module,r]));
  const baseBy=new Map(base.modules.map(r=>[r.module,r]));
  const replacementBy=new Map(overlay.source_replacements.map(r=>[r.module,r]));
  const knownAPIs=new Map(input.subjects.map(s=>[s.module,doc(s.API)]));
  for(const p of input.shared.Contact_APIs){const a=doc(p);knownAPIs.set(a.subject.module,a);}
  const allSourcePins=new Map(Array.from(knownAPIs,([m,a])=>[m,a.subject.source]));
  for(const p of input.attachments)raw(p);
  const contactPeer=doc(input.shared.Contact_peer);
  check("boundary","closed-contact-peer",contactPeer.findings?.length===0||contactPeer.findings===0);
  check("boundary","overlay-source-table",pinEq(overlay.source_table,input.shared.source_table));
  check("boundary","base-graph",pinEq(overlay.base_current_graph,input.shared.base_graph));
  check("boundary","base-owner",pinEq(overlay.base_owner,input.shared.base_owner));
  check("boundary","prior-adoption",pinEq(overlay.native_boundary.adoption34,input.shared.adoption34));
  check("boundary","prior-context",pinEq(overlay.native_boundary.current960,input.shared.current960));
  check("boundary","prior-pool",pinEq(overlay.native_boundary.actual58,input.shared.actual58));
  check("boundary","adoption-pending",overlay.adoption36.status==="PENDING_ROOT");
  check("boundary","no-credited-admission",overlay.adoption36.new_admissions===0);
  check("boundary","no-execution",Object.values(overlay.execution).every(x=>x===0));
  check("boundary","six-distinct-subjects",input.subjects.length===6&&new Set(input.subjects.map(s=>s.module)).size===6);
  check("boundary","selected-five-future-one",input.subjects.filter(s=>s.scope!=="OUTSIDE_FIXED37").length===5&&input.subjects.filter(s=>s.scope==="OUTSIDE_FIXED37").length===1);
  const std=doc(input.shared.standard);
  for(const c of std.contracts){
    check("standard",c.name||c.declaration,raw(c.source).slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    if(c.declaration_identity)check("standard",(c.name||c.declaration)+"-identity",pinEq(H.textPin(c.full_declaration),c.declaration_identity));
  }
  check("standard","exact-natural-quotient-nonnegative",std.contracts.some(c=>c.full_declaration==="theorem ofNat_nonneg (n : Nat) : 0 ≤ (n : Int) := ⟨_⟩"));
  for(const s of input.subjects){
    const b=raw(s.prior_source),n=raw(s.source),driver=raw(s.driver),inv=doc(s.inverse),old=doc(s.prior_API),a=doc(s.API),peer=doc(s.prior_peer),l=s.label;
    check("subject",l+"-source",pinEq(a.subject.source,s.source)&&a.whole_source_utf8===n);
    check("subject",l+"-driver",pinEq(a.subject.driver,s.driver)&&a.complete_public_type_driver.whole_utf8===driver);
    check("subject",l+"-module",a.subject.module===s.module&&old.subject.module===s.module);
    check("subject",l+"-historical-source",pinEq(old.subject.source,s.prior_source)&&old.whole_source_utf8===b);
    check("subject",l+"-old-driver",pinEq(old.subject.driver,s.driver)&&old.complete_public_type_driver.whole_utf8===driver);
    check("subject",l+"-closed-prior",/CLOSED/.test(peer.status)&&pinEq(peer.subject.source,s.prior_source)&&pinEq(peer.subject.driver,s.driver)&&pinEq(peer.subject.API,s.prior_API));
    check("subject",l+"-history-reference",pinEq(a.historical_API,s.prior_API)&&pinEq(a.historical_source,s.prior_source));
    check("subject",l+"-whole-inverse-ref",pinEq(a.whole_source_inverse,s.inverse));
    check("inverse",l+"-before",inv.whole_before_utf8===b&&pinEq(inv.before_source,s.prior_source));
    check("inverse",l+"-after",inv.whole_after_utf8===n&&pinEq(inv.after_source,s.source));
    check("inverse",l+"-driver",pinEq(inv.unchanged_driver,s.driver));
    check("inverse",l+"-regions-exact",eq(inv.regions.map(r=>({before:r.before,after:r.after})),s.expected_regions));
    let forward=b, cumulative=0;const rs=[];
    for(let i=0;i<inv.regions.length;i++){
      const r=inv.regions[i],pos=r.start_utf16;
      check("inverse",l+"-forward-region-"+i,forward.slice(pos,pos+r.before.length)===r.before);
      rs.push({...r,original_start:pos-cumulative});
      forward=forward.slice(0,pos)+r.after+forward.slice(pos+r.before.length);
      cumulative+=r.after.length-r.before.length;
    }
    check("inverse",l+"-whole-forward",forward===n);
    let backward=n;
    for(let i=inv.regions.length-1;i>=0;i--){
      const r=inv.regions[i],pos=r.start_utf16;
      check("inverse",l+"-reverse-region-"+i,backward.slice(pos,pos+r.after.length)===r.after);
      backward=backward.slice(0,pos)+r.before+backward.slice(pos+r.after.length);
    }
    check("inverse",l+"-whole-reverse",backward===b);
    check("source",l+"-imports-literal",eq(imports(n),imports(b)));
    check("source",l+"-lexical-scope-literal",eq(n.match(/^(?:namespace|end|open|noncomputable section).*$/gm),b.match(/^(?:namespace|end|open|noncomputable section).*$/gm)));
    const ods=old.own_declarations,nds=a.own_declarations;
    check("declarations",l+"-declaration-order",eq(nds.map(d=>d.name),ods.map(d=>d.name)));
    check("declarations",l+"-expected-count",nds.length===s.expected_counts.declarations);
    let changed=0,unchanged=0;const currentDerived=[];
    const shift=x=>rs.reduce((v,r)=>v+(r.original_start+r.before.length<=x?r.after.length-r.before.length:0),x);
    for(let i=0;i<ods.length;i++){
      const o=ods[i],d=nds[i],start=shift(o.source_start_utf16),end=shift(o.source_end_utf16);
      check("declarations",l+"-"+i+"-old-full-slice",b.slice(o.source_start_utf16,o.source_end_utf16)===o.full_declaration);
      check("declarations",l+"-"+i+"-current-full-slice",n.slice(start,end)===d.full_declaration&&d.source_start_utf16===start&&d.source_end_utf16===end);
      check("declarations",l+"-"+i+"-header-literal",d.full_header===o.full_header&&d.full_type===o.full_type&&eq(d.binders,o.binders)&&d.return_type===o.return_type);
      check("declarations",l+"-"+i+"-source-owner",pinEq(d.source,s.source));
      const hs=shift(o.source_header_start_utf16??o.source_start_utf16),he=shift(o.source_header_end_utf16??(o.source_start_utf16+o.full_header.length));
      check("declarations",l+"-"+i+"-header-extent",d.source_header_start_utf16===hs&&d.source_header_end_utf16===he&&n.slice(hs,he)===o.full_header);
      check("declarations",l+"-"+i+"-identity",pinEq(H.textPin(d.full_declaration),d.declaration_identity)&&pinEq(H.textPin(d.full_header),d.header_identity));
      const inside=rs.filter(r=>r.original_start>=o.source_start_utf16&&r.original_start+r.before.length<=o.source_end_utf16);
      check("declarations",l+"-"+i+"-no-header-edit",inside.every(r=>r.original_start>=o.source_start_utf16+o.full_header.length));
      if(inside.length){changed++;let expected=o.full_declaration;for(const r of inside.slice().reverse()){const p=r.original_start-o.source_start_utf16;expected=expected.slice(0,p)+r.after+expected.slice(p+r.before.length);}check("declarations",l+"-"+i+"-only-approved-body-delta",expected===d.full_declaration);}
      else{unchanged++;check("declarations",l+"-"+i+"-body-literal",d.full_declaration===o.full_declaration);}
      currentDerived.push({name:d.name,visibility:d.visibility,source:s.source,source_start_utf16:start,source_end_utf16:end,source_header_start_utf16:hs,source_header_end_utf16:he,header_identity:d.header_identity,declaration_identity:d.declaration_identity,changed:inside.length>0});
    }
    check("declarations",l+"-changed-count",changed===s.expected_counts.changed);
    check("declarations",l+"-unchanged-count",unchanged===s.expected_counts.declarations-s.expected_counts.changed);
    const declDoc=doc(a.declaration_document),typeDoc=doc(a.public_type_document),closureDoc=doc(a.complete_source_closure_document);
    check("documents",l+"-declarations",eq(declDoc.declarations,nds)&&pinEq(declDoc.source,s.source)&&declDoc.count===nds.length);
    check("documents",l+"-types",eq(typeDoc.public_types,a.public_types)&&pinEq(typeDoc.source,s.source)&&pinEq(typeDoc.driver,s.driver));
    check("documents",l+"-closure",eq(closureDoc,a.complete_source_closure));
    check("types",l+"-type-order",eq(a.public_type_order,old.public_type_order)&&a.public_types.length===s.expected_counts.types);
    check("types",l+"-driver-complete-literal",pinEq(a.complete_public_type_driver.source,old.complete_public_type_driver.source)&&a.complete_public_type_driver.whole_utf8===old.complete_public_type_driver.whole_utf8&&a.complete_public_type_driver.examples.every((e,i)=>e===a.public_types[i].full_imported_example)&&(old.complete_public_type_driver.examples===undefined||eq(a.complete_public_type_driver.examples,old.complete_public_type_driver.examples))&&a.complete_public_type_driver.public_type_count===a.public_types.length&&a.complete_public_type_driver.source_executed===false);
    for(let i=0;i<a.public_types.length;i++){
      const t=a.public_types[i],o=old.public_types[i],d=at(a,t.api_declaration_locator);
      check("types",l+"-"+i+"-literal",t.name===(o.name??o.declaration_name)&&t.qualified_name===o.qualified_name&&t.full_type===(o.full_type??o.complete_source_type)&&t.full_header===(o.full_header??o.complete_source_header)&&t.full_imported_example===(o.full_imported_example??o.complete_imported_example));
      check("types",l+"-"+i+"-owners",pinEq(t.source,s.source)&&pinEq(t.driver,s.driver));
      check("types",l+"-"+i+"-declaration",!!d&&d.name===t.name&&d.full_header===t.full_header&&d.full_type===t.full_type&&d.source_start_utf16===t.source_start_utf16&&d.source_end_utf16===t.source_end_utf16);
      check("types",l+"-"+i+"-header",n.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.full_header);
      check("types",l+"-"+i+"-driver-slice",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
      check("types",l+"-"+i+"-example-identity",pinEq(H.textPin(t.full_imported_example),t.example_identity));
    }
    const audits=a.ordered_qualified_audits;
    check("audits",l+"-old-ordered-audits",eq(a.ordered_audits,old.ordered_audits));
    check("audits",l+"-source",eq(labels(n).map(x=>qualify(x,a.subject.namespace)),audits));
    check("audits",l+"-driver",eq(labels(driver).map(x=>qualify(x,a.subject.namespace)),audits)&&audits.length===s.expected_counts.audits);
    check("audits",l+"-driver-metadata",eq(a.complete_public_type_driver.ordered_audits,audits));
    check("contracts",l+"-historical-contracts-literal",eq(a.direct_defining_contracts,old.direct_defining_contracts));
    const overrides=a.current_defining_contract_overrides.contracts;
    for(let i=0;i<overrides.length;i++){
      const c=overrides[i],owner=knownAPIs.get(c.module),currentRaw=raw(c.source),d=owner?.own_declarations.find(x=>x.name===c.name);
      check("contracts",l+"-"+i+"-current-owner",!!owner&&pinEq(c.source,owner.subject.source));
      check("contracts",l+"-"+i+"-current-body",currentRaw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&d?.full_declaration===c.full_declaration);
      check("contracts",l+"-"+i+"-current-header",d?.full_header===c.full_header&&currentRaw.slice(c.source_header_start_utf16,c.source_header_end_utf16)===c.full_header);
      check("contracts",l+"-"+i+"-identity",pinEq(H.textPin(c.full_header),c.header_identity)&&pinEq(H.textPin(c.full_declaration),c.declaration_identity));
    }
    const closure=a.complete_source_closure,rows=closure.modules,priorRows=old.complete_source_closure.modules,priorBy=new Map(priorRows.map(r=>[r.module,r]));
    const top=closure.topological_order,positions=new Map(top.map((m,i)=>[m,i]));
    check("closure",l+"-module-set",rows.length===priorRows.length&&eq(rows.map(r=>r.module).slice().sort(),priorRows.map(r=>r.module).slice().sort()));
    check("closure",l+"-topology-domain",new Set(top).size===rows.length&&eq(top.slice().sort(),rows.map(r=>r.module).slice().sort()));
    let qualified=0,pending=0,objectBytes=0;
    for(let i=0;i<rows.length;i++){
      const r=rows[i],oldRow=priorBy.get(r.module),rp=replacementBy.get(r.module);
      check("closure",l+"-"+i+"-imports",eq(r.imports,oldRow?.imports));
      check("closure",l+"-"+i+"-topological-parents",(r.imports||[]).every(m=>!m.startsWith("P196.")||(positions.has(m)&&positions.get(m)<positions.get(r.module))));
      if(r.object){
        qualified++;objectBytes+=r.object.bytes;const p=actualBy.get(r.module);
        check("closure",l+"-"+i+"-qualified-authority",!!p&&pinEq(r.source,p.source)&&pinEq(r.object,p.object));
        check("closure",l+"-"+i+"-old-object-scope",pinEq(r.source,oldRow.source)&&pinEq(r.object,oldRow.object)&&r.status==="QUALIFIED_SAVED_PROVIDER");
      }else{
        pending++;
        const expected=rp?.source||baseBy.get(r.module)?.source||oldRow?.source;
        check("closure",l+"-"+i+"-pending-source",pinEq(r.source,expected));
        check("closure",l+"-"+i+"-pending-status",r.status!=="QUALIFIED_SAVED_PROVIDER"&&!actualBy.has(r.module));
        if(knownAPIs.has(r.module))check("closure",l+"-"+i+"-source-imports",eq(r.imports,imports(raw(knownAPIs.get(r.module).subject.source))));
      }
      if(r.historical_API_module)check("closure",l+"-"+i+"-historical-locator",pinEq(r.historical_API_module.API,s.prior_API)&&at(old,r.historical_API_module.path)?.module===r.module);
    }
    check("closure",l+"-counts",closure.counts.modules===rows.length&&closure.counts.qualified_providers===qualified&&closure.counts.pending_parent_sources===pending-1&&closure.counts.own_uncompiled===1&&closure.counts.qualified_object_bytes===objectBytes);
    check("closure",l+"-API-counts",eq(a.counts.current_closure,closure.counts));
    const own=rows.find(r=>r.module===s.module);
    check("closure",l+"-own-uncompiled",pinEq(own.source,s.source)&&!own.object&&own.status==="OWN_SOURCE_ONLY_DELTA_PEER_PENDING");
    for(const p of a.current_parent_API_resolution){
      const owner=knownAPIs.get(p.module);const ownerRef=input.subjects.find(x=>x.module===p.module)?.API||input.shared.Contact_APIs.find(x=>pinEq(x,p.API));
      check("parents",l+"-"+p.module,!!owner&&pinEq(p.source,owner.subject.source)&&pinEq(p.API,ownerRef));
    }
    check("boundary",l+"-overlay",pinEq(a.current_source_owner_overlay,input.shared.overlay));
    check("boundary",l+"-same-58",pinEq(a.current_authority.actual58,input.shared.actual58));
    check("boundary",l+"-same-960",pinEq(a.current_authority.current960,input.shared.current960));
    check("boundary",l+"-same-adoption",pinEq(a.current_authority.adoption34,input.shared.adoption34));
    check("boundary",l+"-pending36",a.current_authority.original36_final_adoption==="PENDING_ROOT"&&a.original36_boundary.complete_adoption==="PENDING_ROOT");
    check("boundary",l+"-no-subject-failure",a.proof_delta.native_failure_claimed===false&&a.original36_boundary.subject_status==="UNINVOKED_PREVENTIVE");
    check("boundary",l+"-no-execution",Object.values(a.execution).every(v=>v===0));
    check("boundary",l+"-scope",s.scope==="OUTSIDE_FIXED37"?a.selection_scope==="OUTSIDE_FIXED37_SOURCE_ONLY":a.selection_scope==="ALREADY_SELECTED_FIXED37_MODULE_FRESH_PROOF_SOURCE_ONLY");
    check("boundary",l+"-Contact-peer",pinEq(a.closed_contact_pair_peer,input.shared.Contact_peer));
    const overlayRow=replacementBy.get(s.module);
    check("boundary",l+"-overlay-row",pinEq(overlayRow.source,s.source)&&pinEq(overlayRow.prior_source,s.prior_source)&&pinEq(overlayRow.driver,s.driver)&&pinEq(overlayRow.whole_inverse,s.inverse));
    summaries.push({label:l,module:s.module,source:s.source,driver:s.driver,API:s.API,scope:s.scope,declarations:nds.length,changed_declarations:changed,unchanged_declarations:unchanged,public_types:a.public_types.length,ordered_audits:audits.length,contracts:old.direct_defining_contracts.count,current_contract_overrides:overrides.length,closure:closure.counts,source_delta_bytes:s.source.bytes-s.prior_source.bytes});
    derived.push({label:l,module:s.module,declarations:currentDerived,regions:rs.map(r=>({start_utf16:r.start_utf16,original_start_utf16:r.original_start,before_identity:H.textPin(r.before),after_identity:H.textPin(r.after)}))});
  }
  const total=k=>summaries.reduce((a,s)=>a+s[k],0);
  check("totals","declarations44",total("declarations")===44);
  check("totals","changed7",total("changed_declarations")===7);
  check("totals","unchanged37",total("unchanged_declarations")===37);
  check("totals","types19",total("public_types")===19);
  check("totals","audits16",total("ordered_audits")===16);
  check("totals","contracts208",total("contracts")===208);
  check("totals","source-delta314",total("source_delta_bytes")===314);
  return {schema:"P196_ORIGINAL36_PREVENTIVE_SIX_DISTINCT_CHECKS_V1",comparisons,groups,findings,subjects:summaries,derived_expectations:derived,unique_text_inputs:checked.size,execution:{source:0,type:0,native:0,provider:0,endpoint:0,ref:0}};
}
