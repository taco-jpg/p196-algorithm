function checkScalarCoreBoundary(I,H) {
  const checks=[], ck=(name,ok)=>checks.push({name,ok:ok===true});
  const eq=H.equal,pin=H.textPin,B=s=>H.utf8(s).length,norm=s=>s.replace(/\s+/g,"");
  const parse=s=>H.contractDeclarations(s);
  const read=(w,label)=>{ck(label+".whole",eq(pin(w.raw),w.pin));return JSON.parse(w.raw);};
  ck("schema",I.schema==="P196_SCALAR_CORE_BOUNDARY_STATIC_INPUT_V1");
  for(const k of ["source","driver"]){
    ck(k+".whole",eq(pin(I[k].raw),I[k].pin));
    ck(k+".subject",eq(I.subject[k],I[k].pin));
  }
  for(const[k,d]of Object.entries(I.docs)){
    ck("document."+k,eq(pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]));
    ck("document.subject."+k,eq(d.subject||(k==="WORK"?{module:d.module,source:d.source,driver:d.driver}:null),I.subject));
  }
  const own=parse(I.source.raw),decls=I.docs.DECLARATIONS.declarations,pubs=own.filter(d=>!d.private),types=I.docs.TYPES.types;
  ck("six_declarations_four_private_two_public",own.length===6&&own.filter(d=>d.private).length===4&&pubs.length===2);
  ck("declarations.exact_count",decls.length===6);
  for(let i=0;i<own.length;i++){
    const a=own[i],d=decls[i];
    ck("decl.name."+i,a.name===d.name);
    ck("decl.header."+a.name,a.full_header===d.full_header);
    ck("decl.body."+a.name,a.full_declaration===d.full_declaration);
    ck("decl.source."+a.name,eq(d.source,I.source.pin));
    ck("decl.extent."+a.name,a.source_start_utf16===d.source_start_utf16&&a.source_end_utf16===d.source_end_utf16);
    ck("decl.bytes."+a.name,B(I.source.raw.slice(0,a.source_start_utf16))===d.source_start_byte&&B(I.source.raw.slice(0,a.source_end_utf16))===d.source_end_byte);
    ck("decl.header_identity."+a.name,eq(pin(d.full_header),d.header_identity));
    ck("decl.body_identity."+a.name,eq(pin(d.full_declaration),d.declaration_identity));
    ck("decl.visibility."+a.name,d.private===a.private);
  }
  const exs=[...I.driver.raw.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*(P196\.[A-Za-z0-9_.]+)/g)];
  ck("two_complete_driver_examples",exs.length===2&&types.length===2);
  for(let i=0;i<types.length;i++){
    const t=types[i],d=pubs[i],e=exs[i];
    ck("type.name."+i,t.name===d.name&&t.qualified_name===I.subject.module+"."+d.name);
    ck("type.source."+i,eq(t.source,I.source.pin));
    ck("type.header."+i,t.complete_source_header===d.full_header);
    ck("type.source_type."+i,t.complete_source_type===H.typeFromHeader(d.full_header));
    ck("type.quantified_equality."+i,norm(t.complete_source_type)===norm(t.complete_imported_type));
    ck("type.driver_type."+i,e&&e[1].trim()===t.complete_imported_type);
    ck("type.driver_term."+i,e&&e[2]===t.qualified_name);
    ck("type.example."+i,e&&e[0]===t.complete_imported_example);
    ck("type.driver_extent."+i,e&&e.index===t.driver_start_utf16&&e.index+e[0].length===t.driver_end_utf16);
    ck("type.source_extent."+i,t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16);
    ck("type.source_bytes."+i,t.source_start_byte===B(I.source.raw.slice(0,d.source_start_utf16))&&t.source_end_byte===B(I.source.raw.slice(0,d.source_end_utf16)));
    ck("type.identities."+i,eq(pin(t.complete_imported_type),t.type_identity)&&eq(pin(t.complete_imported_example),t.example_identity));
  }
  const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
  const expectedAudits=pubs.map(d=>I.subject.module+"."+d.name);
  ck("source.ordered_two_audits",eq(audits(I.source.raw),expectedAudits));
  ck("driver.ordered_two_audits",eq(audits(I.driver.raw),expectedAudits));
  ck("types.ordered_two_audits",eq(I.docs.TYPES.ordered_axiom_audits,expectedAudits));
  ck("driver.complete_text",I.docs.TYPES.full_driver_utf8===I.driver.raw);
  ck("driver.namespace",I.driver.raw.includes("open DecimalDigits DecimalQuantitativeMass"));
  ck("source.no_private_import",!/\bwidth_foldPrefix\b/.test(H.maskLean(I.source.raw)));
  ck("source.no_proof_placeholder",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(H.maskLean(I.source.raw).replace(/#print axioms[^\n]*/g,"")));
  const A={};for(const[k,w]of Object.entries(I.authority_records)){A[k]=read(w,"authority."+k);ck("authority.pin."+k,eq(w.pin,I.authority[k]));}
  ck("authority214.provider_count",A.providers.providers.length===214&&A.providers.counts.providers===214);
  ck("authority1163.current_count",A.current.count===1163);
  ck("authority42.ratified",A.ratification.status==="ROOT_RATIFIED_ACTUAL42_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL211");
  ck("authority.ratification.providers",eq(A.ratification.providers,I.authority.providers));
  ck("authority.ratification.current",eq(A.ratification.current,I.authority.current));
  ck("authority.ratification.adoption",eq(A.ratification.adoption,I.authority.adoption));
  const C=I.docs.CLOSURE,nodes=C.nodes,nodeMap=new Map(nodes.map(n=>[n.module,n]));
  ck("closure.current_authority",eq(C.current_authority,I.authority));
  ck("closure.counts",nodes.length===46&&C.counts.qualified===41&&C.counts.pending===4&&C.counts.own===1);
  ck("closure.root",C.root===I.subject.module);
  ck("closure.unique_modules",nodeMap.size===nodes.length);
  ck("closure.topological_order",eq(C.topological_order,nodes.map(n=>n.module)));
  const expectedEdges=[],expectedStandard=[];
  let qualified=0,pending=0;
  for(let i=0;i<nodes.length;i++){
    const n=nodes[i],q=n.qualification;
    ck("node.index."+n.module,n.index===i);
    ck("node.whole."+n.module,eq(pin(n.full_source_utf8),n.source));
    const imports=[...n.full_source_utf8.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
    ck("node.imports."+n.module,eq(n.imports,imports));
    for(const to of imports){
      if(nodeMap.has(to)){expectedEdges.push({from:n.module,to});ck("node.order."+n.module+"->"+to,nodeMap.get(to).index<i);}
      else {expectedStandard.push({from:n.module,to});ck("node.standard_only."+n.module+"->"+to,!to.startsWith("P196."));}
    }
    if(q.status==="QUALIFIED_ACTUAL214"){
      qualified++;const row=A.providers.providers[q.provider_index];
      ck("qualified.row."+n.module,!!row&&row.module===n.module&&q.path==="providers["+q.provider_index+"]");
      ck("qualified.source."+n.module,!!row&&eq(row.source,n.source)&&eq(q.source,n.source));
      ck("qualified.object."+n.module,!!row&&eq(row.object,q.object)&&eq(n.object,row.object));
      ck("qualified.authority."+n.module,eq(q.authority,I.authority.providers));
    } else if(n.module===I.subject.module){
      ck("own.source_and_driver",eq(n.source,I.source.pin)&&eq(q.driver,I.driver.pin));
      ck("own.uncompiled",q.status==="SOURCE_ONLY_UNCOMPILED"&&n.object===null);
    } else {
      pending++;const p=I.parents[n.module];
      ck("pending.parent_exists."+n.module,!!p);
      ck("pending.source."+n.module,!!p&&eq(p.source.pin,n.source));
      ck("pending.API."+n.module,!!p&&eq(p.API.pin,n.source_API)&&eq(p.API.pin,q.source_API));
      ck("pending.peer."+n.module,!!p&&eq(p.peer.pin,n.source_peer)&&eq(p.peer.pin,q.source_peer));
      ck("pending.no_object."+n.module,n.object===null&&q.object===null&&q.status==="REVIEWED_SOURCE_ONLY_PENDING_NATIVE");
    }
  }
  ck("closure.qualified41_pending4",qualified===41&&pending===4);
  ck("closure.complete_project_edges",eq(C.edges,expectedEdges)&&expectedEdges.length===62);
  ck("closure.complete_standard_edges",eq(C.standard_edges,expectedStandard)&&expectedStandard.length===2);
  ck("closure.own_whole_source",nodeMap.get(I.subject.module).full_source_utf8===I.source.raw);
  const parentData={};
  for(const[module,p]of Object.entries(I.parents)){
    ck("parent.source.whole."+module,eq(pin(p.source.raw),p.source.pin));
    ck("parent.driver.whole."+module,eq(pin(p.driver.raw),p.driver.pin));
    const api=read(p.API,"parent.API."+module),peer=read(p.peer,"parent.peer."+module),cl=read(p.closure,"parent.closure."+module);
    parentData[module]={api,peer,cl};
    ck("parent.API.subject."+module,api.subject.module===module&&eq(api.subject.source,p.source.pin)&&eq(api.subject.driver,p.driver.pin));
    ck("parent.API.source_text."+module,(api.full_source_utf8||api.subject.full_source_utf8)===p.source.raw);
    ck("parent.API.driver_text."+module,api.complete_public_type_driver.full_driver_utf8===p.driver.raw);
    ck("parent.peer.subject."+module,peer.subject.module===module&&eq(peer.subject.source,p.source.pin)&&eq(peer.subject.driver,p.driver.pin)&&eq(peer.subject.API,p.API.pin));
    ck("parent.peer.closed."+module,peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&Array.isArray(peer.findings)&&peer.findings.length===0);
    const cp=api.dependency_closure.document||api.dependency_closure;
    ck("parent.closure.pin."+module,eq(cp,p.closure.pin));
    ck("parent.closure.root."+module,cl.root===module);
    ck("parent.relation_complete."+module,eq(p.relation.source,p.source.pin)&&eq(p.relation.driver,p.driver.pin)&&eq(p.relation.API,p.API.pin)&&eq(p.relation.peer,p.peer.pin)&&eq(p.relation.closure,p.closure.pin));
    for(const pn of cl.nodes){
      const cn=nodeMap.get(pn.module);
      ck("parent.node."+module+"->"+pn.module,!!cn&&eq(cn.source,pn.source)&&cn.full_source_utf8===pn.full_source_utf8);
      if(pn.object){const idx=A.providers.providers.findIndex(r=>r.module===pn.module);ck("parent.retained_object."+module+"->"+pn.module,idx>=0&&eq(A.providers.providers[idx].object,pn.object));}
    }
  }
  for(const[k,doc]of [["CONTRACTS",I.docs.CONTRACTS],["SDK",I.docs.SDK]]){
    const owners=new Map(doc.whole_sources.map(o=>[o.module,o]));
    ck(k+".unique_owners",owners.size===doc.whole_sources.length);
    for(const o of doc.whole_sources){
      ck(k+".owner.identity."+o.module,eq(pin(o.full_source_utf8),o.source));
      if(k==="CONTRACTS"){const n=nodeMap.get(o.module);ck(k+".owner.cone."+o.module,!!n&&n.full_source_utf8===o.full_source_utf8&&eq(n.source,o.source));}
      else ck(k+".owner.official."+o.module,/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(o.official_url));
    }
    for(let i=0;i<doc.contracts.length;i++){
      const c=doc.contracts[i],o=owners.get(c.module);
      ck(k+".index."+c.qualified_name,c.index===i);
      ck(k+".source."+c.qualified_name,!!o&&eq(o.source,c.source));
      ck(k+".slice."+c.qualified_name,!!o&&o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
      ck(k+".bytes."+c.qualified_name,!!o&&B(o.full_source_utf8.slice(0,c.source_start_utf16))===c.source_start_byte&&B(o.full_source_utf8.slice(0,c.source_end_utf16))===c.source_end_byte);
      ck(k+".header."+c.qualified_name,c.full_declaration.startsWith(c.full_header));
      ck(k+".header_identity."+c.qualified_name,eq(pin(c.full_header),c.header_identity));
      ck(k+".declaration_identity."+c.qualified_name,eq(pin(c.full_declaration),c.declaration_identity));
      if(k==="CONTRACTS")ck(k+".qualification."+c.qualified_name,eq(c.current_qualification,nodeMap.get(c.module).qualification));
    }
  }
  ck("CONTRACTS.count43_owners13",I.docs.CONTRACTS.contracts.length===43&&I.docs.CONTRACTS.whole_sources.length===13);
  const privateContracts=I.docs.CONTRACTS.contracts.filter(c=>c.private);
  ck("CONTRACTS.private_defining_only",privateContracts.length===1&&privateContracts[0].qualified_name==="P196.OriginalMotifScalarCoreProjection.coreCenter"&&privateContracts[0].visibility==="PRIVATE_DEFINITIONAL_DEPENDENCY_ONLY");
  ck("SDK.count41_owners9",I.docs.SDK.contracts.length===41&&I.docs.SDK.whole_sources.length===9);
  for(const g of I.docs.SDK.generated_declaration_bindings){const c=I.docs.SDK.contracts[g.contract_index];ck("SDK.generated."+g.name,!!c&&c.qualified_name===g.owner&&eq(c.source,g.source)&&c.full_header===g.owner_header);}
  for(const o of I.docs.SDK.default_import_route.whole_route_sources)ck("SDK.default_route."+o.module,eq(pin(o.full_source_utf8),o.source));
  ck("SDK.Omega.retained",I.docs.SDK.omega.release==="Lean v4.19.0"||/4\.19\.0/.test(JSON.stringify(I.docs.SDK.omega.release)));
  for(const a of I.docs.REUSE.adapters){const n=nodeMap.get(a.donor_module),d=decls.find(d=>d.name===a.name);ck("reuse.local."+a.name,!!d&&eq(a.local,d));ck("reuse.whole."+a.name,!!n&&eq(a.donor_source,n.source));ck("reuse.literal."+a.name,!!n&&n.full_source_utf8.slice(a.donor_start_utf16,a.donor_end_utf16)===a.full_declaration&&d.full_declaration===a.full_declaration);ck("reuse.qualified."+a.name,!!n&&n.qualification.status==="QUALIFIED_ACTUAL214"&&eq(a.qualification,n.qualification));ck("reuse.identity."+a.name,eq(pin(a.full_declaration),a.identity));}
  ck("reuse.two_literal_two_new",I.docs.REUSE.adapters.length===2&&I.docs.REUSE.new_private_conversion_lemmas.length===2);
  const inv={};for(const[k,w]of Object.entries(I.inverses))inv[k]=read(w,"inverse."+k);
  const ad=inv.addition;
  ck("addition.before.source",eq(pin(ad.before_source_utf8),ad.before.source));ck("addition.after.source",eq(pin(ad.after_source_utf8),ad.after.source));
  ck("addition.before.driver",eq(pin(ad.before_driver_utf8),ad.before.driver));ck("addition.after.driver",eq(pin(ad.after_driver_utf8),ad.after.driver));
  const ni=inv.driver_namespace;
  ck("namespace.before",eq(pin(ni.before.raw),ni.before.pin));ck("namespace.after",eq(pin(ni.after.raw),ni.after.pin));
  ck("namespace.forward",ni.before.raw.replace(ni.regions[0].before,ni.regions[0].after)===ni.after.raw);
  ck("namespace.reverse",ni.after.raw.replace(ni.regions[0].after,ni.regions[0].before)===ni.before.raw);
  ck("namespace.current_driver",ni.after.raw===I.driver.raw);
  const wi=inv.private_width;
  ck("width.before",eq(pin(wi.before.raw),wi.before.pin));ck("width.after",eq(pin(wi.after.raw),wi.after.pin));
  let f=wi.before.raw;for(const c of wi.changes)f=c.kind==="INSERT"?f.replace(c.anchor,c.inserted+c.anchor):f.replace(c.before,c.after);
  ck("width.forward",f===wi.after.raw&&f===I.source.raw);
  let r=wi.after.raw;for(const c of wi.changes.slice().reverse())r=c.kind==="INSERT"?r.replace(c.inserted,""):r.replace(c.after,c.before);
  ck("width.reverse",r===wi.before.raw);
  ck("history.chain_addition_to_namespace",eq(ad.after.source,ni.source)&&eq(ad.after.driver,ni.before.pin));
  ck("history.chain_namespace_to_width",eq(ni.source,wi.before.pin)&&eq(ni.after.pin,wi.driver));
  ck("history.public_headers_literal",pubs.every(p=>parse(ad.after_source_utf8).find(d=>d.name===p.name)?.full_header===p.full_header));
  const core=read(I.retained_source_type_core,"retained_source_type_core");
  ck("core_review.exact_subject",eq(core.subject,I.subject));
  ck("core_review.closed",core.status==="CLOSED_SOURCE_TYPE_CORE_PENDING_COMPLETE_API"&&core.findings.length===0&&core.static.comparisons===48);
  ck("core_review.eight_topics",core.mathematical_topics.length===8);
  ck("ownership.parent_authorship_disclosed",I.docs.WORK.ownership.source_author==="root"&&I.docs.WORK.ownership.reviewer_and_packet_author==="semantic_review"&&I.docs.WORK.ownership.parent_authorship_disclosure.includes("semantic_review authored FixedCaps"));
  ck("WORK.complete_source_driver",I.docs.WORK.full_source_utf8===I.source.raw&&I.docs.WORK.full_driver_utf8===I.driver.raw);
  ck("QUAL.current_authority",eq(I.docs.QUALIFICATION.current_authority,I.authority));
  ck("QUAL.41_plus4",I.docs.QUALIFICATION.qualified_imports.length===41&&I.docs.QUALIFICATION.pending_imports.length===4);
  ck("public.numeric_next_overflow",types[0].complete_source_type.includes("+ v.overflow"));
  ck("public.same_left_width",types[1].complete_source_type.includes("(hlen : b.left.length = a.left.length)"));
  ck("public.all_exponents",types[1].complete_source_type.includes("∀ k : Nat"));
  ck("proof.canonical_cap_lower_bounds",I.source.raw.includes("⟨_, _, _, _, _, hyl, hyu⟩")&&I.source.raw.includes("⟨_, _, _, _, _, hyl', hyu'⟩"));
  ck("proof.actual_positive_middle",I.source.raw.includes("consecutive_motif_numeric_step e v 1")&&I.source.raw.includes("have hL : 0 < ell"));
  ck("proof.actual_target_exponent",I.source.raw.includes("packs (1+e.added)")&&I.source.raw.includes("ell+v.overflow"));
  ck("scope.no_unproved_global_claim",I.docs.WORK.scope.full_return_existence===false&&I.docs.WORK.scope.safety_transfer===false&&I.docs.WORK.scope.actual196_ancestry===false&&I.docs.WORK.scope.all_S_cycle_exclusion===false);
  const findings=checks.filter(x=>!x.ok);
  return {schema:"P196_SCALAR_CORE_BOUNDARY_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"PASS_STATIC_IDENTITIES_ONLY",subject:I.subject,comparisons:checks.length,checks,findings,scope:"Pure whole-text/source/type/API-contract identity validation; no Lean elaboration or native qualification.",execution:{Lean:0,compiler:0,native:0,observer:0,adopter:0}};
}
