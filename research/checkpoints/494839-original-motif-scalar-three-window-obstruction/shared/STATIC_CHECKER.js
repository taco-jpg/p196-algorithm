function parseThreeAdapterExamples(raw,module,H) {
 const starts=[...raw.matchAll(/^example\b/gm)].map(m=>m.index);
 return starts.map((start,index)=>{
  let end=index+1<starts.length?starts[index+1]:raw.length;
  const command=raw.slice(start,end).search(/^#(?:print|check|eval)\b|^end(?:\s|$)/m);
  if(command>=0)end=start+command;
  while(end>start&&/\s/.test(raw[end-1]))end--;
  const full=raw.slice(start,end),at=full.lastIndexOf(":=");
  if(at<0)throw Error("missing example proof "+index);
  const header=full.slice(0,at).trimEnd(),proof=full.slice(at+2).trim();
  if(!/^[A-Za-z_][A-Za-z0-9_'.]*(?:\s|$)/.test(proof)||proof.includes(":="))throw Error("unexpected example proof "+index);
  const head=/^[A-Za-z_][A-Za-z0-9_'.]*/.exec(proof)[0];
  const constant=head.includes(".")?head:module+"."+head;
  if(!head.includes(".")&&!new RegExp("^open\\s+"+module.replace(/\./g,"\\.")+"(?:\\s|$)","m").test(raw))throw Error("missing opened driver namespace");
  const type=H.typeFromHeader("theorem __driver_type "+header.slice("example".length));
  return {index,full_type_utf8:type,constant,raw_constant:head,proof_expression_utf8:proof,full_header_utf8:header,full_example_utf8:full,start_utf16:start,end_utf16:end,start_byte:H.utf8(raw.slice(0,start)).length,end_byte:H.utf8(raw.slice(0,end)).length,presentation:header.slice("example".length).trimStart().startsWith(":")?"EXPLICIT_RESULT_TYPE":"EXPLICIT_BOUND_PARAMETERS"};
 });
}
function adapterTypePresentation(sourceType,example) {
 const norm=s=>s.replace(/\s/g,"");
 if(norm(sourceType)===norm(example.full_type_utf8))return {kind:"LITERAL_WHITESPACE_NORMALIZED_TYPE",verified:true};
 const arrow="(Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat → Nat";
 const dependent="∀ (e : Nat → Nat → Nat) (W : Nat → Nat)\n    (i T : Nat),\n    Nat";
 if(["physicalBlockPort","physicalSeam"].some(n=>example.constant.endsWith("."+n))&&norm(example.full_type_utf8)===norm(arrow)&&norm(sourceType)===norm(dependent))return {kind:"NONDEPENDENT_FORALL_TO_ARROW",verified:true,source_quantifiers:[{names:["e"],type:"Nat → Nat → Nat"},{names:["W"],type:"Nat → Nat"},{names:["i","T"],type:"Nat"}],result_type:"Nat",driver_arrow_utf8:arrow};
 return {kind:"TYPE_MISMATCH",verified:false};
}

function checkThreeAdapterPacket(I,H) {
 const checks=[],findings=[],eq=(name,a,b)=>{const r={name,pass:H.equal(a,b)};checks.push(r);if(!r.pass)findings.push(r);};
 for(const[k,w]of Object.entries(I))if(w?.pin&&typeof w.raw==="string")eq("whole."+k,H.textPin(w.raw),w.pin);
 const A=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),K=JSON.parse(I.SDK.raw),L=JSON.parse(I.closure.raw),Q=JSON.parse(I.qualification.raw),R=JSON.parse(I.reuse.raw);
 const ds=H.contractDeclarations(I.source.raw),pubs=ds.filter(d=>!d.private),norm=s=>s.replace(/\s/g,"");
 const providerDoc=JSON.parse(I.providers.raw),providers=providerDoc.providers,ledger=JSON.parse(I.current.raw);
 eq("subject.declarations",A.subject,{module:I.module,source:I.source.pin});
 eq("subject.types",T.subject,{module:I.module,source:I.source.pin,driver:I.driver.pin});
 eq("subject.contracts",C.subject,A.subject);eq("subject.closure",L.subject,T.subject);eq("subject.qualification",Q.subject,T.subject);eq("subject.reuse",R.subject,T.subject);
 eq("declarations.count",A.declarations.length,ds.length);eq("types.count",T.types.length,pubs.length);
 eq("source.no_admission",/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(I.source.raw)),false);
 eq("source.no_eval",/^#eval\b/m.test(H.maskLean(I.source.raw)),false);
 eq("driver.no_admission",/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(I.driver.raw)),false);
 const fullHead=d=>d.full_declaration.includes(" := by")?d.full_declaration.slice(0,d.full_declaration.indexOf(" := by")):d.full_header;
 for(let i=0;i<ds.length;i++){
  const d=ds[i],a=A.declarations[i],h=fullHead(d);
  eq("own."+i+".name",a.name,d.name);eq("own."+i+".source",a.source,I.source.pin);
  eq("own."+i+".declaration",a.full_declaration,d.full_declaration);eq("own."+i+".header",a.full_header,h);
  eq("own."+i+".extent_utf16",I.source.raw.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);
  eq("own."+i+".extent_bytes",[a.source_start_byte,a.source_end_byte],[H.utf8(I.source.raw.slice(0,a.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,a.source_end_utf16)).length]);
  eq("own."+i+".header_identity",a.header_identity,H.textPin(h));eq("own."+i+".declaration_identity",a.declaration_identity,H.textPin(a.full_declaration));
  eq("own."+i+".private",a.private,d.private);
 }
 const examples=parseThreeAdapterExamples(I.driver.raw,I.module,H);
 eq("driver.examples_count",examples.length,pubs.length);
 const sa=[...I.source.raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),da=[...I.driver.raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 eq("source.ordered_audits",sa,pubs.map(d=>d.name));eq("driver.ordered_audits",da,pubs.map(d=>I.module+"."+d.name));eq("types.ordered_audits",T.ordered_axiom_audits,da);
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],t=T.types[i],h=fullHead(d),ex=examples[i];
  eq("public."+i+".name",t.name,d.name);eq("public."+i+".header",t.full_header,h);
  eq("public."+i+".quantified",t.full_quantified_type,H.typeFromHeader(h));eq("public."+i+".driver_type",adapterTypePresentation(t.full_quantified_type,ex).verified,true);
  eq("public."+i+".constant",ex.constant,I.module+"."+d.name);eq("public."+i+".source",t.source,I.source.pin);eq("public."+i+".presentation",t.driver_type_presentation,adapterTypePresentation(t.full_quantified_type,ex));eq("public."+i+".example_record",t.driver_example,ex);
  eq("public."+i+".header_slice",I.source.raw.slice(t.source_start_utf16,t.source_end_utf16),h);
  eq("public."+i+".bytes",[t.source_start_byte,t.source_end_byte],[H.utf8(I.source.raw.slice(0,t.source_start_utf16)).length,H.utf8(I.source.raw.slice(0,t.source_end_utf16)).length]);
  eq("public."+i+".driver_slice",I.driver.raw.slice(t.driver_example.start_utf16,t.driver_example.end_utf16),t.driver_example.full_example_utf8);
 }
 eq("driver.complete_text",T.complete_driver_utf8,I.driver.raw);
 for(const w of I.owner_sources)eq("owner."+w.module,H.textPin(w.raw),w.pin);
 for(const c of C.contracts){
  const w=I.owner_sources.find(w=>w.module===c.module);eq("contract."+c.qualified_name+".owner",c.source,w.pin);
  const d=H.contractDeclarations(w.raw).find(d=>d.name===c.name);
  eq("contract."+c.qualified_name+".declaration",c.full_declaration,d.full_declaration);
  eq("contract."+c.qualified_name+".header",c.full_header,fullHead(d));eq("contract."+c.qualified_name+".public",c.private,false);
  eq("contract."+c.qualified_name+".extent",w.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
 }
 for(const o of K.whole_sources)eq("SDK.owner."+o.module,H.textPin(o.full_source_utf8),o.source);
 for(const c of K.contracts){
  const o=K.whole_sources.find(o=>o.source.git_blob===c.source.git_blob);
  eq("SDK."+c.index+".slice",o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq("SDK."+c.index+".bytes",[c.source_start_byte,c.source_end_byte],[H.utf8(o.full_source_utf8.slice(0,c.source_start_utf16)).length,H.utf8(o.full_source_utf8.slice(0,c.source_end_utf16)).length]);
  eq("SDK."+c.index+".header_identity",H.textPin(c.full_header),c.header_identity);eq("SDK."+c.index+".declaration_identity",H.textPin(c.full_declaration),c.declaration_identity);
 }
 for(const g of K.generated_declaration_bindings){const c=K.contracts[g.contract_index];eq("generated."+g.name+".owner",g.source,c.source);}
 eq("SDK.version",K.release,"Lean v4.19.0");
 eq("authority.providers",I.authority.providers,I.providers.pin);eq("authority.current",I.authority.current,I.current.pin);
 eq("authority.count",providers.length,233);eq("closure.authority",L.current_authority,I.authority);eq("qualification.authority",Q.authority,I.authority);
 eq("own.unconsumed",ledger.excluded_source_ids.includes(I.source.pin.git_blob),false);
 const all=new Map([...I.owner_sources,{module:I.module,pin:I.source.pin,raw:I.source.raw}].map(w=>[w.module,w]));
 const expectedEdges=[],expectedStandard=[];
 for(const n of L.nodes){
  const w=all.get(n.module);eq("closure."+n.module+".source",n.source,w.pin);eq("closure."+n.module+".whole",n.full_source_utf8,w.raw);
  const imports=[...w.raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);eq("closure."+n.module+".imports",n.imports,imports);
  for(const imp of imports)(imp.startsWith("P196.")?expectedEdges:expectedStandard).push({from:n.module,to:imp});
  if(n.status==="ACTUAL233_QUALIFIED"){eq("closure."+n.module+".row",n.provider_row,providers[n.provider_index]);eq("closure."+n.module+".qualified_source",n.source,n.provider_row.source);eq("closure."+n.module+".object",n.object,n.provider_row.object);}
  else if(n.module!==I.module){const p=I.pending_parent_metadata.find(p=>p.module===n.module);eq("closure."+n.module+".pending",n.pending_review,p);eq("closure."+n.module+".pending_source",n.source,p.source);}
 }
 eq("closure.complete_edges",L.edges.slice().sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b))),expectedEdges.slice().sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b))));
 eq("closure.standard_edges",L.standard_edges.slice().sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b))),expectedStandard.slice().sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b))));
 eq("closure.total",L.counts.total,L.nodes.length);eq("closure.qualified_count",L.counts.qualified_imports,L.nodes.filter(n=>n.status==="ACTUAL233_QUALIFIED").length);eq("closure.pending_count",L.counts.pending_imports,L.nodes.filter(n=>n.status==="REVIEWED_SOURCE_PENDING_NATIVE").length);
 eq("qualification.own_status",Q.own_status,"SOURCE_ONLY_UNCOMPILED");
 eq("reuse.source_author",R.source_author,I.source_author);eq("reuse.source_unchanged",R.source_and_driver_unchanged,true);
 if(I.body_peer)eq("review.body_pin",Q.body_peer,I.body_peer.pin);
 return {schema:"P196_THREE_CLOCK_FULL_PACKET_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS_SOURCE_TYPE_API_JOIN_ONLY",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin},comparisons:checks.length,checks,findings,counts:{declarations:ds.length,public_types:pubs.length,audits:da.length,project_contracts:C.contracts.length,SDK_contracts:K.contracts.length,qualified_imports:L.counts.qualified_imports,pending_imports:L.counts.pending_imports},native_invocations:0,graph_enumerations:0};
}