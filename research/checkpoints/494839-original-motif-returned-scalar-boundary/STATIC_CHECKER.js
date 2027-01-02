
function boundaryMetaHelpers(H) {
  const J=o=>JSON.stringify(o,null,2)+"\n";
  const id=s=>H.textPin(s);
  function declaration(d,raw,source,module,namespace,extra={}) {
    const a=d.source_start_utf16,b=d.source_end_utf16;
    if(raw.slice(a,b)!==d.full_declaration) throw Error("declaration extent "+d.name);
    const name=d.name,qn=name.includes(".")?name:(namespace?namespace+"."+name:name);
    const m=d.full_header.match(/\b(theorem|def|structure|inductive|abbrev|opaque|axiom)\b/);
    return {module,namespace,name,qualified_name:qn,kind:m?m[1]:"declaration",private:!!d.private,
      visibility:d.private?"PRIVATE_LOCAL":"PUBLIC",source,
      source_start_utf16:a,source_end_utf16:b,
      source_start_byte:H.utf8(raw.slice(0,a)).length,
      source_end_byte:H.utf8(raw.slice(0,b)).length,
      full_header:d.full_header,full_declaration:d.full_declaration,
      header_identity:id(d.full_header),declaration_identity:id(d.full_declaration),...extra};
  }
  function checks(driver) {
    const out=[]; const re=/#check\s*\(/g;let m;
    while((m=re.exec(driver))){
      const start=m.index,op=driver.indexOf("(",start);let dep=1,j=op+1;
      while(j<driver.length&&dep){if(driver[j]==="(")dep++;else if(driver[j]===")")dep--;j++;}
      if(dep)throw Error("unbalanced #check");
      const inner=driver.slice(op+1,j-1);let depth=0,colon=-1;
      for(let k=0;k<inner.length;k++){const c=inner[k];if(c==="("||c==="{"||c==="[")depth++;else if(c===")"||c==="}"||c==="]")depth--;else if(c===":"&&depth===0){colon=k;break;}}
      if(colon<0)throw Error("check colon");
      out.push({name:inner.slice(0,colon).trim(),type:inner.slice(colon+1).trim(),text:driver.slice(start,j),start,end:j});
      re.lastIndex=j;
    }
    return out;
  }
  function imports(raw){return [...raw.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
  function auditCommands(raw){return [...raw.matchAll(/^#print axioms\s+([^\r\n]+)$/gm)].map(m=>m[0]);}
  return {J,id,declaration,checks,imports,auditCommands};
}


function checkReturnedBoundaryPacket(I,H) {
 const B=boundaryMetaHelpers(H),D=I.documents,S=I.source.raw,V=I.driver.raw,E=I.expected,sub=I.subject,C=[],F=[];
 const ck=(id,ok)=>{C.push({id,ok:!!ok});if(!ok)F.push({id});};
 const eq=(id,a,b)=>ck(id,H.equal(a,b));
 const pin=(id,raw,p)=>eq(id,H.textPin(raw),p);
 pin("source",S,sub.source);pin("driver",V,sub.driver);eq("imports",B.imports(S),E.imports);
 ck("ordinary Lean only",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(H.maskLean(S)));
 for(const[k,d]of Object.entries(D)){pin("document "+k,JSON.stringify(d,null,2)+"\n",I.document_pins[k]);eq("document subject "+k,d.subject,sub);}
 const parsed=H.contractDeclarations(S),own=D.DECLARATIONS.declarations,pub=own.filter(d=>!d.private);
 eq("declaration count",parsed.length,E.declarations);eq("private count",parsed.filter(d=>d.private).length,E.private);eq("public count",pub.length,E.public);
 for(const[d,i]of own.map((d,i)=>[d,i])){
  const p=parsed[i];eq("own name "+i,d.name,p.name);eq("own body "+i,d.full_declaration,p.full_declaration);eq("own privacy "+i,d.private,p.private);
  eq("own source "+i,d.source,sub.source);eq("own span "+i,S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq("own byte start "+i,H.utf8(S.slice(0,d.source_start_utf16)).length,d.source_start_byte);eq("own byte end "+i,H.utf8(S.slice(0,d.source_end_utf16)).length,d.source_end_byte);
  pin("own header digest "+i,d.full_header,d.header_identity);pin("own body digest "+i,d.full_declaration,d.declaration_identity);
  const projection=(D.DECLARATIONS.header_projections||[]).find(x=>x.name===d.name);
  if(projection){eq("header projection raw "+i,projection.parser_header,p.full_header);eq("header projection complete "+i,projection.complete_header,d.full_header);ck("header final delimiter "+i,d.full_declaration.startsWith(d.full_header+" := by\n"));}
  else eq("parser header "+i,d.full_header,p.full_header);
 }
 eq("type count",D.TYPES.types.length,E.public);eq("full type driver",D.TYPES.full_driver_utf8,V);
 eq("source audit commands",D.TYPES.source_axiom_commands,B.auditCommands(S));eq("driver audit commands",D.TYPES.driver_axiom_commands,B.auditCommands(V));
 eq("ordered audit equality",B.auditCommands(S),B.auditCommands(V));eq("audit names",D.TYPES.ordered_axiom_audits,pub.map(d=>d.qualified_name));
 for(const[t,i]of D.TYPES.types.map((t,i)=>[t,i])){
  const d=pub[i];eq("type name "+i,t.name,d.name);eq("type current source "+i,t.source,sub.source);eq("full header "+i,t.complete_source_type,d.full_header);
  eq("quantified type "+i,t.complete_imported_type,H.typeFromHeader(d.full_header));eq("driver type "+i,t.complete_driver_type,t.complete_imported_type);
  eq("complete example "+i,t.complete_imported_example,"example :\n  "+t.complete_imported_type+" :=\n  "+d.qualified_name);
  eq("header source span "+i,S.slice(t.source_start_utf16,t.source_end_utf16),d.full_header);
  eq("header byte start "+i,H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);eq("header byte end "+i,H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  eq("driver example span "+i,V.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  pin("type digest "+i,t.complete_imported_type,t.type_identity);pin("example digest "+i,t.complete_imported_example,t.example_identity);
  eq("type audit "+i,t.axiom_audit,"#print axioms "+d.qualified_name);
 }
 function declarations(label,doc){
  const owners=new Map(doc.whole_sources.map(o=>[o.source.git_blob,o]));
  for(const[o,i]of doc.whole_sources.map((o,i)=>[o,i]))pin(label+" whole owner "+i,o.full_source_utf8,o.source);
  for(const[d,i]of doc.contracts.map((d,i)=>[d,i])){
   const o=owners.get(d.source.git_blob);ck(label+" owner exists "+i,!!o);if(!o)continue;
   eq(label+" declaration span "+i,o.full_source_utf8.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
   eq(label+" byte start "+i,H.utf8(o.full_source_utf8.slice(0,d.source_start_utf16)).length,d.source_start_byte);eq(label+" byte end "+i,H.utf8(o.full_source_utf8.slice(0,d.source_end_utf16)).length,d.source_end_byte);
   ck(label+" full header prefix "+i,d.full_declaration.startsWith(d.full_header));pin(label+" header digest "+i,d.full_header,d.header_identity);pin(label+" body digest "+i,d.full_declaration,d.declaration_identity);
   if(d.private){eq(label+" private defining visibility "+i,d.visibility,"PRIVATE_DEFINING_DEPENDENCY_NO_DIRECT_IMPORT");ck(label+" no private callable "+i,!H.maskLean(S).split(/\W+/).includes(d.name));}
  }
 }
 declarations("project",D.CONTRACTS);declarations("SDK",D.SDK);
 const sdkNames=new Set(D.SDK.contracts.map(c=>c.qualified_name));
 for(const name of [...new Set(S.match(/\b(?:Nat|List)\.[A-Za-z0-9_]+/g)||[])])ck("named SDK "+name,sdkNames.has(name));
 for(const name of E.bare_SDK||[])ck("bare SDK "+name,sdkNames.has(name));
 for(const[g,i]of D.SDK.generated_declaration_bindings.map((g,i)=>[g,i])){
  const c=D.SDK.contracts[g.contract_index];ck("generated index "+i,!!c);
  if(c){eq("generated owner "+i,c.qualified_name,g.owner);eq("generated source "+i,c.source,g.source);eq("generated header "+i,c.full_header,g.owner_header);}
 }
 for(const[k,p]of Object.entries(I.authority))pin("authority "+k,JSON.stringify(I.authority_records[k],null,2)+"\n",p);
 const rows=I.authority_records.providers.providers,nodes=D.CLOSURE.nodes,qualified=nodes.filter(n=>n.status==="QUALIFIED_ACTUAL214"),pending=nodes.filter(n=>n.status==="REVIEWED_SOURCE_ONLY_PENDING_NATIVE");
 eq("qualified count",qualified.length,E.qualified);eq("pending count",pending.length,E.pending);eq("closure count",nodes.length,E.qualified+E.pending+1);
 eq("topological order",D.CLOSURE.topological_order,nodes.map(n=>n.module));
 for(const[n,i]of nodes.map((n,i)=>[n,i])){
  pin("closure source "+i,n.full_source_utf8,n.source);eq("closure imports "+i,n.imports,B.imports(n.full_source_utf8));eq("closure index "+i,n.index,i);
  for(const m of n.imports.filter(x=>x.startsWith("P196.")))ck("resolved project import "+i+" "+m,nodes.some(n=>n.module===m));
  if(n.status==="QUALIFIED_ACTUAL214"){
   const ix=rows.findIndex(r=>r.module===n.module);ck("provider exists "+i,ix>=0);if(ix<0)continue;
   eq("provider index "+i,n.qualification.provider_index,ix);eq("provider path "+i,n.qualification.path,["providers",ix]);eq("provider authority "+i,n.qualification.authority,I.authority.providers);
   eq("provider full row "+i,n.provider_row,rows[ix]);eq("provider source "+i,n.source,rows[ix].source);eq("provider object "+i,n.object,rows[ix].object);
  }else if(n.module!==sub.module){const p=D.QUALIFICATION.pending.find(p=>p.module===n.module);ck("pending exact record "+i,!!p);if(p){eq("pending source "+i,n.source,p.source);eq("pending API "+i,n.source_API,p.API);eq("pending peer "+i,n.source_peer,p.peer);}}
 }
 eq("own closure source",nodes.at(-1).source,sub.source);eq("own closure status",nodes.at(-1).status,"SUBJECT_SOURCE_ONLY_UNCOMPILED");
 eq("qualification count",D.QUALIFICATION.bindings.length,E.qualified);
 for(const[b,i]of D.QUALIFICATION.bindings.map((b,i)=>[b,i])){const n=nodes.find(n=>n.module===b.module);eq("qualification source "+i,b.source,n.source);eq("qualification object "+i,b.object,n.object);eq("qualification locator "+i,b.qualification,n.qualification);eq("qualification row "+i,b.provider_row,n.provider_row);}
 for(const[c,i]of D.CONTRACTS.contracts.map((c,i)=>[c,i]))eq("contract qualification "+i,c.current_qualification,nodes.find(n=>n.module===c.module).qualification);
 if(I.parent){
  const P=I.parent;pin("parent source",P.source.raw,P.source.pin);pin("parent API",JSON.stringify(P.API,null,2)+"\n",P.pins.API);pin("parent peer",JSON.stringify(P.peer,null,2)+"\n",P.pins.peer);pin("parent closure",JSON.stringify(P.closure,null,2)+"\n",P.pins.closure);
  eq("parent API source",P.API.subject.source,P.source.pin);eq("parent peer source",P.peer.subject.source,P.source.pin);eq("parent peer API",P.peer.subject.API,P.pins.API);eq("parent peer findings",P.peer.findings,[]);eq("parent peer status",P.peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
  for(const n of pending.filter(n=>n.module!==P.API.module))eq("retained pending parent "+n.module,n,P.closure.nodes.find(x=>x.module===n.module));
  for(const[c,i]of D.CONTRACTS.contracts.map((c,i)=>[c,i]))if(c.module===P.API.module){const d=P.API.declarations.complete_declarations.find(d=>d.name===c.name);ck("public pending callable "+i,!!d&&!d.private);if(d){eq("pending callable header "+i,c.full_header,d.full_header);eq("pending callable body "+i,c.full_declaration,d.full_declaration);}}
 }
 eq("literal donor count",D.REUSE.donors.length,E.donors);
 for(const[d,i]of D.REUSE.donors.map((d,i)=>[d,i])){
  eq("literal donor body "+i,d.target.full_declaration,d.donor.full_declaration);eq("literal donor own record "+i,d.target,own.find(x=>x.name===d.name));
  const o=I.donor_sources.find(o=>o.pin.git_blob===d.donor.source.git_blob);ck("donor full owner exists "+i,!!o);if(o){pin("donor owner identity "+i,o.raw,o.pin);eq("donor owner span "+i,o.raw.slice(d.donor.source_start_utf16,d.donor.source_end_utf16),d.donor.full_declaration);}
 }
 if(I.history){
  const Q=I.history;pin("prior source",Q.source.raw,Q.source.pin);pin("prior driver",Q.driver.raw,Q.driver.pin);
  eq("whole inverse source before",Q.inverse.before.source.raw,Q.source.raw);eq("whole inverse driver before",Q.inverse.before.driver.raw,Q.driver.raw);
  eq("whole inverse source after",Q.inverse.after.source.raw,S);eq("whole inverse driver after",Q.inverse.after.driver.raw,V);
  eq("inverse source before pin",Q.inverse.before.source.pin,Q.source.pin);eq("inverse driver before pin",Q.inverse.before.driver.pin,Q.driver.pin);eq("inverse source after pin",Q.inverse.after.source.pin,sub.source);eq("inverse driver after pin",Q.inverse.after.driver.pin,sub.driver);
  const old=H.contractDeclarations(Q.source.raw);for(const name of E.retained_private||[])eq("retained private body "+name,old.find(d=>d.name===name).full_declaration,own.find(d=>d.name===name).full_declaration);
  eq("retained old public header",D.TYPES.types.at(-1).complete_source_type,Q.old_public_header);
 }
 eq("source packet source",I.source_packet.full_source_utf8,S);eq("source packet driver",I.source_packet.full_driver_utf8,V);
 eq("addition source",D.ADDITION.full_source_utf8,S);eq("addition driver",D.ADDITION.full_driver_utf8,V);eq("packaging source amendments",D.ADDITION.source_amendments,0);
 for(const[k,v]of Object.entries(D.ADDITION.execution))eq("no execution "+k,v,0);
 return {schema:"P196_RETURNED_BOUNDARY_STATIC_CHECKS_V1",subject:sub,status:F.length?"FINDINGS":"PASS_STATIC_SOURCE_ONLY",comparisons:C.length,checks:C,findings:F,counts:{declarations:E.declarations,full_types:E.public,audits:E.public,project_contracts:D.CONTRACTS.contracts.length,SDK_contracts:D.SDK.contracts.length,qualified_suppliers:E.qualified,pending_suppliers:E.pending,literal_donors:E.donors},mathematical_topics:D.WORK.proof_topics,execution:D.ADDITION.execution};
}
