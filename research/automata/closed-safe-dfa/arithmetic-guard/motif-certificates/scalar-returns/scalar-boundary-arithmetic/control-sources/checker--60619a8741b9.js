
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

function checkScalarBoundaryForwardPacket(I,H){
 const B=boundaryMetaHelpers(H),checks=[],findings=[],D=I.documents,S=I.source.raw,V=I.driver.raw,sub=I.subject;
 const check=(id,ok,detail=null)=>{const r={id,ok:!!ok};if(detail!==null)r.detail=detail;checks.push(r);if(!ok)findings.push(r);};
 const same=(id,a,b)=>check(id,H.equal(a,b),H.equal(a,b)?null:{expected:b,actual:a});
 const pin=(id,raw,p)=>same(id,H.textPin(raw),p);
 pin("subject source",S,sub.source);pin("subject driver",V,sub.driver);
 same("single exact import",B.imports(S),["P196.OriginalMotifScalarBoundaryLift"]);
 check("no proof bypass token",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(H.maskLean(S)));
 for(const[k,d]of Object.entries(D)){
  pin("document "+k,JSON.stringify(d,null,2)+"\n",I.document_pins[k]);
  same("document subject "+k,d.subject,sub);
 }
 const parsed=H.contractDeclarations(S);
 same("declaration count",parsed.length,6);
 same("declaration names",D.DECLARATIONS.declarations.map(x=>x.name),parsed.map(x=>x.name));
 for(const[d,i]of D.DECLARATIONS.declarations.map((d,i)=>[d,i])){
  const p=parsed[i];same("own name "+i,d.name,p.name);same("own header "+i,d.full_header,p.full_header);
  same("own declaration "+i,d.full_declaration,p.full_declaration);same("own visibility "+i,d.private,p.private);
  same("own source "+i,d.source,sub.source);same("own UTF16 "+i,S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  same("own byte start "+i,H.utf8(S.slice(0,d.source_start_utf16)).length,d.source_start_byte);
  same("own byte end "+i,H.utf8(S.slice(0,d.source_end_utf16)).length,d.source_end_byte);
  pin("own header identity "+i,d.full_header,d.header_identity);pin("own declaration identity "+i,d.full_declaration,d.declaration_identity);
 }
 const starts=[...V.matchAll(/^example\b/gm)].map(m=>m.index),pub=D.DECLARATIONS.declarations.filter(d=>!d.private);
 const exs=starts.map((start,index)=>{
  const end=index+1<starts.length?starts[index+1]:V.indexOf("#print axioms",start);
  const raw=V.slice(start,end).trimEnd(),sep=raw.lastIndexOf(":=");
  return {start,end:start+raw.length,text:raw,type:raw.slice("example".length,sep).replace(/^\s*:\s*/,"").trim()};
 });
 same("public count",pub.length,2);same("full examples count",exs.length,2);
 same("whole type driver",D.TYPES.full_driver_utf8,V);
 same("source audit commands",D.TYPES.source_axiom_commands,B.auditCommands(S));
 same("driver audit commands",D.TYPES.driver_axiom_commands,B.auditCommands(V));
 same("ordered command agreement",B.auditCommands(S),B.auditCommands(V));
 same("qualified audit names",D.TYPES.ordered_axiom_audits,pub.map(d=>d.qualified_name));
 for(const[t,i]of D.TYPES.types.map((t,i)=>[t,i])){
  const d=pub[i],c=exs[i];
  same("type name "+i,t.name,d.name);same("type source "+i,t.source,sub.source);
  same("complete source type "+i,t.complete_source_type,d.full_header);
  same("source quantified presentation "+i,t.complete_imported_type,H.typeFromHeader(d.full_header));
  same("complete driver type "+i,t.complete_driver_type,c.type);
  same("driver source type equality "+i,c.type.replace(/\s+/g,""),t.complete_imported_type.replace(/\s+/g,""));
  same("complete imported example "+i,t.complete_imported_example,c.text);
  same("type source header span "+i,S.slice(t.source_start_utf16,t.source_end_utf16),d.full_header);
  same("type source byte start "+i,H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);
  same("type source byte end "+i,H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  same("type driver span "+i,V.slice(t.driver_start_utf16,t.driver_end_utf16),c.text);
  pin("type identity "+i,t.complete_imported_type,t.type_identity);
  pin("typed example identity "+i,t.complete_imported_example,t.example_identity);
  same("source audit "+i,t.axiom_audit,B.auditCommands(S)[i]);
 }
 function contractRows(label,doc){
  const owners=new Map(doc.whole_sources.map(s=>[s.source.git_blob,s]));
  for(const [i,o]of doc.whole_sources.entries())pin(label+" owner "+i,o.full_source_utf8,o.source);
  for(const[c,i]of doc.contracts.map((c,i)=>[c,i])){
   const o=owners.get(c.source.git_blob);check(label+" owner exists "+i,!!o);if(!o)continue;
   same(label+" source span "+i,o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
   same(label+" byte start "+i,H.utf8(o.full_source_utf8.slice(0,c.source_start_utf16)).length,c.source_start_byte);
   same(label+" byte end "+i,H.utf8(o.full_source_utf8.slice(0,c.source_end_utf16)).length,c.source_end_byte);
   check(label+" complete header prefix "+i,c.full_declaration.startsWith(c.full_header));
   pin(label+" header identity "+i,c.full_header,c.header_identity);
   pin(label+" declaration identity "+i,c.full_declaration,c.declaration_identity);
   check(label+" public visibility "+i,!c.private);
  }
 }
 contractRows("project",D.CONTRACTS);contractRows("SDK",D.SDK);
 for(const [i,g]of D.SDK.generated_declaration_bindings.entries()){
  const p=D.SDK.contracts[g.contract_index];check("generated parent index "+i,!!p);
  if(p){same("generated parent name "+i,p.qualified_name,g.parent);same("generated parent source "+i,p.source,g.source);}
 }
 const needed=[...new Set(S.match(/\bNat\.[A-Za-z0-9_]+/g)||[])],sdkNames=new Set(D.SDK.contracts.map(c=>c.qualified_name));
 for(const n of needed)check("named SDK coverage "+n,sdkNames.has(n));
 for(const n of ["if_neg","if_true","if_false","congrArg"])check("named SDK coverage "+n,sdkNames.has(n));
 for(const[k,p]of Object.entries(I.authority))pin("authority "+k,JSON.stringify(I.authority_records[k],null,2)+"\n",p);
 const nodes=D.CLOSURE.nodes;same("closure size",nodes.length,3);same("closure pending",D.CLOSURE.counts.pending,1);
 same("closure topological order",D.CLOSURE.topological_order,nodes.map(n=>n.module));
 for(const n of nodes){pin("closure source "+n.module,n.full_source_utf8,n.source);same("closure imports "+n.module,n.imports,B.imports(n.full_source_utf8));}
 const owner=nodes[0],q=owner.qualification,ix=I.authority_records.providers.providers.findIndex(r=>r.module===owner.module);
 check("qualified provider index present",ix>=0);
 const row=I.authority_records.providers.providers[ix];
 same("qualified exact index",q.provider_index,ix);same("qualified locator",q.path,["providers",ix]);
 same("qualified authority",q.authority,I.authority.providers);same("qualified provider whole row",owner.provider_row,row);
 same("qualified source",owner.source,row.source);same("qualified object",owner.object,row.object);
 same("fresh own source",nodes[2].source,sub.source);
 same("fresh own status",nodes[2].status,"SUBJECT_SOURCE_ONLY_UNCOMPILED");
 const P=I.parent;
 pin("parent source",P.source.raw,P.source.pin);pin("parent API",JSON.stringify(P.API,null,2)+"\n",P.pins.API);
 pin("parent peer",JSON.stringify(P.peer,null,2)+"\n",P.pins.peer);
 pin("parent closure",JSON.stringify(P.closure,null,2)+"\n",P.pins.closure);
 same("parent subject source",P.API.subject.source,P.source.pin);
 same("parent peer source",P.peer.subject.source,P.source.pin);same("parent peer API",P.peer.subject.API,P.pins.API);
 same("parent peer findings",P.peer.findings,[]);
 same("parent exact closed status",P.peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
 same("pending node source",nodes[1].source,P.source.pin);
 same("pending node API",nodes[1].source_API,P.pins.API);same("pending node peer",nodes[1].source_peer,P.pins.peer);
 same("pending qualifier source",D.QUALIFICATION.pending[0].source,P.source.pin);
 same("pending qualifier API",D.QUALIFICATION.pending[0].API,P.pins.API);
 same("pending qualifier peer",D.QUALIFICATION.pending[0].peer,P.pins.peer);
 same("pending qualifier closure",D.QUALIFICATION.pending[0].closure,P.pins.closure);
 for(const[c,i]of D.CONTRACTS.contracts.map((c,i)=>[c,i])){
  if(c.module===P.API.subject.module){
   const p=P.API.own_declarations.find(d=>d.name===c.name);check("parent public declaration exists "+i,!!p&&!p.private);
   if(p){same("parent full callable header "+i,c.full_header,p.full_header);same("parent complete declaration "+i,c.full_declaration,p.full_declaration);}
   same("pending contract qualification "+i,c.current_qualification,D.QUALIFICATION.pending[0]);
  }else same("qualified contract owner "+i,c.current_qualification,q);
 }
 same("literal private donor count",D.REUSE.donors.length,3);
 for(const[d,i]of D.REUSE.donors.map((d,i)=>[d,i])){
  same("literal donor body "+i,d.target.full_declaration,d.donor.full_declaration);
  const a=D.DECLARATIONS.declarations.find(x=>x.name===d.name),p=P.API.own_declarations.find(x=>x.name===d.name);
  same("literal donor own identity "+i,a,d.target);same("literal donor parent identity "+i,p,d.donor);
  same("literal donor API "+i,d.donor_API,P.pins.API);same("literal donor peer "+i,d.donor_peer,P.pins.peer);
 }
 same("Root source packet source",I.source_packet.full_source_utf8,S);
 same("Root source packet driver",I.source_packet.full_driver_utf8,V);
 same("whole addition source",D.ADDITION.full_source_utf8,S);same("whole addition driver",D.ADDITION.full_driver_utf8,V);
 same("no source amendment",D.ADDITION.source_amendments,0);
 for(const[k,v]of Object.entries(D.ADDITION.execution))same("no execution "+k,v,0);
 return {schema:"P196_SCALAR_BOUNDARY_FORWARD_STATIC_CHECKS_V1",subject:sub,status:findings.length?"FINDINGS":"PASS_STATIC_SOURCE_ONLY",
 checks,comparisons:checks.length,findings,
 counts:{declarations:6,full_types:2,audits:2,project_contracts:D.CONTRACTS.contracts.length,
 SDK_contracts:D.SDK.contracts.length,qualified_suppliers:1,pending_suppliers:1,literal_private_donors:3},
 mathematical_topics:D.WORK.proof_topics,execution:D.ADDITION.execution};
}
