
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

function checkScalarBoundaryLiftRepairPacket(I,H){
 const B=boundaryMetaHelpers(H),checks=[],findings=[];
 const check=(id,ok,detail=null)=>{const r={id,ok:!!ok};if(detail!==null)r.detail=detail;checks.push(r);if(!ok)findings.push(r);};
 const same=(id,a,b)=>check(id,H.equal(a,b),H.equal(a,b)?null:{expected:b,actual:a});
 const pin=(id,raw,p)=>same(id,H.textPin(raw),p);
 const D=I.documents,S=I.source.raw,V=I.driver.raw,sub=I.subject;
 pin("subject source",S,sub.source);pin("subject driver",V,sub.driver);
 same("single exact import",B.imports(S),["P196.Foundations.LychrelDigitSums"]);
 check("no proof bypass token",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(H.maskLean(S)));
 for(const[k,d]of Object.entries(D)){
  pin("document "+k,JSON.stringify(d,null,2)+"\n",I.document_pins[k]);
  same("document subject "+k,d.subject,sub);
 }
 const parsed=H.contractDeclarations(S);
 same("declaration count",parsed.length,26);
 same("declaration names",D.DECLARATIONS.declarations.map(x=>x.name),parsed.map(x=>x.name));
 for(const[d,i]of D.DECLARATIONS.declarations.map((d,i)=>[d,i])){
  const p=parsed[i];same("own name "+i,d.name,p.name);same("own header "+i,d.full_header,p.full_header);
  same("own declaration "+i,d.full_declaration,p.full_declaration);same("own visibility "+i,d.private,p.private);
  same("own source "+i,d.source,sub.source);same("own UTF16 "+i,S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  same("own byte start "+i,H.utf8(S.slice(0,d.source_start_utf16)).length,d.source_start_byte);
  same("own byte end "+i,H.utf8(S.slice(0,d.source_end_utf16)).length,d.source_end_byte);
  pin("own header identity "+i,d.full_header,d.header_identity);pin("own declaration identity "+i,d.full_declaration,d.declaration_identity);
 }
 const cs=B.checks(V),pub=D.DECLARATIONS.declarations.filter(d=>!d.private);
 same("public count",pub.length,14);same("full checks count",cs.length,14);
 same("whole type driver",D.TYPES.full_driver_utf8,V);
 same("source audit commands",D.TYPES.source_axiom_commands,B.auditCommands(S));
 same("driver audit commands",D.TYPES.driver_axiom_commands,B.auditCommands(V));
 same("ordered resolved command agreement",B.auditCommands(S).map(x=>x.replace(/^#print axioms /,"#print axioms "+sub.namespace+".")),B.auditCommands(V));
 same("qualified audit names",D.TYPES.ordered_axiom_audits,pub.map(d=>d.qualified_name));
 for(const[t,i]of D.TYPES.types.map((t,i)=>[t,i])){
  const d=pub[i],c=cs[i];
  same("type name "+i,t.name,d.name);same("check name "+i,c.name,d.name);
  same("type source "+i,t.source,sub.source);same("complete source type "+i,t.complete_source_type,d.full_header);
  same("source quantified presentation "+i,t.declaration_quantified_type,H.typeFromHeader(d.full_header));
  same("complete imported type "+i,t.complete_imported_type,c.type);
  same("complete imported command "+i,t.complete_imported_example,c.text);
  same("type source header span "+i,S.slice(t.source_start_utf16,t.source_end_utf16),d.full_header);
  same("type source byte start "+i,H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);
  same("type source byte end "+i,H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  same("type driver span "+i,V.slice(t.driver_start_utf16,t.driver_end_utf16),c.text);
  pin("type identity "+i,t.complete_imported_type,t.type_identity);
  pin("typed check identity "+i,t.complete_imported_example,t.example_identity);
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
  const p=D.SDK.contracts[g.contract_index];
  check("generated parent index "+i,!!p);
  if(p){same("generated parent name "+i,p.qualified_name,g.parent);same("generated parent source "+i,p.source,g.source);}
 }
 const needed=[...new Set(S.match(/\bNat\.[A-Za-z0-9_]+/g)||[])];
 const sdkNames=new Set(D.SDK.contracts.map(c=>c.qualified_name));
 for(const n of needed)check("named SDK coverage "+n,sdkNames.has(n));
 for(const n of ["if_pos","if_neg","if_true","if_false","funext","congrArg"])check("named SDK coverage "+n,sdkNames.has(n));
 const A=I.authority_records;
 for(const[k,p]of Object.entries(I.authority))pin("authority "+k,JSON.stringify(A[k],null,2)+"\n",p);
 const nodes=D.CLOSURE.nodes;same("closure size",nodes.length,2);
 same("project edge count",D.CLOSURE.edges.length,1);same("closure pending",D.CLOSURE.counts.pending,0);
 same("closure topological order",D.CLOSURE.topological_order,nodes.map(n=>n.module));
 for(const n of nodes){pin("closure source "+n.module,n.full_source_utf8,n.source);same("closure imports "+n.module,n.imports,B.imports(n.full_source_utf8));}
 const owner=nodes[0],q=owner.qualification;
 const ix=A.providers.providers.findIndex(r=>r.module===owner.module),row=A.providers.providers[ix];
 check("qualified provider index present",ix>=0);
 same("qualified exact index",q.provider_index,ix);same("qualified locator",q.path,["providers",ix]);
 same("qualified authority",q.authority,I.authority.providers);
 same("qualified provider whole row",owner.provider_row,row);
 same("qualified source",owner.source,row.source);same("qualified object",owner.object,row.object);
 same("qualified status",owner.status,"QUALIFIED_ACTUAL221");
 same("fresh own source",nodes[1].source,sub.source);
 same("fresh own status",nodes[1].status,"SUBJECT_SOURCE_ONLY_UNCOMPILED");
 for(const[c,i]of D.CONTRACTS.contracts.map((c,i)=>[c,i]))same("project exact current owner "+i,c.current_qualification,q);
 same("qualification exact binding",D.QUALIFICATION.bindings[0].provider_row,row);
 same("qualification count",D.QUALIFICATION.count,1);
 for(const p of I.source_history){pin("history "+p.role,p.raw,p.pin);}
 same("retained rejected source",I.previous_API.subject.source,I.source_inverse.before);
 same("current fresh source",I.source_inverse.after,sub.source);
 same("driver remains literal",I.previous_API.subject.driver,sub.driver);
 same("driver text remains literal",I.previous_API.subject.full_driver_utf8,V);
 pin("retained previous full API",I.previous_API_raw,I.previous_API_pin);
 pin("measured core review",I.measured_core_review.raw,I.measured_core_review.pin);
 pin("measured core checks",I.measured_core_checks.raw,I.measured_core_checks.pin);
 same("measured core zero findings",JSON.parse(I.measured_core_checks.raw).findings,[]);
 same("measured core comparisons",JSON.parse(I.measured_core_checks.raw).comparisons,134);
 same("whole addition source",D.ADDITION.full_source_utf8,S);same("whole addition driver",D.ADDITION.full_driver_utf8,V);
 same("exact measured source amendments",D.ADDITION.source_amendments,2);
 for(const[k,v]of Object.entries(D.ADDITION.execution))same("no execution "+k,v,0);
 return {schema:"P196_SCALAR_BOUNDARY_LIFT_STATIC_CHECKS_V1",subject:sub,status:findings.length?"FINDINGS":"PASS_STATIC_SOURCE_ONLY",
  checks,comparisons:checks.length,findings,
  counts:{declarations:26,full_types:14,audits:14,project_contracts:D.CONTRACTS.contracts.length,
    SDK_contracts:D.SDK.contracts.length,qualified_suppliers:1,pending_suppliers:0},
  mathematical_topics:D.WORK.proof_topics,execution:D.ADDITION.execution};
}
