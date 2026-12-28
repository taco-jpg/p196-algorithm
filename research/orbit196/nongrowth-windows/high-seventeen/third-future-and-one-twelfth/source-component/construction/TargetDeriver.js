function deriveFoundation222Targets(candidate,U) {
  const need=(v,m)=>{if(!v)throw Error(m);};
  const native=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
  const auth=(raw,record,label)=>U.assertIdentity(U.rawIdentity(U.utf8Encode(raw,33554432)),{bytes:record.bytes,sha256:record.sha256,computed_git_blob:record.git_blob||record.computed_git_blob},label);
  const clean=s=>s.replace(/\s+/g," ").trim();
  function header(text,lead){
    need(text.startsWith(lead),"Wrong exact declaration lead");
    let p=lead.length,args=[];
    while(/\s/.test(text[p]||""))p++;
    while(text[p]==="("){
      const start=++p;let depth=1;
      while(p<text.length&&depth){if(text[p]==="(")depth++;else if(text[p]===")")depth--;p++;}
      need(depth===0,"Unbalanced explicit binder");
      const body=text.slice(start,p-1);let level=0,colon=-1;
      for(let j=0;j<body.length;j++){if(body[j]==="(")level++;else if(body[j]===")")level--;else if(body[j]===":"&&level===0){colon=j;break;}}
      need(colon>0,"Missing explicit binder type");
      const names=body.slice(0,colon).trim().split(/\s+/),type=body.slice(colon+1).trim();
      need(names.every(n=>/^[A-Za-z_][A-Za-z0-9_']*$/.test(n))&&type,"Unsupported binder shape");
      args.push(...names.map(name=>({name,type})));
      while(/\s/.test(text[p]||""))p++;
    }
    need(text[p]===":","Expected exact return colon");
    return {arguments:args,return_type:text.slice(p+1).trim()};
  }
  need(candidate.schema==="p196-next-foundation222-source-reviewed-v1"&&candidate.all_candidate_source_review_complete===true,"Unclosed Foundation222 source packet");
  need(candidate.modules.length===2,"Wrong two-module scope");
  return candidate.modules.map((m,i)=>{
    auth(m.source.raw,m.source,"source "+m.module);auth(m.audit.raw,m.audit,"audit "+m.module);auth(m.metadata.raw,m.metadata,"metadata "+m.module);
    const origMeta=JSON.parse(m.metadata.raw);
    need(origMeta.module===m.module&&JSON.stringify(origMeta.endpoints)===JSON.stringify(m.interfaces),"Original interface metadata mismatch");
    const sourceQueries=[...m.source.raw.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
    const auditQueries=[...m.audit.raw.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
    const starts=[...m.audit.raw.matchAll(/^example(?:\s|$)/gm)].map(x=>x.index);
    need(starts.length===m.interfaces.length&&sourceQueries.length===m.interfaces.length,"Incomplete original query/caller set");
    const statements=m.interfaces.map((f,j)=>{
      const endpoint=m.module+"."+f.name,publicHeader=f.header.trimEnd();
      const ph=header(publicHeader,"theorem "+f.name);
      need(ph.arguments.length===f.arity&&JSON.stringify(ph.arguments.map(x=>x.name))===JSON.stringify(f.arguments),"Full source arity/name mismatch");
      need(ph.return_type===f.return_type,"Exact public result type mismatch");
      need(m.source.raw.split(publicHeader+" := by").length-1===1,"Literal public theorem header missing or duplicated");
      const segment=m.audit.raw.slice(starts[j],j+1<starts.length?starts[j+1]:m.audit.raw.length);
      const delim=" := by\n",d=segment.indexOf(delim),call="  exact "+endpoint+" "+f.arguments.join(" ")+"\n";
      need(d>0&&segment.indexOf(call,d+delim.length)>=0,"Exact fully applied audit call missing");
      const fullHeader=segment.slice(0,d),ah=header(fullHeader,"example");
      need(JSON.stringify(ah.arguments.map(x=>({name:x.name,type:clean(x.type)})))===JSON.stringify(ph.arguments.map(x=>({name:x.name,type:clean(x.type)})))&&clean(ah.return_type)===clean(f.return_type),"Audit binder/type mismatch");
      const end=segment.indexOf(call,d+delim.length)+call.length;
      need(segment.slice(d+delim.length,end)===call,"Audit contains additional proof work");
      need(sourceQueries[j]===f.name&&auditQueries[j]===endpoint,"Short source or qualified audit query mismatch");
      return {endpoint,public_header:publicHeader,full_header:fullHeader,header_delimiter:delim,explicit_arguments:f.arity,
        argument_names:[...f.arguments],arguments:ph.arguments,full_call:endpoint+" "+f.arguments.join(" "),
        full_call_token:endpoint,full_call_resolved_endpoint:endpoint,full_block:segment.slice(0,end),
        audit_git_blob:m.audit.git_blob,return_type:f.return_type};
    });
    const sourcePath="sources/"+m.module.replaceAll(".","/")+".lean", auditPath="audits/module"+String(i+1).padStart(2,"0")+"/ImportedAudit.lean";
    const source={path:sourcePath,...native(m.source)},audit={path:auditPath,...native(m.audit)};
    return {module:m.module,source,audit,context_source:m.module.replaceAll(".","/")+".lean",
      context_object:m.module.replaceAll(".","/")+".olean",context_audit:"Audit"+String(i+1).padStart(2,"0")+".lean",
      imports:["P196.Foundations.LychrelDigitSums"],endpoints:statements.map(x=>x.endpoint),
      source_axiom_endpoints:statements.map(x=>x.endpoint),source_print_names:statements.map(x=>x.endpoint),
      source_axiom_query_status:"ALL_PUBLIC_ENDPOINTS_QUERIED",audit_axiom_endpoints:statements.map(x=>x.endpoint),
      full_statements:statements,supplemental_statements:[],audit_examples:statements.length,
      audit_example_arities:statements.map(x=>x.explicit_arguments),
      primary_explicit_arguments:statements.reduce((a,x)=>a+x.explicit_arguments,0),supplemental_explicit_arguments:0,
      audit_explicit_arguments:statements.reduce((a,x)=>a+x.explicit_arguments,0),classification:"NEW_SOURCE",
      source_status:"SOURCE_ONLY_UNCOMPILED",source_handoff:native(U.rawIdentity(U.utf8Encode(JSON.stringify(candidate,null,2)+"\n",33554432))),
      source_metadata:{path:"authority/module"+String(i+1).padStart(2,"0")+"-metadata.original.json",...native(m.metadata)},
      source_query_tokens:sourceQueries,source_query_namespace:m.module,source_native_acceptance:null,prior_native_attempts:0,
      ...native(m.source),source_independent_review:candidate.reviews};
  });
}