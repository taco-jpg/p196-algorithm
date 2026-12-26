
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function verifyAudit202NamespaceRepair(input) {
  const checks=[];
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  const require=(id,condition,details={})=>{
    checks.push({id,pass:!!condition,details});
    if(!condition) throw new Error("Static verification failed: "+id);
  };
  const index=JSON.parse(input.index_text);
  const inv=JSON.parse(input.inverse_text);
  const api=JSON.parse(input.api_text);
  require("immutable index source API Foundation and saved log identities",
    gitBlob(input.index_text)===input.pins.core &&
    gitBlob(input.source)===input.pins.source &&
    gitBlob(input.api_text)===input.pins.api &&
    gitBlob(input.foundation)===input.pins.foundation &&
    gitBlob(input.saved_log)===input.pins.saved_log);
  require("all seven complete source and original audit identities",
    input.modules.length===7 && input.modules.every((m,i)=>
      equal(m.metadata,index.ordered_sources[i]) &&
      gitBlob(m.source)===m.metadata.source_git_blob &&
      gitBlob(m.original_audit)===m.metadata.imported_audit_git_blob));
  require("original repaired audit and inverse identities",
    gitBlob(input.original_audit)===input.pins.audit &&
    gitBlob(input.repaired_audit)===input.pins.repaired_audit &&
    gitBlob(input.inverse_text)===input.pins.inverse);
  require("one complete reversible stage",
    inv.stages.length===1 && inv.before===input.original_audit &&
    inv.after===input.repaired_audit &&
    inv.before_git_blob===input.pins.audit && inv.after_git_blob===input.pins.repaired_audit);
  let forward=inv.before;
  for(const st of inv.stages) {
    require("forward stage exact range and single occurrence",
      st.occurrences===1 && count(forward,st.from)===1 &&
      forward.slice(st.position,st.position+st.from.length)===st.from);
    forward=forward.slice(0,st.position)+st.to+forward.slice(st.position+st.from.length);
  }
  let backward=inv.after;
  for(const st of [...inv.stages].reverse()) {
    require("inverse stage exact range and single occurrence",
      count(backward,st.to)===1 &&
      backward.slice(st.position,st.position+st.to.length)===st.to);
    backward=backward.slice(0,st.position)+st.from+backward.slice(st.position+st.to.length);
  }
  require("whole-file forward and inverse exact",forward===inv.after && backward===inv.before);
  const mod=input.modules[2].metadata.module;
  const shortMod=mod.split(".").at(-1);
  const oldOpen="open "+shortMod+"\n";
  const newOpen="open "+mod+"\n";
  require("only the namespace prefix was inserted",
    inv.stages[0].from===oldOpen && inv.stages[0].to===newOpen &&
    input.repaired_audit===input.original_audit.replace(oldOpen,newOpen) &&
    utf8(input.repaired_audit).length-utf8(input.original_audit).length===33);
  require("all example declarations and proofs unchanged",
    input.original_audit.slice(input.original_audit.indexOf("\nexample"))===
    input.repaired_audit.slice(input.repaired_audit.indexOf("\nexample")));
  require("imports options and all other audit bytes unchanged",
    input.original_audit.replace(oldOpen,"")===input.repaired_audit.replace(newOpen,""));
  require("compiled source has the exact fully qualified namespace",
    count(input.source,"\nnamespace "+mod+"\n")===1 &&
    !input.source.includes("\nnamespace "+shortMod+"\n"));
  require("source sole dependency is the accepted Foundation",
    equal([...input.source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  require("no short namespace export supplies the original audit",
    !input.foundation.includes(shortMod) &&
    !/^export /m.test(input.source) &&
    !/^namespace /m.test(input.original_audit) &&
    !input.original_audit.includes("open P196.Actual196NongrowthAdjacency"));
  require("unchanged API binds the compiled source and two full ten-argument endpoints",
    api.source_git_blob===input.pins.source && api.module===mod &&
    api.endpoints.length===2 && api.endpoints.every(e=>e.explicit_arguments===10));
  function header(source,fullName) {
    const short=fullName.split(".").at(-1);
    const tag="theorem "+short;
    const start=source.indexOf(tag);
    const end=source.indexOf(" := by",start);
    if(start<0||end<0||count(source,tag)!==1) throw new Error("Nonunique source theorem: "+fullName);
    return source.slice(start,end);
  }
  function binderNames(h) {
    let s=h.replace(/^theorem \S+/,"").trimStart(), names=[];
    while(s[0]==="(") {
      let depth=0,end=-1;
      for(let i=0;i<s.length;i++) {
        if(s[i]==="(") depth++;
        if(s[i]===")") depth--;
        if(depth===0){end=i;break;}
      }
      if(end<0) throw new Error("Unbalanced binder");
      const group=s.slice(1,end), colon=group.indexOf(":");
      if(colon<0) throw new Error("Untyped binder");
      names.push(...group.slice(0,colon).trim().split(/\s+/));
      s=s.slice(end+1).trimStart();
    }
    if(s[0]!==":") throw new Error("Unexpected theorem result boundary");
    return names;
  }
  const allSymbols=new Set(input.modules.flatMap(m=>m.metadata.endpoints.map(e=>e.name)));
  const records=[];
  const refs=[];
  const flatCounts=[];
  function context(audit) {
    const opens=[...audit.matchAll(/^open ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    const namespaces=[...audit.matchAll(/^namespace ([^\n]+)$/gm)].map(m=>m[1].trim());
    return {opens,namespaces};
  }
  function resolve(token,ctx) {
    token=token.replace(/^@/,"");
    const possibilities=[token,...ctx.opens.map(n=>n+"."+token)];
    for(const n of ctx.namespaces) {
      const parts=n.split(".");
      while(parts.length){possibilities.push(parts.join(".")+"."+token);parts.pop();}
    }
    return [...new Set(possibilities.filter(x=>allSymbols.has(x)))];
  }
  function references(audit) {
    return [...audit.matchAll(/^\s*(exact |#print axioms |#check )(@?[A-Za-z_][A-Za-z0-9_.]*)([^\n]*)$/gm)]
      .map(m=>({kind:m[1].trim(),token:m[2],args:m[3].trim().split(/\s+/).filter(Boolean)}));
  }
  let allHeaders=true, allArgs=true, allCalls=true, allPrints=true, allResolvable=true;
  for(let i=0;i<input.modules.length;i++) {
    const m=input.modules[i],a=m.selected_audit,ctx=context(a);
    const rs=references(a).map(r=>({...r,resolved:resolve(r.token,ctx)}));
    const endpoints=m.metadata.endpoints.map(e=>{
      const h=header(m.source,e.name), names=binderNames(h);
      const ex=h.replace(/^theorem \S+/,"example")+" := by";
      const matches=count(a,ex);
      allHeaders=allHeaders&&matches===1;
      allArgs=allArgs&&names.length===e.explicit_arguments;
      flatCounts.push(names.length);
      return {name:e.name,header:h,explicit_argument_names:names,explicit_argument_count:names.length,exact_example_boundary_count:matches};
    });
    const calls=rs.filter(r=>r.kind==="exact"),prints=rs.filter(r=>r.kind==="#print axioms");
    allResolvable=allResolvable&&rs.every(r=>r.resolved.length===1);
    allCalls=allCalls&&calls.length===endpoints.length&&calls.every((r,k)=>
      r.resolved[0]===endpoints[k].name&&equal(r.args,endpoints[k].explicit_argument_names));
    allPrints=allPrints&&prints.length===endpoints.length&&prints.every((r,k)=>r.resolved[0]===endpoints[k].name);
    refs.push(...rs.map(r=>({audit_index:i,...r})));
    records.push({index:i,module:m.metadata.module,source_git_blob:gitBlob(m.source),
      original_audit_git_blob:gitBlob(m.original_audit),selected_audit_git_blob:gitBlob(a),
      source_bytes:utf8(m.source).length,audit_bytes:utf8(a).length,context:ctx,endpoints});
  }
  require("all twenty complete source headers match exact imported example boundaries",allHeaders);
  require("all explicit argument counts independently parsed",
    allArgs&&equal(flatCounts,index.explicit_argument_counts)&&flatCounts.length===20&&flatCounts.reduce((a,b)=>a+b,0)===188);
  require("all twenty calls preserve exact argument order and quantity",allCalls);
  require("all twenty axiom print references match source endpoints",allPrints);
  require("all forty-two theorem references have one exact declared binding",
    allResolvable&&refs.length===42&&refs.filter(x=>x.kind==="#check").length===2);
  require("all seven audits import and open their exact module",
    input.modules.every(m=>m.selected_audit.includes("import "+m.metadata.module+"\n")&&
    context(m.selected_audit).opens.includes(m.metadata.module)));
  require("other six audits remain byte exact and have no short module open",
    input.modules.every((m,i)=>i===2||(m.selected_audit===m.original_audit&&!/^open ZeroGap/m.test(m.original_audit))));
  const oldRefs=references(input.original_audit).map(r=>({...r,resolved:resolve(r.token,context(input.original_audit))}));
  require("original audit short names have no source-level namespace binding",
    oldRefs.length===4&&oldRefs.every(r=>r.resolved.length===0));
  require("repaired audit binds all four short references",
    references(input.repaired_audit).every(r=>resolve(r.token,context(input.repaired_audit)).length===1));
  require("both source3 API literal types equal actual theorem types",
    api.endpoints.every(e=>header(input.source,e.fully_qualified_name)===e.full_declaration));
  const logRows=input.saved_log.split("\n").filter(s=>s.includes('{"command":')).map(s=>JSON.parse(s.slice(s.indexOf('{"command":'))));
  require("saved original imported audit outcomes are zero zero one",
    logRows.length===3&&equal(logRows.map(r=>r.returncode),[0,0,1]));
  require("all three measured audit inputs match source identities and complete endpoint lists",
    logRows.every((r,i)=>r.module===input.modules[i].metadata.module&&
      r.source_git_blob===input.modules[i].metadata.imported_audit_git_blob&&
      r.source.bytes===utf8(input.modules[i].original_audit).length&&
      equal(r.endpoints,input.modules[i].metadata.endpoints.map(e=>e.name))&&
      equal(r.explicit_arguments,input.modules[i].metadata.endpoints.map(e=>e.explicit_arguments))));
  require("actual failing command is Audit2 with the original1138-byte audit",
    logRows[2].command.at(-1).endsWith("/Audit2.lean")&&logRows[2].source.bytes===1138&&
    logRows[2].source.sha256==="00fdb422e823283274d8473be4725c5f440e858031029f2e36b695afd96dfd78");
  require("the unread935-byte diagnostic identity is preserved",
    logRows[2].log.bytes===935&&logRows[2].log.sha256==="e7db758cf56d7668de62dbd3b46b4cf58753772287787964f37c245c6ef8f72e");
  const markers=["Build completed successfully.","[build] OK","[kernel replay] 7 module(s); 0 unchanged",
    "[kernel replay] 7/7 re-checked","[axioms] 20 endpoints checked","ALL CHECKS PASSED"];
  const markerPositions=markers.map(s=>input.saved_log.indexOf(s));
  require("original build seven official replays and twenty axioms precede imported failure",
    markerPositions.every(p=>p>=0)&&markerPositions.every((p,i)=>i===0||p>markerPositions[i-1])&&
    markerPositions.at(-1)<input.saved_log.indexOf('"returncode": 1'));
  require("original assertion failure and missing acceptance remain factual",
    input.saved_log.includes("AssertionError: "+mod)&&
    input.saved_log.includes("serotine90-actual-incoming-prefix-exclusions-acceptance.json")&&
    input.saved_log.includes('"missing": ["serotine90-actual-incoming-prefix-exclusions-acceptance.json"]'));
  return {schema:"p196-original202-audit-namespace-repair-static-verification-v1",
    status:"PASS_SOURCE_REPAIR_NATIVE_VALIDATION_PENDING",checks:checks.length,passed:checks.filter(c=>c.pass).length,
    check_details:checks,module_records:records,resolved_references:refs,original_unresolved_references:oldRefs,
    original_imported_audit_rows:logRows,
    original_log_markers:markers.map((text,i)=>({text,offset:markerPositions[i]})),
    diagnosis:{kind:"SOURCE_LEVEL_NAMESPACE_MISMATCH",measured_diagnostic_body_observed:false,
      measured_diagnostic_identity:logRows[2].log,
      repair_changes_only:"Fully qualified namespace in Audit2 open command",
      actual_Lean_elaboration_of_repair_performed:false,
      original_acceptance:false,other_six_same_cause_static_check:"PASS",
      later_four_original_imported_examples_run:false},
    actions:{source_proof_edits:0,source_public_type_edits:0,native:0,kernel_replay:0,
      provider_log_acquisitions:0,artifact_payload_acquisitions:0,ref_mutations:0}};
}
