"use strict";
/* Source/API/dependency joins only; no Lean or prior proof execution. */
  const H = (function () { function utf8(s) {
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  return out;
}
function sha256(s) {
  const data=utf8(s),n=data.length,bit=n*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let j=3;j>=0;j--)data.push((high>>>(8*j))&255);
  for(let j=3;j>=0;j--)data.push((low>>>(8*j))&255);
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const s0=ro(w[i-15],7)^ro(w[i-15],18)^(w[i-15]>>>3);
      const s1=ro(w[i-2],17)^ro(w[i-2],19)^(w[i-2]>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^((~e)&g);
      const t1=(h+s1+ch+K[i]+w[i])>>>0;
      const s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
return {utf8,sha256}; })();
  function gitBlob(text) {
  const bytes=H.utf8(text),head=H.utf8("blob "+bytes.length+"\0"),data=[...head,...bytes];
  const bits=data.length*8;data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(const x of [hi,lo])for(let s=24;s>=0;s-=8)data.push((x>>>s)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])|0;
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else{f=b^c^d;k=0xca62c1d6;}
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}


function check(I) {
 const rows=[],ok=(id,b,evidence)=>rows.push({id,passed:!!b,evidence}),j=JSON.parse,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
 function exact(id,s,p){const q=pin(s);ok(id+".bytes",q.bytes===p.bytes);ok(id+".sha256",q.sha256===p.sha256);ok(id+".git",q.git_blob===(p.git_blob||p.blob));}
 const P=j(I.plan),K=j(I.core_plan),B=j(I.base132),G=j(I.saturated_graph),SI=j(I.saturated_index),AI=j(I.selected_index),SR=j(I.additional_source_texts.selected_registry),R=j(I.saturated_registry);
 exact("new-source",I.source,P.target.source);exact("new-audit",I.audit,P.target.audit);
 exact("core-source",I.core_source,K.target.source);exact("core-audit",I.core_audit,K.target.audit);
 exact("accepted-saturated-source",I.saturated_source,SI.source);exact("accepted-saturated-audit",I.saturated_audit,SI.audit);
 ok("selected-saturated-exact448d",SI.source.git_blob==="448d501ec0d1a5c5c94e9647368323794e7eeb28");
 ok("actual-saturated-four-gates",SI.original_session===56814&&SI.exit_code===0&&SI.successful_required_actions===4&&SI.status==="COMPLETE_ORIGINAL_FOUR_GATE_ACCEPTANCE");
 ok("actual-saturated-original-record",eq(P.accepted_providers[SI.module].authority.complete_original_index,SI)&&eq(P.accepted_providers[SI.module].authority.original_registry_record,R[SI.module]));
 const selected=AI.targets.find(r=>r.module==="P196.Direct196Overflow.BSixEightSevenSelectedGrowing");
 ok("selected-partial-original-four-gates",AI.original_session===18673&&AI.completion===null&&selected.accepted&&selected.action_count===4&&selected.successful_actions===4&&AI.original_collected_exit_code===1);
 ok("selected-original-descriptor",eq(P.accepted_providers[selected.module].authority.original_descriptor,I.selected_descriptor));
 ok("selected-original-registry",eq(P.accepted_providers[selected.module].authority.original_registry_record,SR[selected.module]));
 for(const [m,r] of Object.entries(K.accepted_providers))ok("literal-core137."+m,eq(P.accepted_providers[m],r));
 let extras=0,shared=0;
 for(const [m,r] of Object.entries(B.providers)){
  if(m in K.accepted_providers){ok("literal-shared-base."+m,eq(r,K.accepted_providers[m]));shared++;}
  else if(m in G.graph){ok("literal-additional-base."+m,eq(P.accepted_providers[m],r));extras++;}
 }
 ok("union-counts",shared===124&&extras===7&&Object.keys(P.accepted_providers).length===146&&Object.keys(P.pending_providers).length===2&&P.node_count===149);
 ok("unused15214-not-added",!("P196.Direct196Overflow.BFifteenTwoFourteenFourthBound" in P.accepted_providers));
 const imports=s=>[...s.matchAll(/^import ([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 for(const [m,s] of Object.entries(I.additional_source_texts))if(m!=="selected_registry"){const row=P.accepted_providers[m];exact("additional-source."+m,s,row.source);ok("additional-imports."+m,eq(imports(s),row.imports));}
 ok("new-imports",eq(imports(I.source),P.target.imports));
 ok("audit-import",eq(imports(I.audit),[P.target.module]));
 const all={...P.accepted_providers,...P.pending_providers,[P.target.module]:P.target},done=new Set(),active=new Set(),order=[];
 function visit(m){if(["Std","Lean"].includes(m)||done.has(m))return;if(!all[m])throw Error("Missing "+m);if(active.has(m))throw Error("Cycle "+m);active.add(m);all[m].imports.forEach(visit);active.delete(m);done.add(m);order.push(m);}
 visit(P.target.module);
 ok("minimal149",done.size===149&&Object.keys(all).length===149);
 ok("exact-topology",eq(order,P.topological_order));
 ok("exact-graph",eq(P.graph,Object.fromEntries(Object.entries(all).map(([m,r])=>[m,r.imports]))));
 ok("exact227edges",Object.values(P.graph).reduce((n,a)=>n+a.filter(x=>x in all).length,0)===227&&P.project_edge_count===227);
 ok("pending-core-literal",eq(P.pending_providers[K.target.module].source,K.target.source)&&eq(P.pending_providers[K.target.module].audit,K.target.audit)&&P.pending_providers[K.target.module].status==="SOURCE_ONLY_UNCOMPILED");
 for(const [m,r] of Object.entries(K.pending_providers))ok("pending-prior-literal."+m,eq(P.pending_providers[m],r));
 const old=I.saturated_source.match(/def SixEightSevenFifteenHistory \(t n : Nat\) \(d : Nat → Nat\) : Prop :=\n([\s\S]*?)\n\ntheorem /)[1],cut="  ∃ r R, ",at=old.indexOf(cut),inner=old.slice(at+cut.length),outer=old.slice(0,at);
 ok("old-inner-derived",inner===I.old_inner);
 ok("outer-whole-literal",I.new_predicate.startsWith(outer));
 ok("entire-inner-one-conjunct",I.source.includes("("+inner+") ∧")&&I.audit.includes("("+inner+") ∧"));
 ok("predicate-audit-literal",I.source.includes(P.target.definition_endpoints[0].declaration)&&I.audit.includes("("+I.new_predicate+") := rfl"));
 ok("public-full-type",I.source.includes(I.public_header+" := by")&&P.target.theorem_endpoints[0].header===I.public_header);
 const aq="_root_.Direct196Overflow.BSixEightSevenFifteenCallerPorts.";
 ok("full-audit-header",I.audit.includes(I.public_header.replace("theorem actual_six_eight_seven_fifteen_caller_ports","example").replace("    SixEightSevenFifteenCallerPortsHistory","    "+aq+"SixEightSevenFifteenCallerPortsHistory")));
 ok("one-full-one-predicate",P.target.full_theorem_count===1&&P.target.definition_count===1&&(I.source.match(/^theorem /gm)||[]).length===1&&(I.source.match(/^def /gm)||[]).length===1&&(I.audit.match(/^example(?:\s|\{|\()/gm)||[]).length===2);
 ok("head-only-public-entry",I.public_header.includes("(can : Canonical (orbit 196 t) d n)")&&I.public_header.includes("(head : wordPrefix (columnSum d n) 4=[6,8,7,15])")&&!I.public_header.includes("(room")&&!I.public_header.includes("(clock")&&!I.public_header.includes("(selected"));
 ok("same-old-selected-call",I.source.includes("BSixEightSevenFifteenHistory.actual_six_eight_seven_fifteen_history\n      t n d can head"));
 ok("same-core-call",I.source.includes("BSixteenEightFourZeroCallerPorts.actual_fifteen_eleven_five_nine_selected_future\n      (t-1) R r canR sourceHead far4"));
 ok("same-body-retained",I.source.includes("have keepBody := body")&&I.source.includes("r,R,keepBody,attached⟩"));
 ok("original-physical-carry-present",inner.includes("carry (columnSum r R) (R-4)=1"));
 ok("source-only",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_rebuilds===0&&P.accepted_replays===0&&P.object_acquisitions===0);
 ok("not-whole16840-exclusion",!I.public_header.includes("False")&&!I.source.includes("axiom ")&&!I.source.includes("sorry")&&!I.source.includes("admit"));
 return {schema:"p196-selected68715-caller-ports-author-checks-v1",status:rows.every(r=>r.passed)?"PASS_SOURCE_ONLY":"FINDING",passed:rows.filter(r=>r.passed).length,failed:rows.filter(r=>!r.passed).length,rows,native_actions:0,accepted_proof_replays:0,object_acquisitions:0};
}
if(typeof module!=="undefined")module.exports={check};
