const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};


function checkNative35(C){
 const checks=[],findings=[];
 const stable=v=>Array.isArray(v)?v.map(stable):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])])):v;
 function ck(id,ok,evidence){if(!ok){const e=Error("CHECK FAILED "+id);e.evidence=evidence;throw e;}checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
 function eq(id,a,b){ck(id,JSON.stringify(stable(a))===JSON.stringify(stable(b)),typeof a==="string"&&a.length>800?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
 const norm=s=>s.replace(/\s+/g,"");
 function pin(id,raw,p){const q=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])eq(id+"."+k,q[k],p[k]);}
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 const pubs=s=>[...s.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 const queries=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 pin("saved_builder",C.builder.raw,C.builder.pin);pin("saved_complete_build_input",C.build_input.raw,C.build_input.pin);
 const I=JSON.parse(C.build_input.raw),F=Object.fromEntries(Object.entries(I.files).map(([k,v])=>[k,v.raw]));
 for(const[id,v]of Object.entries(I.files))pin("held_file."+id,v.raw,v.pin);
 const T=JSON.parse(F.template50),Hf=JSON.parse(C.outputs.handoff),A=JSON.parse(C.outputs.archive),E=JSON.parse(C.outputs.endpoints);
 const meta=JSON.parse(F.metadata),author=JSON.parse(F.authorReport),ar=JSON.parse(F.authorRepro),peer=JSON.parse(F.peerReport),pr=JSON.parse(F.peerRepro);
 const M="P196.Direct196Nongrowth.PreviousNineOutputObstructions";
 const names=["two_five_zero_back_nine_impossible","sixteen_fourteen_one_back_nine_impossible"],arities=[18,17];
 eq("fixed.source",U.pin(F.source).git_blob,"862c1afd36919ff90206ee891d097c1ffd8fae9d");
 eq("fixed.audit",U.pin(F.audit).git_blob,"bceb034b1a36fe3245d4aa3a0bd506717c210dd2");
 eq("fixed.template50",U.pin(F.template50).git_blob,"680f333467ecbf19c8a5ecf63a627cd80b072920");
 eq("fixed.template50_repro",U.pin(F.template50Repro).git_blob,"b6e31fbdce3bcba2656e2cdef302c41e77566440");
 eq("fixed.author_repro",U.pin(F.authorRepro).git_blob,"8c81a293c8e3236a2a7c857e9503fb63e209890d");
 eq("fixed.peer_repro",U.pin(F.peerRepro).git_blob,"300e5e8ba3368fd521290162e5a9c5d3715bb53e");
 eq("fixed.peer_report",U.pin(F.peerReport).git_blob,"6228940ae82947e6f354bd6135ad337a0d0d3e78");
 eq("source.public_names",pubs(F.source),names);
 eq("audit.named_callers",pubs(F.audit),names.map(n=>"audited_"+n));
 const deps=["P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay","P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet"];
 eq("source.exact_imports",imports(F.source),deps);eq("audit.exact_import",imports(F.audit),[M]);
 eq("source.queries",queries(F.source),names.map(n=>M+"."+n));
 eq("audit.queries",queries(F.audit),names.map(n=>M+"."+n));
 ck("source.no_holes_or_custom_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(F.source));
 eq("metadata.module",meta.module,M);eq("metadata.arities",meta.full_arities,arities);
 pin("metadata.source",F.source,meta.source);pin("metadata.audit",F.audit,meta.audit);
 const module=Hf.modules[0],metadataModule=E.modules[0];
 eq("one_target",Hf.modules.length,1);eq("one_endpoint_module",E.modules.length,1);
 eq("module.name",module.module,M);eq("module.imports",module.imports,deps);
 eq("module.source_raw",module.source.raw,F.source);eq("module.audit_raw",module.audit.raw,F.audit);
 pin("module.source_pin",module.source.raw,module.source);pin("module.audit_pin",module.audit.raw,module.audit);
 eq("module.proposed_source_path",module.source_path,"work/P196/Direct196Nongrowth/PreviousNineOutputObstructions.lean");
 eq("module.proposed_audit_path",module.audit_path,"audits/PreviousNineOutputObstructions/ImportedAudit.lean");
 eq("module.relative_path_status",module.path_status,"PROPOSED_RELATIVE_ONLY_OWNER365_MUST_BIND_ACTUAL_PATHS");
 eq("module.source_audit_preservation",module.preservation,{source_edits:0,audit_edits:0,byte_identical_to_reviewed:true});
 eq("module.queries",module.axiom_queries,{source:2,audit:2});
 const interfaces=[];
 for(let i=0;i<names.length;i++){
   const n=names[i],s=H.signature(F.source,n),a=H.signature(F.audit,"audited_"+n);
   const b=H.binders(s.header,n),ab=H.binders(a.header,"audited_"+n),p=module.full_publics[i],ep=metadataModule.full_publics[i],mp=meta.publics[i];
   eq("interface."+n+".arity",b.length,arities[i]);eq("interface."+n+".audit_arity",ab.length,arities[i]);
   eq("interface."+n+".source_header_literal",p.header,s.header);eq("interface."+n+".audit_header_literal",p.audit_header,a.header);
   eq("interface."+n+".source_result",s.result,"False");eq("interface."+n+".audit_result",a.result,s.result);
   eq("interface."+n+".metadata_header",mp.header,s.header);eq("interface."+n+".metadata_names",mp.names,b.map(x=>x.name));
   eq("interface."+n+".endpoint_copy",ep,p);eq("interface."+n+".argument_list",p.arguments,b);
   for(let j=0;j<b.length;j++){eq("argument."+n+"."+j+".name",ab[j].name,b[j].name);eq("argument."+n+"."+j+".type",norm(ab[j].type),norm(b[j].type));}
   const expected=M+"."+n+" "+b.map(x=>x.name).join(" "),block=H.block(F.audit,"audited_"+n);
   eq("interface."+n+".exact_call",p.full_call,expected);
   ck("interface."+n+".complete_applied_audit",block.includes("  exact "+expected+"\n"),{call:expected});
   eq("interface."+n+".literal_audit",p.literal_audit,block);
   eq("interface."+n+".full_qualified",p.fully_qualified_name,M+"."+n);
   eq("interface."+n+".count",p.argument_count,arities[i]);
   interfaces.push({name:M+"."+n,arity:b.length,arguments:b,full_call:expected,result:s.result});
 }
 const first=interfaces[0].arguments,second=interfaces[1].arguments;
 eq("room.first_strict",norm(first.find(x=>x.name==="hNext").type),"i+1<N");
 eq("room.second_strict",norm(second.find(x=>x.name==="hNext").type),"i+1<N");
 eq("maps.first_boundary_inclusive",norm(first.find(x=>x.name==="hMK").type),"∀r,r<N+1→nextColumnsmNr=kr");
 eq("maps.second_interior",norm(second.find(x=>x.name==="hQS").type),"∀r,r<N→nextColumnsqNr=sr");
 eq("caller_total",interfaces.reduce((a,p)=>a+p.arity,0),35);
 eq("endpoint_metadata_totals",[E.module_count,E.public_count,E.full_argument_total],[1,2,35]);eq("endpoint_metadata_arities",E.full_arities,arities);
 eq("archive.two_targets",A.files.length,2);
 eq("archive.target_source",A.files[0],{path:module.source_path,role:"PROPOSED_TARGET_SOURCE",pin:I.files.source.pin,raw:F.source});
 eq("archive.target_audit",A.files[1],{path:module.audit_path,role:"COMPLETE_TARGET_IMPORTED_AUDIT",pin:I.files.audit.pin,raw:F.audit});
 eq("archive.no_binaries",A.binary_objects_embedded,false);eq("archive.no_native",A.native,0);
 pin("handoff.archive",C.outputs.archive,Hf.source_archive);pin("handoff.endpoints",C.outputs.endpoints,Hf.endpoint_metadata);
 eq("pending.exact_modules",Hf.pending_context.map(x=>x.module),deps);
 eq("pending.archive_count",A.pending_context_source_references.length,2);
 const pendingFields=["admission","actual_execution_receipt","object","object_receipt","current_carrier","current_copy_receipt","current_object_path"];
 [["shiftSource","shiftAudit",[13]],["strongSource","strongAudit",[14,14]]].forEach(([sid,aid,ars],i)=>{
   const p=Hf.pending_context[i],a=A.pending_context_source_references[i],old=T.modules.find(x=>x.module===p.module);
   eq("pending."+i+".status",p.status,"NATIVE_PENDING_NOT_ADMITTED");
   pin("pending."+i+".source",F[sid],p.source);pin("pending."+i+".audit",F[aid],p.audit);
   eq("pending."+i+".old_source",p.source.git_blob,old.source.git_blob);eq("pending."+i+".old_audit",p.audit.git_blob,old.audit.git_blob);
   eq("pending."+i+".arities",p.selected_public_arities,ars);
   eq("pending."+i+".prerequisite",p.prerequisite_handoff,I.files.template50.pin);
   eq("pending."+i+".prerequisite_reproduction",p.prerequisite_reproduction,I.files.template50Repro.pin);
   eq("pending."+i+".source_peer",p.independent_source_review,T.independent.find(x=>x.module===p.module));
   pendingFields.forEach(k=>eq("pending."+i+".null_"+k,p[k],null));
   eq("pending."+i+".archive_source",a.source.raw,F[sid]);eq("pending."+i+".archive_audit",a.audit.raw,F[aid]);
   eq("pending."+i+".archive_status",a.status,p.status);eq("pending."+i+".archive_object",a.object,null);eq("pending."+i+".archive_admission",a.admission,null);
 });
 eq("accepted.exact_three_contexts",Hf.accepted_transitive_context,T.context);
 eq("accepted.archive_three",A.accepted_context_source_references.length,3);
 Hf.accepted_transitive_context.forEach((p,i)=>{
   const ar=A.accepted_context_source_references[i];eq("accepted."+i+".module",ar.module,p.module);pin("accepted."+i+".source",ar.raw,p.source);
   eq("accepted."+i+".literal_source",ar.raw,F[p.source_reference_file]);eq("accepted."+i+".object_reference",ar.accepted_object,p.accepted_object);
   for(const k of ["current_carrier","current_copy_receipt","current_object_path"])eq("accepted."+i+".current_"+k,p[k],null);
 });
 eq("runtime.literal_template",Hf.runtime_identity,T.runtime_identity);
 eq("copy_authority.literal",Hf.authority_files,T.authority_files);
 pin("copy_authority.raw",F.copyAuthority,Hf.authority_files.foundation_copy);
 pin("runtime.raw",F.runtimeDescriptor,Hf.authority_files.runtime_descriptor);
 eq("copy_foundation.source",Hf.accepted_transitive_context[0].source.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("copy_foundation.object",Hf.accepted_transitive_context[0].accepted_object.git_blob,"63f80c5d3211e3835241337b7622593246519fb3");
 eq("copy_zero_ray.source",Hf.accepted_transitive_context[1].source.git_blob,"ad3d3555417ceeebee040853d685087109029643");
 eq("copy_zero_ray.object",Hf.accepted_transitive_context[1].accepted_object.git_blob,"f7e4da58c893ba31d7ceb5b86b77ecccbb73b329");
 eq("copy_one_ray.source",Hf.accepted_transitive_context[2].source.git_blob,"1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903");
 eq("copy_one_ray.object",Hf.accepted_transitive_context[2].accepted_object.git_blob,"c8b6795efb31e5be4b10d73fafafc27c185ab55f");
 const nodes=[
 {module:M,raw:F.source},
 ...Hf.pending_context.map(x=>({module:x.module,raw:F[x.source_reference_file]})),
 ...Hf.accepted_transitive_context.map(x=>({module:x.module,raw:F[x.source_reference_file]}))
 ];
 eq("closure.six_project_modules",nodes.length,6);
 ck("closure.unique_modules",new Set(nodes.map(x=>x.module)).size===6);
 const graph=nodes.map(x=>({module:x.module,imports:imports(x.raw)}));
 for(const node of graph)for(const dep of node.imports)ck("closure.resolved."+node.module+"."+dep,dep==="Std"||dep==="Init"||nodes.some(x=>x.module===dep));
 eq("closure.only_standard_imports",graph.filter(x=>x.module==="P196.Foundations.LychrelDigitSums")[0].imports,["Std"]);
 ck("closure.excludes_full9_and_consumers",!nodes.some(x=>/GrowingMatchedOneEleven|SevenFourForwardContinuation|ActualEleven|PreviousNineOneBackObstruction/.test(x.module)));
 eq("handoff.status",Hf.status,"INACTIVE_SOURCE_PACKAGING_COMPLETE_DEPENDENCY_NATIVE_RECEIPTS_PENDING");
 eq("archive.status",A.status,"INACTIVE_BLOCKED_ON_EXACT_PENDING13_28_NATIVE_RECEIPTS");
 eq("handoff.ownership",[Hf.preparer,Hf.requested_by,Hf.proposed_owner],[387,370,365]);
 eq("scope.totals",[Hf.scope.new_modules,Hf.scope.public_endpoints,Hf.scope.explicit_arguments,Hf.scope.maximum_fresh_stages],[1,2,35,3]);
 eq("scope.arities",Hf.scope.full_arguments,[18,17]);eq("scope.queries",[Hf.scope.source_side_axiom_queries,Hf.scope.complete_imported_axiom_queries],[2,2]);
 eq("stages.count",Hf.scope.proposed_stages.length,3);
 eq("stages.kinds",Hf.scope.proposed_stages.map(x=>x.kind),["FRESH_SOURCE_COMPILE","SAME_NEW_OBJECT_KERNEL_REPLAY","COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT"]);
 Hf.scope.proposed_stages.forEach((s,i)=>{eq("stage."+i+".target",s.module,M);eq("stage."+i+".ordinal",s.ordinal,i+1);eq("stage."+i+".inactive",s.execution,null);});
 eq("stages.compile_source",Hf.scope.proposed_stages[0].input_source,I.files.source.pin.git_blob);
 eq("stages.object_null",Hf.scope.proposed_stages[0].result_object,null);
 eq("stages.replay_same_object",Hf.scope.proposed_stages[1].input_object_from_stage,1);
 eq("stages.replay_object_null",Hf.scope.proposed_stages[1].object,null);
 eq("stages.audit",Hf.scope.proposed_stages[2].input_audit,I.files.audit.pin.git_blob);
 eq("stages.audit_same_object",Hf.scope.proposed_stages[2].source_object_from_stage,1);
 eq("stages.audit_complete35",Hf.scope.proposed_stages[2].full_arguments,[18,17]);
 eq("native.bindings_literal_null_template",Hf.native_bindings,T.native_bindings);
 Object.entries(Hf.native_bindings).forEach(([k,v])=>eq("native.null_"+k,v,null));
 eq("native.current_source_owner_unbound",Hf.source_owner_commit,null);
 eq("native.pending_receipts_unbound",Hf.import_policy.pending_dependency_native_receipts_bound,false);
 eq("native.receipts_required",Hf.import_policy.pending13_28_objects_required,true);
 eq("native.only_new_target",Hf.import_policy.new_target_only,M);
 eq("native.no_accepted_dependency_rerun",Hf.accounting.accepted_dependency_native,0);
 eq("native.no_pending_dependency_rerun",Hf.accounting.pending_dependency_native,0);
 eq("native.no_preparer_execution",Hf.accounting.preparer_native,0);
 eq("native.no_new_authority",Hf.accounting.new_execution_authority,false);
 eq("native.no_new_identity",Hf.accounting.new_execution_identity,false);
 eq("native.no_old_math_replay",Hf.accounting.old_mathematical_suites_replayed,0);
 eq("native.no_author_replay",Hf.accounting.author_builders_replayed,0);
 ck("native.all_costs_preserved",Hf.accounting.prior_attempts_and_costs.includes("preserve every existing365")&&Hf.accounting.prior_attempts_and_costs.includes("No cost or quota reset"));
 eq("queue.latest_reported_event",Hf.existing_queue.coordination_notice.latest_owner_event_reported_by_root,13219);
 eq("queue.no50_admission_held",Hf.existing_queue.coordination_notice.ray50_admission_held,false);
 eq("queue.exact_pending_handoff",Hf.existing_queue.prerequisite_handoff,I.files.template50.pin);
 ck("queue.requires_actual50",Hf.existing_queue.owner_must_first[0].includes("actual50")&&Hf.existing_queue.owner_must_first[0].includes("13/28 objects"));
 ck("queue.owner_reconciliation",Hf.existing_queue.owner_must_first[1].includes("queued, active and completed"));
 ck("queue.preserve_debits",Hf.existing_queue.owner_must_first[2].includes("failure, debit, cleanup cost and remaining budget"));
 eq("delivery.no_rejoin",Hf.delivery.preparer_session,"LOST_NOT_REJOINED");
 eq("delivery.no_session_created",Hf.delivery.new_session_created,false);
 eq("delivery.no_selection",Hf.delivery.current_execution_selected,false);
 eq("delivery.existing_root_relay",Hf.delivery.route,"Root370 relay to existing owner365");
 eq("review.author_counts",[author.checks,author.findings],[278,16]);eq("review.peer_counts",[peer.checks,peer.findings],[242,12]);
 eq("review.author_repro_counts",[ar.expected.checks,ar.expected.findings],[278,16]);
 eq("review.peer_repro_counts",[pr.checks,pr.findings],[242,12]);
 pin("review.author_source",F.source,author.source);pin("review.author_audit",F.audit,author.audit);
 pin("review.peer_source",F.source,peer.source);pin("review.peer_audit",F.audit,peer.audit);
 eq("review.peer_report_binding",pr.report.git_blob,I.files.peerReport.pin.git_blob);
 eq("review.peer_source_only",pr.status,"INDEPENDENT_PASS_SOURCE_ONLY_UNCOMPILED");
 eq("review.peer_not_replayed",Hf.independent.peer_replayed_here,false);eq("review.author_not_replayed",Hf.author.author_replayed_here,false);
 eq("review.preserved_author_invocation",Hf.preserved_history.author_invocation_failure,I.files.authorInvocationFailure.pin);
 eq("review.preserved_author_packaging",Hf.preserved_history.author_packaging_history,I.files.authorPackageHistory.pin);
 eq("review.preserved_root_failure",Hf.preserved_history.root_peer_failure,I.files.peerFailure.pin);
 eq("review.preserved_root_correction",Hf.preserved_history.root_peer_correction,I.files.peerHistory.pin);
 eq("review.original_peer_successful_runs",JSON.parse(F.peerExecution).successful_review_executions,1);
 eq("review.original_author_successful_runs",JSON.parse(F.authorExecution).successful_complete_runs,2);
 eq("packaging.builds",C.build_evidence.packaging_constructions,2);eq("packaging.whole_outputs_equal",C.build_evidence.complete_outputs_identical,true);
 eq("packaging.no_source_builder_replay",C.build_evidence.source_author_builders_replayed,0);
 eq("scope.no_source_edits",Hf.preserved_history.source_edits,0);eq("scope.no_audit_edits",Hf.preserved_history.audit_edits,0);
 eq("scope.no_actual196",Hf.actual196_occurrence,false);eq("scope.no_global_claim",Hf.whole_P196,"UNDECIDED");
 findings.push(
 "The selected source and imported caller audit are whole-byte exact862c/bceb; no source or proof is generated or changed.",
 "The single module has two public endpoints with full18/17 binders. All35 audit arguments and both fully qualified axiom queries are present.",
 "Both original strict room hypotheses and the distinct boundary-inclusive versus interior maps remain literal.",
 "The source archive separates the two fresh target files, two pending dependency modules, and three accepted transitive source references.",
 "The direct13/28 imports match the selected inactive50 source/audit identities. Their admission, execution receipt, object and installed-copy slots remain null.",
 "Owner365 must obtain the actual50 receipts and exact13/28 objects before this module can be selected. This package neither compiles nor admits those dependencies.",
 "The closed import graph contains exactly six project modules: this target, pending13/28, Foundation and the two original accepted rays. Full9 and actual24 consumers are excluded.",
 "The accepted Foundation and two ray context bindings, copy authority and runtime identity are literal from the established inactive50 handoff.",
 "Only three stages are proposed for this new module: compile, same resulting object replay and full imported audit. No stage executes here.",
 "Every execution, task, claim, run, control, path, object, cost and remaining-budget binding stays null.",
 "All existing owner365 failures, debits, cleanup costs and remaining budgets must be reconciled without reset or duplicate activation.",
 "The author278/16 and Root242/12 source reviews are bound without replay. Their invocation, packaging and reviewer-only histories remain intact.",
 "The original Root peer had one successful selected execution; this package does not retroactively claim two original peer runs or rewrite historical custody labels.",
 "The package is inactive and source-only, with no new native admission, session, actual196 occurrence or global closure."
 );
 return {schema:"p196-native35-bounded-packaging-check-report-v1",decision:"PASS_INACTIVE_PACKAGING_ONLY_NATIVE_PENDING",
 checks:checks.length,findings:findings.length,checks_detail:checks,findings_text:findings,
 selected:{source:I.files.source.pin,audit:I.files.audit.pin,archive:U.pin(C.outputs.archive),endpoints:U.pin(C.outputs.endpoints),handoff:U.pin(C.outputs.handoff)},
 metrics:{modules:1,publics:2,full_arities:[18,17],arguments:35,proposed_stages:3,pending_dependency_modules:2,accepted_transitive_modules:3,import_closure_project_modules:6,source_queries:2,audit_queries:2},
 interfaces,import_graph:graph,
 reused:{author:{checks:278,findings:16,reproduction:I.files.authorRepro.pin},peer:{checks:242,findings:12,reproduction:I.files.peerRepro.pin},inactive50:I.files.template50.pin},
 activities:{new_packaging_checks_only:true,old_math_replay:0,author_builder_replay:0,native:0,host:0,activation:0,ref_mutations:0,source_edits:0,audit_edits:0}
 };
}
