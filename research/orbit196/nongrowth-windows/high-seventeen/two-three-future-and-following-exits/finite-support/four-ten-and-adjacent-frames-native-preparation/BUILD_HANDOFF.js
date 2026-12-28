const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);






function prepare(I){
 const checks=[];function ck(ok,label,evidence){if(!ok)throw new Error(label);checks.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 function pin(raw,p,label){U.exactPin(raw,p,label);ck(true,label,p);}
 ck(I.modules.length===4,"four exact source modules");
 const peer=JSON.parse(I.independent_review.raw),context=JSON.parse(I.foundation_authority.raw);
 pin(I.independent_review.raw,I.independent_review.pin,"independent receipt exact");
 pin(I.foundation_authority.raw,I.foundation_authority.pin,"accepted Foundation authority exact");
 ck(peer.status==="PASS_SOURCE_ONLY_UNCOMPILED","independent source-only verdict");
 ck(peer.metrics.checks===1598&&peer.metrics.findings===22,"independent1598+22 reused, no replay");
 ck(context.module===I.frozen_context.project_module,"Foundation module identity");
 ck(context.source.git_blob===I.frozen_context.source&&context.object.git_blob===I.frozen_context.object,"accepted exact source/object pair");
 ck(context.installed_context_policy.copy_only===true,"accepted context copy-only policy");
 ck(context.runtime.expected_version.includes("4.19.0"),"recorded runtime identity retained");
 const modules=[],arities=[];
 for(const m of I.modules){
  for(const key of ["packet","source","audit","endpoints"])pin(m[key].raw,m[key].pin,m.number+" "+key+" full body");
  const packet=JSON.parse(m.packet.raw),meta=JSON.parse(m.endpoints.raw),src=m.source.raw,audit=m.audit.raw;
  ck(packet.module===meta.module,m.number+" module metadata exact");
  ck(packet.source.git_blob===m.source.pin.git_blob&&packet.audit.git_blob===m.audit.pin.git_blob,m.number+" frozen packet pins");
  ck(meta.source.git_blob===m.source.pin.git_blob&&meta.audit.git_blob===m.audit.pin.git_blob,m.number+" full endpoint source/audit pins");
  ck(peer.source_and_audit_bindings["s"+m.number].git_blob===m.source.pin.git_blob&&peer.source_and_audit_bindings["a"+m.number].git_blob===m.audit.pin.git_blob,m.number+" exact independent source bindings");
  ck(JSON.stringify(src.match(/^import .*$/gm))===JSON.stringify(["import "+context.module]),m.number+" only accepted Foundation import");
  ck(JSON.stringify(audit.match(/^import .*$/gm))===JSON.stringify(["import "+meta.module]),m.number+" imported target module");
  ck(audit.includes("open P196.Direct196Nongrowth\n")&&!/^open Direct196Nongrowth$/m.test(audit),m.number+" audit namespace qualification");
  ck((src.match(/^#print axioms /gm)||[]).length===0,m.number+" source0 axiom reports");
  ck((audit.match(/^#print axioms /gm)||[]).length===meta.endpoints.length,m.number+" imported complete axiom report count");
  ck((src.match(/^theorem /gm)||[]).length===meta.endpoints.length,m.number+" complete public theorem coverage");
  ck(src.includes("set_option autoImplicit false"),m.number+" explicit source scope");
  ck(!/\b(sorry|axiom|admit|unsafe|native_decide)\b/.test(src),m.number+" no proof placeholder or external evaluator");
  const eps=[];
  for(const e of meta.endpoints){
   const sig=U.signature(src,e.name),example=U.signature(e.literal_audit,"","example");
   ck(sig.names.length===e.argument_count,e.name+" full arity");
   ck(JSON.stringify(sig.names)===JSON.stringify(e.arguments),e.name+" complete argument order");
   ck(sig.source_type===e.statement.trim(),e.name+" full source type literal");
   ck(example.source_type===e.statement.trim(),e.name+" full imported type literal");
   ck(audit.includes(e.literal_audit),e.name+" entire recorded audit block present");
   ck(e.literal_audit.includes("exact @"+e.fully_qualified_name+" "+e.arguments.join(" ")),e.name+" fully applied imported example");
   ck(e.literal_audit.includes("#print axioms "+e.fully_qualified_name),e.name+" exact qualified axiom query");
   ck(e.fully_qualified_name===meta.module+"."+e.name,e.name+" qualified name binding");
   arities.push(e.argument_count);eps.push(e);
  }
  modules.push({number:m.number,module:meta.module,source_path:"work/"+meta.module.replaceAll(".","/")+".lean",audit_path:"audits/"+m.number+"/ImportedAudit.lean",source:{...m.source.pin,content:src},audit:{...m.audit.pin,content:audit},endpoint_metadata:m.endpoints.pin,source_packet:m.packet.pin,full_publics:eps,axiom_reports:{compile:0,audit:eps.length},preservation:{source_byte_identical:true,audit_byte_identical:true,independent_source_only:true}});
 }
 ck(JSON.stringify(arities)===JSON.stringify(I.expected.arity_vector),"full5 arity vector27/12/22/15/23");
 ck(arities.reduce((a,b)=>a+b,0)===99,"99 explicit theorem arguments");
 const handoff={schema:"p196-219-222-native-source-handoff-v1",status:"SOURCE_REVIEW_CLOSED_NATIVE_UNBOUND_INACTIVE",repository:"taco-jpg/p196-algorithm",preparer:388,requested_by:370,proposed_owner:365,modules,scope:{new_modules:4,public_endpoints:5,full_arguments:arities,explicit_arguments:99,maximum_fresh_stages:12,stage_policy:"Only a separately authorized fresh source compile, same resulting object kernel replay, and complete imported audit per selected new module. Never rerun an accepted dependency."},independent:{reproduction:I.independent_review.pin,report:peer.report_recovery.whole,metrics:peer.metrics,replayed_here:false},context:[{module:context.module,source:context.source,accepted_object:context.object,copy_authority:I.foundation_authority.pin,admitted_parent:context.admitted_parent,policy:"Copy exactly the accepted Foundation source and object only. Verify an actual copy receipt in the selected current runtime; no accepted dependency compile/replay/audit."}],runtime_identity:context.runtime,native_bindings:null,source_owner_commit:null,existing_queue:I.existing_queue,accounting:{preparer_native:0,accepted_dependency_native:0,prior_source_attempts:"UNBOUND: owner365 retains all actual earlier attempt/debit records; this handoff does not reset or zero them.",new_execution_authority:false},history:I.history,whole_P196:"UNDECIDED"};
 const findings=[
 "Only the four exact already-reviewed sources are included; there is no proof or audit edit.",
 "Five complete public statements have99 explicit arguments, with the exact full27/12/22/15/23 vector.",
 "Each complete imported example applies every argument; compile0 and audit5 report counts are distinct.",
 "The accepted Foundation identity is the real LychrelDigitSums module, not an unbound alias.",
 "Only the accepted Foundation source/object may be copied; their original native stages are not rerun.",
 "Current carrier authentication, source-owner commit, execution activation, output objects and current-copy receipts remain unbound.",
 "The queue query11928 is read-only; no current activation is requested or authorized.",
 "Existing source/native debits and failed receipts must remain attached under execution-owner authority.",
 "Independent1598+22 is reused by exact receipt binding, not recomputed or promoted to native acceptance.",
 "The old185 audit namespace failure is retained as history; these four audits already have the qualified open.",
 "All current source files, audits and metadata are complete inputs, avoiding any reconstruction from prose.",
 "This finite handoff does not establish actual196 occurrence or any full branch closure."
 ];
 const report=U.json({schema:"p196-219-222-native-input-check-v1",status:"PASS_INACTIVE_SOURCE_HANDOFF_ONLY",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,source_edits:0,audit_edits:0,source_math_suite_replays:0,native:0,host:0,refs:0,handoff:H.textPin(U.json(handoff))});
 return {handoff:U.json(handoff),report};
}
return prepare(input);
