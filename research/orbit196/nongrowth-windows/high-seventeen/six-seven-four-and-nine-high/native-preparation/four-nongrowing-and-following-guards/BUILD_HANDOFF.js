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






function extend(I){
 const checks=[];function ck(ok,label,evidence){if(!ok)throw Error(label);checks.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 U.exactPin(I.base.raw,I.base.pin,"immutable prior handoff");U.exactPin(I.additional_peer.raw,I.additional_peer.pin,"additional independent receipt");
 const base=JSON.parse(I.base.raw),peer=JSON.parse(I.additional_peer.raw);
 ck(base.modules.length===4&&base.scope.public_endpoints===5,"entire original four-module proposal retained");
 ck(peer.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&peer.metrics.checks===1336&&peer.metrics.findings===22,"independent224/2251336+22 exact receipt");
 ck(peer.exclusions.native===0&&peer.exclusions.source226_included===false,"native and226 remain outside independent scope");
 ck(I.queue_response.event===11942&&I.queue_response.text.includes("no queued native scope"),"bounded existing219–222 intake answer retained");
 const added=[];
 for(const m of I.additional){
  for(const k of ["packet","source","audit","endpoints"])U.exactPin(m[k].raw,m[k].pin,m.number+" "+k);
  const p=JSON.parse(m.packet.raw),meta=JSON.parse(m.endpoints.raw),ps=peer.sources.find(s=>s.supplier===m.number);
  ck(ps&&ps.source.git_blob===m.source.pin.git_blob&&ps.audit.git_blob===m.audit.pin.git_blob,m.number+" exact independent pair");
  ck(p.source.git_blob===m.source.pin.git_blob&&p.audit.git_blob===m.audit.pin.git_blob,m.number+" frozen source packet pair");
  ck(meta.source.git_blob===m.source.pin.git_blob&&meta.audit.git_blob===m.audit.pin.git_blob,m.number+" full endpoint pair");
  ck(JSON.stringify(m.source.raw.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),m.number+" Foundation-only closure");
  ck(JSON.stringify(m.audit.raw.match(/^import .*$/gm))===JSON.stringify(["import "+meta.module]),m.number+" exact audit target");
  ck(m.audit.raw.includes("open P196.Direct196Nongrowth\n"),m.number+" qualified audit namespace");
  ck((m.source.raw.match(/^#print axioms /gm)||[]).length===0,m.number+" compile0 reports");
  ck((m.audit.raw.match(/^#print axioms /gm)||[]).length===meta.endpoints.length,m.number+" complete imported reports");
  ck((m.source.raw.match(/^theorem /gm)||[]).length===meta.endpoints.length,m.number+" public set complete");
  for(const e of meta.endpoints){
   const sig=U.signature(m.source.raw,e.name);
   ck(sig.source_type===e.statement.trim(),e.name+" source full type exact");
   ck(JSON.stringify(sig.names)===JSON.stringify(e.arguments)&&sig.names.length===e.argument_count,e.name+" argument order exact");
   const literal=e.literal_audit??e.literal_example;
   ck(typeof literal==="string"&&m.audit.raw.includes(literal),e.name+" full audit body present");
   ck(U.signature(literal,"","example").source_type===sig.source_type,e.name+" full imported type exact");
   ck(literal.includes("exact @"+e.fully_qualified_name+" "+e.arguments.join(" ")),e.name+" applied all arguments");
  }
  added.push({number:m.number,module:meta.module,source_path:"work/"+meta.module.replaceAll(".","/")+".lean",audit_path:"audits/"+m.number+"/ImportedAudit.lean",source:{...m.source.pin,content:m.source.raw},audit:{...m.audit.pin,content:m.audit.raw},endpoint_metadata:m.endpoints.pin,source_packet:m.packet.pin,full_publics:meta.endpoints,axiom_reports:{compile:0,audit:meta.endpoints.length},preservation:{source_byte_identical:true,audit_byte_identical:true,independent_source_only:true}});
 }
 const arities=[...base.scope.full_arguments,...added.flatMap(m=>m.full_publics.map(e=>e.argument_count))];
 ck(JSON.stringify(arities)===JSON.stringify([27,12,22,15,23,31,38,38]),"complete eight arities");
 ck(arities.reduce((a,b)=>a+b,0)===206,"206 explicit arguments");
 const out={...base,schema:"p196-219-225-native-source-handoff-v2",parent_handoff:I.base.pin,parent_reproduction:I.base.reproduction,modules:[...base.modules,...added],scope:{...base.scope,new_modules:6,public_endpoints:8,full_arguments:arities,explicit_arguments:206,maximum_fresh_stages:18},additional_independent:{reproduction:I.additional_peer.pin,report:peer.files.find(x=>x.path==="REPORT.json"),metrics:peer.metrics,replayed_here:false},existing_queue:{original_query:base.existing_queue,received_answer:I.queue_response,additional224_225:"No additional reservation or activation created. Owner365 checks its current exact queue/debits before combining these two sources with the existing inactive proposal."},history:{...base.history,addendum:I.history},accounting:{...base.accounting,preserved_base_accounting:true,additional_preparer_native:0}};
 ck(JSON.stringify(out.modules.slice(0,4))===JSON.stringify(base.modules),"whole original four modules byte-identical in successor");
 ck(JSON.stringify(out.context)===JSON.stringify(base.context)&&JSON.stringify(out.runtime_identity)===JSON.stringify(base.runtime_identity),"same accepted Foundation/runtime context");
 ck(out.native_bindings===null&&out.source_owner_commit===null,"activation/source-owner remain unbound");
 const raw=U.json(out),findings=[
 "This is a single inactive successor of the original219–222 proposal, not a second native reservation.",
 "All original four modules and both newly reviewed sources/audits remain byte-identical.",
 "The new full31/38/38 statements are fully applied; total full8 arities27/12/22/15/23/31/38/38 and206 arguments.",
 "Every module imports only the same accepted Foundation. No previous new supplier must be compiled as context.",
 "Source report counts are0; complete imported audits require8 total reports.",
 "Independent1336+22 is bound exactly and not replayed;226/227/actual24 remain outside this handoff.",
 "Owner365's bounded11942 no-queue/no-debit answer for219–222 is retained without a global absence claim.",
 "No new native activation, source owner, current copy receipt, or budget reset is created.",
 "Original accepted dependency copies remain copy-only; actual previous attempts and failed records stay preserved.",
 "The existing six-module scope is only a maximum fresh18-stage candidate pending separate Root365 authority.",
 "No source mathematics, old census, host command, provider original, ref, or native stage was executed."
 ];
 const report=U.json({schema:"p196-219-225-native-handoff-addendum-check-v1",status:"PASS_INACTIVE_SOURCE_HANDOFF_ONLY",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,handoff:H.textPin(raw),old_checks_replayed:0,native:0,source_edits:0,audit_edits:0});
 return {handoff:raw,report};
}
return extend(input);
