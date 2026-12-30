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






function run(input) {
  const I=typeof input==="string"?JSON.parse(input):input;
  const checks=[];
  function ok(label,value){if(!value)throw Error(label);checks.push({label,pass:true});}
  for(const key of ["source","audit","metadata","packet","author_reproduction","peer_report","peer_reproduction","foundation_authority"]){
    U.exactPin(I[key],I.expected[key],key);ok("exact whole "+key,true);
  }
  const M=JSON.parse(I.metadata), F=JSON.parse(I.foundation_authority), P=JSON.parse(I.peer_report), R=JSON.parse(I.peer_reproduction);
  ok("single accepted Foundation import",I.source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
  ok("one module",M.module==="P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards");
  ok("two full public endpoints",M.endpoints.length===2);
  ok("full12 and full16",M.endpoints.map(e=>e.argument_count).join(",")==="12,16");
  for(const e of M.endpoints){
    const s=U.signature(I.source,e.name);
    ok(e.name+" exact names",U.json(s.names)===U.json(e.arguments));
    ok(e.name+" complete type",s.source_type.trim()===e.statement.trim());
    ok(e.name+" exact complete example",I.audit.includes(e.literal_example));
    ok(e.name+" complete application",e.literal_example.trimEnd().endsWith("exact @"+e.fully_qualified_name+" "+e.arguments.join(" ")));
  }
  ok("no source axiom reports",(I.source.match(/^#print axioms /gm)||[]).length===0&&M.source_print_axioms===0);
  ok("two imported axiom reports",(I.audit.match(/^#print axioms /gm)||[]).length===2&&M.imported_audit_print_axioms===2);
  ok("qualified audit namespace",I.audit.includes("open P196.Direct196Nongrowth")&&!/^open Direct196Nongrowth/m.test(I.audit));
  ok("no unsafe proof placeholders",!/^\s*(axiom|opaque)\s/m.test(I.source)&&!/(^|\W)(sorry|admit|native_decide)(\W|$)/.test(I.source));
  ok("peer exact source",P.source.git_blob===M.source.git_blob&&R.source.git_blob===M.source.git_blob);
  ok("peer exact audit",P.audit.git_blob===M.audit.git_blob&&R.audit.git_blob===M.audit.git_blob);
  ok("peer229 and18",P.checks===229&&P.findings===18&&R.checks===229&&R.findings===18);
  ok("peer no native",P.native===0&&R.native===0);
  ok("Foundation exact source",F.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ok("Foundation exact object",F.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
  ok("Foundation exact authority",I.expected.foundation_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
  ok("Foundation only copied project context",F.installed_context_policy.project_modules===1&&F.installed_context_policy.copy_only===true);
  ok("root source-owner commit",/^[0-9a-f]{40}$/.test(I.source_owner_commit));
  const handoff={
    schema:"p196-native233-inactive-handoff-v1",status:"INACTIVE_REVIEWED_SOURCE_ONLY_UNCOMPILED",repository:I.repository,
    preparer:"Support388",requested_by:"Root370",proposed_owner:"Existing native365 only",
    module:{number:233,module:M.module,source_path:"work/P196/Direct196Nongrowth/GrowingEighteenTwelveAdjacentGuards.lean",audit_path:"audits/233/ImportedAudit.lean",
      path_status:"PROPOSED_LOCAL_INSTALL_PATHS_NOT_CURRENT_COPY_RECEIPTS",
      source:{...M.source,raw:I.source},audit:{...M.audit,raw:I.audit},endpoint_metadata:{...I.expected.metadata,raw:I.metadata},source_packet:I.expected.packet,
      author_reproduction:I.expected.author_reproduction,full_publics:M.endpoints,axiom_reports:{compile:0,audit:2},preservation:{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0}},
    scope:{new_modules:1,public_endpoints:2,full_arguments:[12,16],explicit_arguments:28,maximum_fresh_stages:3,
      stage_policy:"Only the existing owner may authorize one fresh source compile, same resulting object kernel replay, and complete imported audit. This handoff does not activate, queue, rerun, or authorize any stage."},
    independent:{report:I.expected.peer_report,reproduction:I.expected.peer_reproduction,checks:229,findings:18,source_corrections:0,audit_corrections:0,
      source_status:"PASS_SOURCE_ONLY_UNCOMPILED",replayed_here:false,readback_here:true,
      reviewer_history:"The peer-only multi-example parser correction is preserved in the complete independent reproduction; no source or audit change."},
    context:[{module:F.module,source:F.source,accepted_object:F.object,copy_authority:I.expected.foundation_authority,admitted_parent:F.admitted_parent,
      policy:"Copy only the exact already accepted Foundation source and object. Authenticate the existing current carrier and preserve a genuine installed-copy receipt; do not compile, replay, or audit the accepted dependency."}],
    runtime_identity:F.runtime,source_owner_commit:I.source_owner_commit,source_owner_notice:I.owner_notice,
    native_bindings:{activation:null,current_source_path:null,current_audit_path:null,installed_foundation_copy_receipt:null,installed_runtime_receipt:null,control:null,selected_cpu:null,target_object:null,original_result:null},
    existing_queue:{status:"UNBOUND_REQUIRES_EXISTING_OWNER365_REGISTRY_RECONCILIATION",
      collision_policy:"Check exact source/audit identities against all queued, active and completed attempts before any separate activation. Preserve every earlier failure, original receipt and source/native scope debit; this handoff grants no retry or cost reset."},
    accounting:{preparer_native:0,accepted_dependency_native:0,new_execution_authority:false,new_execution_identity:false,prior_source_attempts:"UNBOUND: preserve the existing owner registry and every actual earlier attempt/debit."},
    previous_copy_only_route:I.prior_copy_only_route,whole_P196:"UNDECIDED"};
  const report={schema:"p196-native233-inactive-data-review-v1",status:"PASS_INACTIVE_METADATA_ONLY",checks:checks.length,check_results:checks,
    source:M.source,audit:M.audit,full_arities:[12,16],axiom_reports:{source:0,audit:2},peer:{checks:229,findings:18,report:I.expected.peer_report,reproduction:I.expected.peer_reproduction},
    handoff:H.textPin(U.json(handoff)),source_or_audit_mutations:0,old_suite_replays:0,native:0,provider_acquisitions:0,ref_actions:0,activation:false};
  return {handoff:U.json(handoff),report:U.json(report)};
}
