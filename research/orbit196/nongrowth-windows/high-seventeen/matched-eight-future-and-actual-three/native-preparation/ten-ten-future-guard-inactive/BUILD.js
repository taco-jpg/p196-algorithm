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







const I=typeof input==="string"?JSON.parse(input):input,checks=[];
function ok(name,v){if(!v)throw Error("inactive239 "+name);checks.push({name,status:"PASS"});}
for(const[k,v]of Object.entries(I.raws))ok("whole input "+k,U.json(H.textPin(v))===U.json(I.pins[k]));
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata),P=JSON.parse(I.raws.peer_report),T=JSON.parse(I.raws.prior_handoff),F=JSON.parse(I.raws.foundation_authority);
const name="ten_ten_current_guard_impossible",module="P196.Direct196Nongrowth.TenTenFutureGuardObstruction",sig=U.signature(S,name),ag=U.signature(A,"","example"),compact=x=>x.replace(/\s/g,"");
ok("exact239 source",I.pins.source.git_blob==="d9a6f03216cb55b37360e6827c36722c6bfb4b09");
ok("exact239 audit",I.pins.audit.git_blob==="922fb810131dcf3ffdd0611c6f2313677396d9ca");
ok("metadata source",U.json(M.source)===U.json(I.pins.source));
ok("metadata audit",U.json(M.audit)===U.json(I.pins.audit));
ok("module",M.module===module);
ok("single full32",M.publics.length===1&&sig.names.length===32&&M.publics[0].arity===32);
ok("complete caller order",JSON.stringify(sig.names)===JSON.stringify(M.publics[0].arguments));
ok("exact full type",compact(sig.header)===compact(M.publics[0].header)&&compact(sig.source_type)===compact(ag.source_type));
ok("fully applied audit",A.includes("exact "+module+"."+name+" "+sig.names.join(" ")));
ok("only accepted Foundation import",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
ok("one source axiom query",[...S.matchAll(/^#print axioms /gm)].length===1);
ok("one imported axiom query",[...A.matchAll(/^#print axioms /gm)].length===1);
ok("peer exact source",P.source.git_blob===I.pins.source.git_blob);
ok("peer exact audit",P.audit.git_blob===I.pins.audit.git_blob);
ok("peer121/16",P.checks===121&&P.findings.length===16&&P.status==="PASS_SOURCE_ONLY_UNCOMPILED");
ok("peer no candidate correction",P.source_corrections===0&&P.audit_corrections===0&&P.native_calls===0);
ok("Foundation13e2 copy authority",I.pins.foundation_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
ok("Foundation8a865 source",F.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("Foundation63f80 accepted object",F.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
ok("one copied project context",T.context.length===1&&T.context[0].source.git_blob===F.source.git_blob&&T.context[0].accepted_object.git_blob===F.object.git_blob);
ok("same accepted runtime identity",T.runtime_identity.expected_version.includes("4.19.0")&&T.runtime_identity.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
ok("existing owner only",I.request.owner===365&&I.request.preparer===388&&I.request.requested_by===370);
ok("no activation or reset",I.request.native_activation===false&&I.request.scope_reset===false);
ok("physical source owner remains unbound",I.request.source_owner_commit===null);
const literal=A.slice(A.indexOf("example"),A.indexOf("#print axioms")).trimEnd()+"\n";
const endpoint={name,fully_qualified_name:module+"."+name,argument_count:32,arguments:sig.names,statement:sig.source_type,literal_example:literal};
const endpoints={schema:"p196-portable-native-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,source:I.pins.source,audit:I.pins.audit,source_print_axioms:1,imported_audit_print_axioms:1,endpoints:[endpoint]};
const epraw=U.json(endpoints),eppin=H.textPin(epraw);
const sourcePath="work/P196/Direct196Nongrowth/TenTenFutureGuardObstruction.lean",auditPath="audits/TenTenFutureGuardObstruction/ImportedAudit.lean";
const packet={schema:"p196-portable-single-module-native-source-v1",status:"INACTIVE_SOURCE_ONLY",module,source_path:sourcePath,audit_path:auditPath,source:I.pins.source,audit:I.pins.audit,endpoints:eppin,imports:[T.context[0]],original_metadata:I.pins.metadata,original_packet:I.pins.author_packet,original_reproduction:I.pins.author_reproduction,independent_report:I.pins.peer_report,independent_reproduction:I.pins.peer_reproduction,source_edits:0,audit_edits:0,full_argument_counts:[32],source_axiom_queries:1,audit_axiom_queries:1,native_calls:0,source_owner_commit:null};
const packetraw=U.json(packet);
const handoff={schema:"p196-support239-inactive-native-handoff-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",repository:I.repository,preparer:388,requested_by:370,proposed_owner:365,module:{number:239,module,source_path:sourcePath,audit_path:auditPath,path_status:"PROPOSED_PATHS_ONLY_CURRENT_COPY_RECEIPTS_UNBOUND",source:{...I.pins.source,raw:S},audit:{...I.pins.audit,raw:A},endpoint_metadata:{...eppin,raw:epraw},source_packet:H.textPin(packetraw),author_metadata:I.pins.metadata,author_packet:I.pins.author_packet,author_reproduction:I.pins.author_reproduction,full_publics:[endpoint],axiom_reports:{compile:1,audit:1},preservation:{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0}},scope:{new_modules:1,public_endpoints:1,full_arguments:[32],explicit_arguments:32,maximum_fresh_stages:3,stage_policy:T.scope.stage_policy},independent:{report:I.pins.peer_report,reproduction:I.pins.peer_reproduction,checks:121,findings:16,source_corrections:0,audit_corrections:0,status:"PASS_SOURCE_ONLY_UNCOMPILED",peer_replayed_here:false,whole_readback:true,reviewer_history_preserved:true},context:T.context,runtime_identity:T.runtime_identity,source_owner_commit:null,source_owner_notice:"Root370 must bind the exact physical source-owner commit/path before any authorized original. No current source-owner or installed-copy receipt is inferred from an earlier module.",native_bindings:{activation:null,current_source_path:null,current_audit_path:null,installed_foundation_copy_receipt:null,installed_runtime_receipt:null,control:null,selected_cpu:null,target_object:null,original_result:null},existing_queue:T.existing_queue,accounting:T.accounting,previous_copy_only_route:{handoff:I.pins.prior_handoff,new_execution_authority:false},whole_P196:"UNDECIDED"};
ok("all native/current bindings remain null",Object.values(handoff.native_bindings).every(x=>x===null));
ok("prior owner accounting retained verbatim",U.json(handoff.accounting)===U.json(T.accounting)&&handoff.accounting.new_execution_authority===false&&handoff.accounting.new_execution_identity===false);
ok("no new accepted context compile",handoff.accounting.accepted_dependency_native===0&&handoff.context.length===1);
ok("exact32 full imported example",endpoint.argument_count===32&&endpoint.literal_example===literal&&compact(U.signature(literal,"","example").source_type)===compact(sig.source_type));
ok("new packet preserves original bodies",packet.source_edits===0&&packet.audit_edits===0);
return U.json({outputs:{"ENDPOINTS.json":epraw,"SOURCE_PACKET.json":packetraw,"NATIVE_HANDOFF.json":U.json(handoff)},report:{schema:"p196-support239-inactive-handoff-check-v1",status:"PASS_INACTIVE_METADATA_ONLY",checks:checks.length,check_results:checks,source:I.pins.source,audit:I.pins.audit,peer:I.pins.peer_report,public_endpoints:1,full_arguments:[32],source_axiom_queries:1,audit_axiom_queries:1,source_edits:0,audit_edits:0,source_owner_commit:null,current_bindings:"UNBOUND",activity:I.activity}});
