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
function ok(n,v){if(!v)throw Error("inactive54 "+n);checks.push({name:n,status:"PASS"});}
for(const[k,v]of Object.entries(I.raws))ok("whole input "+k,U.json(H.textPin(v))===U.json(I.pins[k]));
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata),P=JSON.parse(I.raws.peer_report),T=JSON.parse(I.raws.prior_handoff),module=I.expected.module,compact=x=>x.replace(/\s/g,"");
ok("sourcea33e exact",I.pins.source.git_blob==="a33e0885ad2f20c63360039cbe437ea8dc246bcf");
ok("current audit29058 exact",I.pins.audit.git_blob==="29058e79f607b8f199653e88a661620e657aefb2");
ok("full metadata binding",U.json(M.source)===U.json(I.pins.source)&&U.json(M.audit)===U.json(I.pins.audit)&&M.module===module);
ok("accepted Foundation only",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
const starts=[...A.matchAll(/^example\b/gm)].map(x=>x.index);ok("three imported examples",starts.length===3);
const eps=[];
for(let n=0;n<I.expected.names.length;n++){
 const name=I.expected.names[n],s=U.signature(S,name),slice=A.slice(starts[n],starts[n+1]??A.length),a=U.signature(slice,"","example");
 ok(name+" complete arity",s.names.length===I.expected.arities[n]&&M.publics[n].arity===s.names.length);
 ok(name+" exact type",compact(s.source_type)===compact(a.source_type)&&compact(s.header)===compact(M.publics[n].header));
 ok(name+" complete audit arguments",slice.includes("exact "+module+"."+name+" "+s.names.join(" ")));
 const end=slice.indexOf("#print axioms"),literal=slice.slice(0,end).trimEnd()+"\n";
 eps.push({name,fully_qualified_name:module+"."+name,argument_count:s.names.length,arguments:s.names,statement:s.source_type,literal_example:literal});
}
ok("all54 callers",eps.reduce((a,e)=>a+e.argument_count,0)===54);
ok("source3 reports",[...S.matchAll(/^#print axioms /gm)].length===3);
ok("audit3 reports",[...A.matchAll(/^#print axioms /gm)].length===3);
ok("exact independent245/18",P.checks===245&&P.findings===18&&P.status==="PASS_SOURCE_ONLY_UNCOMPILED");
ok("independent source/audit exact",U.json(P.source)===U.json(I.pins.source)&&U.json(P.audit)===U.json(I.pins.audit));
ok("independent no candidate changes",P.candidate_source_corrections===0&&P.candidate_audit_corrections===0);
ok("template exact existing239",I.pins.prior_handoff.git_blob==="e99c3fce288ad72887f3d973cee25349a7d19fd4");
ok("one accepted Foundation context",T.context.length===1&&T.context[0].source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&T.context[0].accepted_object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
ok("existing13e2 copy authority",T.context[0].copy_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
ok("same recorded runtime4.19",T.runtime_identity.expected_version.includes("4.19.0")&&T.runtime_identity.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
ok("no execution authority or identity",I.request.native_activation===false&&I.request.new_identity===false&&I.request.scope_reset===false);
const endpoints={schema:"p196-portable-native-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,source:I.pins.source,audit:I.pins.audit,source_print_axioms:3,imported_audit_print_axioms:3,endpoints:eps},epraw=U.json(endpoints);
const spath="work/P196/Direct196Nongrowth/SevenThreeForwardObstruction.lean",apath="audits/SevenThreeForwardObstruction/ImportedAudit.lean";
const packet={schema:"p196-portable-single-module-native-source-v1",status:"INACTIVE_SOURCE_ONLY",module,source_path:spath,audit_path:apath,source:I.pins.source,audit:I.pins.audit,endpoints:H.textPin(epraw),imports:T.context,original_metadata:I.pins.metadata,original_reproduction:I.pins.author_reproduction,independent_report:I.pins.peer_report,independent_reproduction:I.pins.peer_reproduction,full_argument_counts:[10,23,21],source_axiom_queries:3,audit_axiom_queries:3,source_edits:0,audit_edits:0,source_owner_commit:null,native_calls:0,preserved_author_audit_history:{original:"e9682b9de1b2f0cc077d58d7003ffac652066813",current:I.pins.audit.git_blob,correction:"b8201f4db49ea8ac14f79a2a30fbe0a2124af262",detail:"Only the three omitted := by separators were added before native; source unchanged."}},praw=U.json(packet);
const handoff={schema:"p196-upstream54-inactive-native-handoff-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",repository:T.repository,preparer:388,requested_by:370,proposed_owner:365,module:{module,source_path:spath,audit_path:apath,path_status:"PROPOSED_PATHS_ONLY_CURRENT_COPY_RECEIPTS_UNBOUND",source:{...I.pins.source,raw:S},audit:{...I.pins.audit,raw:A},endpoint_metadata:{...H.textPin(epraw),raw:epraw},source_packet:H.textPin(praw),author_metadata:I.pins.metadata,author_reproduction:I.pins.author_reproduction,full_publics:eps,axiom_reports:{compile:3,audit:3},preservation:{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0}},scope:{new_modules:1,public_endpoints:3,full_arguments:[10,23,21],explicit_arguments:54,maximum_fresh_stages:3,stage_policy:T.scope.stage_policy},independent:{report:I.pins.peer_report,reproduction:I.pins.peer_reproduction,checks:245,findings:18,source_corrections:0,audit_corrections:0,status:"PASS_SOURCE_ONLY_UNCOMPILED",peer_replayed_here:false,whole_readback:true,reviewer_history_preserved:true},context:T.context,runtime_identity:T.runtime_identity,source_owner_commit:null,source_owner_notice:"Root370 must bind the exact physical source-owner commit and paths for this distinct module; prior239 ownership is not transferred or inferred.",native_bindings:T.native_bindings,existing_queue:T.existing_queue,accounting:T.accounting,previous_copy_only_route:{handoff:I.pins.prior_handoff,new_execution_authority:false},preserved_audit_history:packet.preserved_author_audit_history,whole_P196:"UNDECIDED"};
ok("all current native bindings unbound",Object.values(handoff.native_bindings).every(x=>x===null));
ok("old debits and owner registry unchanged",U.json(handoff.accounting)===U.json(T.accounting)&&U.json(handoff.existing_queue)===U.json(T.existing_queue));
ok("Foundation copy-only context unchanged",U.json(handoff.context)===U.json(T.context));
ok("separate exact source scope",handoff.module.module!==T.module.module&&handoff.module.source.git_blob!==T.module.source.git_blob&&handoff.scope.maximum_fresh_stages===3);
ok("no source or audit edit",packet.source_edits===0&&packet.audit_edits===0);
return U.json({outputs:{"ENDPOINTS.json":epraw,"SOURCE_PACKET.json":praw,"NATIVE_HANDOFF.json":U.json(handoff)},report:{schema:"p196-upstream54-inactive-native-preflight-v1",status:"PASS_INACTIVE_METADATA_ONLY",checks:checks.length,check_results:checks,source:I.pins.source,audit:I.pins.audit,public_endpoints:3,full_arguments:[10,23,21],source_axiom_queries:3,audit_axiom_queries:3,peer:I.pins.peer_report,source_edits:0,audit_edits:0,current_bindings:"UNBOUND",activity:I.activity}});
