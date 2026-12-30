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
      if(!stack.length && s.slice(i,i+2)===":=") { end=i; break; }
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
function ok(label,v){if(!v)throw Error(label);checks.push({label,pass:true});}
function compact(s){return s.replace(/\s+/g,"");}
function pinRecord(label,r){ok(label+" raw text",typeof r?.raw==="string");const p=H.textPin(r.raw);for(const k of["bytes","sha256","git_blob"])ok(label+" "+k,p[k]===r.pin[k]);return p;}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
const foundationName="P196.Foundations.LychrelDigitSums",strongName="P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet",rayName="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay";
ok("existing owner365 only",I.preparer===388&&I.requested_by===370&&I.proposed_owner===365);
ok("two distinct inactive modes",["TWO_MODULE_FOUNDATION_ONLY","ONE_MODULE_PENDING_STRONGER28"].includes(I.mode));
ok("all new execution bindings null",Object.values(I.bindings).every(x=>x===null));
ok("no activity",Object.values(I.activity).every(x=>x===0));
ok("copy-only existing template",I.template.pin.git_blob==="ae70958822f5a71fbdf9ca5a2e1f01fc33642b33");
pinRecord("Foundation copy authority",I.foundation_copy_authority);
ok("exact Foundation copy identity",I.foundation_copy_authority.pin.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
const f=I.context.find(x=>x.module===foundationName);
ok("Foundation source identity",f?.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("Foundation accepted object identity",f?.accepted_object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
ok("Foundation copy authority binding",f?.copy_authority.git_blob===I.foundation_copy_authority.pin.git_blob);
ok("Foundation current copy not asserted",f.current_installed_copy_receipt===null&&f.current_object===null&&f.current_source_path===null&&f.current_object_path===null);
const selected=[],publics=[],stages=[],archiveModules=[],peerBindings=[],authorBindings=[];
for(const [index,m]of I.modules.entries()){
 for(const k of["source","audit","metadata","author_reproduction","author_report","peer_reproduction","peer_report"])pinRecord(m.key+" "+k,m[k]);
 if(m.author_history)pinRecord(m.key+" author history",m.author_history);
 const sig=U.signature(m.source.raw,m.endpoint),as=U.signature(m.audit.raw,"example","example"),meta=JSON.parse(m.metadata.raw),author=JSON.parse(m.author_report.raw),peer=JSON.parse(m.peer_report.raw);
 const expectedImports=I.mode==="TWO_MODULE_FOUNDATION_ONLY"?[foundationName]:[foundationName,strongName];
 const imports=(m.source.raw.match(/^import .+$/gm)||[]).map(s=>s.slice(7));
 ok(m.key+" literal complete imports",same(imports,expectedImports));
 ok(m.key+" one public theorem",(m.source.raw.match(/^theorem \w+/gm)||[]).length===1);
 ok(m.key+" exact module namespace",m.source.raw.includes("namespace "+m.name+"\n")&&m.source.raw.includes("end "+m.name));
 ok(m.key+" original arity",sig.names.length===m.arity&&meta.endpoints.length===1&&meta.endpoints[0].arity===m.arity);
 ok(m.key+" original caller order",same(meta.endpoints[0].arguments,sig.names));
 ok(m.key+" complete author type",compact(meta.endpoints[0].complete_type)===compact("∀ "+sig.binderText.trim()+", "+sig.returnType));
 ok(m.key+" audit full domain",as.binderText===sig.binderText);
 ok(m.key+" audit full result",compact(as.returnType)===compact(sig.returnType));
 const fq=m.name+"."+m.endpoint,exactLine="exact "+fq+" "+sig.names.join(" ");
 ok(m.key+" audit full application",m.audit.raw.includes(exactLine));
 ok(m.key+" audit correct import",m.audit.raw.startsWith("import "+m.name+"\n"));
 ok(m.key+" source one query",(m.source.raw.match(/^#print axioms /gm)||[]).length===1&&m.source.raw.includes("#print axioms "+m.endpoint));
 ok(m.key+" audit one qualified query",(m.audit.raw.match(/^#print axioms /gm)||[]).length===1&&m.audit.raw.includes("#print axioms "+fq));
 ok(m.key+" no placeholders in proofs",!/\b(sorry|admit|axiom|native_decide)\b/.test(m.source.raw+m.audit.raw));
 ok(m.key+" source-only author status",author.status==="PASS_SOURCE_ONLY_UNCOMPILED");
 ok(m.key+" exact author source/audit",author.source.git_blob===m.source.pin.git_blob&&author.audit.git_blob===m.audit.pin.git_blob);
 const peerSource=m.key==="seventeen"?peer.source:peer.sources[m.key==="twenty"?"twenty":"future"];
 const peerAudit=m.key==="seventeen"?peer.audit:peer.audits[m.key==="twenty"?"twenty":"future"];
 ok(m.key+" exact peer source/audit",peerSource.git_blob===m.source.pin.git_blob&&peerAudit.git_blob===m.audit.pin.git_blob);
 ok(m.key+" peer source-only status",peer.status==="PASS_SOURCE_ONLY_UNCOMPILED");
 ok(m.key+" exact peer metrics",peer.checks===m.peer_metrics.checks&&peer.findings===m.peer_metrics.findings);
 ok(m.key+" peer source unchanged",peer.candidate_source_corrections===0&&peer.candidate_audit_corrections===0);
 const leaf=m.name.split(".").at(-1),sourcePath="work/"+m.name.replace(/\./g,"/")+".lean",auditPath="audits/"+leaf+"/ImportedAudit.lean";
 const literalExample=m.audit.raw.slice(as.start,m.audit.raw.indexOf("\n#print axioms",as.end));
 const endpoint={name:m.endpoint,fully_qualified_name:fq,argument_count:m.arity,arguments:sig.names,statement:sig.source_type,header:sig.header,complete_type:meta.endpoints[0].complete_type,literal_example:literalExample,source_axiom_queries:1,imported_axiom_queries:1};
 const sm={module:m.name,source_path:sourcePath,audit_path:auditPath,path_status:"PROPOSED_ONLY_CURRENT_INSTALLATION_UNBOUND",source:m.source.pin,audit:m.audit.pin,imports,publics:[endpoint],target_object:null,current_source_path:null,current_audit_path:null,current_object_path:null,preservation:{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0},author_metadata:m.metadata.pin,author_reproduction:m.author_reproduction.pin,peer_reproduction:m.peer_reproduction.pin,author_history:m.author_history?.pin??null};
 selected.push(sm);publics.push({module:m.name,...endpoint});
 archiveModules.push({module:m.name,source_path:sourcePath,audit_path:auditPath,source:m.source,audit:m.audit,metadata:m.metadata,object:null});
 peerBindings.push({module:m.name,report:m.peer_report.pin,reproduction:m.peer_reproduction.pin,...m.peer_metrics,source_only:true,replayed_here:false});
 authorBindings.push({module:m.name,report:m.author_report.pin,reproduction:m.author_reproduction.pin,checks:author.checks,findings:author.findings,history:m.author_history?.pin??null,replayed_here:false});
 const base=index*3;
 stages.push(
 {ordinal:base+1,id:String(base+1).padStart(2,"0")+"-compile",module:m.name,kind:"FRESH_SOURCE_COMPILE",source:m.source.pin,proposed_source_path:sourcePath,object:null,execution:null,run:null,claim:null,cost:null,activation:null,command:null},
 {ordinal:base+2,id:String(base+2).padStart(2,"0")+"-replay",module:m.name,kind:"SAME_NEW_OBJECT_KERNEL_REPLAY",object_from_proposed_stage:base+1,object:null,execution:null,run:null,claim:null,cost:null,activation:null,command:null},
 {ordinal:base+3,id:String(base+3).padStart(2,"0")+"-audit",module:m.name,kind:"COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT",audit:m.audit.pin,proposed_audit_path:auditPath,source_object_from_proposed_stage:base+1,full_arguments:[m.arity],object:null,execution:null,run:null,claim:null,cost:null,activation:null,command:null});
}
ok("scope exact module count",selected.length===I.scope.new_modules);
ok("scope exact public count",publics.length===I.scope.public_endpoints);
ok("scope exact caller list",same(selected.map(m=>m.publics[0].argument_count),I.scope.full_arguments));
ok("scope exact argument sum",publics.reduce((n,p)=>n+p.argument_count,0)===I.scope.explicit_arguments);
ok("scope exactly three proposed stages per module",stages.length===I.scope.maximum_fresh_stages&&stages.length===3*selected.length);
for(const s of stages)for(const k of["object","execution","run","claim","cost","activation","command"])ok(s.id+" "+k+" remains null",s[k]===null);
let pending=null;
if(I.mode==="TWO_MODULE_FOUNDATION_ONLY"){
 ok("foundation44 exact scope",same(I.scope.full_arguments,[17,27])&&I.scope.explicit_arguments===44&&stages.length===6);
 ok("foundation44 context only accepted Foundation",I.context.length===1&&I.pending_dependency===null);
 ok("foundation44 excludes full20",selected.every(m=>m.module!== "P196.Direct196Nongrowth.SevenFourNineFourteenBounded"));
}else{
 ok("pending20 exact scope",same(I.scope.full_arguments,[20])&&I.scope.explicit_arguments===20&&stages.length===3);
 ok("pending20 exact dependency module",I.pending_dependency?.module===strongName);
 const d=I.pending_dependency;for(const k of["source","audit","source_peer"])pinRecord("pending28 "+k,d[k]);
 ok("pending28 exact unchanged source",d.source.pin.git_blob==="a75a1351381186626dc2e147648edfba9d6a1e42");
 ok("pending28 exact unchanged audit",d.audit.pin.git_blob==="975573cf0026d6791600ee74fab2ba3ae9d2acd0");
 ok("pending28 import is accepted one-ray",same(d.source.raw.match(/^import .+$/gm),["import "+rayName]));
 ok("pending28 no fabricated admission/object",d.expected_admission===null&&d.accepted_object===null&&d.current_object===null&&d.current_copy_receipt===null);
 pinRecord("existing native50 handoff",I.existing_native50);
 ok("existing route680 retained",I.existing_native50.pin.git_blob==="680f333467ecbf19c8a5ecf63a627cd80b072920"&&d.existing_route.pin.git_blob===I.existing_native50.pin.git_blob);
 const old=JSON.parse(I.existing_native50.raw),oldM=old.modules.find(m=>m.module===strongName);
 ok("native50 exact pending module bytes",oldM?.source.git_blob===d.source.pin.git_blob&&oldM?.audit.git_blob===d.audit.pin.git_blob);
 ok("native50 stages preserved",same(d.existing_route.existing_stage_ordinals,[4,5,6]));
 const ray=I.context.find(x=>x.module===rayName);
 ok("accepted transitive one-ray only",I.context.length===2&&!!ray);
 ok("one-ray exact accepted source/object",ray.source.git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&ray.accepted_object.git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f");
 ok("one-ray exact scoped admission",ray.admission.git_blob==="013d2e9b0ca67af8319e961f829375a7b59cd75c");
 ok("one-ray is copy-only context",ray.current_copy_receipt===null&&ray.current_object_path===null&&ray.current_installed_copy_receipt===null);
 ok("no other native50 source selected",selected.length===1&&!selected.some(m=>m.module===strongName));
 pending={module:d.module,status:d.status,source:d.source.pin,audit:d.audit.pin,source_imports:d.source_imports,public_arities:d.public_arities,source_peer:d.source_peer.pin,existing_route:d.existing_route,expected_admission:null,accepted_object:null,current_object:null,current_copy_receipt:null,policy:d.policy};
}
const scope={...I.scope,source_side_axiom_queries:selected.length,complete_imported_axiom_queries:selected.length,proposed_stages:stages,stage_policy:"Only existing owner365 may reconcile the registry and separately authorize stages. These are inactive proposed stages, not a new execution allowance, queue insertion, retry or cost reset."};
const archive={schema:"p196-exact-inactive-source-archive-v1",status:"SOURCE_ONLY_UNCOMPILED",packet_key:I.packet_key,modules:archiveModules,pending_dependency_source_reference:I.pending_dependency?{module:I.pending_dependency.module,source:I.pending_dependency.source,audit:I.pending_dependency.audit,status:"PENDING_REFERENCE_ONLY_NO_NEW_STAGE"}:null,source_edits:0,audit_edits:0,native:0};
const archiveRaw=U.json(archive),archivePin=H.textPin(archiveRaw);
const endpoints={schema:"p196-inactive-native-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",packet_key:I.packet_key,modules:selected.map(m=>({module:m.module,source:m.source,audit:m.audit,imports:m.imports,publics:m.publics})),public_endpoints:publics.length,full_arguments:I.scope.full_arguments,explicit_arguments:I.scope.explicit_arguments,source_side_axiom_queries:selected.length,complete_imported_axiom_queries:selected.length,source_archive:archivePin,native:0};
const endpointsRaw=U.json(endpoints),endpointsPin=H.textPin(endpointsRaw);
const sourcePacket={schema:"p196-inactive-native-source-packet-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",repository:"taco-jpg/p196-algorithm",packet_key:I.packet_key,source_archive:archivePin,endpoints:endpointsPin,modules:selected,scope,independent:peerBindings,author:authorBindings,accepted_context:I.context,pending_dependency:pending,source_owner_commit:null,current_object:null,activation:null};
const sourcePacketRaw=U.json(sourcePacket),sourcePacketPin=H.textPin(sourcePacketRaw);
const handoff={schema:"p196-inactive-native-handoff-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",repository:"taco-jpg/p196-algorithm",preparer:388,requested_by:370,proposed_owner:365,packet_key:I.packet_key,source_packet:sourcePacketPin,source_archive:archivePin,endpoints:endpointsPin,modules:selected,scope,independent:peerBindings,author:authorBindings,accepted_context:I.context,pending_dependency:pending,readiness:I.mode==="TWO_MODULE_FOUNDATION_ONLY"?"EXACT_SOURCE_READY_PENDING_EXISTING_OWNER_REGISTRY_AND_COPY_RECONCILIATION":"BLOCKED_PENDING_EXACT_STRONGER28_ADMISSION_AND_OBJECT_FROM_EXISTING_NATIVE50",expected_runtime_descriptor:I.expected_runtime_descriptor,current_runtime_receipt:null,source_owner_commit:null,native_bindings:I.bindings,existing_queue:{status:"UNBOUND_REQUIRES_OWNER365_REGISTRY_RECONCILIATION",registry_snapshot:null,enqueue_authority:false,policy:I.history_policy},accounting:{preparer_native:0,accepted_dependency_native:0,new_execution_authority:false,new_execution_identity:false,source_scope_debit:null,prior_attempts:null,prior_costs:null,policy:I.history_policy},previous_pattern:I.template,foundation_copy_authority:I.foundation_copy_authority.pin,source_history:"Source, author and independent peer histories are preserved by exact immutable references; no source/audit edit or old proof replay in this preparation.",whole_P196:"UNDECIDED",actual196_occurrence:"NOT_CLAIMED",activity:I.activity};
const handoffRaw=U.json(handoff),handoffPin=H.textPin(handoffRaw);
ok("no new native scope for pending dependency",scope.new_modules===selected.length);
ok("no activation allocated",Object.values(handoff.native_bindings).every(x=>x===null));
ok("paths remain proposed",handoff.modules.every(m=>m.current_source_path===null&&m.current_audit_path===null&&m.current_object_path===null&&m.target_object===null));
ok("no source/audit mutation",handoff.modules.every(m=>m.preservation.source_edits===0&&m.preservation.audit_edits===0));
const report={schema:"p196-inactive-native-packaging-report-v1",status:"PASS_PACKAGING_ONLY_NO_NATIVE_AUTHORITY",packet_key:I.packet_key,checks:checks.length,check_results:checks,scope:{modules:selected.length,publics:publics.length,full_arguments:I.scope.full_arguments,explicit_arguments:I.scope.explicit_arguments,proposed_stages:stages.length},literal_imports:selected.map(m=>({module:m.module,imports:m.imports})),outputs:{source_archive:archivePin,endpoints:endpointsPin,source_packet:sourcePacketPin,handoff:handoffPin},source_edits:0,audit_edits:0,old_math_replays:0,activity:I.activity,qualification:"Bounded byte/type/import/metadata packaging checks only. No Lean process, kernel replay, native audit, activation, new route, source-scope charge, or accepted-dependency revalidation is performed."};
return {schema:"p196-inactive-native-build-output-v1",packet_key:I.packet_key,files:[{path:"SOURCE_ARCHIVE.json",raw:archiveRaw,pin:archivePin},{path:"ENDPOINTS.json",raw:endpointsRaw,pin:endpointsPin},{path:"SOURCE_PACKET.json",raw:sourcePacketRaw,pin:sourcePacketPin},{path:"INACTIVE_NATIVE_HANDOFF.json",raw:handoffRaw,pin:handoffPin},{path:"PACKAGING_REPORT.json",raw:U.json(report),pin:H.textPin(U.json(report))}]};
