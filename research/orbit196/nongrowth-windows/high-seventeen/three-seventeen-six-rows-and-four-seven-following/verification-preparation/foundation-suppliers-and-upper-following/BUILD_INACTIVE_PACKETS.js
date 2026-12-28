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






const I=typeof INPUT==="string"?JSON.parse(INPUT):INPUT;
const checks=[];
function ok(condition,label,detail=null){if(!condition)throw Error(label+(detail?": "+JSON.stringify(detail):""));checks.push({label,pass:true,detail});}
function compact(x){return x.replace(/\s+/g,"");}
function rec(key){const r=I.records[key];ok(!!r&&typeof r.raw==="string","complete input record "+key);const pin=H.textPin(r.raw);ok(pin.git_blob===r.pin.git_blob&&pin.sha256===r.pin.sha256&&pin.bytes===r.pin.bytes,"exact input bytes "+key);return r;}
function jrec(key){return JSON.parse(rec(key).raw);}
function same(a,b,label){ok(compact(a)===compact(b),label);}
function pinOnly(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
function auditDeclarations(audit){
 const ms=Array.from(audit.matchAll(/^(?:theorem\s+([A-Za-z0-9_]+)|example)\b/gm));
 return ms.map((m,i)=>{
  let end=i+1<ms.length?ms[i+1].index:audit.length;
  const q=audit.indexOf("\n#print ",m.index);if(q>=0&&q<end)end=q;
  const raw=audit.slice(m.index,end).trim()+"\n";
  const name=m[1]||"inactive_packaging_example_"+i;
  const parse=m[1]?raw:raw.replace(/^example\b/,"theorem "+name);
  return {raw,name,signature:U.signature(parse,name),parse};
 });
}
const base=jrec("current44_handoff"),prior20=jrec("current20_handoff");
ok(base.proposed_owner===365&&prior20.proposed_owner===365,"existing route owner365");
ok(base.modules.length===2&&prior20.modules.length===1,"bounded retained packet inventories");
const foundation=base.accepted_context.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
ok(!!foundation,"exact accepted Foundation context retained");
ok(foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2","accepted Foundation source");
ok(foundation.accepted_object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3","accepted Foundation object");
ok(foundation.copy_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e","accepted Foundation copy authority");
ok(foundation.current_installed_copy_receipt===null&&foundation.current_object===null,"current Foundation installation remains unbound");
const small=base.modules.find(x=>x.module==="P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing");
ok(!!small,"pending Small17 found in existing44");
ok(small.source.git_blob==="6971838a438951adcda6079158a3f5988ee47082"&&small.audit.git_blob==="1011a899265ac0ee63a0f695b74ba096215839ae","exact repaired pending Small17 pair");
const smallSource=rec("pending_small17_source"),smallAudit=rec("pending_small17_audit");
ok(smallSource.pin.git_blob===small.source.git_blob&&smallAudit.pin.git_blob===small.audit.git_blob,"pending dependency bytes match existing44");
ok(JSON.stringify(smallSource.raw.match(/^import\s+(.+)$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),"pending Small17 imports Foundation only");
ok(small.target_object===null,"no Small17 object fabricated");
const oldNames=new Set([...base.modules,...prior20.modules].map(m=>m.module));
const descriptors=[];
for(const m of I.modules){
 const source=rec(m.key+"_source"),audit=rec(m.key+"_audit");
 ok(source.pin.git_blob===m.source&&audit.pin.git_blob===m.audit,"selected current source/audit "+m.key);
 const imports=Array.from(source.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),x=>x[1]);
 const expected=m.key==="upper21"?[small.module]:[foundation.module];
 ok(JSON.stringify(imports)===JSON.stringify(expected),"literal import closure "+m.key);
 ok(source.raw.includes("namespace "+m.module+"\n"),"exact source namespace "+m.key);
 const publicNames=Array.from(source.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm),x=>x[1]);
 ok(JSON.stringify(publicNames)===JSON.stringify(m.endpoints.map(x=>x[0])),"complete public declaration inventory "+m.key);
 ok(!oldNames.has(m.module),"module distinct from retained44/20 "+m.key);
 ok(!/^\s*(?:axiom|opaque|constant)\s/m.test(source.raw)&&!/\b(?:sorry|admit)\b/.test(source.raw),"no placeholder declarations "+m.key);
 const adecls=auditDeclarations(audit.raw);
 ok(adecls.length===m.endpoints.length,"complete audit declarations "+m.key);
 ok(JSON.stringify(Array.from(audit.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),x=>x[1]))===JSON.stringify([m.module]),"audit imports selected module "+m.key);
 const publics=m.endpoints.map(([name,arity],idx)=>{
  const sig=U.signature(source.raw,name),ad=adecls[idx],fq=m.module+"."+name;
  ok(sig.names.length===arity,"full explicit arity "+fq);
  same(ad.signature.source_type,sig.source_type,"complete imported type "+fq);
  ok(JSON.stringify(ad.signature.names)===JSON.stringify(sig.names),"audit caller order "+fq);
  const body=ad.parse.slice(ad.signature.end+2).trim();
  same(body,"by\n  exact "+fq+" "+sig.names.join(" "),"fully applied imported audit "+fq);
  const sourceQ=Array.from(source.raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm),x=>x[1]);
  const auditQ=Array.from(audit.raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm),x=>x[1]);
  ok(sourceQ.filter(x=>x===name||x===fq).length===1,"one source axiom query "+fq);
  ok(auditQ.filter(x=>x===fq).length===1,"one fully qualified imported axiom query "+fq);
  return {name,fully_qualified_name:fq,argument_count:arity,arguments:sig.names,binder_groups:sig.groups,statement:sig.source_type,header:sig.header,complete_type:"∀ "+sig.binderText.trim()+", "+sig.returnType.trim(),literal_imported_declaration:ad.raw,source_axiom_queries:1,imported_axiom_queries:1};
 });
 ok((source.raw.match(/^#print axioms /gm)||[]).length===publics.length,"complete source query inventory "+m.key);
 ok((audit.raw.match(/^#print axioms /gm)||[]).length===publics.length,"complete audit query inventory "+m.key);
 const peerRecord=rec(m.key+"_peer_reproduction"),peer=JSON.parse(peerRecord.raw);
 ok(peerRecord.pin.git_blob===m.peer.reproduction,"selected peer reproduction "+m.key);
 ok(peer.source.git_blob===m.source&&peer.audit.git_blob===m.audit,"peer binds selected pair "+m.key);
 ok(peer.checks===m.peer.checks&&peer.findings===m.peer.findings&&peer.report.git_blob===m.peer.report,"exact closed peer counts/report "+m.key);
 const author=rec(m.key+"_author_reproduction");ok(author.pin.git_blob===m.author.reproduction,"original author reproduction preserved "+m.key);
 const histories=m.history_records.map(key=>({key,pin:pinOnly(rec(key).pin)}));
 const leaf=m.module.split(".").at(-1);
 descriptors.push({
  key:m.key,module:m.module,source_path:"work/"+m.module.replace(/\./g,"/")+".lean",audit_path:"audits/"+leaf+"/ImportedAudit.lean",path_status:"PROPOSED_ONLY_CURRENT_INSTALLATION_UNBOUND",
  source:pinOnly(source.pin),audit:pinOnly(audit.pin),imports,publics,target_object:null,current_source_path:null,current_audit_path:null,current_object_path:null,
  preservation:{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0},
  author:{...m.author,reproduction:pinOnly(author.pin),replayed_here:false},
  independent:{checks:peer.checks,findings:peer.findings,report:pinOnly(peer.report),reproduction:pinOnly(peerRecord.pin),status:"SOURCE_REVIEW_ONLY_NOT_NATIVE",replayed_here:false},
  history:histories
 });
}
ok(descriptors.length===5,"five frozen modules retained");
ok(descriptors.reduce((n,m)=>n+m.publics.length,0)===7,"seven complete public endpoints retained");
ok(descriptors.reduce((n,m)=>n+m.publics.reduce((a,p)=>a+p.argument_count,0),0)===146,"original total146 preserved across split");
ok(I.selected_split.selected_split.foundation125.join(",")==="general30,next18,d4_40,narrow37"&&I.selected_split.selected_split.pending21.join(",")==="upper21","Root selected125/21 split preserved");
const forbiddenNewKeys=["claim","run","execution","plan","ACT","cost","activation","control","controller","object","original_result","source_owner_commit","current_source_path","current_audit_path","current_object_path","installed_dependency_receipts","installed_runtime_receipt","selected_cpu"];
const nullBindings=Object.fromEntries(forbiddenNewKeys.map(k=>[k,null]));
const policy="Only existing owner365 may reconcile the registry, queue, installed copies and prior accounting before any separately authorized execution. This preparation is not an activation, queue insertion, retry, new route, new budget or accounting reset.";
const pending={module:small.module,status:"PENDING_ADMISSION_THROUGH_EXISTING44_ONLY",source:pinOnly(small.source),audit:pinOnly(small.audit),existing_preparation:pinOnly(rec("current44_handoff").pin),source_scope_already_prepared_elsewhere:true,additional_compile_stages_here:0,admission:null,object:null,current_installed_copy_receipt:null,claim:null,run:null,execution:null,plan:null,ACT:null,cost:null,activation:null,controller:null,qualification:"Root holds no genuine Small17 native admission in its checked current work. No global registry absence claim; owner365 must reconcile exact existing44 before use. Source review is not native admission."};
const splitRecord={schema:"p196-inactive146-import-finding-and-split-v1",status:"PRESERVED_PROPOSAL_CORRECTED_BEFORE_EXECUTION",original_proposal:I.selected_split.original_proposal,observed_imports:descriptors.map(m=>({module:m.module,source:m.source,imports:m.imports})),finding:"Upper21 imports SevenFourNineThirteenSmallFollowing; the earlier all-five-Foundation description was incorrect.",selected_split:{foundation125:{modules:4,publics:6,arguments:125,proposed_stages:12},pending21:{modules:1,publics:1,arguments:21,proposed_stages:3,pending_dependency:pending}},source_edits:0,audit_edits:0,duplicate_dependency_compile:0,root_decision:I.selected_split,duplicate_check:I.duplicate_check,activity:I.activity};
const splitRaw=U.json(splitRecord),files=[{path:"SPLIT_SCOPE.json",raw:splitRaw,pin:H.textPin(splitRaw)}],summaries=[];
for(const [key,selected,total] of [["foundation125",["general30","next18","d4_40","narrow37"],125],["pending21",["upper21"],21]]){
 const mods=selected.map(k=>descriptors.find(m=>m.key===k)),dep=key==="pending21"?pending:null;
 const full=mods.flatMap(m=>m.publics.map(p=>p.argument_count));
 ok(full.reduce((a,b)=>a+b,0)===total,key+" explicit argument total");
 const sourceFiles=mods.flatMap(m=>[{path:m.source_path,kind:"LEAN_SOURCE",module:m.module,pin:m.source,raw:rec(m.key+"_source").raw},{path:m.audit_path,kind:"COMPLETE_IMPORTED_AUDIT",module:m.module,pin:m.audit,raw:rec(m.key+"_audit").raw}]);
 const archive={schema:"p196-exact-source-archive-v1",status:"SOURCE_ONLY_UNCOMPILED",packet_key:key,files:sourceFiles,accepted_context:[foundation],pending_dependency:dep,preservation:{all_source_audit_bytes_unchanged:true,old_proofs_replayed:false},activity:I.activity};
 const archiveRaw=U.json(archive),archivePin=H.textPin(archiveRaw);
 const endpoints={schema:"p196-full-imported-endpoints-v1",packet_key:key,modules:mods.map(m=>({module:m.module,source:m.source,audit:m.audit,publics:m.publics})),public_endpoints:mods.reduce((n,m)=>n+m.publics.length,0),full_arguments:full,explicit_arguments:total,source_side_axiom_queries:full.length,complete_imported_axiom_queries:full.length,status:"EXACT_TYPES_AND_FULL_APPLICATIONS_SOURCE_ONLY"};
 const endpointRaw=U.json(endpoints),endpointPin=H.textPin(endpointRaw);
 const stageObjects=[];
 for(const m of mods){
  const start=stageObjects.length+1;
  stageObjects.push({ordinal:start,id:String(start).padStart(2,"0")+"-compile",module:m.module,kind:"FRESH_SOURCE_COMPILE",source:m.source,proposed_source_path:m.source_path,object:null,execution:null,run:null,claim:null,plan:null,ACT:null,cost:null,activation:null,controller:null,command:null});
  stageObjects.push({ordinal:start+1,id:String(start+1).padStart(2,"0")+"-replay",module:m.module,kind:"DEFAULT_SAME_NEW_OBJECT_KERNEL_REPLAY",object_from_proposed_stage:start,object:null,execution:null,run:null,claim:null,plan:null,ACT:null,cost:null,activation:null,controller:null,command:null});
  stageObjects.push({ordinal:start+2,id:String(start+2).padStart(2,"0")+"-audit",module:m.module,kind:"COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT",audit:m.audit,proposed_audit_path:m.audit_path,source_object_from_proposed_stage:start,full_arguments:m.publics.map(p=>p.argument_count),object:null,execution:null,run:null,claim:null,plan:null,ACT:null,cost:null,activation:null,controller:null,command:null});
 }
 ok(stageObjects.length===mods.length*3,key+" three proposed stages per new module");
 for(const s of stageObjects)for(const f of ["object","execution","run","claim","plan","ACT","cost","activation","controller","command"])ok(s[f]===null,key+" inactive stage"+s.ordinal+" "+f);
 const scope={new_modules:mods.length,public_endpoints:full.length,full_arguments:full,explicit_arguments:total,maximum_fresh_stages:stageObjects.length,source_side_axiom_queries:full.length,complete_imported_axiom_queries:full.length,proposed_stages:stageObjects,stage_policy:policy,accepted_dependency_stages:0,pending_dependency_stages:0};
 const sourcePacket={schema:"p196-native-source-packet-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",repository:I.repository,preparer:I.preparer,requested_by:I.requested_by,proposed_owner:I.proposed_owner,packet_key:key,modules:mods,scope,source_archive:archivePin,endpoints:endpointPin,accepted_context:[foundation],pending_dependency:dep,readiness:dep?"BLOCKED_PENDING_EXISTING44_SMALL17_ADMISSION_AND_OWNER365_RECONCILIATION":"EXACT_SOURCE_READY_PENDING_OWNER365_REGISTRY_AND_FOUNDATION_COPY_RECONCILIATION",split_scope:H.textPin(splitRaw),native_bindings:{...nullBindings},existing_queue:{status:"UNBOUND_REQUIRES_OWNER365_REGISTRY_RECONCILIATION",registry_snapshot:null,enqueue_authority:false,policy},accounting:{preparer_native:0,accepted_dependency_native:0,pending_dependency_native:0,new_execution_authority:false,new_execution_identity:false,source_scope_debit:null,prior_attempts:null,prior_costs:null,policy},activity:I.activity};
 const sourcePacketRaw=U.json(sourcePacket),sourcePacketPin=H.textPin(sourcePacketRaw);
 const handoff={schema:"p196-inactive-native-handoff-v1",status:sourcePacket.status,repository:I.repository,preparer:I.preparer,requested_by:I.requested_by,proposed_owner:I.proposed_owner,packet_key:key,source_packet:sourcePacketPin,source_archive:archivePin,endpoints:endpointPin,modules:mods,scope,independent:mods.map(m=>({module:m.module,...m.independent})),author:mods.map(m=>({module:m.module,...m.author,history:m.history})),accepted_context:[foundation],pending_dependency:dep,readiness:sourcePacket.readiness,expected_runtime_descriptor:base.expected_runtime_descriptor,current_runtime_receipt:null,source_owner_commit:null,native_bindings:{...nullBindings},existing_queue:sourcePacket.existing_queue,accounting:sourcePacket.accounting,previous_pattern:{pin:pinOnly(rec("current44_handoff").pin),role:"Existing owner365 route and copy-only inactive format; no prior source or debit reused as new authority."},foundation_copy_authority:foundation.copy_authority,split_scope:H.textPin(splitRaw),bounded_duplicate_check:I.duplicate_check,preservation:{previous_packets_unchanged:I.duplicate_check.preserve_unmodified,all_source_audit_bytes_unchanged:true,accepted_Foundation_copy_only:true,no_duplicate_Small17_compile:true,source_review_not_native:true},source_history:"Original and selected source/audit/author/peer histories remain immutable by exact references. No old proof replay or current source edit.",whole_P196:"UNDECIDED",actual196_occurrence:"NOT_CLAIMED",activity:I.activity};
 const handoffRaw=U.json(handoff),handoffPin=H.textPin(handoffRaw);
 for(const k of forbiddenNewKeys)ok(handoff.native_bindings[k]===null,key+" null native binding "+k);
 ok(handoff.scope.proposed_stages.every(s=>s.module!==foundation.module&&s.module!==small.module),key+" no dependency compile or replay");
 ok(archive.files.length===mods.length*2,key+" complete exact source/audit archive");
 for(const f of sourceFiles){const p=H.textPin(f.raw);ok(p.git_blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256,key+" literal archive member "+f.path);}
 files.push({path:key+"/SOURCE_ARCHIVE.json",raw:archiveRaw,pin:archivePin},{path:key+"/ENDPOINTS.json",raw:endpointRaw,pin:endpointPin},{path:key+"/SOURCE_PACKET.json",raw:sourcePacketRaw,pin:sourcePacketPin},{path:key+"/INACTIVE_NATIVE_HANDOFF.json",raw:handoffRaw,pin:handoffPin});
 summaries.push({key,new_modules:mods.length,public_endpoints:full.length,arguments:total,full_arguments:full,proposed_stages:stageObjects.length,readiness:handoff.readiness,source_archive:archivePin,endpoints:endpointPin,source_packet:sourcePacketPin,handoff:handoffPin,pending_dependency:dep?{module:dep.module,existing_preparation:dep.existing_preparation,admission:null,object:null}:null});
}
ok(summaries.reduce((n,s)=>n+s.arguments,0)===146,"split conserves146");
ok(summaries.reduce((n,s)=>n+s.proposed_stages,0)===15,"split conserves15 proposed stages");
const report={schema:"p196-inactive125-pending21-packaging-report-v1",status:"PASS_INACTIVE_PACKAGING_ONLY",checks:checks.length,check_records:checks,selected_split:summaries,complete_input:H.textPin(typeof INPUT==="string"?INPUT:U.json(INPUT)),source_and_audit_changes:0,dependency_objects_created:0,math_or_source_review_replays:0,native_execution_or_activation:0,prior_packets_unchanged:true,import_finding_preserved:true,source_only_qualification:"Packaging checks bind exact reviewed source and audit bytes, literal imports, complete caller types and full applications. They are not Lean elaboration, kernel replay, an additional mathematical review or admission.",activity:I.activity};
const reportRaw=U.json(report);files.push({path:"PACKAGING_REPORT.json",raw:reportRaw,pin:H.textPin(reportRaw)});
return {schema:"p196-inactive125-pending21-packaging-output-v1",checks:checks.length,summaries,files,activity:I.activity};
