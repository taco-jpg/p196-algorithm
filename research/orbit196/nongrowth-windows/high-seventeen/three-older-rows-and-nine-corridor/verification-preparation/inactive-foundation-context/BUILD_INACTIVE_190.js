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







function buildInactiveDirect190(INPUT) {
  const I=typeof INPUT==="string"?JSON.parse(INPUT):INPUT,checks=[];
  function ok(v,label,detail=null){if(!v)throw Error(label+" "+JSON.stringify(detail));checks.push({label,pass:true,...(detail===null?{}:{detail})});}
  function compact(s){return s.replace(/\s+/g,"");}
  function pinOnly(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
  function rec(key){const r=I.records[key];ok(!!r&&typeof r.raw==="string","complete record "+key);const p=H.textPin(r.raw);ok(JSON.stringify(p)===JSON.stringify(pinOnly(r.pin)),"exact whole input "+key);return r;}
  function json(key){return JSON.parse(rec(key).raw);}
  function same(a,b,label){ok(compact(a)===compact(b),label);}
  function filePin(f){return pinOnly(f.pin||f);}
  function auditDeclarations(audit){
    const ms=[...audit.matchAll(/^(?:theorem\s+([A-Za-z0-9_]+)|example)\b/gm)];
    return ms.map((m,i)=>{
      let end=i+1<ms.length?ms[i+1].index:audit.length;
      const q=audit.indexOf("\n#print ",m.index);if(q>=0&&q<end)end=q;
      const raw=audit.slice(m.index,end).trim()+"\n",name=m[1]||"packaging_example_"+i;
      const parse=m[1]?raw:raw.replace(/^example\b/,"theorem "+name);
      return {raw,name,parse,signature:U.signature(parse,name)};
    });
  }
  const base=json("template125");
  ok(base.proposed_owner===365&&I.proposed_owner===365,"existing owner365 route");
  ok(I.preparer===388&&I.requested_by===370,"same authorized preparation identities");
  ok(I.peer_gate==="CLOSED_ALL_SIX_SOURCE_REVIEWS","combined190 seals only after final independent gate");
  const legacy=base.accepted_context.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
  ok(!!legacy,"accepted Foundation candidate context");
  ok(legacy.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2","exact accepted Foundation source candidate");
  ok(legacy.accepted_object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3","exact accepted Foundation object candidate");
  ok(legacy.copy_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e","exact copy-only authority candidate");
  const foundation={
    module:legacy.module,source_candidate:pinOnly(legacy.source),accepted_object_candidate:pinOnly(legacy.accepted_object),
    prior_copy_authority:pinOnly(legacy.copy_authority),prior_admission_evidence:legacy.admitted_parent,
    role:"PRIOR_ACCEPTED_COPY_ONLY_CANDIDATE_NOT_A_CURRENT_INSTALLATION_OR_EXECUTION",
    current_copy_metadata:null,current_copy_receipt:null,current_source_path:null,current_object_path:null,current_object:null,
    policy:"Owner365 must authenticate and reconcile the accepted source/object and authority against its current installed context. No new Foundation compilation, replay, audit or duplicate dependency stage is proposed."
  };
  const oldModules=new Set(base.modules.map(m=>m.module)),descriptors=[],sourceFiles=[],historyLedger=[];
  for(const m of I.modules){
    const source=rec(m.key+"_source"),audit=rec(m.key+"_audit");
    ok(source.pin.git_blob===m.source&&audit.pin.git_blob===m.audit,"exact selected pair "+m.key);
    const imports=[...source.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    ok(JSON.stringify(imports)===JSON.stringify([foundation.module]),"literal direct-Foundation import "+m.key);
    const namespaces=[...source.raw.matchAll(/^namespace\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    ok(JSON.stringify(namespaces)===JSON.stringify([m.namespace]),"literal namespace "+m.key);
    ok(source.raw.trimEnd().endsWith("end "+m.namespace),"matching namespace close "+m.key);
    ok(!oldModules.has(m.module),"new module distinct from retained125 "+m.key);
    ok(!/^\s*(?:axiom|opaque|constant)\s/m.test(source.raw)&&!/\b(?:sorry|admit)\b/.test(source.raw),"no placeholder source "+m.key);
    const names=[...source.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
    ok(JSON.stringify(names)===JSON.stringify(m.endpoints.map(x=>x.name)),"complete public inventory "+m.key);
    const auditImports=[...audit.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    ok(JSON.stringify(auditImports)===JSON.stringify([m.module]),"literal audit module path "+m.key);
    const auditDecls=auditDeclarations(audit.raw);
    ok(auditDecls.length===m.endpoints.length,"complete imported examples "+m.key);
    const sourceQueries=[...source.raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    const auditQueries=[...audit.raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    ok(sourceQueries.length===m.source_axiom_queries,"exact source query count "+m.key);
    ok(auditQueries.length===m.endpoints.length,"complete imported query count "+m.key);
    const publics=m.endpoints.map((e,j)=>{
      const sig=U.signature(source.raw,e.name),ad=auditDecls[j],fq=m.namespace+"."+e.name;
      ok(sig.names.length===e.arity,"full arity "+fq);
      same(ad.signature.source_type,sig.source_type,"complete imported public type "+fq);
      ok(JSON.stringify(ad.signature.names)===JSON.stringify(sig.names),"all caller names in order "+fq);
      const body=ad.parse.slice(ad.signature.end+2).trim();
      const possibleCallees=[fq];
      if(audit.raw.includes("open "+m.namespace+"\n"))possibleCallees.push(e.name);
      const actual=possibleCallees.find(x=>compact(body)===compact("by\n  exact "+x+" "+sig.names.join(" ")));
      ok(!!actual,"fully applied imported example "+fq);
      ok(auditQueries.filter(x=>x===fq).length===1,"fully qualified imported axiom query "+fq);
      const sq=sourceQueries.filter(x=>x===e.name||x===fq).length;
      ok(sq===(m.source_axiom_queries===0?0:1),"actual source-query convention "+fq);
      return {name:e.name,fully_qualified_name:fq,module_path:m.module,namespace:m.namespace,
        argument_count:sig.names.length,arguments:sig.names,binder_groups:sig.groups,
        header:sig.header,statement:sig.source_type,complete_type:"∀ "+sig.binderText.trim()+", "+sig.returnType,
        literal_imported_declaration:ad.raw,literal_audit_callee:actual,
        source_axiom_queries:sq,complete_imported_axiom_queries:1};
    });


    const pRec=rec(m.key+"_peer"),peer=JSON.parse(pRec.raw),aRec=rec(m.key+"_author"),author=JSON.parse(aRec.raw);
    ok(pRec.pin.git_blob===m.peer.reproduction,"exact closed peer reproduction "+m.key);
    ok(peer.source.git_blob===m.source&&peer.audit.git_blob===m.audit,"peer binds exact pair "+m.key);
    ok(peer.checks===m.peer.checks&&peer.findings===m.peer.findings,"exact completed peer counts "+m.key);
    ok(/PASS/.test(peer.status||peer.decision||""),"peer source status closed "+m.key);
    const rp=peer.report||peer.files.find(f=>/^(?:REPORT|PEER_REPORT)\.json$/.test(f.path));
    ok(!!rp&&rp.git_blob===m.peer.report,"exact independent report "+m.key);
    ok(aRec.pin.git_blob===m.author.reproduction,"exact immutable author reproduction "+m.key);
    const authorFiles=author.files||[],afSource=authorFiles.find(f=>filePin(f).git_blob===m.source),afAudit=authorFiles.find(f=>filePin(f).git_blob===m.audit);
    ok(!!afSource&&!!afAudit,"author complete manifest binds current pair "+m.key);
    const histories={
      author_reproduction:pinOnly(aRec.pin),independent_reproduction:pinOnly(pRec.pin),
      original_author_metadata:author.history||author.preserved_history||author.author_history||null,
      original_peer_metadata:peer.preserved_history||peer.candidate_history||peer.candidate_author_history||peer.reviewer_corrections||null,
      author_members:authorFiles.map(f=>({path:f.path,pin:filePin(f)})),
      independent_members:(peer.files||[]).map(f=>({path:f.path,pin:filePin(f)})),
      policy:"Exact old manifests and their failure/correction members remain immutable. They are preserved as dependency references, not replayed or replaced by packaging."
    };
    historyLedger.push({module:m.module,...histories});
    const leaf=m.module.split(".").at(-1),sourcePath="work/"+m.module.replace(/\./g,"/")+".lean",auditPath="audits/"+leaf+"/ImportedAudit.lean";
    descriptors.push({key:m.key,module:m.module,namespace:m.namespace,source:pinOnly(source.pin),audit:pinOnly(audit.pin),imports,
      proposed_source_path:sourcePath,proposed_audit_path:auditPath,path_status:"PROPOSED_ARCHIVE_PATHS_NOT_INSTALLED_BINDINGS",
      publics,source_side_axiom_queries:sourceQueries.length,complete_imported_axiom_queries:auditQueries.length,
      target_object:null,current_source_path:null,current_audit_path:null,current_object_path:null,
      author:{reproduction:pinOnly(aRec.pin),source_history_preserved:true,program_replayed:false},
      independent:{reproduction:pinOnly(pRec.pin),report:pinOnly(rp),checks:peer.checks,findings:peer.findings,status:"CLOSED_SOURCE_REVIEW_NOT_NATIVE_ADMISSION",replayed:false},
      history:histories,preservation:{source_byte_identical:true,audit_byte_identical:true}});
    sourceFiles.push({path:sourcePath,role:"literal selected source",pin:pinOnly(source.pin),raw:source.raw});
    sourceFiles.push({path:auditPath,role:"literal complete imported audit",pin:pinOnly(audit.pin),raw:audit.raw});
  }
  const full=descriptors.flatMap(m=>m.publics.map(p=>p.argument_count));
  ok(descriptors.length===6,"six selected modules");
  ok(full.length===10,"ten complete publics");
  ok(full.reduce((a,b)=>a+b,0)===190,"full190 explicit arguments");
  ok(JSON.stringify(full)===JSON.stringify([25,20,23,13,17,21,13,22,23,13]),"exact ordered full argument inventory");
  ok(sourceFiles.length===12,"twelve exact source/audit files");
  ok(descriptors.reduce((n,m)=>n+m.source_side_axiom_queries,0)===7,"seven source-side queries; two root modules intentionally have none");
  ok(descriptors.reduce((n,m)=>n+m.complete_imported_axiom_queries,0)===10,"ten fully applied imported query endpoints");
  for(const f of sourceFiles)ok(JSON.stringify(H.textPin(f.raw))===JSON.stringify(f.pin),"archive member exact "+f.path);
  const noAuthority={claim:null,run:null,execution:null,ACT:null,PLAN:null,plan:null,controller:null,control:null,
    copy_metadata:null,copy_receipt:null,attempt_counter:null,retry_counter:null,cost:null,object:null,activation:null,
    current_source_path:null,current_audit_path:null,current_object_path:null,current_runtime_receipt:null,source_owner_commit:null,
    installed_dependency_receipts:null,original_result:null,selected_cpu:null};
  const policy="This is an inactive source handoff on the existing365 route. Only owner365 may reconcile current registry, queue, accepted copies, admission, prior scope debit, attempts and costs before any separately authorized stage. No activation, new route, identity, scope reset, quota, retry, queue insertion or fresh ledger authority is granted.";
  const stages=[];
  for(const m of descriptors){
    const first=stages.length+1;
    stages.push({ordinal:first,id:String(first).padStart(2,"0")+"-compile",module:m.module,kind:"PROPOSED_NEW_SOURCE_COMPILE",source:m.source,proposed_source_path:m.proposed_source_path,source_axiom_queries:m.source_side_axiom_queries,...noAuthority});
    stages.push({ordinal:first+1,id:String(first+1).padStart(2,"0")+"-replay",module:m.module,kind:"PROPOSED_DEFAULT_SAME_NEW_OBJECT_KERNEL_REPLAY",object_from_proposed_stage:first,...noAuthority});
    stages.push({ordinal:first+2,id:String(first+2).padStart(2,"0")+"-audit",module:m.module,kind:"PROPOSED_COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT",audit:m.audit,proposed_audit_path:m.proposed_audit_path,object_from_proposed_stage:first,complete_imported_arguments:m.publics.map(p=>p.argument_count),complete_imported_axiom_queries:m.complete_imported_axiom_queries,...noAuthority});
  }
  ok(stages.length===18,"eighteen proposed stages only");
  for(const s of stages)for(const k of Object.keys(noAuthority))ok(s[k]===null,"unbound stage"+s.ordinal+" "+k);
  ok(stages.every(s=>s.module!==foundation.module),"accepted Foundation is never a proposed new compile/replay/audit target");
  const scope={new_modules:6,public_endpoints:10,full_arguments:full,explicit_arguments:190,maximum_proposed_stages:18,
    source_side_axiom_queries:7,complete_imported_axiom_queries:10,proposed_stages:stages,stage_policy:policy,
    accepted_dependency_new_stage_proposals:[],actual_stage_count:null,actual_attempts:null,actual_cost:null};
  const preservation={all_source_audit_bytes_unchanged:true,all_historical_failures_preserved_by_exact_manifests:true,
    existing_packets_unchanged:["125","pending21","44","20","50","22","35","Future88"],accepted_Foundation_copy_only:true,
    old_proofs_and_suites_not_replayed:true,no_duplicate_dependency_stages_requested:true};
  const duplicateCheck={scope:"The six exact selected modules were compared with the retained125 module inventory and Root's explicit new190 assignment. No global queue or native-registry absence is inferred.",retained125:pinOnly(rec("template125").pin),old125_modules:[...oldModules],owner365_registry_reconciliation_required:true,preserved_existing_packets:preservation.existing_packets_unchanged};
  const gate={status:"ALL_SIX_INDEPENDENT_SOURCE_REVIEWS_CLOSED",independent:descriptors.map(m=>({module:m.module,...m.independent})),native_admission:null};


  const archives={schema:"p196-exact-source-archive-v1",status:"SOURCE_ONLY_UNCOMPILED",packet_key:"directFoundation190",files:sourceFiles,accepted_context_candidates:[foundation],preservation};
  const endpoints={schema:"p196-full-imported-endpoints-v1",packet_key:"directFoundation190",public_endpoints:10,explicit_arguments:190,full_arguments:full,source_side_axiom_queries:7,complete_imported_axiom_queries:10,modules:descriptors.map(m=>({module:m.module,namespace:m.namespace,source:m.source,audit:m.audit,publics:m.publics}))};
  const files=[];
  function emit(path,obj){const raw=U.json(obj),pin=H.textPin(raw);files.push({path,raw,pin});return pin;}
  const archivePin=emit("SOURCE_ARCHIVE.json",archives),endpointsPin=emit("ENDPOINTS.json",endpoints),historyPin=emit("PRESERVED_HISTORY.json",{schema:"p196-native190-immutable-history-index-v1",modules:historyLedger,policy:"No historical file edited, native-promoted or replayed."});
  const packet={schema:"p196-native-source-packet-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",repository:I.repository,preparer:388,requested_by:370,proposed_owner:365,
    packet_key:"directFoundation190",source_archive:archivePin,endpoints:endpointsPin,preserved_history:historyPin,modules:descriptors,scope,
    accepted_context_candidates:[foundation],peer_gate:gate,readiness:"SOURCE_PEERS_CLOSED_PENDING_OWNER365_REGISTRY_QUEUE_AND_COPY_RECONCILIATION",
    native_bindings:{...noAuthority},accounting:{source_scope_debit:null,prior_attempts:null,current_attempts:null,attempt_counter:null,prior_costs:null,current_costs:null,cost:null,policy},
    queue:{registry_snapshot:null,queue_position:null,enqueue_authority:null,owner_reconciliation_required:true},
    bounded_duplicate_check:duplicateCheck,preservation};
  const packetPin=emit("SOURCE_PACKET.json",packet);
  const handoff={schema:"p196-inactive-native-handoff-v1",status:packet.status,repository:I.repository,preparer:388,requested_by:370,proposed_owner:365,packet_key:"directFoundation190",
    source_packet:packetPin,source_archive:archivePin,endpoints:endpointsPin,preserved_history:historyPin,modules:descriptors,scope,
    independent:descriptors.map(m=>({module:m.module,...m.independent})),author:descriptors.map(m=>({module:m.module,...m.author})),
    accepted_context_candidates:[foundation],expected_runtime_descriptor_candidate:base.expected_runtime_descriptor,current_runtime_receipt:null,source_owner_commit:null,
    native_bindings:{...noAuthority},existing_queue:packet.queue,accounting:packet.accounting,peer_gate:gate,readiness:packet.readiness,
    previous_pattern:{pin:pinOnly(rec("template125").pin),role:"Existing365 inactive/copy-only format. All runtime and accounting fields are newly unbound; no old authority is borrowed."},
    bounded_duplicate_check:duplicateCheck,preservation,policy,whole_P196:"UNDECIDED",actual196_occurrence:"NOT_CLAIMED"};
  for(const[k,v]of Object.entries(handoff.native_bindings))ok(v===null,"unbound handoff "+k);
  const handoffPin=emit("INACTIVE_NATIVE_HANDOFF.json",handoff);
  const report={schema:"p196-native190-packaging-report-v1",status:"PASS_INACTIVE_PACKAGING_ONLY",checks:checks.length,check_records:checks,
    input:H.textPin(typeof INPUT==="string"?INPUT:U.json(INPUT)),scope:{modules:6,publics:10,arguments:190,proposed_stages:18,source_queries:7,audit_queries:10},
    source_archive:archivePin,endpoints:endpointsPin,preserved_history:historyPin,source_packet:packetPin,handoff:handoffPin,
    declaration_namespaces:descriptors.map(m=>({module:m.module,namespace:m.namespace,publics:m.publics.map(p=>p.fully_qualified_name)})),
    actions_performed:["exact-byte and import inventory","public type and applied-audit packaging","immutable history binding","null-authority packaging"],
    mathematical_review_replayed:false,author_program_replayed:false,native_execution_performed:false,controller_action_performed:false};
  emit("PACKAGING_REPORT.json",report);
  return {schema:"p196-native190-packaging-output-v1",status:"INACTIVE_SOURCE_ONLY",checks:checks.length,files,summary:{new_modules:6,public_endpoints:10,explicit_arguments:190,proposed_stages:18,source_axiom_queries:7,imported_axiom_queries:10,handoff:handoffPin,source_packet:packetPin,source_archive:archivePin,endpoints:endpointsPin,preserved_history:historyPin}};
}
