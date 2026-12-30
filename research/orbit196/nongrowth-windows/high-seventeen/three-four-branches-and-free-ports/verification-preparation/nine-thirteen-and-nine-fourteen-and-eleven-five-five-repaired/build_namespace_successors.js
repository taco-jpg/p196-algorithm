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
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function rec(k){if(!I.records[k])throw Error("missing "+k);return JSON.parse(I.records[k].raw);}
function clone(x){return JSON.parse(JSON.stringify(x));}
for(const[k,v]of Object.entries(I.records)){const pin=H.textPin(v.raw);for(const f of["bytes","sha256","git_blob"])ok("whole "+k+" "+f,pin[f]===v.pin[f]);}
for(const m of I.modules)for(const role of["source","audit"]){const pin=H.textPin(m[role].raw);for(const f of["bytes","sha256","git_blob"])ok("selected "+m.key+" "+role+" "+f,pin[f]===m[role].pin[f]);}
ok("existing preparer/owner",I.preparer===388&&I.owner===365);
ok("zero execution activity",Object.values(I.activity).every(x=>x===0));
const delta=rec("repair_delta"),repairRepro=rec("repair_reproduction"),outputs=[],summaries=[];
for(const key of["foundation44","pending20"]){
 const scopeStart=checks.length;
 const oldArchive=rec(key+"_SOURCE_ARCHIVE.json"),oldEndpoints=rec(key+"_ENDPOINTS.json"),oldPacket=rec(key+"_SOURCE_PACKET.json"),oldHandoff=rec(key+"_INACTIVE_NATIVE_HANDOFF.json"),oldRepro=rec(key+"_original_reproduction");
 const archive=clone(oldArchive),endpoints=clone(oldEndpoints),packet=clone(oldPacket),handoff=clone(oldHandoff),changes=[],metadataOutputs=[];
 ok(key+" original inactive",oldHandoff.status==="INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY");
 ok(key+" original bindings null",Object.values(oldHandoff.native_bindings).every(x=>x===null));
 const selected=oldHandoff.modules.map(old=>{
  const d=delta.deltas.find(x=>x.module===old.module),m=I.modules.find(x=>x.key===d?.key),a=oldArchive.modules.find(x=>x.module===old.module);
  ok(key+" exact selected module "+old.module,!!d&&!!m&&!!a);
  ok(old.module+" old source",old.source.git_blob===d.oldSource.git_blob&&a.source.raw&&H.textPin(a.source.raw).git_blob===d.oldSource.git_blob);
  ok(old.module+" old audit",old.audit.git_blob===d.oldAudit.git_blob&&H.textPin(a.audit.raw).git_blob===d.oldAudit.git_blob);
  ok(old.module+" new pins",m.source.pin.git_blob===d.newSource.git_blob&&m.audit.pin.git_blob===d.newAudit.git_blob);
  for(const role of["source","audit"]){
   const previous=a[role].raw,current=m[role].raw;
   ok(old.module+" unique old open "+role,U.count(previous,d.operation.find)===1);
   ok(old.module+" unique new open "+role,U.count(current,d.operation.replace)===1);
   ok(old.module+" exact forward "+role,previous.replace(d.operation.find,d.operation.replace)===current);
   ok(old.module+" exact inverse "+role,current.replace(d.operation.replace,d.operation.find)===previous);
   ok(old.module+" byte delta29 "+role,H.textPin(current).bytes===H.textPin(previous).bytes+29);
   ok(old.module+" selected required scopes "+role,current.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
  }
  const imports=m.source.raw.match(/^import .+$/gm).map(x=>x.slice(7));
  ok(old.module+" imports unchanged",same(imports,old.imports));
  for(const e of old.publics){
   const s=U.signature(m.source.raw,e.name),prev=U.signature(a.source.raw,e.name);
   ok(old.module+" full header literal "+e.name,s.header===prev.header&&s.source_type===e.statement&&same(s.names,e.arguments)&&s.names.length===e.argument_count);
   ok(old.module+" whole declaration literal "+e.name,U.decl(m.source.raw,e.name)===U.decl(a.source.raw,e.name));
   ok(old.module+" complete audit literal "+e.name,m.audit.raw.includes(e.literal_example.trim()));
  }
  const currentMetadata={schema:"p196-selected-namespace-native-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",module:old.module,source:m.source.pin,audit:m.audit.pin,imports,publics:old.publics,historical_author_metadata:old.author_metadata,historical_author_reproduction:old.author_reproduction,historical_peer_reproduction:old.peer_reproduction,namespace_delta:I.records.repair_delta.pin,namespace_reproduction:I.records.repair_reproduction.pin,qualification:"Public types and proof bodies are literal. Previous mathematical reviews are reused without replay; their earlier lexical-scope readiness is qualified by the preserved omission and exact repair.",native:0};
  const metadataRaw=U.json(currentMetadata),metadataPin=H.textPin(metadataRaw);
  metadataOutputs.push({path:key+"/metadata/"+old.module.split(".").at(-1)+".json",raw:metadataRaw,pin:metadataPin});
  const selectedModule={...clone(old),source:m.source.pin,audit:m.audit.pin,current_metadata:metadataPin,author_metadata_status:"HISTORICAL_PRE_NAMESPACE_REPAIR",preservation:{public_types_literal:true,private_and_public_bodies_literal:true,source_exact_inverse:true,audit_exact_inverse:true,author_namespace_line_changes:{source:1,audit:1},preparer_source_edits:0,preparer_audit_edits:0},namespace_repair:{delta:I.records.repair_delta.pin,reproduction:I.records.repair_reproduction.pin,old_source:old.source,old_audit:old.audit}};
  const amended=archive.modules.find(x=>x.module===old.module);
  amended.historical_metadata=amended.metadata;amended.metadata={raw:metadataRaw,pin:metadataPin};amended.source=clone(m.source);amended.audit=clone(m.audit);
  const em=endpoints.modules.find(x=>x.module===old.module);em.source=m.source.pin;em.audit=m.audit.pin;
  changes.push({module:old.module,old_source:old.source,new_source:m.source.pin,old_audit:old.audit,new_audit:m.audit.pin,public_arguments:old.publics.map(x=>x.argument_count),exact_inverse:true});
  return selectedModule;
 });


 const supplement={schema:"p196-inactive-namespace-supplement-v1",old_reproduction:I.records[key+"_original_reproduction"].pin,old_handoff:H.textPin(I.records[key+"_INACTIVE_NATIVE_HANDOFF.json"].raw),static_hold_event:I.hold_event,static_finding:I.records.scope_finding.pin,author_delta:I.records.repair_delta.pin,author_repair_reproduction:I.records.repair_reproduction.pin,selected_changes:changes,closed_math_reused_without_replay:true,prior_readiness_qualification:"The old open line omitted DecimalDigits and DecimalZeroGap. Earlier mathematical/source-body checks remain valid; their lexical readiness is superseded by this exact namespace repair.",owner_must_reconcile_hold_and_registry:true,no_native_authority:true};
 const key2=oldHandoff.packet_key+"-namespace-r1";
 for(const x of[archive,endpoints,packet,handoff]){x.packet_key=key2;x.namespace_repair=supplement;}
 archive.namespace_source_revisions=selected.length;archive.namespace_audit_revisions=selected.length;archive.preparer_source_edits=0;archive.preparer_audit_edits=0;
 const archiveRaw=U.json(archive),archivePin=H.textPin(archiveRaw);
 endpoints.source_archive=archivePin;
 const endpointsRaw=U.json(endpoints),endpointsPin=H.textPin(endpointsRaw);
 const currentScope=clone(oldHandoff.scope);
 for(const stage of currentScope.proposed_stages){
  const m=selected.find(x=>x.module===stage.module);
  if(stage.source)stage.source=m.source;if(stage.audit)stage.audit=m.audit;
  for(const k of["object","execution","run","claim","cost","activation","command"])ok(key+" stage "+stage.id+" "+k,stage[k]===null);
 }
 for(const [k,v]of Object.entries(oldHandoff.scope))if(k!=="proposed_stages")ok(key+" unchanged scope "+k,same(currentScope[k],v));
 const qualify=items=>items.map(x=>({...clone(x),namespace_successor:changes.find(c=>c.module===x.module),scope_qualification:"Prior math/API-body review retained with the exact namespace-only source/audit inverse; no old suite replay."}));
 for(const x of[packet,handoff]){
  x.source_archive=archivePin;x.endpoints=endpointsPin;x.modules=selected;x.scope=currentScope;
  x.independent=qualify(oldHandoff.independent);x.author=qualify(oldHandoff.author);
  ok(key+" accepted copy context unchanged",same(x.accepted_context,oldHandoff.accepted_context));
  ok(key+" pending dependency unchanged",same(x.pending_dependency,oldHandoff.pending_dependency));
 }
 const sourcePacketRaw=U.json(packet),sourcePacketPin=H.textPin(sourcePacketRaw);
 handoff.source_packet=sourcePacketPin;
 handoff.source_history="Original inactive packets, all author/peer histories and static hold13293 are preserved. Selected sources/audits have only the owner-authored open-line repair; every public type and proof body is literal. No old mathematical review, proof or native process was rerun.";
 handoff.existing_queue.policy=I.history_policy;handoff.existing_queue.static_hold_event=I.hold_event;handoff.existing_queue.owner_must_reconcile_repaired_payload=true;
 handoff.accounting.policy=I.history_policy;handoff.activity=I.activity;
 ok(key+" current native bindings remain null",Object.values(handoff.native_bindings).every(x=>x===null));
 ok(key+" account attempt/debit fields unchanged",handoff.accounting.prior_attempts===oldHandoff.accounting.prior_attempts&&handoff.accounting.prior_costs===oldHandoff.accounting.prior_costs&&handoff.accounting.source_scope_debit===null);
 ok(key+" no new route or runtime",handoff.proposed_owner===365&&handoff.current_runtime_receipt===null&&handoff.current_runtime_receipt===oldHandoff.current_runtime_receipt);
 for(const m of selected)ok(key+" selected object/installed paths null "+m.module,m.target_object===null&&m.current_source_path===null&&m.current_audit_path===null&&m.current_object_path===null);
 if(key==="foundation44")ok("44 exact Foundation-only imports",selected.every(m=>same(m.imports,["P196.Foundations.LychrelDigitSums"])));
 else{
  ok("20 exact pending stronger28 import",same(selected[0].imports,["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet"]));
  ok("20 still pending no fabricated object",handoff.pending_dependency.status==="PENDING_ADMISSION_EXISTING_NATIVE50_SCOPE"&&handoff.pending_dependency.expected_admission===null&&handoff.pending_dependency.accepted_object===null&&handoff.pending_dependency.current_object===null);
 }
 const handoffRaw=U.json(handoff),handoffPin=H.textPin(handoffRaw);
 const report={schema:"p196-inactive-namespace-packaging-checks-v1",status:"PASS_PACKAGING_ONLY_NO_NATIVE_AUTHORITY",scope:key,checks:checks.length-scopeStart,check_records:checks.slice(scopeStart),changes,supplement,full_arguments:currentScope.full_arguments,explicit_arguments:currentScope.explicit_arguments,proposed_stages:currentScope.maximum_fresh_stages,outputs:{source_archive:archivePin,endpoints:endpointsPin,source_packet:sourcePacketPin,handoff:handoffPin},old_math_replays:0,preparer_source_edits:0,preparer_audit_edits:0,activity:I.activity};
 const files=[...metadataOutputs,{path:key+"/SOURCE_ARCHIVE.json",raw:archiveRaw,pin:archivePin},{path:key+"/ENDPOINTS.json",raw:endpointsRaw,pin:endpointsPin},{path:key+"/SOURCE_PACKET.json",raw:sourcePacketRaw,pin:sourcePacketPin},{path:key+"/INACTIVE_NATIVE_HANDOFF.json",raw:handoffRaw,pin:handoffPin},{path:key+"/PACKAGING_REPORT.json",raw:U.json(report),pin:H.textPin(U.json(report))}];
 outputs.push(...files);summaries.push({scope:key,checks:report.checks,...report.outputs});
}
return {schema:"p196-inactive-namespace-successor-output-v1",checks:checks.length,summaries,files:outputs,activity:I.activity};
