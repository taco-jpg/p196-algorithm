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

return function review(I,inputRaw){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,pass,evidence){if(!pass)throw Error(name);const c={name,passed:true};if(evidence!==undefined)c.evidence=evidence;checks.push(c);}
 const pin=s=>H.textPin(s),p=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),sp=(a,b)=>!!a&&!!b&&eq(p(a),p(b)),J=x=>JSON.parse(x.content);
 const id=I.scope_id,isActual=id==="actual16";
 const cfg=isActual?{
  module:"P196.Direct196Nongrowth.ElevenSixFourteenActualGrowingSeventeenZeroRoom",name:"actual196_eleven_six_growing_seventeen_zero_room",argc:16,old:23,copies:51,traces:5,files:64,
  input:"742ee2534de802595fcdccafdd3d2b32306a8816",activation:"a784836b0a2e386029c139fbfb97a2058ab1174f",source:"ce72798865abce972bbea4a00edf7db5d2257103",audit:"5284a33d0984887c278c201a672337dc3fcbb62e",
  sourceReview:"43833923c09c26efdc34ae8efd6040ec322cbfdb",objectBytes:323336,objectSha:"5c3b71389569f9909c8f918a936ec4d38497a89eeee9b9a4dced1df896b106aa",objectGit:"be2a85169f81c0b5a384f210ba191aed9e8ec064",
  inventoryPrefix:"original_actual_prefix_room_r1/",axioms:["propext","Classical.choice","Quot.sound"]
 }:{
  module:"P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample",name:"admissible_seven_nine_ten_outside_four_cases",argc:0,old:1,copies:3,traces:1,files:16,
  input:"c9c50a4f1a82a04673f71373d66a3a522758c13f",activation:"73f34715a7ba4dc62847e74ca8b55d14d3767706",source:"56fa57825e49ad2aeb271f8f080a63ada4e7bb3c",audit:"4157fb49083453eff29c86eb2906f596550c432d",
  sourceReview:"54c239b90dd4d4b9f805207da284441c2fd39b21",objectBytes:185456,objectSha:"444197fae82684c3401beb8d1340cb317ed39b2d84ea5ea8acb498818ebe3b5d",objectGit:"67f49caf0b598d18d3ab70e015d41c83a2032b89",
  inventoryPrefix:"original_spatial_counterexample/",axioms:["propext","Quot.sound"]
 };
 ck("Two explicitly separate permitted scopes",id==="actual16"||id==="counterexample");
 ck("Exact complete immutable input identity",pin(inputRaw).git_blob===cfg.input,pin(inputRaw));
 const F=I.files,C=I.contexts,M=cfg.module,N=cfg.name,rel=M.replaceAll(".","/");
 ck("Complete original file count",Object.keys(F).length===cfg.files);
 for(const[path,f]of Object.entries(F)){
  if(typeof f.content==="string")ck("Exact original text: "+path,sp(pin(f.content),f),p(f));
  else ck("Whole local binary byte-hash observation: "+path,f.binary===true&&f.whole_local_body_read===true,p(f));
 }
 for(const[k,v]of Object.entries(C))ck("Exact complete review context: "+k,sp(pin(v.content),v),p(v));
 for(const[k,v]of Object.entries(I.preserved_failed_originals))ck("Exact retained failure text: "+k,sp(pin(v.content),v),p(v));
 const A=J(F["ACTIVATION.json"]),R=J(F["RESULT.json"]),E=J(F["ENDPOINTS.json"]),V=J(C.source_review),P=J(C.source_adapter),Reuse=J(F["evidence/dependency-reuse.json"]);
 const source=F["work/"+rel+".lean"].content,audit=F["ImportedAudit.lean"].content,O=F["work/"+rel+".olean"];
 ck("Root activation exact",F["ACTIVATION.json"].git_blob===cfg.activation);
 ck("One exact module and current source owner",A.module===M&&R.module===M&&E.module===M&&P.module===M&&A.source_commit==="67ca4ff7122e8ffa17efd40968f283d309a225e5"&&R.source_commit===A.source_commit);
 ck("Explicit local original identity",A.github_run===null&&R.github_run===null&&A.output===I.original_directory&&R.activation_blob===F["ACTIVATION.json"].git_blob);
 ck("Completed original remains pending distinct Root admission",R.status==="PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION"&&R.native_processes===3&&R.old_native===0&&R.acceptance_credit===0&&R.error===null&&R.full_endpoints===1);
 ck("Exact new1 full1 old-copy-only scope",eq(A.scope,{new_modules:1,full_endpoints:1,max_native:3,old_modules:cfg.old,old_native:0,closure:cfg.old+1}));
 ck("Exact current source pin",pin(source).git_blob===cfg.source&&sp(pin(source),A.source)&&sp(pin(source),E.source)&&sp(pin(source),P.source));
 ck("Exact current full audit pin",pin(audit).git_blob===cfg.audit&&sp(pin(audit),A.audit)&&sp(pin(audit),E.audit)&&sp(pin(audit),P.audit));
 ck("Complete original metadata and source adapter bound",sp(F["ENDPOINTS.json"],A.endpoints)&&sp(F["ENDPOINTS.json"],P.endpoints)&&sp(C.source_adapter,A.source_packet));
 ck("Actual independent source authority is bound",C.source_review.git_blob===cfg.sourceReview&&A.review===cfg.sourceReview);
 const sig=U.signature(source,N),ep=E.endpoints[0],example=ep.audit_example||ep.complete_literal_audit;
 ck("One full endpoint with exact explicit arity",E.full_endpoint_count===1&&E.endpoints.length===1&&sig.names.length===cfg.argc&&ep.argument_count===cfg.argc&&eq(sig.names,ep.argument_names));
 ck("Whole public header is literal",sig.header.trimEnd()===ep.complete_public_header);
 ck("Full audit example expands the same complete public type",example.slice(0,example.indexOf(" := by")).replace(/^example/,"theorem "+N)===sig.header.trimEnd());
 ck("Full audit contains the complete literal example",audit.includes(example));
 ck("Audit applies exactly all public arguments",example.endsWith("  exact "+M+"."+N+(sig.names.length?" "+sig.names.join(" "):"")+"\n"));
 ck("Only one imported-type example and axiom query",(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes("#print axioms "+M+"."+N));
 ck("Original metadata retains historical source-only status",E.status==="SOURCE_ONLY_NATIVE_PENDING");
 const proofText=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("No proof bypass in actual compiled target",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b/.test(proofText));
 const objectBytes=H.b64decode(O.base64),object={bytes:objectBytes.length,sha256:H.sha256(objectBytes),git_blob:H.gitBlob(objectBytes)};
 ck("Complete actual original target object rehashed",sp(object,O)&&object.bytes===cfg.objectBytes&&object.sha256===cfg.objectSha&&object.git_blob===cfg.objectGit,object);
 const W=A.output+"/work",commands={compile:[A.compiler,"-DwarningAsError=true","-j1","-o",W+"/"+rel+".olean",W+"/"+rel+".lean"],replay:[A.checker,M],audit:[A.compiler,"-DwarningAsError=true","-j1",A.output+"/ImportedAudit.lean"]};
 const stages=["compile","replay","audit"],parsed={};
 function axioms(log){
  const re=/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g,out={};let m;
  while((m=re.exec(log))!==null){ck("Axiom endpoint is unique: "+m[1],!(m[1]in out));out[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean);}
  ck("Entire raw axiom output is consumed",log.replace(re,"").trim()==="");return out;
 }
 ck("Exact original stage order",eq(R.stages.map(x=>x.stage),stages));
 for(let i=0;i<3;i++){
  const stage=stages[i],S=J(F["evidence/"+stage+".json"]),log=F["evidence/"+stage+".log"].content;
  ck(stage+" complete receipt equals result row",eq(S,R.stages[i])&&S.stage===stage);
  ck(stage+" successful under original time bounds",S.status==="PASS"&&S.exit_code===0&&S.seconds>=0&&S.seconds<=1200);
  ck(stage+" exact command",eq(S.command,commands[stage]));
  ck(stage+" exact isolated source environment",S.cwd===W&&S.LEAN_PATH===W&&S.LEAN_NUM_THREADS==="1");
  ck(stage+" unchanged resource limits",eq(S.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}));
  ck(stage+" exact source and literal audit identity",S.source_sha256===pin(source).sha256&&S.audit_source_sha256===pin(audit).sha256);
  ck(stage+" exact accepted-copy receipt",S.dependency_reuse_sha256===F["evidence/dependency-reuse.json"].sha256);
  ck(stage+" complete raw log hash",S.log_sha256===pin(log).sha256);
  ck(stage+" unchanged original target object",S.object_bytes===object.bytes&&S.object_sha256===object.sha256);
  if(stage!=="compile")ck(stage+" explicitly consumes the same object",S.input_object_sha256===object.sha256);
  if(stage==="replay")ck("Empty replay log retained with successful receipt",log===""&&pin(log).git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  else{parsed[stage]=axioms(log);ck(stage+" exact fully qualified axiom set",eq(parsed[stage],{[M+"."+N]:cfg.axioms}));}
 }
 ck("Final result pins and complete axiom map agree",R.source_sha256===pin(source).sha256&&R.audit_sha256===pin(audit).sha256&&eq(R.axioms,parsed.audit));
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/)).filter(x=>x.startsWith("P196."));
 ck("Literal imports match original metadata",eq(imports(source),E.literal_imports||E.imports));
 const obs=Object.fromEntries(I.copy_observations.map(x=>[x.path,x])),oldSources={};
 ck("Exact copy-only file count",A.dependencies.length===cfg.copies&&I.copy_observations.length===cfg.copies&&Object.keys(Reuse.files).length===cfg.copies&&Reuse.old_native===0);
 for(const d of A.dependencies){
  const f=F["work/"+d.path],o=obs[d.path],r=Reuse.files[d.path];
  ck("Actual accepted origin and installed bytes: "+d.path,!!f&&!!o&&!!r&&sp(f,d)&&sp(o.origin_pin,d)&&sp(o.destination_pin,d)&&o.both_whole_local_bodies_read===true&&o.origin_path===d.original_local_path&&r.source===d.original_local_path&&r.destination===W+"/"+d.path&&r.bytes===d.bytes&&r.sha256===d.sha256,p(d));
  if(d.path.endsWith(".lean"))oldSources[d.path.slice(0,-5).replaceAll("/",".")]=f.content;
 }
 ck("Exact old source/object pairs and selected traces",Object.keys(oldSources).length===cfg.old&&A.dependencies.filter(x=>x.path.endsWith(".olean")).length===cfg.old&&A.dependencies.filter(x=>x.path.endsWith(".trace")).length===cfg.traces);
 const seen=new Set();function visit(m){if(seen.has(m))return;ck("Actual imported old source exists: "+m,typeof oldSources[m]==="string");seen.add(m);imports(oldSources[m]).forEach(visit);}
 imports(source).forEach(visit);
 ck("Exact semantic dependency closure",eq([...seen].sort(),Object.keys(oldSources).sort())&&!seen.has(M));
 const CA=J(C.corrected_core_admission),CO=J(C.core_original_review);
 ck("Corrected Root core254 admission is genuine",C.corrected_core_admission.git_blob==="15cceb1d8fac1f7fcfcb7e99b3188ccea1e9e335"&&CA.status==="ADMITTED"&&CA.source.git_blob==="6f9d24955ae99dfd1bd344a0efd4ce74a10a1f57");
 ck("Existing220+15 original core approval remains exact",C.core_original_review.git_blob==="73c166aee6d4cd87c7ea416e535f924b5c079e90"&&CO.passed===220&&CO.findings_count===15&&sp(C.core_original_review,CA.independent_original_review.review)&&sp(CO.source,CA.source)&&sp(CO.object,CA.object));
 let authoritySpecific={},counterexampleData=null;
 if(isActual){
  ck("Current275+13 namespace source approval",V.status==="PASS_SOURCE_REPAIR_ORIGINAL_FAILURE_CLOSED"&&V.passed===275&&V.findings_count===13&&eq(V.argument_counts,[16])&&sp(V.source,pin(source))&&sp(V.audit,pin(audit))&&sp(V.metadata,F["ENDPOINTS.json"]));
  ck("Full16 endpoint matches earlier approved contract",eq(V.endpoints,E.endpoints));
  ck("Only the reviewed namespace repair is used",sp(V.repair_packet,C.source_adapter)&&V.delta.source_bytes===20&&V.delta.audit_bytes===20&&V.delta.insertion==="open DecimalZeroGap\n"&&V.delta.public_header_unchanged===true&&V.delta.proof_bodies_unchanged===true);
  ck("Both actual source and audit explicitly open DecimalZeroGap",source.includes("\nopen DecimalZeroGap\n")&&audit.includes("\nopen DecimalZeroGap\n"));
  ck("Corrected admission replaces only the historical wrong source field",sp(V.core_admission,C.corrected_core_admission)&&CA.metadata_correction.supersedes==="4a64b6bb7b25d32cfa079f84e468c55c21a7d70c"&&CA.metadata_correction.native_reruns===0);
  const CM=CA.module.replaceAll(".","/");
  ck("Actual copied core source and object use corrected accepted pins",sp(F["work/"+CM+".lean"],CA.source)&&sp(F["work/"+CM+".olean"],CA.object));
  const PA=J(C.provider_root_admission),PO=J(C.provider_original_review),clock=J(C.clock_reuse_receipt),cpins=J(C.clock_original_context_pins);
  ck("Corrected Root253 accepted provider original is bound",C.provider_root_admission.git_blob==="625d03e776eac85fdb12f93919039e75166d9711"&&PA.status==="ADMITTED"&&sp(C.provider_original_review,PA.independent_original_review.report)&&PO.checks_passed===1576&&PO.checks_failed===0&&PO.finding_count===17);
  ck("Clock0111 exact accepted-provider recovery receipt",C.clock_reuse_receipt.git_blob==="0ffaa0f4685fed2755ef089bd3c19ae0be8717c8"&&clock.schema==="p196-clock0111-accepted-provider-reuse-v1"&&clock.source_commit==="ad4c6aba10154ae46dd466e3206289be510e70e4"&&clock.native===0&&clock.all_exact===true&&clock.context.length===42&&cpins.length===47);
  for(const x of clock.context)ck("Clock original context and current copied body: "+x.path,x.status==="PASS"&&x.git_blob===x.actual_git_blob&&F["work/"+x.path]?.git_blob===x.git_blob);
  const clockStem="P196/Direct196Nongrowth/ActualElevenFifthIncomingClock0111";
  ck("Clock whole recovered object pin",F["work/"+clockStem+".olean"].bytes===clock.object_bytes&&F["work/"+clockStem+".olean"].sha256===clock.object_sha256&&F["work/"+clockStem+".olean"].git_blob==="349589488864c6db99160e6336a9d02af7f31d72");
  const providerMap=Object.fromEntries(PO.dependency_inventory.map(x=>[x.path,x.pin]));
  for(const d of cpins){
   ck("Clock preserved original context pin: "+d.path,F["work/"+d.path]?.git_blob===d.git_blob);
   if(!d.path.startsWith(clockStem+"."))ck("Clock context matches admitted253 copy supplier: "+d.path,sp(F["work/"+d.path],providerMap[d.path]));
  }
  const acceptedMap=new Map(cpins.map(x=>[x.path,x.git_blob]));
  for(const d of CO.dependencies)acceptedMap.set(d.path,d.git_blob);
  acceptedMap.set(CM+".lean",CA.source.git_blob);acceptedMap.set(CM+".olean",CA.object.git_blob);
  ck("Every old copy has exact existing accepted custody",A.dependencies.every(d=>acceptedMap.get(d.path)===d.git_blob));
  ck("No new antecedent was added to actual16",sig.names.join(" ")==="t d L hd hL hp f a F A hf ha v hRoom hSeventeen hZero"&&sig.returnType.includes("v+7<F")&&sig.returnType.includes("columnSum a A v=11 → 6≤v"));
  authoritySpecific={namespace_review:p(C.source_review),corrected_core_admission:p(C.corrected_core_admission),core_original_review:p(C.core_original_review),corrected_provider_admission:p(C.provider_root_admission),provider_original_review:p(C.provider_original_review),clock_accepted_reuse:p(C.clock_reuse_receipt),clock_original_context:p(C.clock_original_context_pins)};
 }else{
  ck("Existing442+24 independent source review is exact",V.status==="PASS_SOURCE_API_MATHEMATICS_RUNTIME_COMPATIBILITY_ONLY"&&V.check_count===442&&V.checks_failed===0&&V.finding_count===24&&V.source_correction_required===false);
  ck("Counterexample source and audit are the distinct second reviewed target",sp(V.sources[1],pin(source))&&sp(V.audits[1],pin(audit))&&eq(V.full_endpoint_table[1],ep)&&source.includes(V.complete_reviewed_public_proofs[1]));
  ck("Adapter packet is pinned by that source authority",sp(C.adapter_packet,V.adapter_packet)&&C.source_adapter.git_blob==="d9cc49d758c6cad54dbeadb6c8992e2c5158974d");
  ck("Full0 denotes no hypotheses and one complete theorem",sig.names.length===0&&ep.source_type===sig.source_type&&ep.full_expanded_type===sig.source_type&&ep.complete_literal_audit===audit&&E.data_definitions.length===1&&E.data_definitions[0].kind==="finite_example_data_not_proof_endpoint");
  ck("Literal finite example definition",source.includes("def counterexampleColumns (i : Nat) : Nat := [3,9,15,0,15,9,3].getD i 0"));
  const q=[3,9,15,0,15,9,3],carry=[0];for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));
  const digits=q.map((x,i)=>(x+carry[i])%10),next=digits.map((x,i)=>x+digits[6-i]),triple=q.slice(0,3);
  ck("Declared finite row is admissible",q.length===7&&q[0]>0&&q.every((x,i)=>x<=18&&x===q[6-i])&&q[3]%2===0);
  ck("All eight actual carries correlate with the same finite row",eq(carry,[0,0,0,1,0,1,1,0])&&carry[7]===0);
  ck("Same nongrowing nextColumns prefix is71910",eq(next,[7,9,10,2,10,9,7])&&eq(next.slice(0,3),[7,9,10]));
  ck("Same spatial predecessor triple escapes all four preliminary cases",eq(triple,[3,9,15])&&![[3,14,14],[13,14,4],[3,4,15],[13,4,5]].some(x=>eq(x,triple)));
  counterexampleData={q,width:7,index:0,carry,digits,next,actual196_occurrence_claim:false,all_six_realizability_claim:false};
  ck("Finite computation agrees with source review without stronger orbit claim",eq(counterexampleData,V.finite_counterexample));
  ck("Only Foundation is imported, never the failed classifier",eq(imports(source),["P196.Foundations.LychrelDigitSums"])&&!source.includes("import P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming"));
  for(const d of A.dependencies)ck("Foundation copy matches admitted core original context: "+d.path,CO.dependencies.some(x=>x.path===d.path&&sp(x,d)));
  authoritySpecific={source_review:p(C.source_review),source_review_scope:{full_endpoints:2,arguments:[9,0],current_selected_endpoint:N},adapter_packet:p(C.adapter_packet),foundation_context_core_admission:p(C.corrected_core_admission),foundation_context_core_review:p(C.core_original_review)};
 }
 const HFs=I.preserved_failed_originals,HR=J(HFs["RESULT.json"]),HA=J(HFs["ACTIVATION.json"]),HC=J(HFs["evidence/compile.json"]),HL=HFs["evidence/compile.log"].content,HO=I.failed_original_observations;
 ck("Previous failed original remains immutable and separate",HR.status==="FAILED"&&HR.old_native===0&&HR.native_processes===1&&HR.acceptance_credit===0&&HR.stages.length===1&&eq(HR.stages[0],HC)&&HR.activation_blob===HFs["ACTIVATION.json"].git_blob);
 ck("Failure raw log and source remain exactly bound",HC.stage==="compile"&&HC.status==="FAIL"&&HC.log_sha256===pin(HL).sha256&&HC.source_sha256===HA.source.sha256&&HR.source_sha256===HA.source.sha256);
 ck("Failed original had no object or subsequent stages",HO.target_object_exists===false&&HO.replay_receipt_exists===false&&HO.audit_receipt_exists===false&&HR.axioms===null);
 if(isActual){
  ck("The preserved actual16 failure is the reviewed namespace failure",HR.module===M&&HFs["ACTIVATION.json"].git_blob==="876f229b98146c5a80ccd691cc026e4e0155da78"&&eq(HR,V.original.result)&&sp(HFs["evidence/compile.log"],V.original.compile_log)&&HC.exit_code===1);
  ck("Four exact missing-backCarry diagnostics remain historical",(HL.match(/unknown identifier 'backCarry'/g)||[]).length===4&&HL.includes("sorryAx")&&HA.source.git_blob==="583ac73bc5a14a4184f4c3cf2fb9c031e1a0f0c1"&&HA.audit.git_blob==="f05797c3f04c6d06c11de6b5af939a9286590c4c");
  ck("Freshattempt2 source is distinct from failedattempt1",A.output!==HA.output&&A.source.git_blob!==HA.source.git_blob&&A.audit.git_blob!==HA.audit.git_blob);
 }else{
  ck("Classifier failure is a different module and not admitted",HR.module==="P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming"&&HR.module!==M&&HC.exit_code===-9&&HL===""&&HA.source.git_blob===V.sources[0].git_blob);
  const ci=J(C.classifier_failure_inventory),found=ci.files.find(x=>x.path.endsWith("/RESULT.json"));
  ck("Root classifier failure inventory binds that excluded result",!!found&&sp(found,HFs["RESULT.json"])&&found.content===HFs["RESULT.json"].content);
 }
 const inv=J(C.root_original_inventory),inventoryPaths=[];
 ck("Root selected-original inventory contains all13 new-original members",inv.files.length===13);
 for(const x of inv.files){
  ck("Root inventory selected-original prefix",x.path.startsWith(cfg.inventoryPrefix));
  const path=x.path.slice(cfg.inventoryPrefix.length),v=F[path];inventoryPaths.push(path);
  ck("Root original inventory exact: "+path,!!v&&sp(v,x)&&x.local_path===A.output+"/"+path);
  if(x.encoding==="utf-8")ck("Root original full text preserved: "+path,x.content===v.content);
  else ck("Root inventory target binary descriptor is rehashed",x.encoding==="base64"&&path==="work/"+rel+".olean"&&sp(x,object));
 }
 ck("Only accepted copies lie outside the13 original members",eq(Object.keys(F).filter(x=>!inventoryPaths.includes(x)).sort(),A.dependencies.map(x=>"work/"+x.path).sort()));
 const expected={driver:"c67f92f0f24640dec5431268f8af2211831bee20",stage_helper:"1168180f307e7f4dd05e81a8a07198923e75fbac",runtime_control:"7fc407c66850c87e064884a8818a0335fde26683",runtime_receipt:"13592f0885bd0afe5524be26c412609a3f6720bc"};
 for(const[k,v]of Object.entries(expected))ck("Immutable runtime/control input: "+k,C[k].git_blob===v);
 ck("Activation binds original driver/helper",sp(C.driver,A.driver)&&C.stage_helper.sha256===A.stage_helper_sha256);
 const CTRL=J(C.runtime_control),rr=J(C.runtime_receipt),rk={compiler:"lean_sha256",checker:"checker_sha256",runtime_manifest:"manifest_sha256"};
 for(const[k,field]of Object.entries(rk)){const x=I.runtime_observations[k];ck("Whole actual runtime observation: "+k,x.whole_local_body_read===true&&x.sha256===rr[field]&&x.sha256===CTRL.runtime[field],p(x));}
 ck("Exact runtime version and official checker",C.runtime_receipt.sha256===CTRL.runtime.export_receipt_sha256&&rr.toolchain==="leanprover/lean4:v4.19.0"&&rr.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
 const driver=C.driver.content;
 for(const[name,frag]of [
 ["Explicit local authorization","p.add_argument('--execute-local',action='store_true',required=True)"],
 ["Fresh output guard","assert not output.exists()"],
 ["Fixed compile/replay/audit native loop","for stage,command in stages:h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)"],
 ["Exact resource caps","h.LIMITS==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)"],
 ["Poststage immutable source/object snapshots","h.check_snapshots(snapshots);h.validate_runtime(args,control)"],
 ["Whole endpoint axiom parser","axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),names)"]
 ])ck(name,driver.includes(frag));
 ck("Runtime guard both before and after",driver.split("h.validate_runtime(args,control)").length-1===2);
 ck("Reviewer performed only original data review",I.collection_scope.read_only_local_original===true&&I.collection_scope.target_object_complete_base64===true&&I.collection_scope.old_binary_streamed_hashes_only===true&&I.collection_scope.native_executions===0&&I.collection_scope.provider_original_acquisitions===0&&I.collection_scope.ref_mutations===0);
 const findings=isActual?[
 "One corrected actual16 module completed compile, official same-object replay and the full16 imported-type audit. Final Root admission remains separate.",
 "Current sourcece727988 and audit5284a33d are byte-identical to the independently approved275+13 namespace repair; no new source proof is substituted.",
 "The complete16 antecedents and conclusion are literal, including original canonical orbit histories, retained initial six-column prefix, derived room and the conditional predecessor consequence.",
 "The earlier four unknown-backCarry diagnostics, rejected sorryAx recovery and114.5267-second failed attempt are preserved. That attempt had no object/replay/audit.",
 "The fresh successful attempt uses its own output, source/audit pins and Rootactivationa784; no old failed receipt is relabeled.",
 "The complete323336-byte original object is included as base64 and rehashed. All three native receipts agree on its same SHA256.",
 "Compile and audit raw logs each contain exactly the one fully qualified endpoint with propext,Classical.choice,Quot.sound. Empty replay output is retained with its successful receipt.",
 "Exactly23 accepted modules and51 copied files form the actual literal closure. Origin and installed bytes were read and hashed; old native work is zero.",
 "The copied core binds corrected Root254 admission15cceb and the existing220+15 original review; superseded wrong source-field metadata remains history.",
 "Clock0111 uses Root's exact ad4c accepted-provider recovery receipt and all47 original source/object/trace pins. Its42 source/object observations match the current copied context.",
 "The transitive Clock context matches Root253's admitted actual-U13 provider and its1576+17 original review, except the independently recovered Clock module itself.",
 "All13 selected original members and51 accepted copies account for all64 files in this original directory.",
 "The immutable driver, native helper, runtime control, compiler and official checker agree with the actual runtime observations.",
 "Every stage retains8GiB memory,1200 CPU seconds,1200 wall seconds and one Lean thread; no hosted identity is fabricated.",
 "Historical source-only metadata remains unchanged. This evidence review grants no actualG bridge or stronger room theorem beyond the full16 endpoint.",
 "This review performs no Lean/native execution, provider-original acquisition or ref mutation."
 ]:[
 "One counterexample module completed compile, official same-object replay and its full imported-type audit. Final Root admission remains separate.",
 "Full0 means one theorem with zero explicit hypotheses. The finite data definition is not a second proof endpoint.",
 "Exact source56fa5782 and audit4157fb49 are the counterexample half of Direct's442+24 source review, with the full literal public statement preserved.",
 "The witness row[3,9,15,0,15,9,3] is symmetric, bounded by18 and has even center0, so its actual finite admissibility conditions are retained.",
 "Its complete eight carries are[0,0,0,1,0,1,1,0]; the nongrowing successor prefix is[7,9,10] while the same predecessor triple is[3,9,15].",
 "That concrete triple lies outside the four preliminary tuples. The theorem makes no actual196-orbit occurrence or all-six-realizability claim.",
 "The complete185456-byte original object is included and rehashed. Compile, replay and audit bind the same SHA256.",
 "Both complete compile/audit logs contain exactly the fully qualified endpoint with propext and Quot.sound; Classical.choice and sorryAx are absent.",
 "Only admitted Foundation source/object/trace are copied. The failed spatial classifier is neither an import nor an accepted supplier.",
 "The separate classifier result remains FAILED with exit-9 after28.7351 seconds, empty log and no object/replay/audit. Its failure cause is not inferred.",
 "Root's13 selected original members and the three Foundation copies account for all16 original files.",
 "Foundation pins match the admitted core's original dependency context; no accepted proof was rebuilt.",
 "Actual runtime observations, immutable driver/helper and unchanged8GiB/1200CPU/1200wall/j1 caps are bound.",
 "The review is data-only and grants only proposed scoped counterexample admission; the classifier remains unadmitted."
 ];
 return {schema:"p196-independent-"+id+"-original-review-v1",status:"PASS_PROPOSED_SCOPED_ORIGINAL_ADMISSION",reviewer:"support_witness_lean",scope_id:id,passed:checks.length,failed:0,findings_count:findings.length,checks,findings,module:M,source_commit:A.source_commit,activation:p(F["ACTIVATION.json"]),result:p(F["RESULT.json"]),source:pin(source),audit:pin(audit),metadata:p(F["ENDPOINTS.json"]),object:{...object,whole_original_local_read:true,original_path:W+"/"+rel+".olean",git_publication_owned_by_root:true},scope:A.scope,argument_counts:[cfg.argc],full_endpoint_table:E.endpoints,original_stage_table:R.stages,axioms:parsed.audit,dependencies:{semantic_modules:[...seen].sort(),files:A.dependencies,copy_observations:I.copy_observations,old_native:0},source_and_dependency_authority:authoritySpecific,finite_counterexample:counterexampleData,failed_original:{directory:HO.directory,result:HR,files:Object.fromEntries(Object.entries(HFs).map(([k,v])=>[k,p(v)])),absence_observations:HO,accepted:false},runtime_observations:I.runtime_observations,original_inventory:Object.fromEntries(Object.entries(F).map(([k,v])=>[k,p(v)])),root_inventory:p(C.root_original_inventory),qualification:"Complete new object and every text are portable. Old binary/runtime bodies were locally read and hashed, then omitted from inputs; reproduction validates these recorded byte observations, not absent bodies. Final Root admission is separate. No classifier or other target admission is inferred.",execution:{native:0,provider_original_acquisitions:0,ref_mutations:0}};
};
