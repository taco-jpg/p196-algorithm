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

;return {textPin};})();
const U=(()=>{
function p196TwelveTools(H) {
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
const K={
  "packet": {
    "bytes": 819145,
    "sha256": "792a70d6874d407207e6860f3b36f09b1201a195be2ddec7e745d6f413c2d019",
    "git_blob": "fdc4c5d87a074e42bb3340a7d18334eafb4ec0ac"
  },
  "review": {
    "bytes": 184751,
    "sha256": "77a600871b7819bc37b0830ad4687bd54f3f872fcf71f1a58a606ede4275d905",
    "git_blob": "73ee9a24ce669447c0d35c33840c16fe9877e0df"
  },
  "reproduction": {
    "bytes": 4227,
    "sha256": "1a07ddde5002756f9f0485592363aebbb4ac8bfcacf13da48afc0c911045cd6a",
    "git_blob": "4d9e3ec5f25cace448fa2c559293d1d30768bcc7"
  },
  "blocker": {
    "bytes": 1999,
    "sha256": "803d55643b4286b2dcfda3e182a81605cea7360cde29ae30668731625fb2b284",
    "git_blob": "effbc4a8d356371272b440710c6cf91af29d969b"
  },
  "helper": {
    "bytes": 2961,
    "sha256": "fb887dbf50da635c939cee6586cb1a2ef9df4c886b078aceb56b863f9daee9bd",
    "git_blob": "bda2c646a9cf623193b9d57a2b29bde4b956f1af"
  }
};

return function build(I) {
 const checks=[];
 function ck(name,ok,evidence={}){if(!ok)throw Error(name+" "+JSON.stringify(evidence));checks.push({name,passed:true,evidence});}
 function eq(name,a,b){ck(name,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 const J=x=>JSON.stringify(x,null,2)+"\n",pin=H.textPin;
 for(const [field,key] of [["source_packet_raw","packet"],["independent_review_raw","review"],["independent_reproduction_raw","reproduction"],["original_blocker_raw","blocker"],["native_preparer_raw","helper"]])eq("Whole pinned input "+field,pin(I[field]),K[key]);
 const p=JSON.parse(I.source_packet_raw),r=JSON.parse(I.independent_review_raw),repro=JSON.parse(I.independent_reproduction_raw);
 const f=Object.fromEntries(p.files.map(x=>[x.path,x.content]));
 for(const x of p.files)eq("Packet file pin "+x.path,pin(x.content),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 eq("Independent source status",r.status,"PASS_SOURCE_API_MATHEMATICS");
 eq("Independent current packet",r.source_packet,K.packet);
 eq("Independent complete result",[r.passed,r.failed,r.findings_count,r.full_endpoint_count],[315,0,23,3]);
 eq("Independent original blocker retained",r.static_original_blocker,K.blocker);
 eq("Reproduction includes actual review pin",repro.files.find(x=>x.path==="INDEPENDENT_SOURCE_REVIEW.json").git_blob,K.review.git_blob);
 ck("Reproduction actual Node whole bytes exact",repro.actual_node_reproduction.whole_report_exact===true);
 ck("Preparation helper accepts explicit paths",I.native_preparer_raw.includes("packet.get('source_path'")&&I.native_preparer_raw.includes("packet.get('audit_path'"));
 ck("Preparation helper checks actual source and audit hashes",I.native_preparer_raw.includes("pin(source)['sha256']==packet['source']['sha256']")&&I.native_preparer_raw.includes("pin(audit)['sha256']==packet['audit']['sha256']"));
 ck("Preparation helper uses fully qualified metadata",I.native_preparer_raw.includes("x['fully_qualified_name'] for x in meta['endpoints']"));
 const configs=[
 {directory:"core",stem:"ElevenFiveFourGrowingSeventeenZeroPrefixRoom",arity:[14,13],source:"6f9d24955ae99dfd1bd344a0efd4ce74a10a1f57",audit:"cdc106be25e558dbfd56f8a10816b28605bb7897"},
 {directory:"actual",stem:"ElevenSixFourteenActualGrowingSeventeenZeroRoom",arity:[16],source:"583ac73bc5a14a4184f4c3cf2fb9c031e1a0f0c1",audit:"f05797c3f04c6d06c11de6b5af939a9286590c4c"}
 ];
 const files={},adapters=[];
 for(const c of configs){
  const module="P196.Direct196Nongrowth."+c.stem;
  const source=f[c.stem+".lean.txt"],audit=f[c.stem+".ImportedAudit.lean.txt"],metaRaw=f[c.stem+".ENDPOINTS.json"],meta=JSON.parse(metaRaw);
  const mr=r.modules.find(x=>x.module===module);
  ck(module+" independent module record exists",!!mr);
  eq(module+" exact source identity",pin(source).git_blob,c.source);
  eq(module+" exact audit identity",pin(audit).git_blob,c.audit);
  eq(module+" source metadata",meta.source,pin(source));
  eq(module+" audit metadata",meta.audit,pin(audit));
  eq(module+" independent source",mr.source,pin(source));
  eq(module+" independent audit",mr.audit,pin(audit));
  eq(module+" independent metadata",mr.metadata,pin(metaRaw));
  eq(module+" complete arities",meta.endpoints.map(e=>e.argument_count),c.arity);
  eq(module+" complete independent arities",mr.argument_counts,c.arity);
  eq(module+" literal import bindings",meta.literal_imports,mr.literal_imports);
  ck(module+" full names",meta.endpoints.every(e=>e.fully_qualified_name===module+"."+e.name));
  const publicNames=[...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
  eq(module+" all public declarations represented",publicNames,meta.endpoints.map(x=>x.name));
  for(const e of meta.endpoints){
   const sig=U.signature(source,e.name);
   eq(module+" source argument names "+e.name,sig.names,e.argument_names);
   eq(module+" source full header "+e.name,sig.header.trimEnd(),e.complete_public_header);
   ck(module+" complete audit literal "+e.name,audit.includes(e.complete_literal_audit));
   ck(module+" complete audit axiom query "+e.name,audit.includes("#print axioms "+e.fully_qualified_name+"\n"));
  }
  const paths={source_path:"SOURCE.lean.txt",audit_path:"ImportedAudit.lean.txt",endpoint_metadata_path:"ENDPOINTS.json"};
  const binding={
   schema:"p196-portable-native-input-review-binding-v1",module,status:"INDEPENDENT_SOURCE_REVIEW_PASS_NATIVE_PENDING",
   source_packet:K.packet,source:pin(source),audit:pin(audit),endpoint_metadata:pin(metaRaw),
   independent_review:K.review,independent_reproduction:K.reproduction,
   reviewed_module:mr,combined_review_scope:{modules:2,full_endpoints:3,checks:315,findings:23},
   qualification:"The combined independent review covers both current modules. Counts are shared, not separate per-module approvals. Native acceptance remains pending.",
   native:0,provider_originals:0,ref_actions:0
  };
  const dependencies=c.directory==="core"?[
   {module:"P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor",source:r.dependencies.growing17_source,root_admission:r.dependencies.growing17_admission,status:"EXISTING_ADMITTED_SOURCE_CONTEXT"}
  ]:[
   {module:"P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111",source:r.dependencies.clock_source,status:"EXISTING_ACCEPTED_RECORD",accepted_record:{run:r.dependencies.clock_record.run,job:r.dependencies.clock_record.job,report:r.dependencies.clock_record.report,source_sha256:r.dependencies.clock_record.source_sha256,audit_sha256:r.dependencies.clock_record.audit_sha256}},
   {module:"P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom",source:r.modules[0].source,status:"SOURCE_REVIEWED_NATIVE_PENDING",independent_review:K.review}
  ];
  const packet={
   schema:"p196-portable-single-module-native-input-v1",status:"SOURCE_REVIEWED_NATIVE_PENDING",module,
   ...paths,source:pin(source),audit:pin(audit),endpoint_metadata:pin(metaRaw),
   full_endpoint_count:meta.full_endpoint_count,argument_counts:c.arity,
   frozen_packet:K.packet,original_packet:r.original_packet,
   source_review:K.review,review_reproduction:K.reproduction,original_static_blocker:K.blocker,
   literal_imports:meta.literal_imports,dependencies,
   native_preparer:{path:"recovery/prepare_leaf_original_flexible_paths.py",pin:K.helper},
   scope:{new_modules:1,full_endpoints:meta.full_endpoint_count,max_new_native_stages:3,old_native:0,closure:"Resolved by the unchanged preparer from actual source/object providers; no object or native acceptance is fabricated."},
   source_owner:"The exact source blob is immutable; Root supplies the genuine published owner commit when preparing activation.",
   qualification:"Metadata-only adapter. Source, literal imported audit, and original endpoint metadata are byte-identical to the frozen current packet.",
   execution:{native:0,provider_originals:0,ref_actions:0}
  };
  const reference={
   schema:"p196-frozen-source-packet-reference-v1",module,current_packet:K.packet,original_packet:r.original_packet,
   source_path_in_frozen_packet:c.stem+".lean.txt",audit_path_in_frozen_packet:c.stem+".ImportedAudit.lean.txt",metadata_path_in_frozen_packet:c.stem+".ENDPOINTS.json",
   current_source:pin(source),audit:pin(audit),original_static_blocker:K.blocker,
   source_delta:c.directory==="core"?"Exactly three Classical.byContradiction/intro substitutions; whole original inverse and public types/audit retained.":"The complete actual source/audit/metadata remain byte-identical to the original pair.",
   original_packet_modified:false,new_native_acceptance:false
  };
  const local={
   "SOURCE_PACKET.json":J(packet),"ENDPOINTS.json":metaRaw,"SOURCE.lean.txt":source,
   "ImportedAudit.lean.txt":audit,"CURRENT_REVIEW_BINDING.json":J(binding),
   "FROZEN_PACKET_REFERENCE.json":J(reference),"INDEPENDENT_SOURCE_REVIEW.json":I.independent_review_raw,
   "INDEPENDENT_REVIEW_REPRODUCTION.json":I.independent_reproduction_raw
  };
  eq(module+" raw metadata untouched",local["ENDPOINTS.json"],f[c.stem+".ENDPOINTS.json"]);
  eq(module+" source remains byte-identical",local[packet.source_path],source);
  eq(module+" audit remains byte-identical",local[packet.audit_path],audit);
  eq(module+" fully qualified activation-name list",JSON.parse(local["ENDPOINTS.json"]).endpoints.map(e=>e.fully_qualified_name),mr.endpoints.map(e=>e.fully_qualified_name));
  for(const [path,raw] of Object.entries(local)){ck(module+" output ends in LF "+path,raw.endsWith("\n"));files[c.directory+"/"+path]=raw;}
  adapters.push({directory:c.directory,module,full_endpoint_count:meta.full_endpoint_count,argument_counts:c.arity,source:pin(source),audit:pin(audit),source_packet:pin(local["SOURCE_PACKET.json"]),metadata:pin(metaRaw),independent_review:K.review,files:Object.fromEntries(Object.entries(local).map(([p,s])=>[p,pin(s)]))});
 }
 return {files,report:{schema:"p196-prefix-room-portable-adapter-data-review-v1",status:"PASS",passed:checks.length,checks,source_packet:K.packet,independent_review:K.review,adapters,scope:{separate_fresh_modules:2,full_endpoints:3,no_combined_native_activation:true},execution:{data_only:true,source_edited:false,audit_edited:false,frozen_metadata_edited:false,native:0,provider_originals:0,ref_actions:0}}};
};
