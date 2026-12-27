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

;return {textPin,b64decode,sha256,gitBlob,utf8,sha1};})();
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
  "original": {
    "bytes": 390787,
    "sha256": "7c33c4b2754e3fb94ae8753b1de20e33147d376738ec7b04a9b79dd93d0a6dcc",
    "git_blob": "b29936d4ab1814849bc1f26dac139bd748c9c549"
  },
  "current": {
    "bytes": 819145,
    "sha256": "792a70d6874d407207e6860f3b36f09b1201a195be2ddec7e745d6f413c2d019",
    "git_blob": "fdc4c5d87a074e42bb3340a7d18334eafb4ec0ac"
  },
  "blocker": {
    "bytes": 1999,
    "sha256": "803d55643b4286b2dcfda3e182a81605cea7360cde29ae30668731625fb2b284",
    "git_blob": "effbc4a8d356371272b440710c6cf91af29d969b"
  },
  "admission": {
    "bytes": 12284,
    "sha256": "b761742bd5f033d6b161929bf8da25e6a117dc794e747fe3304a9872cbb09bab",
    "git_blob": "5c09a8568f4118f79d39400732e667e5f93070d0"
  },
  "classical": {
    "bytes": 9051,
    "sha256": "850a3be386c6000ebd2c61814ce1ef3bd973ed3da312283b5d77645c9ae5e1ef",
    "git_blob": "f00e1b34ef8631939a71f6852b4ad473ff3cb652"
  },
  "context_pins": {
    "ElevenFiveFourGrowingSeventeenZeroPrefixRoom.lean.txt": {
      "bytes": 5861,
      "sha256": "72c38f9c75ae99bb07583c8d85d00ca386d6e926b17872567d3d662eb8c0c9db",
      "git_blob": "a52adb9da189c80502e58d95db1dd65d86ceaafe"
    },
    "ElevenSixFourteenActualGrowingSeventeenZeroRoom.lean.txt": {
      "bytes": 4923,
      "sha256": "cfa7882e17175fcf8fa92a10fb4c1198d83682e3e2388e83140334be55afda90",
      "git_blob": "583ac73bc5a14a4184f4c3cf2fb9c031e1a0f0c1"
    },
    "context/Clock0111.lean.txt": {
      "bytes": 5357,
      "sha256": "6509457086db6bc95d0018af15912618b6b4fcdc019f07716139c7e30fa14e77",
      "git_blob": "97644892fa274ce18f4cbbdb9defc56a3d4296e4"
    },
    "context/Clock0111ImportedAudit.lean.txt": {
      "bytes": 4077,
      "sha256": "2da0c68bbf6a9d940190a45cc30c09caff798bf4098f0f812839ae19f7421a73",
      "git_blob": "878811d73e8f2417e7799d5f818736afd1961027"
    },
    "context/ElevenGrandparentGrowth.lean.txt": {
      "bytes": 20959,
      "sha256": "b8a570e968740c819ed4e9c3ee1a071690ff81175c68430e2b9836f5a21b2285",
      "git_blob": "0e4dac3a2ec03ffb77c0ff6ebaa10a384601b8c5"
    },
    "context/ActualPrefix.lean.txt": {
      "bytes": 12661,
      "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
      "git_blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647"
    },
    "context/Growing17R2.lean.txt": {
      "bytes": 3826,
      "sha256": "e7f733bedf84a02c3ef6019e68cacbefe32725c178e033a5f7b4047a52b73f09",
      "git_blob": "77ce3676fef5a094c6fa7a56eedf967ff6a46fec"
    },
    "context/Growing17R2Audit.lean.txt": {
      "bytes": 879,
      "sha256": "903730993d749360dce6c57cb20ec15017aa6757f272e45e91a2de8c301a74e4",
      "git_blob": "66a8166049d74ad485c96f1e16e39fb167026b33"
    },
    "context/Foundation.lean.txt": {
      "bytes": 218799,
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    "context/PrefixObstruction.lean.txt": {
      "bytes": 11637,
      "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
      "git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
    }
  }
};

return function review(I) {
 const checks=[]; const findings=[];
 function ck(name,ok,evidence={}) { if(!ok)throw Error(name+" :: "+JSON.stringify(evidence)); checks.push({name,passed:true,evidence}); }
 function evidenceValue(v) { if(typeof v==="string"&&v.length>1000)return {complete_text_pin:H.textPin(v)}; if(Array.isArray(v))return v.map(evidenceValue); if(v&&typeof v==="object")return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,evidenceValue(x)])); return v; }
 function eq(name,a,b){ck(name,JSON.stringify(a)===JSON.stringify(b),{actual:evidenceValue(a),expected:evidenceValue(b)});}
 const pin=H.textPin; const norm=s=>s.replace(/\s+/g,"").trim();
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const occurrences=(s,t)=>s.split(t).length-1;
 function exactPin(name,raw,expected){eq(name,pin(raw),expected);}
 exactPin("Original packet whole bytes",I.original_packet_raw,K.original);
 exactPin("Corrected packet whole bytes",I.current_packet_raw,K.current);
 exactPin("Original static API finding",I.static_blocker_raw,K.blocker);
 exactPin("Actual Growing17 Root admission",I.growing17_admission_raw,K.admission);
 exactPin("Classical API source body",I.classical_api_raw,K.classical);
 const O=JSON.parse(I.original_packet_raw),P=JSON.parse(I.current_packet_raw);
 const F={},OF={};
 for(const [packet,target,label] of [[O,OF,"original"],[P,F,"current"]]) {
  ck(label+" packet has unique relative file paths",new Set(packet.files.map(f=>f.path)).size===packet.files.length&&packet.files.every(f=>!f.path.startsWith("/")&&!f.path.split("/").includes("..")));
  for(const f of packet.files){target[f.path]=f.content;exactPin(label+" file "+f.path,f.content,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});}
 }
 eq("Original file count",O.files.length,11);eq("Current file count",P.files.length,15);
 eq("Original author check count retained as author evidence",P.author_checks,{passed:95,findings:14});
 eq("Narrow author delta count remains separate",P.author_delta_checks,{passed:38,findings:8});
 eq("Current packet status",P.status,"SOURCE_ONLY_NATIVE_PENDING");
 eq("Author native/ref/original scope",P.execution,{native:0,provider_originals:0,refs:0});
 eq("Complete original packet retained verbatim",F["history/OriginalSourcePacket.json"],I.original_packet_raw);
 const coreStem="ElevenFiveFourGrowingSeventeenZeroPrefixRoom";
 const actualStem="ElevenSixFourteenActualGrowingSeventeenZeroRoom";
 const core=F[coreStem+".lean.txt"],actual=F[actualStem+".lean.txt"],oldCore=OF[coreStem+".lean.txt"];
 const repair=JSON.parse(F["R1_REPAIR.json"]);
 eq("Three repair sites only",repair.edits.map(e=>e.name),["prefix_lower_five","reflected_upper_room","prefix_lower_six"]);
 const expectedEdits=[
 {name:"prefix_lower_five",old:"  have hFour : 4≤v := by\n    by_contra h\n",new:"  have hFour : 4≤v := by\n    apply Classical.byContradiction\n    intro h\n"},
 {name:"reflected_upper_room",old:"  have hFar : 5≤F-1-(v+2) := by\n    by_contra h\n",new:"  have hFar : 5≤F-1-(v+2) := by\n    apply Classical.byContradiction\n    intro h\n"},
 {name:"prefix_lower_six",old:"    6≤v := by\n  by_contra h\n",new:"    6≤v := by\n  apply Classical.byContradiction\n  intro h\n"}
 ];
 eq("Exact reviewed substitutions",repair.edits,expectedEdits);
 let forward=oldCore,inverse=core;
 for(const e of expectedEdits){
  eq("Unique original span "+e.name,occurrences(forward,e.old),1);
  eq("Unique corrected span "+e.name,occurrences(inverse,e.new),1);
  forward=forward.replace(e.old,e.new);inverse=inverse.replace(e.new,e.old);
  const os=U.signature(oldCore,e.name),cs=U.signature(core,e.name);
  eq("Private helper type retained "+e.name,cs.header,os.header);
 }
 eq("Whole forward source exact",forward,core);
 eq("Whole inverse source exact",inverse,oldCore);
 eq("Exact source byte delta",pin(core).bytes-pin(oldCore).bytes,94);
 eq("Current core source pin",pin(core),repair.repaired_source);
 eq("Original source pin",pin(oldCore),repair.original_source);
 eq("No native failure claimed for syntax finding",repair.native_failure_claimed,false);
 ck("Bare tactic removed only from current core",/\bby_contra\b/.test(oldCore)&&!/\bby_contra\b/.test(core));
 eq("Exactly three supported classical invocations",occurrences(core,"apply Classical.byContradiction"),3);
 ck("Exact foundational classical theorem is available",I.classical_api_raw.includes("theorem byContradiction {p : Prop} (h : ¬p → False) : p :=\n  Decidable.byContradiction (dec := propDecidable _) h"));
 for(const path of [coreStem+".ImportedAudit.lean.txt",actualStem+".lean.txt",actualStem+".ImportedAudit.lean.txt",actualStem+".ENDPOINTS.json"])
  eq("Unchanged source/audit/metadata "+path,F[path],OF[path]);
 const CI=JSON.parse(F["INPUTS.json"]),OI=JSON.parse(OF["INPUTS.json"]);
 const C={};
 for(const [path,f] of Object.entries(CI.files)){
  C[path]=f.content;
  exactPin("Context file "+path,f.content,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
  if(path.startsWith("context/")){
   eq("Imported context retained "+path,f.content,OI.files[path].content);
   exactPin("Independently held context pin "+path,f.content,K.context_pins[path]);
  }
 }
 eq("Current core input copy is rebound",C[coreStem+".lean.txt"],core);
 eq("Current actual input copy remains exact",C[actualStem+".lean.txt"],actual);
 const prov=JSON.parse(F["PROVENANCE.json"]);
 eq("Current module provenance agrees",prov.new_modules.map(x=>({module:x.module,source:x.source,audit:x.audit,full_endpoint_count:x.full_endpoint_count,argument_counts:x.argument_counts})),P.modules);
 const scopes=[
 {stem:coreStem,names:["growing_eleven_seventeen_zero_predecessor","growing_seventeen_zero_retained_prefix_room"],arities:[14,13],
  args:["f a F A v hf hAF hfg hfa hRoom hEleven hSeventeen hZero hv0","f a F A v hf hAF hfg hfa hRoom hSeventeen hZero hPrefix"],
  imports:["P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor"]},
 {stem:actualStem,names:["actual196_eleven_six_growing_seventeen_zero_room"],arities:[16],
  args:["t d L hd hL hp f a F A hf ha v hRoom hSeventeen hZero"],
  imports:["P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111","P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom"]}
 ];
 const moduleReports=[];
 for(const S of scopes){
  const source=F[S.stem+".lean.txt"],audit=F[S.stem+".ImportedAudit.lean.txt"];
  const meta=JSON.parse(F[S.stem+".ENDPOINTS.json"]),module="P196.Direct196Nongrowth."+S.stem;
  const oldSource=OF[S.stem+".lean.txt"];
  eq(module+" literal imports",imports(source),S.imports);
  eq(module+" audit imports",imports(audit),[module]);
  eq(module+" source metadata",meta.source,pin(source));
  eq(module+" audit metadata",meta.audit,pin(audit));
  eq(module+" full endpoint count",meta.full_endpoint_count,S.names.length);
  eq(module+" source public names",[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),S.names);
  eq(module+" metadata names",meta.endpoints.map(e=>e.name),S.names);
  eq(module+" metadata imports",meta.literal_imports,S.imports);
  ck(module+" no unchecked proof commands",!/\b(?:sorry|admit|native_decide)\b|^axiom\s|^unsafe\s/m.test(source));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck(module+" "+option,source.includes(option));
  eq(module+" strict source pragma count",[...source.matchAll(/^set_option /gm)].length,4);
  eq(module+" audit examples count",[...audit.matchAll(/^example\b/gm)].length,S.names.length);
  eq(module+" complete axiom queries",[...audit.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1]),S.names.map(n=>module+"."+n));
  const endpoints=[];
  for(let i=0;i<S.names.length;i++){
   const name=S.names[i],sig=U.signature(source,name),oldSig=U.signature(oldSource,name),ep=meta.endpoints[i];
   eq(module+" argument arity "+name,sig.names.length,S.arities[i]);
   eq(module+" exact argument names "+name,sig.names,S.args[i].split(" "));
   eq(module+" current header equals original "+name,sig.header,oldSig.header);
   eq(module+" complete metadata header "+name,ep.complete_public_header,sig.header.trimEnd());
   eq(module+" complete metadata arguments "+name,ep.argument_names,sig.names);
   eq(module+" metadata argument count "+name,ep.argument_count,sig.names.length);
   eq(module+" full qualified endpoint "+name,ep.fully_qualified_name,module+"."+name);
   const example="example"+sig.header.slice(("theorem "+name).length).trimEnd()+" := by\n  exact "+module+"."+name+" "+sig.names.join(" ")+"\n";
   eq(module+" literal full audit expansion "+name,ep.complete_literal_audit,example);
   eq(module+" exact example occurs once "+name,occurrences(audit,example),1);
   ck(module+" full type has no hidden placeholder "+name,!/\.\.\.|sorry|_\s*:\s*/.test(sig.source_type));
   endpoints.push({name,fully_qualified_name:ep.fully_qualified_name,argument_count:sig.names.length,argument_names:sig.names,complete_public_header:sig.header.trimEnd(),complete_literal_audit:example,return_type:sig.returnType});
  }
  moduleReports.push({module,source:pin(source),audit:pin(audit),metadata:pin(F[S.stem+".ENDPOINTS.json"]),literal_imports:S.imports,full_endpoint_count:S.names.length,argument_counts:S.arities,endpoints});
 }
 const gp=U.signature(C["context/Growing17R2.lean.txt"],"growing_seventeen_zero_predecessor");
 eq("Accepted Growing17 full12 API",gp.names,"f a F A v hf hAF hfg hfa hRoom hSeventeen hZero".split(" "));
 const g1=U.signature(core,scopes[0].names[0]),g2=U.signature(core,scopes[0].names[1]),act=U.signature(actual,scopes[1].names[0]);
 ck("Eleven predecessor retains all nine Growing17 facts",norm(g1.returnType).startsWith(norm(gp.returnType)+"∧"));
 ck("Room endpoint retains all nine Growing17 facts",norm(g2.returnType).startsWith(norm(gp.returnType)+"∧"));
 eq("Eleven predecessor exact new pair",norm(g1.returnType).slice(norm(gp.returnType).length),norm("∧ f (v-1)=4+9*carry f v ∧ backCarry f F (v-1)=carry f v"));
 const rowNorm=s=>norm(s.replace(/\(columnSum f F\)/g,"columnSum f F").replace(/\(columnSum a A\)/g,"columnSum a A"));
 const asActual=g2.returnType.replace(/\bf\b/g,"__F_ROW__").replace(/\ba\b/g,"__A_ROW__").replace(/__F_ROW__/g,"(columnSum f F)").replace(/__A_ROW__/g,"(columnSum a A)");
 eq("Actual conclusion is exactly the core conclusion at the SAME supplied rows",rowNorm(act.returnType),rowNorm(asActual));
 eq("Core predecessor one direct inherited call",occurrences(U.decl(core,scopes[0].names[0]),"growing_seventeen_zero_predecessor f a F A v hf hAF hfg hfa"),1);
 eq("Core room one direct inherited call",occurrences(U.decl(core,scopes[0].names[1]),"growing_seventeen_zero_predecessor f a F A v hf hAF hfg hfa"),1);
 eq("Actual one direct core13 call",occurrences(actual,"exact growing_seventeen_zero_retained_prefix_room (columnSum f F)"),1);
 const apiRequests=[
 ["context/Foundation.lean.txt","next_zero_overflow",["q","L","i","hL","hc","hi","hz"],"0 < i ∧ i < L ∧ output q i = 0 ∧ backOutput q L (i - 1) = 0"],
 ["context/Foundation.lean.txt","folded_emission_overflow",["q","L","i","hi","hc"],"nextColumns q L i = (q i + carry q i) % 10 + extended q L (L - i)"],
 ["context/Foundation.lean.txt","back_column_equation",["q","L","i","hs","hi"],"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"],
 ["context/Foundation.lean.txt","column_equation",["q","i"],"output q i + 10 * carry q (i + 1) = q i + carry q i"],
 ["context/Foundation.lean.txt","backCarry_bounded",["q","L","i","hq"],"backCarry q L i ≤ 1"],
 ["context/Foundation.lean.txt","output_bounded",["q","i"],"output q i ≤ 9"],
 ["context/Foundation.lean.txt","carry_bounded",["q","L","hq"],"∀ i, i ≤ L → carry q i ≤ 1"],
 ["context/Foundation.lean.txt","canonical_admissible",["n","d","L","hc"],"Admissible L (columnSum d L)"],
 ["context/Foundation.lean.txt","representation_next",["n","d","q","L","hcan","hrep"],"∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i"],
 ["context/Foundation.lean.txt","numeric196_width_bounds",["K"],"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7"],
 ["context/Foundation.lean.txt","canonical_exists",["n","hn"],"∃ d L, Canonical n d L"],
 ["context/Foundation.lean.txt","orbit_positive",["n","hn","k"],"0 < Lychrel196.orbit n k"],
 ["context/PrefixObstruction.lean.txt","canonical_columns_agree",["n","d","e","L","W","hd","he"],"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"]
 ];
 const apiTable=[];
 for(const [path,name,args,ret] of apiRequests){const sig=U.signature(C[path],name);eq("Imported API arguments "+name,sig.names,args);eq("Imported API result "+name,norm(sig.returnType),norm(ret));apiTable.push({path,name,source:pin(C[path]),full_header:sig.header.trimEnd()});}
 const clock=U.signature(C["context/Clock0111.lean.txt"],"actual196_incoming_clock0111");
 eq("Clock full21 argument names",clock.names,"t b f a e d X U V W L r hb hf ha he hd hL hr0 hr1 hcurrent".split(" "));
 ck("Clock matched tuple supplies required F/A data",norm(clock.returnType).includes(norm("6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧ V = U+1 ∧ L = U+3")));
 ck("Clock retained pair is the actual supplied rows",clock.returnType.includes("(wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈"));
 apiTable.push({path:"context/Clock0111.lean.txt",name:"actual196_incoming_clock0111",source:pin(C["context/Clock0111.lean.txt"]),full_header:clock.header.trimEnd()});
 apiTable.push({path:"context/Growing17R2.lean.txt",name:"growing_seventeen_zero_predecessor",source:pin(C["context/Growing17R2.lean.txt"]),full_header:gp.header.trimEnd()});
 const ga=JSON.parse(I.growing17_admission_raw);
 eq("Growing17 admission status",ga.status,"ADMITTED");
 eq("Growing17 provenance has actual Root admission",prov.Growing17.root_admission,K.admission.git_blob);
 eq("Growing17 supplied source is admitted R2",pin(C["context/Growing17R2.lean.txt"]).git_blob,"77ce3676fef5a094c6fa7a56eedf967ff6a46fec");
 ck("Growing17 admission binds actual source",I.growing17_admission_raw.includes("77ce3676fef5a094c6fa7a56eedf967ff6a46fec"));
 eq("Clock accepted record retained verbatim",CI.Clock0111_accepted_record,OI.Clock0111_accepted_record);
 const ca=CI.Clock0111_accepted_record;
 eq("Clock source accepted pin",[ca.source_bytes,ca.source_sha256],[pin(C["context/Clock0111.lean.txt"]).bytes,pin(C["context/Clock0111.lean.txt"]).sha256]);
 eq("Clock audit accepted pin",[ca.audit_bytes,ca.audit_sha256],[pin(C["context/Clock0111ImportedAudit.lean.txt"]).bytes,pin(C["context/Clock0111ImportedAudit.lean.txt"]).sha256]);
 eq("Clock actual three successful records",ca.records.map(r=>[r.stage,r.status,r.exit_code]),[["compile","PASS",0],["replay","PASS",0],["audit","PASS",0]]);
 for(const [i,t] of ca.full_types.entries())ck("Clock complete literal type retained "+i,C["context/Clock0111ImportedAudit.lean.txt"].includes(t));
 ck("Current actual dependency explicitly remains source-only",prov.source_only_prerequisites.includes("P196.Direct196Nongrowth."+coreStem+" for the actual consumer"));
 const sourceProofAnchors=[
 ["Matched predecessor is actual immediate p=v-1","let p := v-1\n  have hpv : p+1=v := by dsimp [p]; omega"],
 ["Delayed reflected index has explicit subtraction equality","have hIndex : F-v=F-1-p := by omega"],
 ["Delayed term rewrites only under actual interior","rw [extended,if_pos hMirror]\n    change output f (F-v)=output f (F-1-p)\n    rw [hIndex]"],
 ["Actual A=11 emission is used","rw [hfa v hvA,hEleven,hDelayed] at hEmit"],
 ["Current lower carry and seven row enter the physical column equation","rw [hLowP,hSeven] at hCurrent"],
 ["Previous forward/back indices are normalized before arithmetic","rw [hpv] at hPreviousLow hPreviousBack\n  rw [hBackV] at hPreviousBack"],
 ["Previous digit bound is actual","have hDigit := output_bounded f p"],
 ["Previous and current carry bounds are actual","have hLowBound := carry_bounded f F hf.2.2.1 v (Nat.le_of_lt hv)"],
 ["Previous lower carry domain is supplied","have hPreviousLowBound := carry_bounded f F hf.2.2.1 p (Nat.le_of_lt hp)"],
 ["Previous reflected carry bound is supplied","have hPreviousBackBound := backCarry_bounded f F p hf.2.2.1"],
 ["Returned predecessor alias is normalized","change f (v-1)=4+9*carry f v ∧ backCarry f F (v-1)=carry f v at hPrevious"],
 ["Prefix excludes only indices below five","∀ j, j<5 → f j≠9 ∧ f j≠10"],
 ["Five exact prefix positions are split","have hCases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega"],
 ["Lower bound uses successor nine","exact (hAvoid (v+1) (by omega)).1 hNine"],
 ["v=4 excluded using retained f4","rw [hv] at hSeven\n    omega"],
 ["Reflection uses admitted symmetry with actual interior","have hReflection := hf.2.2.2.1 (v+2) hInterior"],
 ["Reflected ten orientation is correct","hReflection.symm.trans hTen"],
 ["Reflected lower bound uses the same prefix","exact (hAvoid (F-1-(v+2)) (by omega)).2 hTenReflected"],
 ["Conditional lower six uses actual preceding equality","change f 4=4+9*carry f 5 at hPrevious"],
 ["Interior room comes from actual zero emission","(next_zero_overflow f F (v+2) hf.1 hfg (by omega) hZeroNext).2.1"],
 ["Conditional first endpoint gets derived positivity","hRoom hEleven hSeventeen hZero (by omega)"]
 ];
 for(const [name,fragment] of sourceProofAnchors)ck(name,core.includes(fragment));
 const actualAnchors=[
 ["Original six prefix remains a premise",act.header.includes("[1,7,15,11,6,14]")],
 ["No growing or retained F-prefix premise is added",!act.binderText.includes("hPrefix")&&!act.binderText.includes("nextColumns")&&!act.binderText.includes("carry")],
 ["SAME F/A witnesses are supplied canonically",act.binderText.includes("Canonical (orbit 196 (t-3)) f F")&&act.binderText.includes("Canonical (orbit 196 (t-2)) a A")],
 ["Current five-prefix derived by take",actual.includes("have hCurrent := congrArg (List.take 5) hp")],
 ["Only auxiliary earlier row is chosen",actual.includes("canonical_exists (orbit 196 (t-4))")],
 ["Only auxiliary nearer row is chosen",actual.includes("canonical_exists (orbit 196 (t-1))")],
 ["Clock exact r=6 complete call",norm(actual).includes(norm("t b f a e d X F A E L 6 hb hf ha he hd hL (by decide) (by decide) hCurrent"))],
 ["Clock projection positions match complete conjunction",actual.includes("⟨_hHistory,hAPrefix,hF,_hOuter,hfg,hAF,_hLF,hPairs,_⟩")],
 ["SAME retained table pair projected",actual.includes("rw [hAPrefix] at hPairs")&&actual.includes("change ([9,16,11,9,13],wordPrefix (columnSum f F) 5) ∈")],
 ["Actual admissibility obtained canonically",actual.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f F hf")],
 ["Early time bound uses numeric width",actual.includes("DecimalWidthGrowth.numeric196_width_bounds (t-3)")],
 ["Numeric witness width identified with supplied F",norm(actual).includes(norm("(orbit 196 (t-3)) g f N F hg hf"))],
 ["Truncated subtraction shift is proved explicitly",actual.includes("have ht4 : 4≤t := by omega")&&actual.includes("have hShift : t-3+1=t-2 := by omega")],
 ["Actual step transport uses exact shift",actual.includes("change orbit 196 (t-3+1)=orbit 196 (t-2)\n    rw [hShift]")],
 ["Actual A canonical row is transported to next step",actual.includes("rw [hStep]\n    exact ha")],
 ["Representation uses actual column sum",norm(actual).includes(norm("representation_next (orbit 196 (t-3)) f (columnSum f F) F hf (fun _ _ => rfl)"))],
 ["Next canonical agreement has correct width",norm(actual).includes(norm("(step (orbit 196 (t-3))) gNext a (nextWidth (columnSum f F) F) A hgNext haStep"))],
 ["Only j<A domains are used",actual.includes("have hfa : ∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j := by")],
 ["Column equality orientation is explicitly correct",actual.includes("(hRep j hjNext).symm.trans (hColumnsNext j hjNext)")],
 ["Final exact thirteen arguments are complete",norm(actual).includes(norm("(columnSum a A) F A v hfAdm hAF hfg hfa hRoom hSeventeen hZero hPrefix"))]
 ];
 for(const [name,ok] of actualAnchors)ck(name,ok);
 const td=C["context/ElevenGrandparentGrowth.lean.txt"].match(/def retainedPairs : List \(Word × Word\) := ([^\n]+)/);
 ck("Accepted retained table literal exists",!!td);
 const pairs=JSON.parse(td[1].replace(/\(/g,"[").replace(/\)/g,"]"));
 eq("Closed supplied table row count",pairs.length,48);
 eq("Closed supplied table rows distinct",new Set(pairs.map(x=>JSON.stringify(x))).size,48);
 const isSix=r=>JSON.stringify(r[0])===JSON.stringify([9,16,11,9,13]);
 const allowed=[[18],[7,16],[4,13],[5,14],[8,17]];
 for(let i=0;i<pairs.length;i++){const pair=pairs[i];ck("Existing retained table implication row "+i,!isSix(pair)||(pair[1].length===5&&pair[1].every((v,j)=>allowed[j].includes(v))),{row:pair,selected:isSix(pair)});}
 const selected=pairs.filter(isSix);
 eq("Exactly sixteen existing r6 rows projected",selected.length,16);
 ck("wordPrefix is reducible exact segment",C["context/ActualPrefix.lean.txt"].includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 ck("Segment recursion preserves index order",C["context/ActualPrefix.lean.txt"].includes("| n + 1 => q start :: segment q (start + 1) n"));
 ck("Public actual table proof uses the supplied table only",actual.includes("ElevenGrandparentGrowth.retainedPairs.all")&&actual.includes("of_decide_eq_true ((List.all_eq_true.mp hChecked)")&&actual.includes("have hShape := hRow rfl"));
 for(let j=0;j<allowed.length;j++)ck("Retained coordinate avoids nine and ten "+j,allowed[j].every(x=>x!==9&&x!==10),{allowed:allowed[j]});
 ck("Retained f4 excludes seven",allowed[4].every(x=>x!==7));
 ck("Retained f4 excludes values congruent four mod nine",allowed[4].every(x=>x%9!==4));
 const linear={
 variables:["d","e","x","y","c","b","l","constant"],
 current:[1,0,0,0,-1,0,0,-7],emission:[1,1,0,0,0,0,0,-11],
 previous_back:[0,1,-1,0,0,10,0,0],previous_low:[0,0,-1,1,10,0,-1,0]
 };
 const combine=(coeff)=>linear.variables.map((_,j)=>coeff[0]*linear.current[j]+coeff[1]*linear.emission[j]+coeff[2]*linear.previous_back[j]+coeff[3]*linear.previous_low[j]);
 eq("Universal preceding-value affine identity",combine([-1,1,-1,0]),[0,0,1,0,1,-10,0,-4]);
 eq("Universal preceding-digit affine identity",combine([-1,1,-1,1]),[0,0,0,1,11,-10,-1,-4]);
 eq("Mismatch c0 b1 forces digit at least fourteen",4+10*1-11*0,14);
 ck("Mismatch c0 b1 contradicts actual digit upper bound",14>9);
 eq("Mismatch c1 b0 leaves digit at most negative six",4+10*0-11*1+1,-6);
 ck("Mismatch c1 b0 contradicts Nat nonnegativity",-6<0);
 eq("Matched predecessor coefficient",10-1,9);
 eq("Early-width integer margin",2*6-7,5);
 ck("Early-width bound excludes t below four",2*6>0+7);
 const invariants={
  predecessor_equations:linear,
  universal_value_relation:"x = 4 - c + 10*b",
  universal_output_relation:"y = 4 + 10*b - 11*c + l",
  physical_bounds:"0 <= c,b,l <= 1; 0 <= y <= 9",
  mismatch_c0_b1:"y = 14+l >= 14 > 9",
  mismatch_c1_b0:"y = l-7 <= -6 < 0",
  conclusion:"b=c; x=4+9*c",
  prefix_lower:"v<4 forces f(v+1)=9 at an avoided index; v=4 contradicts f4 in {8,17}; hence v>=5.",
  reflection_upper:"r=F-1-(v+2), v+2<F, f(r)=10. Prefix avoidance implies r>=5, hence F>=v+8 and v+7<F.",
  conditional_lower:"v=5 would give f4=4+9*c, inconsistent with f4 in {8,17}; hence v>=6.",
  early_time:"6<=F=N and 2*N<=t-3+7 imply t-3>=5, so in particular 4<=t and t-3+1=t-2.",
  canonical_transport:"hRep: columnSum gNext nextWidth j = nextColumns f F j; hColumnsNext: same columnSum = columnSum a A j. Symmetry of hRep followed by hColumnsNext gives the required direction."
 };
 const findingTexts=[
 "Both complete public core types are retained; the actual consumer has exactly sixteen original premises and is separately identified from the larger actual13 theorem.",
 "The original packet is rejected only for the three unregistered bare by_contra invocations. This was a static API finding, not a native failure.",
 "The R1 source has exactly three forward/inverse substitutions. It applies the exact available Classical.byContradiction theorem and preserves all public headers, both audits, and the actual source.",
 "The accepted Growing17 R2 supplier provides all nine current/next columns and carry facts at the same v. The failed association-only R1 remains historical.",
 "The first core endpoint derives the preceding matched carry from actual forward/back equations and digit bounds; it adds no free carry assumptions or new scalar assignment search.",
 "The delayed reflected index F-v=F-1-(v-1) uses the explicit positivity premise. All extended/output rewrites are guarded by actual interior inequalities.",
 "The linear mismatch proof eliminates only c0/b1 and c1/b0 using actual bounds. The surviving correlation is backCarry(v-1)=carry(v), with preceding value4+9*carry(v).",
 "The prefix avoidance lemma covers exactly positions0..4 and excludes both9 and10.",
 "The lower bound5<=v combines f(v+1)=9 with the retained prefix and then excludes v=4 using f4 in{8,17}.",
 "The original room v+2<A and actual zero emission derive v+2<F internally, using the exact next_zero_overflow conjunction position.",
 "Admissible reflection transports the actual ten value to F-1-(v+2); avoidance of the same first five positions gives v+7<F.",
 "The conditional A_v11 result strengthens to6<=v because v=5 would make f4 congruent4 modulo9, inconsistent with either retained f4 value.",
 "The actual consumer keeps the supplied canonical F/A witnesses and derives their growth, width relation, and retained prefix from the accepted r6 clock API.",
 "Only auxiliary canonical rows at t-4 and t-1 are chosen; the supplied F/A witnesses are never replaced or reselected.",
 "The table projection checks the closed accepted48-row table. Exactly16 existing rows match the r6 first component; no new predecessor census is introduced.",
 "The actual six-column premise is preserved; List.take5 supplies the clock's current five-column premise exactly.",
 "The numeric-width upper bound and canonical width agreement exclude the truncated-subtraction early-time cases before the t-3+1=t-2 rewrite.",
 "The next-row relation is obtained from representation_next and canonical_columns_agree with the exact equality orientation and j<A domain.",
 "The actual result is the complete core conclusion instantiated at columnSum f F and columnSum a A, with every original Growing17 fact retained.",
 "Each endpoint has one complete literal imported example and the exact fully qualified axiom query. Public arities are14,13,16.",
 "Growing17 Root admission and the exact accepted Clock0111 record are bound as existing evidence. No new original or accepted binary body was acquired.",
 "Current core and actual artifacts remain source-reviewed/native-pending. The actual consumer depends on the new core; this review grants no native acceptance.",
 "The report is reproducible DATA/source inspection. It executes neither the author builder nor Lean, native verification, provider originals, or ref actions."
 ];
 findingTexts.forEach((text,i)=>findings.push({id:i+1,text}));
 return {
  schema:"p196-growing17-prefix-room-independent-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS",
  reviewer:"support_witness_lean",source_packet:K.current,original_packet:K.original,static_original_blocker:K.blocker,
  passed:checks.length,failed:0,findings_count:findings.length,checks,findings,
  modules:moduleReports,full_endpoint_count:3,argument_counts:[14,13,16],
  corrected_source:pin(core),actual_source_unchanged:pin(actual),
  exact_repair:{record:repair,whole_forward:true,whole_inverse:true,public_types_unchanged:true,audits_unchanged:true,actual_source_unchanged:true},
  dependencies:{growing17_admission:K.admission,growing17_source:pin(C["context/Growing17R2.lean.txt"]),clock_record:ca,clock_source:pin(C["context/Clock0111.lean.txt"]),api_table:apiTable,all_context_pins:Object.fromEntries(Object.entries(C).map(([p,s])=>[p,pin(s)]))},
  existing_table_projection:{table_source:pin(C["context/ElevenGrandparentGrowth.lean.txt"]),rows:48,selected_rows:selected,selected_count:16,assignment_search:false},
  symbolic_checks:invariants,
  source_authority_scope:{whole_source_review:true,original_public_math_review_retained:true,current_core_syntax_delta_reviewed:true,actual_source_byte_identical:true,new_native_acceptance:false},
  execution:{data_only:true,author_builder_executed:false,source_edited:false,audit_edited:false,native:0,provider_original_acquisitions:0,accepted_object_body_reads:0,ref_mutations:0},
  reviewer_history:I.reviewer_history
 };
};
