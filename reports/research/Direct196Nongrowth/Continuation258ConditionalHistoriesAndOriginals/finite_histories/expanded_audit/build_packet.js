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
return function buildExpandedAudit(X,inputRaw){
 const checks=[];
 const ck=(name,ok,evidence)=>{checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const pin=H.textPin,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=JSON.parse(X.original_packet_raw),R=JSON.parse(X.independent_source_review_raw),T=X.expanded_semantic_type_raw;
 ck("Original source packet exact",pin(X.original_packet_raw).git_blob==="1acb475ae8e3f3c9a6a95f8dff976f2942f342c3");
 ck("Original complete source review exact",pin(X.independent_source_review_raw).git_blob==="c330c64ca78bd5f2d87f3181a34bccec15af0533");
 ck("Original source review verdict",R.passed===564&&R.failed===0&&R.findings_count===22&&!R.source_correction_required);
 ck("Exact semantic expansion supplied by source review",pin(T).git_blob==="4b74e2e2353ac0c482975bbdfbbb3a4c6f4ef062"&&pin(T).bytes===5003&&T===R.full_endpoint.full_definition_expanded_semantic_type);
 const S=P.source_body,A0=P.audit_body,M=P.module,N=R.full_endpoint.name,F=P.endpoint;
 ck("Packet endpoint is correctly fully qualified",F===M+"."+N);
 ck("Exact unchanged source",eq(pin(S),P.source)&&pin(S).git_blob==="8c785e23ada62c018a640db91a3854457d26605c");
 ck("Exact preserved original audit",eq(pin(A0),P.audit)&&pin(A0).git_blob==="d04b4174a9e221c70868ce1ad3ea1f79688106b5");
 ck("Original audit matches independent source review",A0===R.full_endpoint.complete_literal_audit);
 ck("Exact module",M==="P196.Direct196Nongrowth.TwoNongrowingConditionalElevenFiniteHistories");
 ck("Exact single public endpoint",N==="conditional_eleven_complete_numerical_histories"&&(S.match(/^theorem /gm)||[]).length===1);
 ck("Source imports Foundation only",eq((S.match(/^import .+$/gm)||[]),["import P196.Foundations.LychrelDigitSums"]));
 ck("Exact Foundation source authority",P.foundation.source==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("Exact declared Foundation object authority",P.foundation.object==="63f80c5d3211e3835241337b7622593246519fb3");
 ck("One Fin18 argument",P.argument_count===1&&R.argument_count===1&&eq(R.full_endpoint.argument_names,["k"])&&T.startsWith("(k : Fin 18) :\n"));
 ck("Original public header retained exactly",S.includes(R.full_endpoint.complete_public_header+" := by"));
 ck("All new certificate predicates expanded",!/\b(?:WordCertificate|StepCertificate|HistoryCertificate|Represents)\b/.test(T));
 ck("Six canonical realizability witnesses explicit",(T.match(/∃ d : Nat → Nat/g)||[]).length===6);
 ck("Five nextWidth transition constraints explicit",(T.match(/\bnextWidth\b/g)||[]).length===5);
 ck("Five nextColumns transition constraints explicit",(T.match(/\bnextColumns\b/g)||[]).length===5);
 ck("One common positive numerical start explicit",(T.match(/∃ n : Nat/g)||[]).length===1&&T.includes("∃ n : Nat, 0<n"));
 for(let j=1;j<=5;j++)ck("Common numerical orbit step "+j,T.includes("(orbit n "+j+")"));
 const e=A0.indexOf("example "),q=A0.indexOf("#print axioms ");
 ck("Unique original example and axiom query",e>=0&&q>e&&(A0.match(/^example /gm)||[]).length===1&&(A0.match(/^#print axioms /gm)||[]).length===1);
 const head=A0.slice(0,e),query=A0.slice(q),before=A0.slice(e,q);
 ck("Qualified original axiom query unchanged",query==="#print axioms "+F+"\n");
 const after="example "+T+" :=\n  "+F+" k\n";
 const audit=head+after+query;
 ck("Expanded audit has one complete example",(audit.match(/^example /gm)||[]).length===1);
 ck("Expanded audit has exact semantic type",audit.includes("example "+T+" :=\n"));
 ck("Expanded audit uses original endpoint directly",after.endsWith("  "+F+" k\n"));
 ck("Only original example body replaced",audit.replace(after,before)===A0);
 ck("All original audit imports opens options retained",audit.slice(0,head.length)===head&&head.includes("set_option maxHeartbeats 4000000\n"));
 ck("Native and scope remain explicit",X.native===0&&X.source_edit===false&&eq(X.scope,{new_modules:1,full_endpoints:1,new_native_stages:3,old_modules:1,old_native:0,closure:2}));
 const auditPin=pin(audit),sourcePin=pin(S),reviewPin=pin(X.independent_source_review_raw),originalPin=pin(X.original_packet_raw);
 const metadata={
  schema:"p196-conditional18-definition-expanded-complete-endpoints-v1",
  status:"SOURCE_UNCHANGED_EXPANDED_AUDIT_PENDING_ROOT_REVIEW_NATIVE_PENDING",
  module:M,source:sourcePin,audit:auditPin,
  source_path:"SOURCE.lean.txt",audit_path:"ImportedAudit.lean.txt",
  literal_imports:["P196.Foundations.LychrelDigitSums"],
  full_endpoint_count:1,
  endpoints:[{name:N,fully_qualified_name:F,argument_count:1,argument_names:["k"],argument_domain:"Fin 18",complete_public_header:R.full_endpoint.complete_public_header,complete_literal_audit:audit,definition_expanded_type:T,definition_expanded:true,semantic_type_pin:pin(T)}],
  original_audit:P.audit,original_source_packet:originalPin,
  independent_source_review:{...reviewPin,checks:564,findings:22,scope:"Unchanged source and original audit; current expanded audit is pending distinct Root review."},
  source_bytes_unchanged:true,public_header_unchanged:true,
  native:0
 };
 const metaRaw=JSON.stringify(metadata,null,2)+"\n";
 const delta={
  schema:"p196-conditional18-exact-audit-expansion-delta-v1",
  source_before:sourcePin,source_after:sourcePin,source_edit:false,
  audit_before:P.audit,audit_after:auditPin,
  semantic_type:pin(T),source_review:reviewPin,
  recipes:[{path:"ImportedAudit.lean.txt",operation:"replace_once",before,after,inverse:"replace after by before exactly"}],
  audit_header_unchanged:true,fully_qualified_query_unchanged:true,
  endpoint:N,argument_count:1,
  qualification:"Definition expansion only; no extra hypothesis, theorem proof edit, finite data edit, or native claim."
 };
 const files={
  "SOURCE.lean.txt":S,
  "ImportedAudit.lean.txt":audit,
  "ENDPOINTS.json":metaRaw,
  "EXPANDED_SEMANTIC_TYPE.txt":T,
  "history/ORIGINAL_ImportedAudit.lean.txt":A0,
  "history/ORIGINAL_SOURCE_PACKET.json":X.original_packet_raw,
  "context/INDEPENDENT_SOURCE_REVIEW.json":X.independent_source_review_raw,
  "AUDIT_DELTA.json":JSON.stringify(delta,null,2)+"\n"
 };
 ck("Metadata source pin is current unchanged source",eq(metadata.source,sourcePin));
 ck("Metadata audit pin is new expanded audit",eq(metadata.audit,auditPin));
 ck("Metadata full endpoint retains exact public type",metadata.endpoints[0].complete_public_header===R.full_endpoint.complete_public_header);
 ck("Metadata full endpoint carries literal new audit",metadata.endpoints[0].complete_literal_audit===files["ImportedAudit.lean.txt"]);
 ck("No extra public argument introduced",metadata.endpoints[0].argument_count===1&&metadata.endpoints[0].argument_names[0]==="k");
 ck("Original raw audit physically retained",files["history/ORIGINAL_ImportedAudit.lean.txt"]===A0);
 ck("Original raw source packet physically retained",files["history/ORIGINAL_SOURCE_PACKET.json"]===X.original_packet_raw);
 const report={
  schema:"p196-conditional18-audit-native-input-author-checks-v1",
  status:"PASS_DATA_CONSTRUCTION_NATIVE_PENDING",
  author:"/root/support_witness_lean",
  passed:checks.length,failed:0,checks,
  source:sourcePin,audit:auditPin,metadata:pin(metaRaw),
  original_packet:originalPin,source_review:reviewPin,semantic_type:pin(T),
  scope:X.scope,source_edit:false,source_reproof:false,
  current_audit_independent_review:"PENDING_ROOT",
  native:0,host:0,provider_original:0,ref:0,
  files:Object.entries(files).map(([path,raw])=>({path,...pin(raw)}))
 };
 files["AUTHOR_CHECKS.json"]=JSON.stringify(report,null,2)+"\n";
 const packet={
  schema:"p196-portable-conditional18-expanded-audit-native-input-v1",
  status:"SOURCE_UNCHANGED_EXPANDED_AUDIT_PENDING_ROOT_REVIEW_NATIVE_PENDING",
  module:M,source_path:"SOURCE.lean.txt",audit_path:"ImportedAudit.lean.txt",
  source:sourcePin,audit:auditPin,endpoints:pin(metaRaw),
  full_endpoint_count:1,endpoint_argument_counts:[1],argument_domain:"Fin 18",
  literal_imports:["P196.Foundations.LychrelDigitSums"],
  foundation:P.foundation,scope:X.scope,
  original_source_packet:originalPin,original_audit:P.audit,
  independent_source_review:reviewPin,semantic_expansion:pin(T),
  source_origin:{packet:originalPin.git_blob,field:"source_body",source_blob:sourcePin.git_blob},
  audit_origin:{type_blob:pin(T).git_blob,construction:"Exact prior header + example + exact expanded type + direct qualified theorem application + exact prior axiom query"},
  source_bytes_unchanged:true,native:0,host:0,ref:0,
  files:Object.entries(files).map(([path,content])=>({path,...pin(content),content}))
 };
 const packetRaw=JSON.stringify(packet,null,2)+"\n";
 files["SOURCE_PACKET.json"]=packetRaw;
 return {files,packet,packetRaw,metadata,report};
};