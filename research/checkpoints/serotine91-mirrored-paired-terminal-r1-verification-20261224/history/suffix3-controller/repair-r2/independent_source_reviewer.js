
"use strict";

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

function reviewMirroredNextR1(I){
 const checks=[],cache=new Map();
 const P=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),v={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,v);return v;};
 const same=(a,b)=>canon(a)===canon(b),rec=(id,pass,detail={})=>(checks.push({id,pass:!!pass,...detail}),!!pass);
 const bind=(id,raw,expected)=>{const actual=P(raw);rec(id,actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&(!expected.git_blob||actual.git_blob===expected.git_blob),{expected:{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob},actual});};
 const packet=JSON.parse(I.packetRaw),F=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,v.content]));
 const old=F["original/ElevenFiveFourMirroredNext.lean"],cur=F["source/ElevenFiveFourMirroredNext.lean"],audit=F["ImportedAudit.lean.txt"];
 const originalPacket=JSON.parse(F["original/SOURCE_PACKET.json"]),OM=JSON.parse(F["original/ENDPOINTS.json"]),M=JSON.parse(F["CURRENT_ENDPOINTS.json"]),prior=JSON.parse(I.originalFullReviewRaw);
 const expectedOriginal={bytes:30674,sha256:"4e67fbfb3c73c24fba0536d14c8138f57b5e128aa2b4e471257de1ce9f97c79d",git_blob:"3dcc6c17e404ac621d828bcd7fef7d49d4383274"};
 const expectedCurrent={bytes:30715,sha256:"3ded7eee4fd5c81283ab9a10d9dfec8a47219ef06d415a725aca66ce96818f18",git_blob:"c3b01771ef0a47189a484f114bd6bc43ff78f507"};
 const expectedAudit={bytes:4331,sha256:"914b1cf163a4bfb1001587e42043c21f3ecb33ef426680c228fbaa017adf46ed",git_blob:"2004c08913d2c6f01fb08d1d7f41d26b214a5a69"};
 const originalPacketPin={bytes:160744,sha256:"cf2467630b3ece6c4aa7abad72fe9baa4725872ff1c5844932559beeb76f78cc",git_blob:"5ab057f8410b9c4df9de863b02e02f2b57dff9f2"};
 bind("repair.packet",I.packetRaw,{bytes:263175,sha256:"0ad70bcc1dfa12f16f63d555e823dfe6bff1f49aae770e4dee92669513da1950",git_blob:"7e19c232bcd654510a53d775c5b2132718a62596"});
 rec("packet.file_count11",Object.keys(F).length===11);
 for(const [name,entry] of Object.entries(packet.files))bind("file:"+name,F[name],entry);
 bind("old.source",old,expectedOriginal);bind("new.source",cur,expectedCurrent);bind("full2.audit",audit,expectedAudit);
 bind("original.complete.packet",F["original/SOURCE_PACKET.json"],originalPacketPin);
 rec("original.packet.source",originalPacket.files["ElevenFiveFourMirroredNext.lean.txt"].content===old);
 rec("original.packet.audit",originalPacket.files["ImportedAudit.lean.txt"].content===audit);
 const PM=JSON.parse(originalPacket.files["ENDPOINTS.json"].content);
 rec("original.packet.metadata.contract",["module","imports","endpoints","audit_layout","audit_header","type_examples"].every(k=>same(PM[k],OM[k])));
 rec("original.canonical.metadata.held.controller",F["original/ENDPOINTS.json"]===I.originalControllerMetadataRaw);
 rec("original.canonical.metadata.exact.normalization",same(OM,{module:PM.module,imports:PM.imports,endpoints:PM.endpoints,audit_header:PM.audit_header,type_examples:PM.type_examples,audit_layout:PM.audit_layout,audit_query_order:"examples_then_queries",source:expectedOriginal,audit:expectedAudit,source_packet:originalPacketPin}));
 bind("original.full2.independent.review",I.originalFullReviewRaw,{bytes:52581,sha256:"d294e92359ec4180e8c36ff900418de6572e7ccaa78fbed01657e0c251b2a913",git_blob:"69a5d6a0b2071c67df070479c8c7472ba8396126"});
 rec("original.review.binding",same(prior.source,expectedOriginal)&&same(prior.audit,expectedAudit)&&prior.check_count===214&&prior.finding_count===28&&prior.status==="PASS_STATIC_FULL2_NATIVE_PENDING");
 const insertion="      change a k=3+9*gamma at hAPrevious\n";
 const before="    have hOldThree : a k=3 := by\n      simpa only [hGammaZero,Nat.mul_zero,Nat.add_zero] using hAPrevious\n";
 const after="    have hOldThree : a k=3 := by\n"+insertion+"      simpa only [hGammaZero,Nat.mul_zero,Nat.add_zero] using hAPrevious\n";
 rec("delta.unique.original.site",old.split(before).length===2);
 rec("delta.unique.current.site",cur.split(after).length===2);
 rec("delta.forward.exact",old.replace(before,after)===cur);
 rec("delta.inverse.exact",cur.replace(after,before)===old);
 rec("delta.exact41bytes",P(cur).bytes-P(old).bytes===41&&P(insertion).bytes===41);
 const editAt=old.indexOf(before)+"    have hOldThree : a k=3 := by\n".length;
 rec("delta.prefix.exact",cur.slice(0,editAt)===old.slice(0,editAt));
 rec("delta.suffix.exact",cur.slice(editAt+insertion.length)===old.slice(editAt));
 rec("definitional.gamma",old.includes("  let gamma := carry a (A-k)\n  let back := carry a (A-p)"));
 rec("definitional.public.hypothesis.unchanged",old.includes("(hAPrevious : a k=3+9*carry a (A-k))")&&cur.includes("(hAPrevious : a k=3+9*carry a (A-k))"));
 rec("definitional.zero.fact.retained",cur.includes("obtain ⟨hGammaZero,haNine,hBackOne,hInnerOne,hLowZero⟩ := hAProfile.2.2 h13.2.1"));
 rec("definitional.existing.other.block",old.includes("have hOldAliases : a k=3 ∨ a k=12 := by\n    change a k=3+9*gamma at hAPrevious\n    omega"));
 rec("definitional.new.command.local",cur.includes(after)&&cur.indexOf(insertion,cur.indexOf("have hOldThree"))<cur.indexOf("    exact Or.inr (Or.inr (Or.inl ⟨h13.1"));
 rec("definitional.same.simplifier",cur.split("simpa only [hGammaZero,Nat.mul_zero,Nat.add_zero] using hAPrevious").length===2);
 const decls=t=>{const a=[...t.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)];return a.map((m,i)=>{const end=i+1<a.length?a[i+1].index:t.length,body=t.slice(m.index,end),at=body.startsWith("def ")?body.indexOf(" :="):body.indexOf(" := by\n");if(at<0)throw Error("Missing definition body "+m[1]);return{name:m[1],header:body.slice(0,at),span:body,start:m.index,private:body.startsWith("private "),kind:body.includes("def "+m[1])?"def":"theorem"};});};
 const ds=decls(old),cs=decls(cur);
 rec("declaration.inventory.unchanged",same(ds.map(d=>d.name),cs.map(d=>d.name))&&ds.length===20);
 const headers=[];
 for(let i=0;i<ds.length;i++){
   rec("unchanged.header:"+ds[i].name,ds[i].header===cs[i].header);
   if(ds[i].name!=="physical_mirrored_incoming_next_profile")rec("unchanged.complete.declaration:"+ds[i].name,ds[i].span===cs[i].span);
   headers.push({name:ds[i].name,private:ds[i].private,kind:ds[i].kind,header_pin:P(cs[i].header)});
 }
 rec("unchanged.imports",same(old.match(/^import .+$/gm),cur.match(/^import .+$/gm)));
 rec("unchanged.options",same(old.match(/^set_option .+$/gm),cur.match(/^set_option .+$/gm)));
 rec("unchanged.full2.endpoints",same(packet.endpoints,M.endpoints)&&same(OM.endpoints,M.endpoints)&&M.endpoints.length===2);
 rec("unchanged.public.examples",same(OM.type_examples,M.type_examples)&&M.type_examples.length===2);
 rec("unchanged.audit.metadata",OM.audit_header===M.audit_header&&same(OM.audit,M.audit)&&OM.audit_layout===M.audit_layout&&OM.audit_query_order===M.audit_query_order);
 rec("current.source.guard",same(M.source,expectedCurrent)&&same(packet.source,expectedCurrent));
 rec("current.full2.audit.guard",same(M.audit,expectedAudit)&&same(packet.audit,expectedAudit));
 rec("historical.original.packet.guard",same(M.original_source_packet,originalPacketPin));
 const expectedMeta={...OM,source:expectedCurrent};delete expectedMeta.source_packet;expectedMeta.original_source_packet=originalPacketPin;
 rec("metadata.only.authority.changes",same(M,expectedMeta));
 function binderNames(example){
   let i=example.indexOf("\n")+1,names=[];
   while(i<example.length){
     while(/\s/.test(example[i]||"")&&i<example.length)i++;
     if(example[i]!== "(")break;
     const st=i;let depth=0;do{if(example[i]==="(")depth++;if(example[i]===")")depth--;i++;}while(depth&&i<example.length);
     const group=example.slice(st+1,i-1),colon=group.indexOf(":");if(colon<0)throw Error("Binder without type");
     names.push(...group.slice(0,colon).trim().split(/\s+/));
   }return names;
 }
 const publicNames=M.type_examples.map(binderNames);
 rec("public.parameter.counts32.29",same(publicNames.map(x=>x.length),[32,29]));
 for(let i=0;i<M.endpoints.length;i++){
   const endpoint=M.endpoints[i],example=M.type_examples[i];
   rec("audit.complete.example:"+i,audit.includes(example.trimEnd()));
   rec("audit.exact.application:"+i,example.includes("  exact "+endpoint+" "+publicNames[i].join(" ")+"\n"));
   rec("audit.axiom.query:"+i,audit.includes("#print axioms "+endpoint));
 }
 const rendered=M.audit_header+M.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+M.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
 rec("audit.full2.canonical.renderer",rendered===audit);
 const compile=JSON.parse(F["original/compile.json"]),log=F["original/compile.log"];
 rec("failure.original.identity",packet.original_failure.candidate==="7ab91609be2c03f57efae01e4b55fd149cc8b40d"&&packet.original_failure.run_id===51960576229&&packet.original_failure.job_id===160652663920&&packet.original_failure.attempt===1);
 rec("failure.original.source.audit",compile.source_sha256===expectedOriginal.sha256&&compile.audit_source_sha256===expectedAudit.sha256);
 rec("failure.original.log.pin",P(log).sha256===compile.log_sha256);
 rec("failure.original.compile.only",compile.stage==="compile"&&compile.exit_code===1&&compile.status==="FAIL"&&compile.seconds===12.798420127&&packet.original_failure.module_native_processes===1&&packet.original_failure.accepted_modules===0);
 rec("failure.actual.alias.diagnostic",log.includes(":648:6: error: type mismatch")&&log.includes("a k = 3 + 9 * carry a (A - k) : Prop")&&log.includes("a k = 3 : Prop"));
 rec("failure.no.repair.native.claim",packet.native_executions===0&&packet.status==="SOURCE_ONLY_AUTHOR_CHECKED_INDEPENDENT_AND_NATIVE_PENDING");
 rec("failure.original.warning.error.command",compile.command.includes("-DwarningAsError=true")&&compile.command.includes("-j1"));
 rec("failure.current.options.not.relaxed",cur.includes("set_option maxHeartbeats 4000000")&&cur.includes("set_option autoImplicit false"));
 const stripped=cur.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/"(?:[^"\\]|\\.)*"/g,'""');
 rec("source.no.admissions.native.shortcuts",!/\b(sorry|admit|axiom|native_decide|unsafe|extern)\b|#eval|set_option\s+linter\.\S+\s+false/.test(stripped));
 rec("review.no.execution",I.execution.native===0&&I.execution.provider_original===0&&I.execution.host_commands===0&&I.execution.ref_actions===0);
 const findings=[
 {id:"F01",finding:"The exact41-byte insertion is the only source edit. Complete forward and inverse reconstruction bind all bytes outside the local hOldThree proof."},
 {id:"F02",finding:"gamma is the same local definition carry a(A-k). The added change tactic is definitionally equal to the existing hAPrevious type and adds no proposition or assumption."},
 {id:"F03",finding:"hGammaZero already supplies gamma=0. The unchanged simpa-only list then reduces9*0 and3+0 to the required a k=3."},
 {id:"F04",finding:"The earlier identical normalization occurs inside hOldAliases' local proof scope. It does not normalize the later hOldThree context; the new local command directly addresses the recorded diagnostic."},
 {id:"F05",finding:"All20 declaration headers, all17 private theorem bodies, the row predicate and the complete second public proof remain byte-exact. The first public header and both32/29-argument APIs are unchanged."},
 {id:"F06",finding:"The complete4331-byte full2 imported audit and both literal type examples are unchanged. Independent canonical audit rendering matches exactly."},
 {id:"F07",finding:"CURRENT_ENDPOINTS binds the genuine repaired source30715/3ded7eee; its original160744-byte packet pointer is explicitly historical. All other authority/type fields remain unchanged."},
 {id:"F08",finding:"The embedded original compile log and receipt bind candidate7ab91609/run51960576229/job160652663920, exit1 after12.798420127s. This review does not reacquire the original provider log or infer repair-native success."},
 {id:"F09",finding:"The earlier full2 source review214+28 remains separately pinned to the original source. This narrow current-byte review supplements it; it does not relabel that earlier verdict."},
 {id:"F10",finding:"Imports, warnings policy, recursion/heartbeat limits, full public conclusions and all actual correlated rows are unchanged. No enumeration, axiom, new public premise or native shortcut is introduced."},
 {id:"F11",finding:"The R1 source remains native-pending. No host/Python/AST/Lean, accepted dependency native execution, provider-original request or ref mutation occurred in this independent review."}
 ];
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-support-mirrored-next-r1-alias-repair-review-v1",status:failed.length?"FAIL_NARROW_SOURCE_DELTA_REVIEW":"PASS_NARROW_PROOF_DELTA_FULL2_API_NATIVE_PENDING",reviewer:"support_witness_lean",source_author:"Root",module:packet.module,endpoints:packet.endpoints,
 packet:P(I.packetRaw),source:expectedCurrent,audit:expectedAudit,current_metadata:P(F["CURRENT_ENDPOINTS.json"]),
 original_source:expectedOriginal,original_packet:originalPacketPin,original_full_review:{...P(I.originalFullReviewRaw),checks:214,findings:28},original_metadata_kind:"CANONICAL_CONTROLLER_DESCRIPTOR; ORIGINAL_PACKET_METADATA_ALSO_RETAINED",original_controller_metadata:P(I.originalControllerMetadataRaw),
 full_endpoints:2,public_argument_counts:[32,29],public_argument_names:publicNames,
 delta:{kind:"ONE_DEFINITIONALLY_EQUAL_CHANGE_TACTIC",insertion,bytes:41,original_site:before,repaired_site:after,inverse_exact:true},
 declarations:headers,original_failure:{...packet.original_failure,compile:P(F["original/compile.json"]),compile_log:P(log),exit_code:compile.exit_code,seconds:compile.seconds},
 check_count:checks.length,checks,all_checks_pass:failed.length===0,failure_count:failed.length,finding_count:findings.length,findings,
 source_corrections_requested:[],file_pins:Object.fromEntries(Object.entries(F).map(([name,s])=>[name,P(s)])),execution:I.execution,review_harness_history:I.harnessHistory||[],
 limits:["Source/API/proof-delta review only; actual repaired native compile/replay/full2 audit remain pending.","Only cached original evidence supplied in the immutable repair packet was inspected.","Original full2 review214+28 is separately identified and remains original-byte history."]};
}
return reviewMirroredNextR1(inputs);
