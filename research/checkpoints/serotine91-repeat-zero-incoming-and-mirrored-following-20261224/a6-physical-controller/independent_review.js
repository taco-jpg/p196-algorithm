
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


/*
Independent A6 controller review. All operations are pure text/data checks.
Call reviewA6Controller(inputs); do not execute embedded author programs,
Python controllers, native compilers, proof checkers, provider collectors or refs.
*/
function reviewA6Controller(X) {
 const cache=new Map(),pin=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,p);return p;};
 const body=x=>typeof x==="string"?x:x.content;
 const J=x=>JSON.stringify(x,null,2)+"\n";
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const choose=(x,keys)=>Object.fromEntries(keys.map(k=>[k,x[k]]));
 const pp=x=>choose(x,["bytes","sha256","git_blob"]),sp=x=>choose(x,["bytes","sha256"]);
 const checks=[],check=(name,ok,evidence)=>{if(!ok)throw Error("Independent check failed: "+name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});};
 const safe=s=>typeof s==="string"&&!s.startsWith("/")&&!s.includes("\\")&&s.split("/").every(x=>x&&x!=="."&&x!=="..");
 const p=JSON.parse(X.proposal_raw),base=JSON.parse(X.baseline_raw);
 const F=Object.fromEntries(Object.entries(p.files).map(([k,v])=>[k,body(v)]));
 const BF=Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,body(v)]));
 const D=JSON.parse(F["CONTROLLER_DERIVATION.json"]),spec=JSON.parse(F["input.json"]),oldSpec=JSON.parse(BF["input.json"]);
 const sourcePacket=JSON.parse(X.source_packet_raw),SF=Object.fromEntries(Object.entries(sourcePacket.files).map(([k,v])=>[k,body(v)]));
 const sr=JSON.parse(X.source_review_raw),prior=JSON.parse(X.baseline_review_raw);
 const approval=JSON.parse(F["history/F288_ROOT_ACCEPTANCE.json"]);
 const transfer=JSON.parse(X.transfer_manifest_raw),scope={new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:3,old_native_processes:0,project_import_closure_count:4};
 const foundation="P196.Foundations.LychrelDigitSums",repeat="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",incoming="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 const target="P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming",short=target.split(".").pop(),prefix="targets/"+short+"/";
 const source=F["sources/"+short+".lean.txt"],audit=F["audits/"+short+".lean.txt"],metadata=JSON.parse(F[prefix+"ENDPOINTS.json"]);
 const proposalPin={bytes:4417742,sha256:"39a7dc12224bcb2cc6a4b455da6c160482558c6712ef4a5e6e372aaa9523eb3e",git_blob:"9d21002361f7cec96d9f076310cf336e46ec4bc4"};
 const baselinePin={bytes:3074330,sha256:"4c4aa8d7d863a64709463d953dc83308a7b01d7e5894960ad54750f6a92f8cb9",git_blob:"f288ff3ac3ea853b43bd3b0b9126bb5c9fd29e5e"};
 const sourcePacketPin={bytes:169829,sha256:"58dce60682bc5a804d11e52f6a401e264fbb9d48e281a0cefb325bf52dcdb95c",git_blob:"93b9111c2226b5a393c1866e725d1266208388b9"};
 const sourceReviewPin={bytes:35206,sha256:"2f4d05bcbe5a236e0d8d9b8a0f3d3f5c7ad0f934f43dee6e966af2b445c6d9a8",git_blob:"1144ef3c60d0d62b55edd1eedf75d4e550d28049"};
 const priorReviewPin={bytes:475733,sha256:"f9ec876aba4474ca6958a6eb37fa18c6962a1ebf45a7fedc97051d5a942544e7",git_blob:"e57abb4f31d263573d6739df96cd91db58f8d410"};
 const acceptancePin={bytes:41035,sha256:"d1fdb91c68ecfa632b84efabe1607dbe2f709c8647cd183ae5c66b8569932f4c",git_blob:"03b3cfbcac3d9c4809a475b0195cf8f882ece29d"};
 for(const [label,raw,expected]of [
 ["proposal",X.proposal_raw,proposalPin],["accepted baseline",X.baseline_raw,baselinePin],
 ["source packet",X.source_packet_raw,sourcePacketPin],["independent source review",X.source_review_raw,sourceReviewPin],
 ["prior independent controller review",X.baseline_review_raw,priorReviewPin],
 ["actual baseline Root acceptance",F["history/F288_ROOT_ACCEPTANCE.json"],acceptancePin]
 ])check("Exact authority: "+label,eq(pin(raw),expected),expected);
 check("Exact bounded transfer manifest",eq(pin(X.transfer_manifest_raw),{bytes:3159,sha256:"ebfda5334d16b96bd0f51e96e8105b5fb30a8773c768ee30917c146658b37286",git_blob:"823a72f7a028966064ba43b3486b0f1a8fcac960"}));
 check("Transfer cardinality and order",transfer.parts.length===3&&X.transfer_parts.length===3&&transfer.parts.every((v,i)=>v.index===i));
 for(let i=0;i<3;i++)check("Transfer part "+i,eq(pin(X.transfer_parts[i]),pp(transfer.parts[i])),pp(transfer.parts[i]));
 check("Lossless raw transfer reconstructs exact proposal",X.transfer_parts.join("")===X.proposal_raw&&eq(transfer.proposal,proposalPin));
 check("Original accepted independent review authority",prior.status==="PASS_INDEPENDENT_INACTIVE_CONTROLLER_ONLY_NO_NATIVE"&&prior.reviewer==="/root/support_witness_lean"&&prior.checks_passed===1276&&prior.findings_count===23&&prior.correction_requested===false);
 check("Prior report retained verbatim",F["history/F288_INDEPENDENT_CONTROLLER_REVIEW.json"]===X.baseline_review_raw);
 check("Actual accepted baseline decision",approval.status==="ACCEPTED_ORIGINAL_TWO_MODULES_FULL4"&&approval.check_count===166&&approval.checks.length===166&&approval.checks.every(c=>c.pass===true)&&approval.decoder_checks===838&&approval.accepted_increment===2&&approval.accepted_total===170);
 check("Original accepted run and scope",approval.candidate==="1d3180ddb219baecf198a217701f0efdeb2b6d40"&&approval.run===51924976775&&approval.job===160540791775&&approval.attempt===1&&approval.old_native_processes===0&&approval.new_native_processes===6&&approval.full_endpoints===4);
 for(const name of ["byte-exact prepared control","same exact reviewed control preflight/control.json","same exact reviewed control run/control.json","preparation exact control and manifest","preparation copy only","exact frozen copy provenance FOUNDATION_COPY_RECEIPT.json","exact frozen copy provenance REPEAT_ZERO_COPY_RECEIPT.json","exact frozen copy provenance INCOMING_COPY_RECEIPT.json"])check("Actual acceptance includes "+name,approval.checks.some(c=>c.name===name&&c.pass===true));
 check("Independent roles and inactive scope",p.controller_author==="/root/verification_route"&&p.independent_controller_reviewer==="/root/support_witness_lean"&&p.activation_and_original_custody_owner==="/root"&&p.candidate===null&&p.activated===false&&p.branch_created===false&&p.workflow_installed===false);
 check("No new execution attributed to frozen proposal",p.native_executions===0&&p.old_native_executions===0&&p.provider_log_acquisitions===0&&p.provider_proof_archives_acquired===0&&p.ref_mutations===0&&p.python_executed===false&&p.ast_executed===false&&p.generated_preparer_executed===false);
 check("Exact parent and isolated target",p.repository==="taco-jpg/p196-algorithm"&&p.proposed_primary_parent==="81b85846138668efacb0ff24eab918913b8ba334"&&eq(p.proposed_additional_commit_parents,[])&&p.branch==="research/serotine91-eight-six-incoming-verify-20261224"&&p.directory==="research/checkpoints/serotine91-eight-six-incoming-verification-20261224");
 check("Exact scope has one full1 target",eq(p.scope,scope)&&eq(spec.scope,scope)&&p.payload_file_count===168&&Object.keys(F).length===168);
 const payloadPins={};
 for(const [path,rec]of Object.entries(p.files)){
  check("Payload path and full bytes: "+path,safe(path)&&typeof body(rec)==="string"&&eq(pin(body(rec)),pp(rec)),pp(rec));
  payloadPins[path]=pin(body(rec));
 }
 const manifest=JSON.parse(F["payload_manifest.json"]);
 check("Manifest binds exactly all other payload files",manifest.schema==="p196-eight-six-incoming-payload-v1"&&eq(Object.keys(manifest.files).sort(),Object.keys(F).filter(k=>k!=="payload_manifest.json").sort())&&Object.keys(manifest.files).length===167);
 for(const [path,m]of Object.entries(manifest.files))check("Manifest member: "+path,eq(m,sp(payloadPins[path])));
 check("Exact manifest pin",eq(pin(F["payload_manifest.json"]),p.manifest)&&eq(p.manifest,{bytes:27138,sha256:"1aebc2c4358150ec1b1bf4304ef863c22200b986d6e52f035e669245ff6b84a4",git_blob:"cb3eb287ee495d06d392884478202edf99646abd"}));
 const retention=JSON.parse(F["BASELINE_RETENTION.json"]);
 check("Every baseline path appears once",Object.keys(BF).length===137&&retention.files.length===137&&eq(retention.files.map(r=>r.original_path).sort(),Object.keys(BF).sort()));
 for(const r of retention.files){
  check("Complete baseline body retained: "+r.original_path,F[r.preserved_path]===BF[r.original_path]&&eq(pin(BF[r.original_path]),r.pin)&&["UNCHANGED","EXACT_HISTORY_COPY"].includes(r.mode),{path:r.preserved_path,pin:r.pin});
  check("Original baseline file descriptor: "+r.original_path,eq(pin(BF[r.original_path]),pp(base.files[r.original_path])));
 }
 function gitTree(fileMap){
  const root={dirs:{},blobs:{}},trees={};
  for(const [path,raw]of Object.entries(fileMap)){const bits=path.split("/"),leaf=bits.pop();let n=root;for(const b of bits)n=n.dirs[b]||(n.dirs[b]={dirs:{},blobs:{}});if(n.dirs[leaf]||n.blobs[leaf])throw Error("Tree collision");n.blobs[leaf]=pin(raw).git_blob;}
  function visit(n,path){
   const entries=[];
   for(const name of Object.keys(n.dirs))entries.push({name,type:"tree",sha:visit(n.dirs[name],path?path+"/"+name:name)});
   for(const [name,sha]of Object.entries(n.blobs))entries.push({name,type:"blob",sha});
   entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
   const bytes=[];for(const e of entries){bytes.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
   const value=sha1(new Uint8Array([...utf8("tree "+bytes.length+"\0"),...bytes]));trees[path]={sha:value,entries};return value;
  }
  return {root:visit(root,""),trees};
 }
 const tree=gitTree(F);
 check("Exact payload Git root",tree.root==="398a2d5c69208ee4fe9c3d7a7eae55be2c500fa7"&&tree.root===p.computed_payload_tree);
 check("Complete tree path set",Object.keys(tree.trees).length===24&&eq(Object.keys(tree.trees).sort(),Object.keys(p.computed_trees).sort()));
 for(const [path,t]of Object.entries(tree.trees))check("Actual Git tree: "+(path||"<root>"),eq(t,p.computed_trees[path]),t);
 const bt=gitTree(BF);check("Baseline tree reconstructed",bt.root==="7d5aa641cc83c5498bd82799a8e1cd0443e5ad76"&&bt.root===base.computed_payload_tree);


 // Rebind the exact independently reviewed source, audit and accepted import context.
 for(const [path,rec]of Object.entries(sourcePacket.files))check("Source packet raw member: "+path,eq(pin(body(rec)),pp(rec)));
 check("Single immutable source packet authority",F[prefix+"SOURCE_PACKET.json"]===X.source_packet_raw&&F[prefix+"support_source_review.json"]===X.source_review_raw&&eq(p.source_authorities,{packet:sourcePacketPin,review:sourceReviewPin}));
 check("Independent source review is complete and disjoint",sr.status==="PASS_INDEPENDENT_FULL1_SOURCE_API_AND_LOCAL_MATHEMATICS_NATIVE_PENDING"&&sr.source_author==="/root"&&sr.reviewer==="/root/verification_route"&&sr.static_check_count===168&&sr.checks.length===168&&sr.checks.every(c=>c.passed===true)&&sr.mathematical_finding_count===21&&sr.mathematical_findings.length===21&&sr.requested_correction===null);
 check("Source review states no native or provider/ref action",sr.native_execution===false&&sr.provider_original_acquisitions===0&&sr.branch_ref_actions===0);
 check("Current source byte identity",source===SF[short+".lean.txt"]&&eq(pin(source),sr.source)&&eq(pin(source),{bytes:11560,sha256:"5dafe36ab745a33e236b48a2279ae9a85263322876e3e77dcb40fb5dbae11b54",git_blob:"8236345c980a1e210ab8285ae005ebac7cae9d34"}));
 check("Current full1 audit byte identity",audit===SF["ImportedAudit.lean.txt"]&&audit===sr.full_audit&&eq(pin(audit),sr.audit)&&eq(pin(audit),{bytes:3243,sha256:"2b8c6b29108b52ff03ec2ebdcee9a1a3c4c5f16fa11063125fe5f45f2ed029a7",git_blob:"2411dd3c5bd11780644ac6927cd4336aa583f95c"}));
 check("Complete metadata unchanged",F[prefix+"ENDPOINTS.json"]===SF["ENDPOINTS.json"]&&eq(pin(F[prefix+"ENDPOINTS.json"]),sr.metadata)&&eq(sr.reviewed_packet,sourcePacketPin));
 check("Literal full public type retained",eq(metadata.declarations,[sr.public_declaration])&&source.includes(sr.public_declaration.trimEnd()+" := by")&&eq(metadata.type_examples,[sr.expanded_full_type_example]));
 check("Exact input schema and target list",spec.schema==="p196-r91-eight-six-incoming-input-v1"&&spec.expected_branch===p.branch&&spec.modules.length===1&&spec.modules[0].module===target&&eq(Object.keys(spec.source_origins),[target]));
 const row=spec.modules[0];
 check("One endpoint with literal complete example",eq(row.endpoints,[target+".physical_eight_six_incoming_following"])&&eq(row.endpoints,sr.endpoints)&&eq(row.type_examples,[sr.expanded_full_type_example])&&row.audit_header===sr.audit_header&&row.audit_layout==="batched"&&row.audit_query_order==="queries_then_examples");
 for(const key of ["module","endpoints","audit_header","type_examples","audit_layout"])check("Metadata field exact: "+key,eq(row[key],metadata[key]));
 check("Exact row source and audit",row.source_bytes===pin(source).bytes&&row.source_sha256===pin(source).sha256&&row.audit_bytes===pin(audit).bytes&&row.audit_sha256===pin(audit).sha256&&row.audit_path==="audits/"+short+".lean.txt");
 const renderedAudit=row.audit_header+row.endpoints.map(n=>"#print axioms "+n+"\n").join("")+"\n"+row.type_examples.join("\n");
 check("Full query-first audit renderer is byte exact",renderedAudit===audit&&audit.match(/^#print axioms /gm).length===1&&audit.match(/^example(?:\s|:|$)/gm).length===1);
 check("Actual immutable source origins only",eq(row.source_origin,spec.source_origins[target])&&row.original_source_commit===null&&row.source_origin.source_owner_commit===null&&row.source_origin.packet_blob===sourcePacketPin.git_blob&&row.source_origin.review_blob===sourceReviewPin.git_blob&&row.source_origin.source_blob===pin(source).git_blob&&row.source_origin.audit_blob===pin(audit).git_blob);
 for(const k of ["status","dependencies","accepted_repeat_zero","accepted_incoming","toolchain","checker_commit","runtime"])check("Exact inherited input: "+k,eq(spec[k],oldSpec[k]));
 check("Exact three old module identities",eq(Object.keys(spec.dependencies).sort(),[foundation,repeat,incoming].sort())&&eq(spec.dependencies[repeat],spec.accepted_repeat_zero.identity)&&eq(spec.dependencies[incoming],spec.accepted_incoming.identity));
 const origin=JSON.parse(F["FOUNDATION_ORIGIN.json"]);
 check("Accepted Foundation descriptor is unchanged",F["FOUNDATION_ORIGIN.json"]===BF["FOUNDATION_ORIGIN.json"]&&eq(origin.accepted_identity,spec.dependencies[foundation])&&origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3");
 check("Previously held Foundation source bytes bind",eq(pin(X.foundation_source_raw),pp(origin.material[".lean"])));
 const R=spec.accepted_repeat_zero,N=spec.accepted_incoming;
 check("RepeatZero original five-module context preserved",R.original_batch_index===3&&R.original_endpoint_count===2&&R.original_native_processes===3&&eq(R.original_endpoint_counts,[1,1,2,2,2])&&R.original_batch_modules.length===5&&R.original_accepted_prefix.length===3&&String(R.workflow_run)==="51901177548"&&R.source_candidate==="4745e0a6c18319c934634f1482749f4b6c4d6b89"&&R.native_reruns===0);
 check("Incoming original index-one full2 context preserved",N.original_batch_index===1&&N.original_endpoint_count===2&&N.original_native_processes===3&&eq(N.original_endpoint_counts,[1,2,1])&&N.original_batch_modules.length===3&&N.original_accepted_prefix.length===1&&String(N.workflow_run)==="51917488653"&&N.carrier==="644911635ebfe5ce873e90a3e272bb16eeab30a6"&&N.native_reruns===0);
 check("Incoming prefix object is validation only",N.restoration_scope.original_prefix_objects_restored===false&&eq(N.restoration_scope.restored_modules,[foundation,repeat,incoming])&&eq(N.original_dependencies,oldSpec.accepted_incoming.original_dependencies));
 const originalTextPins={repeat_zero:{},incoming:{}};
 function originalPath(folder,role){return folder+role+((role==="source"||role==="audit"||role==="prefix_source"||role==="prefix_audit")?".lean.txt":role.endsWith("_log")?".log":".json");}
 for(const [folder,binding,key]of [["original-repeat-zero/",R,"repeat_zero"],["original-incoming/",N,"incoming"]]){
  for(const [role,descriptor]of Object.entries(binding.files)){
   check("Original exact descriptor: "+key+"/"+role,typeof descriptor.bytes==="number"&&descriptor.bytes>=0&&/^[0-9a-f]{64}$/.test(descriptor.sha256)&&/^[0-9a-f]{40}$/.test(descriptor.git_blob)&&eq(descriptor,oldSpec[key==="repeat_zero"?"accepted_repeat_zero":"accepted_incoming"].files[role]));
   if(role==="object")continue;
   const path=originalPath(folder,role),raw=F[path];
   check("Original complete text body: "+key+"/"+role,typeof raw==="string"&&raw===BF[path]&&eq(pin(raw),pp(descriptor)),pp(descriptor));
   originalTextPins[key][role]=pin(raw);
  }
 }
 check("RepeatZero has fifteen full text originals plus object",Object.keys(originalTextPins.repeat_zero).length===15&&Object.keys(R.files).length===16);
 check("Incoming has thirty full text originals plus object",Object.keys(originalTextPins.incoming).length===30&&Object.keys(N.files).length===31);
 check("Independent source review accepted parent matches actual original",sr.accepted_parent.module===incoming&&eq(sr.accepted_parent.source,pin(F["original-incoming/source.lean.txt"]))&&eq(sr.accepted_parent.approval,pin(F["original-incoming/root_acceptance.json"]))&&eq(sr.accepted_parent.object,pp(N.files.object)));
 check("Source packet carries the genuine accepted parent",SF["context/AcceptedIncomingSource.lean.txt"]===F["original-incoming/source.lean.txt"]&&SF["context/AcceptedIncomingRootApproval.json"]===F["original-incoming/root_acceptance.json"]);
 function stripLean(s){let i=0,d=0,out="";while(i<s.length){if(d){if(s.startsWith("/-",i)){d++;i+=2;}else if(s.startsWith("-/",i)){d--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.startsWith("/-",i)){d++;i+=2;}else if(s.startsWith("--",i)){const j=s.indexOf("\n",i+2);i=j<0?s.length:j;}else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}}else out+=s[i++];}return out;}
 function imports(s){return [...stripLean(s).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
 const strippedSource=stripLean(source),strippedAudit=stripLean(audit);
 const ban=/(?<![\w.'])(?:sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s/m;
 const meta=/set_option\s+debug\.|(?<![\w.'])(?:run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern/m;
 check("Source and audit pass unchanged lexical policies",!ban.test(strippedSource)&&!ban.test(strippedAudit)&&!meta.test(strippedSource)&&!meta.test(strippedAudit));
 check("Exact direct imports",eq(imports(source),[incoming])&&eq(imports(audit),[target])&&eq(row.imports,[incoming]));
 const sources={[target]:source,[incoming]:F["original-incoming/source.lean.txt"],[repeat]:F["original-repeat-zero/source.lean.txt"],[foundation]:X.foundation_source_raw};
 const todo=[target],closure=new Set();
 while(todo.length){const m=todo.pop();if(closure.has(m))continue;check("Reachable source is available: "+m,typeof sources[m]==="string");closure.add(m);todo.push(...imports(sources[m]).filter(n=>n.startsWith("P196.")));}
 check("Actual transitive source closure exactly four",eq([...closure].sort(),[target,foundation,repeat,incoming].sort()));


 // Complete forward/inverse control reconstruction rules out hidden engine edits.
 const mapping={
  prepare:[BF[base.preparer],F[p.preparer]],
  driver:[BF[base.driver],F[p.driver]],
  "workflow.template.yml":[BF["workflow.template.yml"],F["workflow.template.yml"]],
  "export_console_evidence.py":[BF["export_console_evidence.py"],F["export_console_evidence.py"]],
  "save_job_outcomes.py":[BF["save_job_outcomes.py"],F["save_job_outcomes.py"]],
  "reproduce_preparation.js":[BF["reproduce_preparation.js"],F["reproduce_preparation.js"]]
 };
 const groups={prepare:17,driver:19,"workflow.template.yml":10,"export_console_evidence.py":5,"save_job_outcomes.py":1,"reproduce_preparation.js":4};
 check("All fifty-six controller recipes accounted for",D.recipes.length===56&&eq(Object.keys(groups).sort(),[...new Set(D.recipes.map(r=>r.file))].sort()));
 const reversible=[];
 for(const [file,[before,after]]of Object.entries(mapping)){
  const rs=D.recipes.filter(r=>r.file===file);check("Exact recipe group: "+file,rs.length===groups[file]);
  let text=before;
  for(const [i,r]of rs.entries()){
   const positions=[];let j=0;
   while((j=text.indexOf(r.before,j))>=0){positions.push(j);j+=r.before.length;if(!r.before.length)throw Error("Empty old recipe text");}
   check("Forward literal recipe "+file+" #"+i,positions.length===r.count&&eq(positions,r.positions),{count:r.count,before:pin(r.before),after:pin(r.after)});
   text=text.split(r.before).join(r.after);
  }
  check("Whole forward control equality: "+file,text===after,{before:pin(before),after:pin(after)});
  for(const [i,r]of [...rs].reverse().entries()){
   for(let k=r.positions.length-1;k>=0;k--){const at=r.positions[k]+k*(r.after.length-r.before.length);check("Inverse literal recipe "+file+" #"+i+"/"+k,text.slice(at,at+r.after.length)===r.after);text=text.slice(0,at)+r.before+text.slice(at+r.after.length);}
  }
  check("Whole inverse control equality: "+file,text===before);
  reversible.push({file,recipes:rs.length,before:pin(before),after:pin(after),forward_exact:true,inverse_exact:true});
 }
 function functions(s){
  const starts=[...s.matchAll(/^(?:def ([A-Za-z_]\w*)\(|class [^\n]+|if __name__[^\n]*)/gm)],result={};
  starts.forEach((m,i)=>{if(m[1])result[m[1]]=s.slice(m.index,i+1<starts.length?starts[i+1].index:s.length);});return result;
 }
 const inherited=[];
 for(const [label,a,b]of [["prepare",BF[base.preparer],F[p.preparer]],["driver",BF[base.driver],F[p.driver]],["exporter",BF["export_console_evidence.py"],F["export_console_evidence.py"]]]){
  const af=functions(a),bf=functions(b);check("Function inventory unchanged: "+label,eq(Object.keys(af),Object.keys(bf)));
  for(const name of Object.keys(af).filter(n=>label==="exporter"||n!=="main")){
   check("Whole inherited function: "+label+"."+name,af[name]===bf[name],pin(bf[name]));
   inherited.push({file:label,name,pin:pin(bf[name])});
  }
 }
 const invariantFiles=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py","FOUNDATION_ORIGIN.json","incoming/EXPECTED_ROW.json","repeat-zero/EXPECTED_ROW.json","validate_original_incoming_texts.js","validate_original_texts.js"];
 for(const file of invariantFiles)check("Entire inherited engine/adapter/context: "+file,F[file]===BF[file],pin(F[file]));
 const prep=F[p.preparer],driver=F[p.driver],helper=F["successor_gate.py"];
 const nstart='            records.append(h.run_stage("compile",',nend="            axioms = h.parse_axioms";
 const native=s=>{const i=s.indexOf(nstart),j=s.indexOf(nend,i);if(i<0||j<i)throw Error("Missing native stage span");return s.slice(i,j);};
 const nativeSpan=native(driver),runStage=functions(helper).run_stage.trimEnd()+"\n";
 check("Exact unchanged native compile/replay/audit span",nativeSpan===native(BF[base.driver])&&eq(pin(nativeSpan),{bytes:686,sha256:"dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5",git_blob:"d710b30e5b33686c0fdab07a1006b7f6aaa08aca"}));
 const loop=s=>{const a=s.indexOf("        for index, row in enumerate(rows):");return s.slice(a,s.indexOf("        h.require(h.NATIVE_PROCESSES == ",a));};
 check("Entire module execution loop unchanged",loop(driver).length>1000&&loop(driver)===loop(BF[base.driver]));
 check("Actual accepted run_stage body unchanged",eq(pin(runStage),{bytes:2118,sha256:"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2",git_blob:"3c2e6b3470bc02babcb41ac9e3ed7653fb22d9a7"}));
 check("Complete native helper canonical identity",eq(pin(helper),{bytes:29007,sha256:"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6",git_blob:"1168180f307e7f4dd05e81a8a07198923e75fbac"}));
 const guardChecks=[
 ["hosted isolated preparation",prep,"os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY"],
 ["fresh preparation",prep,"require(not output.exists(),'Fresh output required')"],
 ["exact manifest member set",prep,"==set(manifest['files'])|{'payload_manifest.json'}"],
 ["exact source authority pair",prep,"[pin(v)['git_blob'] for v in (raw_packet,raw_review)]==AUTHORITIES[row['module']]"],
 ["independent full source packet bound",prep,"review['reviewed_packet']==pin(raw_packet)"],
 ["complete public header bound",prep,"metadata['declarations']==[review['public_declaration']]"],
 ["accepted parent object bound",prep,"review['accepted_parent']['object']=={k:incoming_binding['files']['object'][k] for k in ('bytes','sha256','git_blob')}"],
 ["old adapters data only",prep,"require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')"],
 ["only copy three old dependencies",prep,"set(spec['dependencies'])=={FOUNDATION,REPEAT_ZERO,INCOMING}"],
 ["fixed blob response bound",prep,"0<=descriptor['bytes']<=32*1024*1024"],
 ["fixed Git descriptor bound",prep,"pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}"],
 ["no redirected blob fetch",prep,"urllib.request.build_opener(NoRedirect())"],
 ["hosted exact expected output control",prep,"pin(raw)['sha256']==args.expected_control"],
 ["driver exact member set",driver,'actual != set(control["files"]) | {"control.json"}'],
 ["driver exact self hash",driver,'digest(__file__) != control["files"]["eight_six_incoming_gate.py"]["sha256"]'],
 ["no old proof execution",driver,'control["dependency_compilations"] == control["dependency_replays"] == 0'],
 ["zero proof work in data validation",driver,'h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs"'],
 ["no new object before proof",driver,'not (packet / rel).with_suffix(".olean").exists()'],
 ["exact reachable closure count",driver,'len(closure) == 4, "Exact one-new/three-old reachable closure differs"'],
 ["preparation-only path",driver,'if args.prepare_only:'],
 ["original runtime preflight",driver,'h.validate_runtime(args, control)'],
 ["one native thread",driver,'LEAN_NUM_THREADS="1"'],
 ["one CPU affinity",driver,'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
 ["strict warning policy",nativeSpan,'"-DwarningAsError=true", "-j1"'],
 ["exact three new stages",driver,'h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"'],
 ["eight GiB unchanged",helper,"MEMORY = 8 * 1024**3"],
 ["1200 second cap unchanged",helper,"SECONDS = 1200"],
 ["CPU limit unchanged",helper,"resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))"],
 ["address space limit unchanged",helper,"resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))"],
 ["retained failure outcome",driver,'"status": "FAILED"'],
 ["retained partial accepted modules",driver,'"accepted_modules": accepted']
 ];
 for(const [label,text,needle]of guardChecks)check("Protected control: "+label,text.includes(needle));
 check("Complete new source-review guard exact",prep.includes(F["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"])&&F["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"].length>3000);
 check("Native target inventory identical between preparer/driver/input",prep.includes("MODULES="+JSON.stringify([target]))&&driver.includes("MODULES = "+JSON.stringify([target]))&&prep.includes("COUNTS=[1]")&&driver.includes("COUNTS = [1]"));
 check("Audit query-order guards identical",prep.includes('AUDIT_QUERY_ORDERS=["queries_then_examples"]')&&driver.includes('AUDIT_QUERY_ORDERS = ["queries_then_examples"]'));
 const renderedWorkflow=F["workflow.template.yml"].replaceAll("__PAYLOAD_MANIFEST_SHA256__",pin(F["payload_manifest.json"]).sha256).replaceAll("__PREPARED_CONTROL_SHA256__",p.expected_prepared_control.sha256);
 check("Exact installed workflow rendering",renderedWorkflow===p.workflow.content&&p.workflow.path===p.workflow_path&&eq(pin(renderedWorkflow),pp(p.workflow))&&eq(pin(renderedWorkflow),{bytes:4918,sha256:"63d99a449f685cea5988867938c2d2c8fee4d6368e483ddf68a4c197c8f08c34",git_blob:"a3427327385978beed65f507191cdb527bba1cac"}));
 const wf=renderedWorkflow;
 check("Workflow is dedicated branch/path only",wf.includes("branches: ["+p.branch+"]")&&wf.includes("      - '"+p.directory+"/**'")&&wf.includes("      - '"+p.workflow_path+"'")&&!/workflow_dispatch|pull_request|schedule:/.test(wf));
 check("Workflow permissions and checkout remain narrow",wf.includes("permissions:\n  contents: read\n  actions: read\n")&&wf.includes("persist-credentials: false")&&wf.includes("fetch-depth: 1")&&wf.includes("filter: blob:none")&&!wf.includes("contents: write"));
 check("Explicit bash and sequential failure propagation",wf.includes("defaults:\n  run:\n    shell: bash\n")&&!wf.includes("continue-on-error")&&!wf.includes("|| true"));
 check("Pinned checkout and preservation actions",wf.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&wf.includes("cancel-in-progress: false"));
 const prepareAt=wf.indexOf("id: prepare"),runtimeAt=wf.indexOf("id: runtime"),nativeAt=wf.indexOf("id: native");
 check("Hosted prepare and preflight precede runtime/native",prepareAt>=0&&runtimeAt>prepareAt&&nativeAt>runtimeAt&&wf.slice(prepareAt,runtimeAt).includes("--prepare-only")&&wf.slice(prepareAt,runtimeAt).includes("--expected-control "+p.expected_prepared_control.sha256)&&wf.slice(nativeAt).includes("--expected-control "+p.expected_prepared_control.sha256));
 check("Runtime hydration uses unchanged runtime archive only",wf.includes("/actions/artifacts/17786433755/zip")&&wf.includes("/workspace/scratch/ffba608bf883")&&(wf.match(/\/actions\/artifacts\/\d+\/zip/g)||[]).length===1);
 check("Each final custody step runs on failure",wf.match(/if: always\(\)/g).length===3&&wf.includes("save_job_outcomes.py")&&wf.includes("export_console_evidence.py")&&wf.includes("retention-days: 30")&&wf.includes("timeout-minutes: 210"));
 const allow=[...F["export_console_evidence.py"].matchAll(/^    \("([^"]+)", (\d+)\),$/gm)].map(m=>({path:m[1],limit:+m[2]}));
 check("Exporter literal allowlist is bounded and unique",allow.length===33&&new Set(allow.map(v=>v.path)).size===33&&allow.every(v=>safe(v.path)&&v.path.startsWith("r91-eight-six-incoming-")&&v.limit>0));
 check("Only new target object may be console exported",allow.filter(v=>v.path.endsWith(".olean")).length===1&&allow.find(v=>v.path.endsWith(".olean")).path.endsWith(short+".olean")&&allow.every(v=>!v.path.includes("LychrelDigitSums")&&!v.path.includes("ElevenFiveFourFiveRepeatZero")));
 for(const stage of ["compile","replay","audit"])check("Exporter retains actual "+stage+" record and log",allow.some(v=>v.path.endsWith("/evidence/"+stage+".json"))&&allow.some(v=>v.path.endsWith("/evidence/"+stage+".log")));
 check("Current full source/audit/control fit explicit caps",allow.some(v=>v.path.endsWith(short+".lean")&&v.limit>=pin(source).bytes)&&allow.some(v=>v.path.endsWith("/ImportedAudit.lean")&&v.limit>=pin(audit).bytes)&&allow.some(v=>v.path.endsWith("/packet/control.json")&&v.limit>=p.expected_prepared_control.bytes));
 check("Console resource caps and nonclaiming recorder exact",F["export_console_evidence.py"].includes("CHUNK_BYTES = 32768")&&F["export_console_evidence.py"].includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&F["export_console_evidence.py"].includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&F["save_job_outcomes.py"].includes('"canonical_acceptance_claimed": False')&&F["save_job_outcomes.py"].includes('"native_processes_launched_by_this_recorder": 0'));


 // Independently model the data-only preparer's exact staged bytes and JSON ordering.
 // Object bytes are pinned by accepted descriptors, never fetched or executed here.
 function modelPreparation(files,packet,modern){
  const s=JSON.parse(files["input.json"]),o=JSON.parse(files["FOUNDATION_ORIGIN.json"]),r=s.accepted_repeat_zero,n=s.accepted_incoming,entries={};
  const put=(path,pn)=>{if(entries[path])throw Error("Duplicate staged path: "+path);entries[path]=sp(pn);};
  const rawPut=(path,text)=>put(path,pin(text));
  for(const file of [packet.driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py"])rawPut(file,files[file]);
  const provenanceNames=modern?["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]:["SOURCE_PACKET.json","ENDPOINTS.json","independent_source_delta_review.json","original_full_source_packet.json","original_full_source_review.json"];
  for(const row of s.modules){
   const sh=row.module.split(".").pop();
   rawPut("work/"+row.module.replaceAll(".","/")+".lean",files["sources/"+sh+".lean.txt"]);
   rawPut(row.audit_path,files[row.audit_path]);
   for(const name of provenanceNames){const rel="targets/"+sh+"/"+name;rawPut("provenance/"+rel,files[rel]);}
  }
  for(const suffix of [".lean",".olean",".trace"])put("work/"+foundation.replaceAll(".","/")+suffix,o.material[suffix]);
  for(const [mod,binding,folder]of [[repeat,r,"repeat-zero"],[incoming,n,"incoming"]]){
   put("work/"+mod.replaceAll(".","/")+".lean",binding.files.source);
   put("work/"+mod.replaceAll(".","/")+".olean",binding.files.object);
   for(const [role,desc]of Object.entries(binding.files))if(role!=="source"&&role!=="object")put("provenance/"+folder+"/"+role,desc);
  }
  for(const name of ["input.json","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","incoming/EXPECTED_ROW.json"])rawPut("provenance/"+name,files[name]);
  const repeatReceipt={
   status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",
   module:repeat,identity:r.identity,source_candidate:r.source_candidate,workflow_run:String(r.workflow_run),original_batch_index:3,
   original_batch_modules:r.original_batch_modules,original_endpoint_counts:r.original_endpoint_counts,original_accepted_prefix:r.original_accepted_prefix,
   restored_modules:[foundation,repeat],original_files:Object.fromEntries(Object.entries(r.files).map(([k,v])=>[k,pp(v)])),
   native_processes:0,dependency_compilations:0,dependency_replays:0
  };
  const incomingReceipt={
   status:"EXACT_ORIGINAL_INCOMING_FULL2_BATCH_PREFIX_VALIDATED_COPY_ONLY",
   module:incoming,identity:n.identity,source_candidate:n.source_candidate,workflow_run:String(n.workflow_run),original_batch_index:1,
   original_batch_modules:n.original_batch_modules,original_endpoint_counts:n.original_endpoint_counts,original_dependencies:n.original_dependencies,
   original_accepted_prefix:n.original_accepted_prefix,restored_modules:[foundation,repeat,incoming],prefix_objects_restored:false,
   original_files:Object.fromEntries(Object.entries(n.files).map(([k,v])=>[k,pp(v)])),
   native_processes:0,dependency_compilations:0,dependency_replays:0
  };
  const foundationReceipt={
   status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:o.carrier,
   files:[".lean",".olean",".trace"].map(suffix=>({suffix,...pp(o.material[suffix])})),
   native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0
  };
  const receipts={
   FOUNDATION_COPY_RECEIPT:foundationReceipt,
   REPEAT_ZERO_COPY_RECEIPT:repeatReceipt,
   INCOMING_COPY_RECEIPT:incomingReceipt
  };
  for(const [key,value]of Object.entries(receipts))rawPut("provenance/"+key+".json",J(value));
  const sorted=Object.fromEntries(Object.keys(entries).sort().map(k=>[k,entries[k]]));
  const control={
   schema:modern?"p196-r91-eight-six-incoming-control-v1":"p196-r91-seventeen-nine-following-two-control-v1",
   status:s.status,modules:s.modules,dependencies:s.dependencies,accepted_repeat_zero:r,accepted_incoming:n,
   toolchain:s.toolchain,checker_commit:s.checker_commit,runtime:s.runtime,source_origins:s.source_origins,
   dependency_compilations:0,dependency_replays:0,files:sorted
  };
  return {control,raw:J(control),pin:pin(J(control)),files:sorted,receipts:Object.fromEntries(Object.entries(receipts).map(([k,v])=>[k,{value:v,raw:J(v),pin:pin(J(v))}]))};
 }
 const current=modelPreparation(F,p,true),old=modelPreparation(BF,base,false);
 check("Current prepared control independently reconstructed",current.raw===F["EXPECTED_PREPARED_CONTROL.json"]&&eq(current.pin,p.expected_prepared_control)&&eq(current.pin,{bytes:70670,sha256:"3257a099d552709e3faed986f4885f6d0f6aa1460bb31e10ed00a19e59436deb",git_blob:"b6da966ab57b09f3f5a6fd797b8a72cc8091dcbf"}),current.pin);
 check("Exactly sixty-eight current staged files",Object.keys(current.files).length===68);
 for(const [path,v]of Object.entries(current.files))check("Current modeled staged pin: "+path,eq(v,JSON.parse(F["EXPECTED_PREPARED_CONTROL.json"]).files[path]),v);
 check("Accepted original control independently reconstructed",old.raw===BF["EXPECTED_PREPARED_CONTROL.json"]&&old.raw===F["history/F288_ORIGINAL_PREPARED_CONTROL.json"]&&eq(old.pin,{bytes:80289,sha256:"a19abd0f03400722fc493a242d324f04714026cb04d324bc45982a79c0e20845",git_blob:"93341976760831c6b024efc50598204a4270b64d"}),old.pin);
 check("Exactly seventy-seven old staged files",Object.keys(old.files).length===77&&eq(old.pin,prior.prepared_control));
 const actualReceiptPins={
  FOUNDATION_COPY_RECEIPT:{bytes:893,sha256:"ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14",git_blob:"3ed43053bd1da4b9903b50079c32074d65c5f60b"},
  REPEAT_ZERO_COPY_RECEIPT:{bytes:5455,sha256:"0b650c8daf1cfb36a2da480174af52cc58b9dfe577b236dcdc9412b77bafadab",git_blob:"bbaad2cabe7f87986f307133b333c6d32d2be415"},
  INCOMING_COPY_RECEIPT:{bytes:8433,sha256:"4cfdeb25080b51767ca6ee8cc4f6a79a946639ddb89e419126da101857fb6a7b",git_blob:"2796cae3102c5ade44b4f9ed7e85feb6c5f7877c"}
 };
 for(const [key,expected]of Object.entries(actualReceiptPins)){
  const raw=F["history/F288_ACTUAL_"+key+".json"];
  check("Actual original copy receipt exact: "+key,eq(pin(raw),expected),expected);
  check("Independent old and new receipt reproduction: "+key,current.receipts[key].raw===raw&&old.receipts[key].raw===raw&&eq(current.receipts[key].pin,expected));
 }
 const oldObjects=Object.keys(current.files).filter(k=>k.endsWith(".olean")).sort();
 check("Only three accepted original object paths staged",eq(oldObjects,[foundation,repeat,incoming].map(m=>"work/"+m.replaceAll(".","/")+".olean").sort()));
 check("No validation-prefix or earlier target object staged",!Object.keys(current.files).some(k=>k.startsWith("work/")&&(k.includes("CenterGap")||k.includes("SeventeenNine"))));
 check("No prebuilt new target object",!Object.hasOwn(current.files,"work/"+target.replaceAll(".","/")+".olean"));
 check("Only current source authority records staged",eq(Object.keys(current.files).filter(k=>k.startsWith("provenance/targets/")).sort(),["ENDPOINTS.json","SOURCE_PACKET.json","support_source_review.json"].map(n=>"provenance/"+prefix+n).sort()));
 check("Prepared import identities retained",eq(current.control.dependencies,spec.dependencies)&&eq(current.control.accepted_repeat_zero,R)&&eq(current.control.accepted_incoming,N)&&current.control.dependency_compilations===0&&current.control.dependency_replays===0);
 const findings=[
  "The frozen proposal is exactly 4,417,742 UTF-8 bytes; the three independently read parts reconstruct its original Git identity with no separator.",
  "All 168 complete payloads and 24 Git tree objects reconstruct the declared 398a2d5c subtree. All 167 manifest entries bind the complete payload membership.",
  "All 137 accepted F288 baseline file bodies are retained verbatim at current or explicit historical paths, including previous failures and source revisions.",
  "The complete accepted F288 independent controller report and actual Root166/decoder838 acceptance are pinned as separate evidence; their original two targets are not new A6 targets.",
  "The A6 source packet and independent full1 source review bind 168 source checks and 21 findings to the exact current source, full type, audit and accepted parent; this controller review does not reclassify source review as native acceptance.",
  "A6 directly imports accepted Incoming, whose exact sources reach RepeatZero and Foundation. The project closure is exactly one new module plus three copied accepted dependencies.",
  "Incoming's original index-one/full2/three-module context and complete accepted CenterGap prefix remain validated from exact originals, while the prefix object remains unstaged.",
  "RepeatZero's original index-three/full2/five-module context and complete accepted prefix remain unchanged. No original log or proof archive was newly acquired by this reviewer.",
  "Complete old adapters, lexical guard, native helper and runtime hydrator are byte-identical to the accepted baseline; original object bodies were not fetched or executed during review.",
  "Fifty-six exact forward and inverse recipes reconstruct every changed controller, workflow, exporter, outcome recorder and author model file without hidden edits.",
  "The preparer replacement source-review block binds the actual new source authority, public declaration, complete example, actual parent source/object and independent review instead of claiming the old source verdict covers new bytes.",
  "The full query-first audit is reconstructed byte for byte. Both preparation and driver retain a literal audit_query_order guard.",
  "An independent data-only model reconstructs the current 70,670-byte control and all 68 staged files exactly.",
  "The same independent model reconstructs the accepted original 80,289-byte control and 77 staged files; all three modeled copy receipts equal the actual accepted original raw receipts.",
  "The only staged object files are accepted Foundation, RepeatZero and Incoming. No A6 object exists before its compile; no CenterGap or earlier E17 target object is staged.",
  "The complete native module loop, 686-byte compile/replay/audit span and 2,118-byte run_stage body remain unchanged.",
  "New execution is constrained to one strict-warning compile, replay of its same object and one full imported type/axiom audit. Old dependency compilation and replay counters remain zero.",
  "The 8-GiB, 1,200-second CPU/wall, one-thread, one-affinity and accepted-runtime identity policies remain unchanged; this review makes no performance claim.",
  "The workflow uses only the dedicated branch and payload/workflow paths, read-only permissions, pinned checkout/upload actions and explicit bash pipeline semantics.",
  "Hosted exact preparation and preflight are mandatory before unchanged runtime hydration and the single native target. No Python, AST, generated preparer, Lean or checker was run by this review.",
  "The bounded 33-file console allowlist retains the new source/object, full audit, controls and stage receipts/logs, with explicit partial/absent evidence behavior inherited unchanged. It does not export old proof objects.",
  "Outcome recording and final artifact/console preservation remain unconditional on success, without an acceptance or ref-publication claim.",
  "Root publication and independent-review metadata must remain outside the strict 168-file payload; an extra file inside it would correctly fail exact membership.",
  "The proposed primary is actual accepted custody commit 81b858. Candidate creation, fresh immutable candidate binding, branch activation and sole original intake remain Root-owned and pending."
 ];
 return {
  schema:"p196-support-independent-eight-six-incoming-controller-review-v1",
  status:"PASS_INDEPENDENT_INACTIVE_CONTROLLER_ONLY_NO_NATIVE",
  reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",
  source_author:"/root",source_reviewer:"/root/verification_route",activation_and_original_custody_owner:"/root",
  proposal:pin(X.proposal_raw),baseline:pin(X.baseline_raw),prior_independent_controller_review:pin(X.baseline_review_raw),
  original_baseline_root_acceptance:pin(F["history/F288_ROOT_ACCEPTANCE.json"]),
  scope,branch:p.branch,directory:p.directory,workflow_path:p.workflow_path,
  proposed_primary_parent:p.proposed_primary_parent,proposed_additional_commit_parents:[],
  payload:{file_count:168,tree:tree.root,tree_count:24,nested_tree_count:23,pins:payloadPins,trees:tree.trees},
  manifest:pin(F["payload_manifest.json"]),workflow:pin(renderedWorkflow),
  prepared_control:current.pin,prepared_file_count:68,prepared_files:current.files,
  baseline_original_prepared_control:old.pin,baseline_original_prepared_file_count:77,
  actual_copy_receipts:actualReceiptPins,original_text_pins:originalTextPins,
  source_binding:{packet:sourcePacketPin,review:sourceReviewPin,module:target,endpoints:row.endpoints,source:pin(source),audit:pin(audit),metadata:pin(F[prefix+"ENDPOINTS.json"]),full_type:row.type_examples[0],audit_query_order:row.audit_query_order,accepted_parent:sr.accepted_parent},
  retained_baseline_file_count:137,recipes:reversible,inherited_function_spans:inherited,
  native_call_span:pin(nativeSpan),run_stage:pin(runStage),native_helper:pin(helper),
  checks_passed:checks.length,checks,findings_count:findings.length,findings,
  correction_requested:null,final_candidate_binding:"PENDING_ROOT_ACTUAL_CANDIDATE",
  review_program:X.review_program_pin||null,
  reproduction_inputs:X.reproduction_inputs_pin||null,
  reviewer_program_failure_history:X.reviewer_program_failure_history||[],
  reviewer_program_adjustments:X.reviewer_program_adjustments||[],
  execution:{pure_javascript_data_checks:true,author_programs_executed:false,python:false,ast:false,generated_preparer:false,host_probes:0,native_processes:0,old_native_processes:0,provider_log_acquisitions:0,provider_proof_archives_acquired:0,ref_actions:0,object_body_reads:0},
  private_claim:"No live Support Serotine lease is asserted; this is authorized immutable source/controller review."
 };
}
