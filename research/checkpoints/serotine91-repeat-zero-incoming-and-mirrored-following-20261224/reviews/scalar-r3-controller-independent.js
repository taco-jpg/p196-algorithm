
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function reviewScalarR3Controller(packetText,baselineText,refs) {
 const P=JSON.parse(packetText),B=JSON.parse(baselineText),checks=[],findings=[];
 const body=d=>typeof d==="string"?d:d.content;
 const pin=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const json=x=>JSON.stringify(x,null,2)+"\n",equal=(a,b)=>canon(a)===canon(b);
 const ck=(name,test)=>{if(!test)throw Error("Review check failed: "+name);checks.push({name,passed:true});};
 const f=n=>body(P.files[n]),old=n=>body(B.files[n]),obj=n=>JSON.parse(f(n));
 const descriptor=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 ck("complete original R3 proposal pin",equal(pin(packetText),{bytes:6546486,sha256:"4a59d2a910e4e388dfe95e6cb20a409c83b8d531ba70250372198d8fc6573fc5",git_blob:"8c2f99ef47ba598e9e3225c81f91f7c4e9189415"}));
 ck("complete directly retrieved reviewed R2 baseline pin",equal(pin(baselineText),{bytes:3572206,sha256:"a3447c325a00fba48ff730ee1e7793352c3b8c29185bdcb24da9ac09ce0e5188",git_blob:"6028aeff66437f163324684f362d57094fe3c7ca"}));
 ck("prior independent R2 report exact",pin(refs.baselineReview).git_blob==="94616fac646c9a7c0875bd71319c037176c2856a"&&f("history/r2-controller/INDEPENDENT_CONTROLLER_REVIEW.json")===refs.baselineReview);
 const prior=JSON.parse(refs.baselineReview);
 ck("prior R2 review scope and exact baseline",prior.check_count===398&&prior.finding_count===18&&equal(prior.proposal,pin(baselineText)));
 ck("all current and baseline members accounted",Object.keys(P.files).length===81&&P.payload_file_count===81&&Object.keys(B.files).length===58);
 const payloadPins={};
 for(const[n,d]of Object.entries(P.files)){
  ck("safe unique regular payload path: "+n,n.length>0&&!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(x=>["",".",".."].includes(x)));
  payloadPins[n]=pin(body(d));
  ck("current raw member identity: "+n,equal(payloadPins[n],descriptor(d)));
 }
 const preservation=P.baseline_preservation;
 ck("complete baseline preservation inventory",equal(Object.keys(preservation).sort(),Object.keys(B.files).sort())&&equal(preservation,obj("BASELINE_PRESERVATION.json").mapping));
 for(const[n,d]of Object.entries(B.files)){
  const loc=preservation[n];
  ck("unchanged original R2 raw body preserved: "+n,!!P.files[loc.current_path]&&f(loc.current_path)===body(d)&&equal(pin(body(d)),descriptor(loc)));
 }
 const changed=Object.keys(B.files).filter(n=>P.files[n]&&old(n)!==f(n)).sort();
 const unchanged=Object.keys(B.files).filter(n=>P.files[n]&&old(n)===f(n)).sort();
 const added=Object.keys(P.files).filter(n=>!B.files[n]).sort(),removed=Object.keys(B.files).filter(n=>!P.files[n]).sort();
 const expectedChanged=["sources/ElevenFiveFourFiveNextScalar.lean.txt","targets/ElevenFiveFourFiveNextScalar/SOURCE_PACKET.json","targets/ElevenFiveFourFiveNextScalar/support_source_review.json","input.json","prepare_rows.py","q5_nine_rows_gate.py","workflow.template.yml","save_job_outcomes.py","export_console_evidence.py","PREPARED_CONTROL_REPRODUCED.json","PREPARATION_FILE_MAP.json","CONTROLLER_DERIVATION.json","README.md","AUTHOR_STATIC_CHECKS.json","BASELINE_PRESERVATION.json","payload_manifest.json"].sort();
 ck("exact sixteen changed old paths and no deletion",equal(changed,expectedChanged)&&changed.length===16&&unchanged.length===42&&added.length===23&&removed.length===0);
 ck("declared whole baseline delta exact",equal(P.baseline_changes.changed_paths.slice().sort(),changed)&&equal(P.baseline_changes.added_paths.slice().sort(),added)&&equal(P.baseline_changes.deleted_paths,[]));
 const manifest=obj("payload_manifest.json");
 ck("exact eighty-member manifest plus own file",manifest.schema==="p196-q5-nine-rows-payload-v1"&&equal(Object.keys(manifest.files).sort(),Object.keys(P.files).filter(n=>n!=="payload_manifest.json").sort()));
 for(const[n,h]of Object.entries(manifest.files))ck("manifest bytes and digest: "+n,equal(h,{bytes:payloadPins[n].bytes,sha256:payloadPins[n].sha256}));
 ck("exact declared manifest pin",equal(pin(f("payload_manifest.json")),P.manifest));
 const D=obj("CONTROLLER_DERIVATION.json");
 const recipes=[
 ["prepare_rows.py","research/checkpoints/serotine91-q5-nine-rows-r2-verification-20261224","research/checkpoints/serotine91-q5-nine-rows-r3-verification-20261224",1],
 ["prepare_rows.py","research/serotine91-q5-nine-rows-r2-verify-20261224","research/serotine91-q5-nine-rows-r3-verify-20261224",1],
 ["prepare_rows.py","76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4","50ffab3ed334e098336e62631a892f5d29823a81",1],
 ["prepare_rows.py","33aed5a6765dc7ad013cbf913ca5e1d1f414cbe0","168c537c5495f10c8b39ee77402bed709410fbfd",1],
 ["prepare_rows.py","source_name=short+('.r2.lean.txt' if index == 0 else '.lean.txt')","source_name=short+('.r3.lean.txt' if index == 0 else '.lean.txt')",1],
 ["prepare_rows.py","                require(review['status']=='PASS_EXACT_TWO_PROOF_EDITS_PUBLIC_FULL1_UNCHANGED_NATIVE_PENDING' and review['check_count']==97 and review['mathematical_finding_count']==13 and review['full_imported_audit']==audit.decode(),'Exact repaired scalar R2 review scope differs')","                require(review['status']=='PASS_PRIVATE_CLASSIFIER_REFACTOR_FULL1_UNCHANGED_NATIVE_PENDING' and review['check_count']==115 and review['mathematical_finding_count']==16 and review['full_imported_audit']==audit.decode(),'Exact repaired scalar R3 review scope differs')",1],
 ["q5_nine_rows_gate.py","research/serotine91-q5-nine-rows-r2-verify-20261224","research/serotine91-q5-nine-rows-r3-verify-20261224",1],
 ["q5_nine_rows_gate.py","76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4","50ffab3ed334e098336e62631a892f5d29823a81",1],
 ["q5_nine_rows_gate.py","33aed5a6765dc7ad013cbf913ca5e1d1f414cbe0","168c537c5495f10c8b39ee77402bed709410fbfd",1],
 ["export_console_evidence.py","r91-q5-nine-rows-r2-","r91-q5-nine-rows-r3-",46],
 ["export_console_evidence.py","P196_R91_Q5_NINE_ROWS_R2_BYTES_V1","P196_R91_Q5_NINE_ROWS_R3_BYTES_V1",1],
 ["save_job_outcomes.py","p196-q5-nine-rows-r2-original-job-outcomes-v1","p196-q5-nine-rows-r3-original-job-outcomes-v1",1],
 ["workflow.template.yml","research/checkpoints/serotine91-q5-nine-rows-r2-verification-20261224","research/checkpoints/serotine91-q5-nine-rows-r3-verification-20261224",5],
 ["workflow.template.yml","research/serotine91-q5-nine-rows-r2-verify-20261224","research/serotine91-q5-nine-rows-r3-verify-20261224",1],
 ["workflow.template.yml",".github/workflows/serotine91-q5-nine-rows-r2.yml",".github/workflows/serotine91-q5-nine-rows-r3.yml",1],
 ["workflow.template.yml","r91-q5-nine-rows-r2-","r91-q5-nine-rows-r3-",25],
 ["workflow.template.yml","group: serotine91-q5-nine-rows-r2","group: serotine91-q5-nine-rows-r3",1],
 ["workflow.template.yml","name: serotine91-q5-nine-rows-r2-$"+"{{","name: serotine91-q5-nine-rows-r3-$"+"{{",1],
 ["workflow.template.yml","name: Serotine91 Q5 Nine Row Scalar R2 and Physical","name: Serotine91 Q5 Nine Row Scalar R3 and Physical",1]
 ].map(([path,from,to,count])=>({path,from,to,count}));
 ck("independently specified nineteen exact control recipes",equal(D.changes,recipes)&&equal(D.baseline,pin(baselineText)));
 for(const path of [...new Set(recipes.map(r=>r.path))]){
  let forward=old(path),reverse=f(path);
  for(const r of recipes.filter(r=>r.path===path)){ck("forward literal count: "+path+" / "+r.from,forward.split(r.from).length-1===r.count);forward=forward.split(r.from).join(r.to);}
  ck("whole forward executable reconstruction: "+path,forward===f(path));
  for(const r of recipes.filter(r=>r.path===path).reverse()){ck("inverse literal count: "+path+" / "+r.to,reverse.split(r.to).length-1===r.count);reverse=reverse.split(r.to).join(r.from);}
  ck("whole inverse executable reconstruction: "+path,reverse===old(path));
 }
 const functions=s=>{const hits=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(hits.map((x,i)=>{const at=s.indexOf("\nif __name__",x.index);return[x[1],s.slice(x.index,i+1<hits.length?hits[i+1].index:s.length)];}));};
 const functionPins={};
 for(const path of ["q5_nine_rows_gate.py","prepare_rows.py","export_console_evidence.py"]){
  const a=functions(old(path)),b=functions(f(path));ck("same complete top-level function inventory: "+path,equal(Object.keys(a),Object.keys(b)));functionPins[path]={};
  for(const n of Object.keys(a)){functionPins[path][n]={original:pin(a[n]),current:pin(b[n]),unchanged:a[n]===b[n]};if(path!=="prepare_rows.py"||n!=="main")ck("unchanged complete function: "+path+" / "+n,a[n]===b[n]);}
 }
 for(const d of D.unchanged_functions)ck("author unchanged function descriptor: "+d.path+" / "+d.name,!!functionPins[d.path][d.name]&&functionPins[d.path][d.name].unchanged&&equal(functionPins[d.path][d.name].current,descriptor(d)));
 for(const d of D.protected_files)ck("protected source or control body: "+d.path,equal(payloadPins[d.path],descriptor(d))&&f(d.path)===old(d.path));
 ck("exact original native helper",equal(payloadPins["successor_gate.py"],{bytes:29007,sha256:"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6",git_blob:"1168180f307e7f4dd05e81a8a07198923e75fbac"}));

 const input=obj("input.json"),oldInput=JSON.parse(old("input.json"));
 const scalar="P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar",physical="P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical",foundation="P196.Foundations.LychrelDigitSums";
 const scope={new_module_count:2,new_endpoint_count:2,new_native_processes:6,old_module_count:1,old_native_processes:0,project_import_closure_count:3};
 ck("unchanged two-module full2 six-stage scope",equal(P.scope,scope)&&equal(input.scope,scope)&&equal(B.scope,scope));
 ck("fresh dedicated R3 paths",P.directory==="research/checkpoints/serotine91-q5-nine-rows-r3-verification-20261224"&&P.branch==="research/serotine91-q5-nine-rows-r3-verify-20261224"&&P.workflow_path===".github/workflows/serotine91-q5-nine-rows-r3.yml");
 ck("inactive proposal uses actual f2a80 failure parent only",P.candidate===null&&P.proposed_primary_parent==="f2a80c2028ac6ea1f9fd0f2d96353f3f6e2a2d37"&&equal(P.proposed_additional_parents,[])&&!P.branch_created&&!P.workflow_installed&&!P.activated);
 ck("held independent current source packet and report exact",f("targets/ElevenFiveFourFiveNextScalar/SOURCE_PACKET.json")===refs.sourcePacket&&f("targets/ElevenFiveFourFiveNextScalar/support_source_review.json")===refs.sourceReview);
 const sp=JSON.parse(refs.sourcePacket),review=JSON.parse(refs.sourceReview);
 ck("exact independently reviewed current source packet",pin(refs.sourcePacket).git_blob==="50ffab3ed334e098336e62631a892f5d29823a81"&&pin(refs.sourceReview).git_blob==="168c537c5495f10c8b39ee77402bed709410fbfd"&&equal(review.packet,pin(refs.sourcePacket)));
 ck("R3 review status and completed scope",review.status==="PASS_PRIVATE_CLASSIFIER_REFACTOR_FULL1_UNCHANGED_NATIVE_PENDING"&&review.check_count===115&&review.mathematical_finding_count===16&&review.public_statement_unchanged&&review.public_proof_unchanged&&review.full_audit_unchanged&&review.correction_requested===false);
 const sourceOrigin={kind:"EXACT_R3_SOURCE_PACKET_WITH_INDEPENDENT_PRIVATE_PROOF_AND_FULL1_REVIEW",packet_blob:pin(refs.sourcePacket).git_blob,packet_bytes:pin(refs.sourcePacket).bytes,packet_sha256:pin(refs.sourcePacket).sha256,review_blob:pin(refs.sourceReview).git_blob,review_bytes:pin(refs.sourceReview).bytes,review_sha256:pin(refs.sourceReview).sha256,source_blob:payloadPins["sources/ElevenFiveFourFiveNextScalar.lean.txt"].git_blob,audit_blob:payloadPins["audits/ElevenFiveFourFiveNextScalar.lean.txt"].git_blob,source_owner_commit:null};
 const expectedInput=JSON.parse(JSON.stringify(oldInput));
 expectedInput.expected_branch=P.branch;expectedInput.modules[0].source_sha256=review.source.sha256;expectedInput.modules[0].source_bytes=review.source.bytes;
 expectedInput.modules[0].source_origin=sourceOrigin;expectedInput.source_origins[scalar]=sourceOrigin;
 ck("complete input differs only in branch and scalar source authority",equal(expectedInput,input));
 ck("source authority repeated consistently",equal(input.source_origins,P.source_authorities)&&equal(input.modules[0].source_origin,sourceOrigin));
 ck("physical row completely unchanged",equal(input.modules[1],oldInput.modules[1]));
 ck("canonical project dependency order unchanged",equal(input.modules.map(r=>r.module),[scalar,physical])&&equal(input.modules.map(r=>r.imports),[[foundation],[scalar]]));
 const sourceBindings={};
 for(const[index,row]of input.modules.entries()){
  const short=row.module.split(".").at(-1),prefix="targets/"+short+"/",packetRaw=f(prefix+"SOURCE_PACKET.json"),reviewRaw=f(prefix+"support_source_review.json");
  const source=f("sources/"+short+".lean.txt"),audit=f(row.audit_path),packet=JSON.parse(packetRaw),rr=JSON.parse(reviewRaw),meta=obj(prefix+"ENDPOINTS.json");
  const sourceName=short+(index===0?".r3.lean.txt":".lean.txt");
  ck("current packet canonical source and full audit bodies: "+short,body(packet.files[sourceName])===source&&body(packet.files["ImportedAudit.lean.txt"])===audit);
  ck("row source and audit pins: "+short,pin(source).bytes===row.source_bytes&&pin(source).sha256===row.source_sha256&&pin(audit).bytes===row.audit_bytes&&pin(audit).sha256===row.audit_sha256);
  ck("actual independent review byte pins: "+short,equal(descriptor(rr.source),pin(source))&&equal(descriptor(rr.audit),pin(audit)));
  ck("actual immutable authority rows: "+short,row.source_origin.packet_blob===pin(packetRaw).git_blob&&row.source_origin.review_blob===pin(reviewRaw).git_blob&&row.source_origin.source_blob===pin(source).git_blob&&row.source_origin.audit_blob===pin(audit).git_blob&&row.original_source_commit===null&&row.source_origin.source_owner_commit===null);
  for(const key of ["module","endpoints","audit_print_names","audit_header","type_examples","audit_layout"])ck("complete full1 metadata remains exact: "+short+" / "+key,equal(row[key],meta[key]));
  const rendered=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
  ck("complete canonical audit renderer: "+short,rendered===audit&&row.endpoints.length===1&&row.type_examples.length===1&&row.audit_layout==="batched");
  const printed=row.audit_print_names[0],endpoint=row.endpoints[0];
  ck("actual printed axiom name resolves to public endpoint: "+short,printed===endpoint||(endpoint==="P196.Direct196Nongrowth."+printed&&row.audit_header.includes("\nopen P196.Direct196Nongrowth\n")));
  ck("source literal project imports: "+short,equal([...source.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].split(/\s+/)),row.imports));
  ck("current source and audit have no admitted declarations",!/(^|\s)(sorry|admit|native_decide)(\s|$)|^\s*(private\s+)?axiom\s/m.test(source+"\n"+audit));
  if(index===0)ck("actual R3 review full audit guard",rr.full_imported_audit===audit&&"theorem following_nine_rows\n"+rr.reviewed_public_type===obj("history/scalar_original_source_review.json").reviewed_public_type);
  else ck("unchanged physical full1 source review",rr.status==="PASS_SOURCE_API_FULL1_NO_NATIVE"&&rr.check_count===72&&rr.full_imported_type===row.type_examples[0]);
  sourceBindings[row.module]={source:pin(source),audit:pin(audit),packet:pin(packetRaw),review:pin(reviewRaw),endpoints:row.endpoints,full_imported_types:row.type_examples};
 }
 const originalReview=obj("history/scalar_original_source_review.json");
 ck("original scalar review remains independently pinned",pin(f("history/scalar_original_source_review.json")).git_blob==="1ec7e37d863c1a1015ce248a23644720831205b7"&&originalReview.status==="PASS_SOURCE_API_FULL1_NO_NATIVE"&&originalReview.check_count===52&&originalReview.full_imported_type===input.modules[0].type_examples[0]);
 const currentMetadata=obj("targets/ElevenFiveFourFiveNextScalar/SOURCE_ENDPOINT_METADATA.json");
 ck("separate current source metadata binds R3 bytes and unchanged endpoint",equal(currentMetadata.source,review.source)&&equal(currentMetadata.audit,review.audit)&&currentMetadata.module===scalar&&currentMetadata.endpoints[0].name===input.modules[0].endpoints[0]&&currentMetadata.endpoints[0].type===review.reviewed_public_type&&currentMetadata.endpoints[0].expanded_type===review.expanded_public_type);
 ck("actual source review binding guard text installed",equal(obj("R3_SOURCE_REVIEW_BINDING.json"),P.source_review_binding)&&f("prepare_rows.py").includes(P.source_review_binding.python_review_guard)&&equal(P.source_review_binding.review_pin,pin(refs.sourceReview)));
 ck("existing full metadata protected independently of current source identity",f("targets/ElevenFiveFourFiveNextScalar/ENDPOINTS.json")===old("targets/ElevenFiveFourFiveNextScalar/ENDPOINTS.json")&&f("audits/ElevenFiveFourFiveNextScalar.lean.txt")===old("audits/ElevenFiveFourFiveNextScalar.lean.txt"));
 const origin=obj("FOUNDATION_ORIGIN.json");
 const expectedFoundation={
 ".lean":{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"},
 ".olean":{bytes:13922984,sha256:"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4",git_blob:"63f80c5d3211e3835241337b7622593246519fb3"},
 ".trace":{bytes:24198,sha256:"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea",git_blob:"13b62a10abdbdb59c2e643241577588be9d7c70a"}
 };
 ck("exact sole accepted Foundation identity",equal(Object.keys(input.dependencies),[foundation])&&equal(input.dependencies[foundation],origin.accepted_identity)&&f("FOUNDATION_ORIGIN.json")===old("FOUNDATION_ORIGIN.json"));
 ck("original Foundation carrier and acceptance record retained",origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&origin.root_acceptance_checkpoint==="1db26a67b36cd7574f89e80ca87987c8748c6426");
 ck("already-held original Foundation source bytes",equal(pin(refs.foundationSource),expectedFoundation[".lean"]));
 for(const suffix of [".lean",".olean",".trace"]){const d=origin.material[suffix];ck("original copied Foundation descriptor: "+suffix,equal(descriptor(d),expectedFoundation[suffix])&&d.commit===origin.carrier&&d.path===origin.original_report_root+"/actual-files/P196/Foundations/LychrelDigitSums"+suffix&&d.encoding==="raw");}
 const copied=[".lean",".olean",".trace"].map(suffix=>({suffix,...expectedFoundation[suffix]}));
 const copyReceipt=json({status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0});
 function prepared(packet){const ff=n=>body(packet.files[n]),input=JSON.parse(ff("input.json")),staged={};const stage=(n,t)=>{const h=pin(t);staged[n]={bytes:h.bytes,sha256:h.sha256};};
  for(const n of ["q5_nine_rows_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])stage(n,ff(n));
  for(const row of input.modules){const short=row.module.split(".").at(-1);stage("work/"+row.module.replaceAll(".","/")+".lean",ff("sources/"+short+".lean.txt"));stage(row.audit_path,ff(row.audit_path));for(const n of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"])stage("provenance/targets/"+short+"/"+n,ff("targets/"+short+"/"+n));}
  for(const suffix of [".lean",".olean",".trace"])staged["work/P196/Foundations/LychrelDigitSums"+suffix]={bytes:expectedFoundation[suffix].bytes,sha256:expectedFoundation[suffix].sha256};
  for(const n of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+n,ff(n));stage("provenance/FOUNDATION_COPY_RECEIPT.json",copyReceipt);
  const files=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
  return{schema:"p196-r91-q5-nine-rows-control-v1",status:input.status,modules:input.modules,dependencies:input.dependencies,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files};
 }
 const control=prepared(P),baselineControl=prepared(B),controlText=json(control);
 ck("independently reconstructed exact current prepared control",controlText===f("PREPARED_CONTROL_REPRODUCED.json")&&equal(pin(controlText),P.expected_prepared_control)&&pin(controlText).sha256==="13cbe9dbafbcbf1ef4ded306af3d974da44bb2773844823e80ad5a1e47bfd319");
 ck("independently reconstructed exact prior R2 prepared control",json(baselineControl)===old("PREPARED_CONTROL_REPRODUCED.json")&&pin(json(baselineControl)).sha256==="0129862c1ab95b6126d25c2a85519a8b576c3f9b6943764fadc8ba2dc38a9a5c");
 ck("complete twenty-file current staging map",Object.keys(control.files).length===20&&equal(control.files,obj("PREPARATION_FILE_MAP.json").files));
 ck("exact copied Foundation receipt",pin(copyReceipt).bytes===893&&pin(copyReceipt).sha256==="ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14");
 ck("toolchain checker runtime and no pending placeholder",!controlText.includes("PENDING")&&equal(control.runtime,baselineControl.runtime)&&control.toolchain==="leanprover/lean4:v4.19.0"&&control.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");

 const failurePins={};
 for(const[n,expected]of [
 ["history/failures/R0_COMPLETE_FAILURE_CUSTODY.json",{bytes:473828,sha256:"59f692aaa979cbc23b6a568d77a63a7e4cd4b9e65a80e0f255a8da10a8faca1c",git_blob:"69e70438e6ae196f1e1567c641f43e8366455eff"}],
 ["history/failures/R1_COMPLETE_FAILURE_CUSTODY.json",{bytes:485852,sha256:"17590a97b1329156a5f2eec5a871c5506011f446e0389b14cd34450ce8d24b18",git_blob:"f09389d7db03a154c953311551a8aa988050839a"}],
 ["history/failures/R2_COMPLETE_FAILURE_CUSTODY.json",{bytes:378583,sha256:"7cd8825d56c8007225e213e11e2dc5e8a284d41ca217d20a16e5e38944dd8ef5",git_blob:"4257044c1f08d026ff0a929d3107fbcab1319a91"}],
 ["history/failures/R2_PREPARATION_METADATA_FAILURE.log",{bytes:36767,sha256:"180bd27276c1ad9581ef3a818f55d3352f852c2a14152e3214358c3fbbecff8f",git_blob:"6cc051b8e6c98354c26908cb9f0967341c099d98"}]
 ]){failurePins[n]=pin(f(n));ck("whole immutable original failure body: "+n,equal(failurePins[n],expected));}
 ck("new R2 original failure matches reviewed source custody",f("history/failures/R2_COMPLETE_FAILURE_CUSTODY.json")===body(sp.files["history/R2_COMPLETE_FAILURE_CUSTODY.json"]));
 const failure=obj("history/failures/R2_COMPLETE_FAILURE_CUSTODY.json"),failureBinding=failure.binding;
 for(const[n,d]of Object.entries(failure.files))ck("embedded R2 custody file pin: "+n,equal(pin(body(d)),descriptor(d)));
 for(const[n,d]of Object.entries(failure.original))ck("embedded exact original R2 member pin: "+n,equal(pin(body(d)),descriptor(d)));
 ck("original R2 complete inventory remains 27 present and 19 absent",Object.keys(failure.original).length===27&&Object.keys(failure.original_absent_members).length===19&&failure.original_inventory.members.length===46);
 ck("actual R2 candidate/run/job bound",failureBinding.candidate===P.proposed_primary_parent&&failureBinding.run===51909382398&&failureBinding.job===160490909367&&failureBinding.attempt===1);
 ck("literal original OOM and no inferred location",failureBinding.literal_diagnostic==="INTERNAL PANIC: out of memory\n"&&failureBinding.missing_declaration_position===true&&failureBinding.claimed_failure_location===null&&failureBinding.compile.exit_code===1&&failureBinding.compile.status==="FAIL");
 ck("one original new compile no accepted prefix",failureBinding.new_native_executions===1&&failureBinding.old_native_executions===0&&equal(failureBinding.accepted_prefix,[])&&equal(failure.accepted_prefix,[]));
 ck("prior original collection counters preserved",failure.original_log_acquisitions===1&&failure.original_archive_acquisitions===0);
 ck("R2 original prepare control validates independent data model",body(failure.original["r91-q5-nine-rows-r2-prepare/packet/control.json"])===json(baselineControl));
 ck("R2 original copy receipt validates copy-only model",body(failure.original["r91-q5-nine-rows-r2-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"])===copyReceipt);
 const repair=obj("R3_REPAIR.json");
 ck("R3 repair records all original failure kinds without invented location",repair.failure_r0.kind==="DETERMINISTIC_FOUR_MILLION_HEARTBEAT_TIMEOUT"&&repair.failure_r1.kind==="LITERAL_OOM_WITHOUT_DECLARATION_LOCATION"&&repair.failure_r2_native.kind==="LITERAL_OOM_WITHOUT_DECLARATION_LOCATION"&&repair.source_oom_location_claimed===null&&repair.source_performance_verified===false);
 ck("preparation-only failure kept distinct from native failures",repair.failure_r2_preparation.new_native_processes===0&&repair.failure_r2_preparation.original_source_unchanged===true&&repair.failure_r2_preparation.kind==="ROOT_METADATA_PLACEMENT_OUTSIDE_STRICT_PAYLOAD_CORRECTED_SEPARATELY");
 const prep=f("prepare_rows.py"),driver=f("q5_nine_rows_gate.py"),stage=f("successor_gate.py");
 ck("strict exact payload membership guard remains",prep.includes("==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs'"));
 ck("source packet and review remain immutable paired authorities",prep.includes("require((pin(raw_packet)['git_blob'],pin(raw_review)['git_blob'])==AUTHORITIES[row['module']]"));
 ck("original full1 type and literal example checked at prepare",prep.includes("prior['full_imported_type']==row['type_examples'][0]")&&prep.includes('prior[\'reviewed_public_type\']==("theorem following_nine_rows\\n"+review["reviewed_public_type"])'));
 ck("no reviewed source can bypass runtime lexical guard",prep.includes("engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])")&&driver.includes('h.validate_source(body, policy, row["imports"])'));
 ck("new source objects absent before native",driver.includes('h.require(not (packet / rel).with_suffix(".olean").exists(), "New object present before execution")')&&driver.includes('h.require(not obj.exists(), "New target object must be absent")'));
 ck("old compilation/replay explicitly zero",driver.includes('h.require(control["dependency_compilations"] == control["dependency_replays"] == 0')&&driver.includes('"dependency_compilations": 0, "dependency_replays": 0'));
 ck("strict compile same-object checker replay and full audit commands unchanged",driver.includes('[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]')&&driver.includes('h.run_stage("replay", [checker, "-v", current]')&&driver.includes('[compiler, "-DwarningAsError=true", "-j1", str(audit)]')&&driver.includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")'));
 ck("same native thread and original fixed limits",driver.includes('LEAN_NUM_THREADS="1"')&&stage.includes('MEMORY = 8 * 1024**3')&&stage.includes('SECONDS = 1200')&&equal(failureBinding.compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}));
 ck("unchanged 4m source and full audit heartbeats",f("sources/ElevenFiveFourFiveNextScalar.lean.txt").includes("set_option maxHeartbeats 4000000")&&f("audits/ElevenFiveFourFiveNextScalar.lean.txt").includes("set_option maxHeartbeats 4000000"));
 ck("new physical target uses same accepted in-run scalar",driver.includes('"accepted_prior_targets": [')&&driver.includes('"object_sha256": item["object_sha256"]')&&driver.indexOf("accepted.append(item)")>driver.indexOf('h.parse_axioms'));
 ck("exact six process success and partial failure custody",driver.includes('h.require(h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required")')&&driver.includes('"accepted_modules": accepted')&&driver.includes('"scope": "Only separately completed module results retain acceptance"'));
 const template=f("workflow.template.yml"),workflow=template.replaceAll("__PAYLOAD_MANIFEST_SHA256__",P.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P.expected_prepared_control.sha256);
 ck("exact rendered workflow pins and bytes",workflow===P.workflow.content&&equal(pin(workflow),descriptor(P.workflow))&&pin(workflow).bytes===4790&&pin(workflow).sha256==="e143502daab595fa5c5974eca178cbc2a01450b2071cb2b6580d7d4262884487");
 ck("rendered dedicated workflow has no unresolved or old execution path",!workflow.includes("__PAYLOAD_")&&!workflow.includes("__PREPARED_")&&!workflow.includes("r91-q5-nine-rows-r2-")&&workflow.includes(P.directory)&&workflow.includes(P.branch)&&workflow.includes(P.workflow_path));
 ck("read-only workflow permissions and explicit bash retained",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&workflow.includes("defaults:\n  run:\n    shell: bash\n")&&!workflow.includes("contents: write"));
 ck("unchanged runtime artifact and narrow destination",workflow.includes("/actions/artifacts/17786433755/zip")&&workflow.includes("sudo mkdir -p /workspace/scratch/ffba608bf883")&&workflow.includes('sudo chown "$USER" /workspace/scratch/ffba608bf883'));
 ck("hosted prepare and no-native preflight precede runtime and native",workflow.indexOf("--prepare-only")<workflow.indexOf("id: runtime")&&workflow.indexOf("id: runtime")<workflow.indexOf("id: native")&&workflow.includes("timeout-minutes: 210")&&workflow.includes("cancel-in-progress: false"));
 ck("finalize original outcomes export and upload on failure",workflow.split("if: always()").length-1===3&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&workflow.includes("if-no-files-found: warn"));
 ck("data-only bounded console exporter retained",f("export_console_evidence.py").includes('CHUNK_BYTES = 32768')&&f("export_console_evidence.py").includes('MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024')&&f("export_console_evidence.py").includes('MAX_CONSOLE_BYTES = 36 * 1024 * 1024'));
 ck("strict payload exclusion note explicit",P.strict_payload_note==="Root review, Root binding and publication records must be outside the exact payload directory.");
 function computeTree(files){
  const root={dirs:{},leaves:{}},trees=[];
  for(const[n,d]of Object.entries(files)){const a=n.split("/"),leaf=a.pop();let cur=root;for(const s of a)cur=cur.dirs[s]||(cur.dirs[s]={dirs:{},leaves:{}});cur.leaves[leaf]=pin(body(d));}
  function visit(node,path){const entries=Object.entries(node.leaves).map(([name,h])=>({name,mode:"100644",type:"blob",sha:h.git_blob,bytes:h.bytes}));
   for(const[name,n]of Object.entries(node.dirs))entries.push({name,mode:"40000",type:"tree",sha:visit(n,path?path+"/"+name:name)});
   entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
   const bytes=[];for(const e of entries){bytes.push(...utf8(e.mode+" "+e.name+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
   const h=sha1([...utf8("tree "+bytes.length+"\0"),...bytes]);trees.push({path,sha:h,entries});return h;
  }
  return{root:visit(root,""),file_count:Object.keys(files).length,tree_count:trees.length,trees};
 }
 const tree=computeTree(P.files);
 ck("independently reconstructed full binary payload tree",tree.root==="d4c478e88e2e24962240ad68941584a1f1358809"&&tree.root===P.tree.root&&tree.file_count===81&&tree.tree_count===16);
 for(const t of tree.trees)ck("exact full binary subtree: "+(t.path||"/"),equal(t,P.tree.trees.find(x=>x.path===t.path)));
 ck("author builder immutable bytes only",equal(pin(f("build_scalar_r3.js")),descriptor(P.builder))&&P.builder.git_blob==="845068e4e2d9c3bddfb017247453b4de9b2cf242");
 const transfer=JSON.parse(refs.transferManifest);
 ck("bounded transfer manifest exact",pin(refs.transferManifest).git_blob==="883dd5d115cbd00770ce2562ccad606969753592"&&equal(transfer.complete,pin(packetText)));
 for(const[i,part]of refs.transferParts.entries())ck("exact retained transfer part "+(i+1),equal(pin(part),descriptor(transfer.parts[i])));
 ck("lossless original packet reassembly",refs.transferParts.join("")===packetText);
 ck("no source/controller native or provider/ref claims",P.native_executions===0&&P.old_native_executions===0&&P.provider_proof_archives_acquired===0&&P.provider_log_acquisitions===0&&D.python_execution===false);
 ck("model limitations accurate",obj("PREPARATION_FILE_MAP.json").generated_preparer_executed===false&&obj("PREPARATION_FILE_MAP.json").generated_driver_executed===false&&obj("PREPARATION_FILE_MAP.json").original_foundation_bytes_reacquired===false);
 findings.push(
 {topic:"Full raw baseline custody",result:"All81 current bodies are independently hashed. All58 original R2 bodies survive exactly, including16 changed current paths whose previous raw versions remain under history;42 remain identical,23 are added,none deleted."},
 {topic:"Complete executable delta",result:"Nineteen specified recipes reconstruct and reverse every changed control/workflow byte:6 preparer,3 driver constants,2 exporter,1 recorder,7 workflow replacements. No hidden executable change remains."},
 {topic:"Native implementation retained",result:"The driver main and all other top-level driver functions are byte-identical to reviewed R2. The29007-byte original native helper, runtime hydrator and source policy remain exact; no resource limit, process count or axiom guard is weakened."},
 {topic:"Current R3 authority",result:"The scalar source is12953/20f8f201 from exact50ffab3 packet. The preparer binds actual Support report168c537c,115 checks/16 findings and full audit. Its source filename changes only to the genuine .r3.lean.txt entry."},
 {topic:"Public statement validation",result:"The new review and exact original scalar full1 report1ec7e37d agree through the fixed theorem-name prefix. The original complete example and literal expanded audit remain unchanged. Current source metadata is separately pinned; historical ENDPOINTS bytes supply the unchanged API."},
 {topic:"Physical target and ordering",result:"The complete physical source, review, public statement and full audit are unchanged. It imports the scalar, is blocked unless that target completes all three native stages, and reuses exactly that in-run object."},
 {topic:"Complete staged-control reconstruction",result:"An independent pure-data model reconstructs the20-file staged map and exact14285-byte control13cbe9db. The same model reproduces the genuine R2 prepared control and893-byte original Foundation-copy receipt from retained original custody."},
 {topic:"Old Foundation copy-only boundary",result:"The sole old semantic dependency remains the accepted Foundation source/object/trace from carrier17b2cf7b. Its original descriptors, accepted key and context are unchanged. No old compiler or checker invocation is added."},
 {topic:"Exact scope",result:"The scope remains2 new modules,2 complete endpoint audits,6 new stages,1 old module with0 old native processes and reachable project closure3."},
 {topic:"Workflow binding",result:"The4790-byte rendered workflowe143502d names the fresh R3 branch and exact manifestfe842712/control13cbe9db. It retains explicit bash, read-only permissions, pinned actions, mandatory hosted preparation/preflight and failure-preserving exporter/upload steps."},
 {topic:"Payload placement",result:"Strict membership is81 exact files including the manifest. Root review, publication and activation metadata must be placed outside the payload. The original metadata-placement failure is preserved separately from native failures."},
 {topic:"Original native failure histories",result:"Complete R0 heartbeat-timeout, R1 unlocalized OOM and R2 unlocalized OOM custody are retained. The R2 original contains27 present/19 absent members, one failed new compile, no accepted prefix and no old native. No declaration location or performance conclusion is inferred."},
 {topic:"Evidence exporter",result:"The exporter body/functions and bounded literal allowlist remain unchanged except the R3 prefix. It records originals for later sole-owner intake and makes no acceptance claim."},
 {topic:"Prepared versus executed state",result:"The original prepare-only snapshot reports0 processes while its later compile receipt records the actual failed new process. Current R3 data checks have not executed the preparer, Python driver, Lean or checker."},
 {topic:"Independent review role",result:"The frozen proposal records the earlier planned Root independent-review role. This report supplies Support's delegated independent proposal review externally; Root still owns concrete candidate binding and final activation. The packet is not edited to rewrite its historical preparation statement."},
 {topic:"Binary tree and full transfer",result:"All81 leaves and16 trees reproduce d4c478e8. Three independently pinned UTF-8 transfer parts reassemble the original6546486-byte proposal exactly after two whole-blob transport errors; no controller bytes were changed to facilitate transfer."},
 {topic:"Activation boundary",result:"The proposal has no candidate, created branch or installed workflow. The sole proposed parent is actual failed f2a80c20. Root must bind the eventual candidate, ordered parents, whole paths, rendered workflow and fresh branch state before activation."},
 {topic:"Limitations",result:"This is source/data/control review only. Hosted Python preparation and preflight remain mandatory. No native success, speedup, mathematical acceptance, global orbit occurrence or old-proof execution is claimed."}
 );
 return{schema:"p196-independent-q5-scalar-r3-controller-review-v1",status:"PASS_INDEPENDENT_NARROW_R3_CONTROLLER_PROPOSAL_NATIVE_PENDING",reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",activation_owner:"/root",proposal:pin(packetText),transfer_manifest:pin(refs.transferManifest),baseline:pin(baselineText),prior_independent_review:pin(refs.baselineReview),repository:P.repository,directory:P.directory,branch:P.branch,workflow_path:P.workflow_path,proposed_primary_parent:P.proposed_primary_parent,candidate:null,scope,source_bindings:sourceBindings,manifest:pin(f("payload_manifest.json")),prepared_control:pin(controlText),workflow:pin(workflow),payload_subtree:tree.root,payload_trees:tree.trees,payload_file_pins:payloadPins,exact_delta:{changed,unchanged,added,removed,recipes},python_function_spans:functionPins,preserved_failure_file_pins:failurePins,check_count:checks.length,checks,finding_count:findings.length,findings,execution:{javascript_data_checks:true,author_builder_executed:false,python_execution:false,host_calls:0,native_processes:0,old_native_processes:0,provider_log_acquisitions:0,provider_archive_acquisitions:0,ref_mutations:0},limitations:["Hosted Python preparation and prepare-only preflight are mandatory and not executed by this review.","Root must bind the actual candidate/parents/tree/installed workflow and fresh dedicated-branch activation separately.","Root metadata stays outside the exact81-file payload.","No speedup, native success, accepted prefix or mathematical acceptance is claimed."]};
}
