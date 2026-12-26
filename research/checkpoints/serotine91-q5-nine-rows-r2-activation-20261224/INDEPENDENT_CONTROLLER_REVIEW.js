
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

function reviewScalarR2Controller(packetText, baselineText, refs) {
 const P=JSON.parse(packetText),B=JSON.parse(baselineText);
 const checks=[],findings=[],ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name);};
 const body=x=>typeof x==="string"?x:x.content;
 const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const json=x=>JSON.stringify(x,null,2)+"\n";
 const equal=(a,b)=>canon(a)===canon(b);
 const f=n=>body(P.files[n]),old=n=>body(B.files[n]),obj=n=>JSON.parse(f(n));
 ck("complete R2 proposal identity",equal(pin(packetText),{bytes:3572206,sha256:"a3447c325a00fba48ff730ee1e7793352c3b8c29185bdcb24da9ac09ce0e5188",git_blob:"6028aeff66437f163324684f362d57094fe3c7ca"}));
 ck("complete independently reviewed R1 baseline",equal(pin(baselineText),{bytes:1462737,sha256:"be12850f286d08488f1dc389b82b4deab97e0f4ec9688ef4722fcde1614d86f3",git_blob:"52f35a855a7fc9ed449614a1c3d1032423e8dcae"}));
 ck("held R1 independent controller review",pin(refs.baselineReview).git_blob==="62b8514cc7c3bcf46c0cd7434640a06476f2175f");
 ck("58 current files and 37 baseline files",P.payload_file_count===58&&Object.keys(P.files).length===58&&Object.keys(B.files).length===37);
 for(const[n,d]of Object.entries(P.files)){
  ck("safe and exact current raw member: "+n,!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(s=>!s||s==="."||s==="..")&&equal(pin(body(d)),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}));
 }
 const preservation=obj("BASELINE_PRESERVATION.json");
 ck("baseline preservation identity and full membership",equal(preservation.baseline,pin(baselineText))&&preservation.original_file_count===37&&equal(Object.keys(preservation.mapping).sort(),Object.keys(B.files).sort()));
 ck("top-level preservation map exact",equal(P.baseline_preservation,preservation.mapping));
 for(const[n,d]of Object.entries(B.files)){const loc=preservation.mapping[n];ck("complete original body retained: "+n,!!loc&&f(loc.current_path)===body(d)&&equal({bytes:loc.bytes,sha256:loc.sha256,git_blob:loc.git_blob},pin(body(d))));}
 const changed=Object.keys(B.files).filter(n=>f(n)!==old(n)).sort();
 const unchanged=Object.keys(B.files).filter(n=>f(n)===old(n)).sort();
 const added=Object.keys(P.files).filter(n=>!B.files[n]).sort();
 const expectedChanged=["sources/ElevenFiveFourFiveNextScalar.lean.txt","targets/ElevenFiveFourFiveNextScalar/SOURCE_PACKET.json","targets/ElevenFiveFourFiveNextScalar/support_source_review.json","input.json","prepare_rows.py","q5_nine_rows_gate.py","workflow.template.yml","save_job_outcomes.py","export_console_evidence.py","PREPARED_CONTROL_REPRODUCED.json","PREPARATION_FILE_MAP.json","CONTROLLER_DERIVATION.json","README.md","AUTHOR_STATIC_CHECKS.json","payload_manifest.json"].sort();
 ck("exact fifteen modified baseline paths",equal(changed,expectedChanged));
 ck("twenty-two baseline paths remain byte identical",unchanged.length===22);
 ck("no removed baseline path and twenty-one added custody paths",Object.keys(B.files).every(n=>n in P.files)&&added.length===21);
 const manifest=obj("payload_manifest.json");
 ck("manifest schema and exact 57-member set",manifest.schema==="p196-q5-nine-rows-payload-v1"&&equal(Object.keys(manifest.files).sort(),Object.keys(P.files).filter(n=>n!=="payload_manifest.json").sort()));
 for(const[n,d]of Object.entries(manifest.files)){const h=pin(f(n));ck("manifest raw identity: "+n,equal(d,{bytes:h.bytes,sha256:h.sha256}));}
 ck("manifest whole identity",equal(P.manifest,pin(f("payload_manifest.json")))&&P.manifest.sha256==="d9ef18fdbb9de722528a910ff9b2c8192e97ae0becee2db70518488c16c7c4c7");
 const D=obj("CONTROLLER_DERIVATION.json");
 const sourceBlob="76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4",reviewBlob="33aed5a6765dc7ad013cbf913ca5e1d1f414cbe0";

 const expectedRecipes=[
  ["prepare_rows.py",B.directory,P.directory,1],
  ["prepare_rows.py",B.branch,P.branch,1],
  ["prepare_rows.py","5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2",sourceBlob,1],
  ["prepare_rows.py","fe9e02e6b7867920c170389461f2bbeadd214f55",reviewBlob,1],
  ["prepare_rows.py","            require(file_body(packet['files'][short+'.lean.txt']).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')","            source_name=short+('.r2.lean.txt' if index == 0 else '.lean.txt')\n            require(file_body(packet['files'][source_name]).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')",1],
  ["prepare_rows.py","                require(review['status']=='PASS_SOURCE_DELTA_API_MATH_NATIVE_PENDING' and review['check_count']==52 and review['mathematical_finding_count']==13 and review['full_imported_audit']==audit.decode(),'Exact repaired scalar review scope differs')","                require(review['status']=='PASS_EXACT_TWO_PROOF_EDITS_PUBLIC_FULL1_UNCHANGED_NATIVE_PENDING' and review['check_count']==97 and review['mathematical_finding_count']==13 and review['full_imported_audit']==audit.decode(),'Exact repaired scalar R2 review scope differs')",1],
  ["prepare_rows.py","prior['reviewed_public_type']==review['reviewed_public_type']","prior['reviewed_public_type']==(\"theorem following_nine_rows\\n\"+review[\"reviewed_public_type\"])",1],
  ["q5_nine_rows_gate.py",B.branch,P.branch,1],
  ["q5_nine_rows_gate.py","5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2",sourceBlob,1],
  ["q5_nine_rows_gate.py","fe9e02e6b7867920c170389461f2bbeadd214f55",reviewBlob,1],
  ["export_console_evidence.py","r91-q5-nine-rows-r1-","r91-q5-nine-rows-r2-",46],
  ["export_console_evidence.py","P196_R91_Q5_NINE_ROWS_R1_BYTES_V1","P196_R91_Q5_NINE_ROWS_R2_BYTES_V1",1],
  ["save_job_outcomes.py","p196-q5-nine-rows-r1-original-job-outcomes-v1","p196-q5-nine-rows-r2-original-job-outcomes-v1",1],
  ["workflow.template.yml",B.directory,P.directory,5],
  ["workflow.template.yml",B.branch,P.branch,1],
  ["workflow.template.yml",B.workflow_path,P.workflow_path,1],
  ["workflow.template.yml","r91-q5-nine-rows-r1-","r91-q5-nine-rows-r2-",25],
  ["workflow.template.yml","group: serotine91-q5-nine-rows-r1","group: serotine91-q5-nine-rows-r2",1],
  ["workflow.template.yml","name: serotine91-q5-nine-rows-r1-"+String.fromCharCode(36)+"{{","name: serotine91-q5-nine-rows-r2-"+String.fromCharCode(36)+"{{",1],
  ["workflow.template.yml","name: Serotine91 Q5 Nine Row Scalar R1 and Physical","name: Serotine91 Q5 Nine Row Scalar R2 and Physical",1]
 ].map(([path,from,to,count])=>({path,from,to,count}));
 ck("complete twenty exact executable recipes",equal(D.changes,expectedRecipes));
 const count=(s,t)=>s.split(t).length-1;
 for(const path of [...new Set(expectedRecipes.map(x=>x.path))]){
  const recipes=expectedRecipes.filter(x=>x.path===path);let forward=old(path),reverse=f(path);
  for(const r of recipes){ck("exact forward multiplicity: "+path+" / "+r.from.slice(0,55),count(forward,r.from)===r.count);forward=forward.split(r.from).join(r.to);}
  ck("complete executable forward reconstruction: "+path,forward===f(path));
  for(const r of recipes.slice().reverse()){ck("exact inverse multiplicity: "+path+" / "+r.to.slice(0,55),count(reverse,r.to)===r.count);reverse=reverse.split(r.to).join(r.from);}
  ck("complete executable inverse reconstruction: "+path,reverse===old(path));
 }
 const functions=s=>{const hits=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(hits.map((x,i)=>{const at=s.indexOf("\nif __name__",x.index);return[x[1],s.slice(x.index,i+1<hits.length?hits[i+1].index:at>0?at:s.length)];}));};
 const functionPins={};
 for(const path of ["q5_nine_rows_gate.py","prepare_rows.py","export_console_evidence.py"]){
  const a=functions(old(path)),b=functions(f(path));ck("same top-level function inventory: "+path,equal(Object.keys(a),Object.keys(b)));
  functionPins[path]={};
  for(const n of Object.keys(a)){functionPins[path][n]={original:pin(a[n]),current:pin(b[n]),unchanged:a[n]===b[n]};if(path!=="prepare_rows.py"||n!=="main")ck("unchanged complete function: "+path+" / "+n,a[n]===b[n]);}
 }
 for(const d of D.protected_files)ck("protected bytes remain exact: "+d.path,equal(pin(f(d.path)),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob})&&f(d.path)===old(d.path));
 ck("unchanged native helper identity",pin(f("successor_gate.py")).bytes===29007&&pin(f("successor_gate.py")).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 const input=obj("input.json"),oldInput=JSON.parse(old("input.json"));
 const scalar="P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar",physical="P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical",foundation="P196.Foundations.LychrelDigitSums";
 const scope={new_module_count:2,new_endpoint_count:2,new_native_processes:6,old_module_count:1,old_native_processes:0,project_import_closure_count:3};
 ck("exact two/full2/six-stage/old1-zero/closure3 scope",equal(P.scope,scope)&&equal(input.scope,scope)&&equal(B.scope,scope));
 ck("exact new isolated branch paths",P.directory==="research/checkpoints/serotine91-q5-nine-rows-r2-verification-20261224"&&P.branch==="research/serotine91-q5-nine-rows-r2-verify-20261224"&&P.workflow_path===".github/workflows/serotine91-q5-nine-rows-r2.yml");
 ck("inactive proposal and actual prior candidate parent",P.candidate===null&&P.proposed_primary_parent==="ff046bcb165d6ea0e86ea4065ea77744e1473414"&&equal(P.proposed_additional_parents,[])&&!P.branch_created&&!P.workflow_installed&&!P.activated);
 ck("current source and source-review exact held bytes",f("targets/ElevenFiveFourFiveNextScalar/SOURCE_PACKET.json")===refs.sourcePacket&&f("targets/ElevenFiveFourFiveNextScalar/support_source_review.json")===refs.sourceReview&&pin(refs.sourcePacket).git_blob===sourceBlob&&pin(refs.sourceReview).git_blob===reviewBlob);
 const sp=JSON.parse(refs.sourcePacket),sr=JSON.parse(refs.sourceReview),sb=body(sp.files["ElevenFiveFourFiveNextScalar.r2.lean.txt"]);
 ck("current source 5586 and audit exact",sb===f("sources/ElevenFiveFourFiveNextScalar.lean.txt")&&pin(sb).bytes===5586&&pin(sb).sha256==="97bbfbb023e36efde04df783c7056988641d0c38dfa9881606c946bc06e22001"&&body(sp.files["ImportedAudit.lean.txt"])===f("audits/ElevenFiveFourFiveNextScalar.lean.txt"));
 const sourceOrigin={kind:"EXACT_R2_SOURCE_PACKET_WITH_INDEPENDENT_DELTA_AND_FULL1_REVIEW",packet_blob:sourceBlob,packet_bytes:pin(refs.sourcePacket).bytes,packet_sha256:pin(refs.sourcePacket).sha256,review_blob:reviewBlob,review_bytes:pin(refs.sourceReview).bytes,review_sha256:pin(refs.sourceReview).sha256,source_blob:pin(sb).git_blob,audit_blob:pin(f("audits/ElevenFiveFourFiveNextScalar.lean.txt")).git_blob,source_owner_commit:null};
 ck("exact immutable source authority without invented owner",equal(input.source_origins[scalar],sourceOrigin)&&equal(P.source_authorities[scalar],sourceOrigin));
 const expectedInput=JSON.parse(JSON.stringify(oldInput));expectedInput.expected_branch=P.branch;expectedInput.modules[0].source_bytes=pin(sb).bytes;expectedInput.modules[0].source_sha256=pin(sb).sha256;expectedInput.modules[0].source_origin=sourceOrigin;expectedInput.source_origins[scalar]=sourceOrigin;
 ck("complete input differs only by branch and current scalar authority/source pins",json(expectedInput)===f("input.json"));
 ck("physical source authority unchanged",equal(input.source_origins[physical],oldInput.source_origins[physical]));

 const priorOriginal=obj("history/scalar_original_source_review.json"),binding=obj("R2_SOURCE_REVIEW_BINDING.json");
 ck("R2 review guard matches genuine source report",sr.status==="PASS_EXACT_TWO_PROOF_EDITS_PUBLIC_FULL1_UNCHANGED_NATIVE_PENDING"&&sr.check_count===97&&sr.mathematical_finding_count===13&&sr.full_imported_audit===f("audits/ElevenFiveFourFiveNextScalar.lean.txt"));
 ck("public type prefix correction is exact rather than normalization",priorOriginal.reviewed_public_type==="theorem following_nine_rows\n"+sr.reviewed_public_type&&priorOriginal.full_imported_type===input.modules[0].type_examples[0]);
 ck("original full1 source review remains distinct authority",pin(f("history/scalar_original_source_review.json")).git_blob==="1ec7e37d863c1a1015ce248a23644720831205b7"&&priorOriginal.status==="PASS_SOURCE_API_FULL1_NO_NATIVE"&&priorOriginal.check_count===52);
 ck("machine-readable source review binding exact",equal(binding.review_pin,pin(refs.sourceReview))&&binding.status===sr.status&&binding.check_count===97&&binding.math_count===13&&binding.public_type_prefix==="theorem following_nine_rows\n"&&f("prepare_rows.py").includes(binding.python_review_guard));
 const sourceBindings=[];
 for(let i=0;i<input.modules.length;i++){
  const row=input.modules[i],short=row.module.split(".").at(-1),pre="targets/"+short+"/",source=f("sources/"+short+".lean.txt"),audit=f(row.audit_path),m=obj(pre+"ENDPOINTS.json"),r=obj(pre+"support_source_review.json");
  ck("exact ordered module and own full1: "+short,row.module===[scalar,physical][i]&&row.endpoints.length===1&&row.type_examples.length===1&&row.audit_layout==="batched");
  ck("current source and audit identity: "+short,row.source_bytes===pin(source).bytes&&row.source_sha256===pin(source).sha256&&row.audit_bytes===pin(audit).bytes&&row.audit_sha256===pin(audit).sha256);
  ck("independent review binds full current source and audit: "+short,equal(r.source.bytes,pin(source).bytes)&&r.source.sha256===pin(source).sha256&&r.source.git_blob===pin(source).git_blob&&r.audit.bytes===pin(audit).bytes&&r.audit.sha256===pin(audit).sha256&&r.audit.git_blob===pin(audit).git_blob);
  ck("complete type metadata unchanged: "+short,["module","endpoints","audit_print_names","audit_header","type_examples","audit_layout"].every(k=>equal(row[k],m[k])));
  const prints=row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
  ck("native full audit renderer: "+short,audit===row.audit_header+row.type_examples.join("\n")+"\n"+prints);
  ck("canonical full audit renderer: "+short,audit===row.audit_header+row.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+prints);
  ck("literal full audit unchanged from R1: "+short,audit===old(row.audit_path));
  ck("exact print namespace resolution: "+short,row.audit_print_names[0]===row.endpoints[0]||(row.endpoints[0]==="P196.Direct196Nongrowth."+row.audit_print_names[0]&&row.audit_header.includes("\nopen P196.Direct196Nongrowth\n")));
  ck("project import closure: "+short,equal(row.imports,i===0?[foundation]:[scalar])&&equal(source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),row.imports));
  ck("current source is immutable packet-owned, no invented commit: "+short,row.original_source_commit===null&&equal(row.source_origin,input.source_origins[row.module]));
  ck("original public source limits unchanged: "+short,source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000"));
  sourceBindings.push({module:row.module,source:pin(source),audit:pin(audit),packet:pin(f(pre+"SOURCE_PACKET.json")),review:pin(f(pre+"support_source_review.json")),endpoints:row.endpoints,full_type_examples:1});
 }
 ck("unchanged physical complete row",equal(input.modules[1],oldInput.modules[1]));
 const origin=obj("FOUNDATION_ORIGIN.json");
 ck("exact accepted Foundation-only original identity",equal(Object.keys(input.dependencies),[foundation])&&equal(input.dependencies[foundation],origin.accepted_identity)&&f("FOUNDATION_ORIGIN.json")===old("FOUNDATION_ORIGIN.json"));
 ck("Foundation original carrier and acceptance locator",origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&origin.root_acceptance_checkpoint==="1db26a67b36cd7574f89e80ca87987c8748c6426");
 const expectedFoundation={
  ".lean":{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"},
  ".olean":{bytes:13922984,sha256:"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4",git_blob:"63f80c5d3211e3835241337b7622593246519fb3"},
  ".trace":{bytes:24198,sha256:"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea",git_blob:"13b62a10abdbdb59c2e643241577588be9d7c70a"}
 };
 ck("held accepted Foundation source bytes",equal(pin(refs.foundationSource),expectedFoundation[".lean"]));
 for(const suffix of [".lean",".olean",".trace"]){const d=origin.material[suffix];ck("exact original Foundation descriptor: "+suffix,equal({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob},expectedFoundation[suffix])&&d.commit===origin.carrier&&d.path===origin.original_report_root+"/actual-files/P196/Foundations/LychrelDigitSums"+suffix&&d.encoding==="raw");}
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
 ck("independent exact R2 prepared-control serialization",controlText===f("PREPARED_CONTROL_REPRODUCED.json")&&equal(pin(controlText),P.expected_prepared_control)&&P.expected_prepared_control.sha256==="0129862c1ab95b6126d25c2a85519a8b576c3f9b6943764fadc8ba2dc38a9a5c");
 ck("independent baseline prepared-control serialization",json(baselineControl)===old("PREPARED_CONTROL_REPRODUCED.json")&&pin(json(baselineControl)).sha256==="59c08f9d2b8b570025605eaed683828506065bedb64a478a9e44286d594c5a8a");
 ck("complete 20-file staged map",Object.keys(control.files).length===20&&equal(control.files,obj("PREPARATION_FILE_MAP.json").files));
 ck("exact 893-byte Foundation copy receipt",pin(copyReceipt).bytes===893&&pin(copyReceipt).sha256==="ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14");
 ck("no pending control placeholder",!controlText.includes("PENDING"));
 ck("runtime toolchain and checker context exact",equal(control.runtime,baselineControl.runtime)&&control.toolchain==="leanprover/lean4:v4.19.0"&&control.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");

 const F0=obj("history/failures/R0_COMPLETE_FAILURE_CUSTODY.json"),F1=obj("history/failures/R1_COMPLETE_FAILURE_CUSTODY.json");
 ck("complete original R0 custody blob",equal(pin(f("history/failures/R0_COMPLETE_FAILURE_CUSTODY.json")),{bytes:473828,sha256:"59f692aaa979cbc23b6a568d77a63a7e4cd4b9e65a80e0f255a8da10a8faca1c",git_blob:"69e70438e6ae196f1e1567c641f43e8366455eff"}));
 ck("complete original R1 custody blob",equal(pin(f("history/failures/R1_COMPLETE_FAILURE_CUSTODY.json")),{bytes:485852,sha256:"17590a97b1329156a5f2eec5a871c5506011f446e0389b14cd34450ce8d24b18",git_blob:"f09389d7db03a154c953311551a8aa988050839a"}));
 ck("R1 custody matches independently reviewed R2 source packet",f("history/failures/R1_COMPLETE_FAILURE_CUSTODY.json")===body(sp.files["history/R1_COMPLETE_FAILURE_CUSTODY.json"]));
 const failurePins={};
 for(const[label,d]of [["R0",F0],["R1",F1.decoded]]){
  ck(label+" retains exact 27 failure-projection files and 19 explicit absences",Object.keys(d.files).length===27&&Object.keys(d.statuses).length===19&&Object.values(d.statuses).every(x=>x.status==="ABSENT"));
  failurePins[label]={};
  for(const[n,r]of Object.entries(d.files)){const h=pin(r.text),dec=b64decode(r.base64_chunks.join(""));failurePins[label][n]=h;ck(label+" preserved exact failure member: "+n,h.bytes===r.bytes&&h.sha256===r.sha256&&dec.length===r.bytes&&sha256(dec)===r.sha256);}
 }
 ck("actual R1 prepared control reproduces independently",F1.decoded.files["r91-q5-nine-rows-r1-prepare/packet/control.json"].text===json(baselineControl));
 ck("actual R1 Foundation copy receipt reproduces independently",F1.decoded.files["r91-q5-nine-rows-r1-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].text===copyReceipt);
 ck("R0 timeout remains a distinct original",F0.binding.run===51898797312&&F0.binding.compile.seconds===417.927899204&&F0.binding.compile.exit_code===1&&F0.binding.raw_error.includes("maximum number of heartbeats (4000000)"));
 ck("R1 unlocalized OOM remains a distinct original",F1.root_binding.run===51903096082&&F1.root_binding.job===160470932308&&F1.root_binding.source_commit===P.proposed_primary_parent&&F1.root_binding.compile.seconds===359.35025857&&F1.root_binding.raw_error==="INTERNAL PANIC: out of memory\n"&&equal(F1.root_binding.accepted_prefix,[]));
 ck("original R1 current source and unchanged audit identities",F1.root_binding.compile.source_sha256===pin(old("sources/ElevenFiveFourFiveNextScalar.lean.txt")).sha256&&F1.root_binding.compile.audit_source_sha256===pin(f("audits/ElevenFiveFourFiveNextScalar.lean.txt")).sha256);
 ck("original R1 no source location assigned",P.source_repair.original_error_location===null&&P.source_repair.performance_improvement_verified===false);
 ck("original resource caps retained",equal(F1.root_binding.compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&equal(F0.binding.compile.limits,F1.root_binding.compile.limits));
 const driver=f(P.driver),prepare=f("prepare_rows.py"),exporter=f("export_console_evidence.py");
 ck("preparer guards full membership manifest and final control",prepare.includes("set(manifest['files'])|{'payload_manifest.json'}")&&prepare.includes("pin(manifest_raw)['sha256']==args.expected_manifest")&&prepare.includes("pin(raw)['sha256']==args.expected_control"));
 ck("preparer executes data guards before source staging",prepare.indexOf("Exact repaired scalar R2 review scope differs")<prepare.indexOf("packet=output/'packet'")&&prepare.includes("engine.NATIVE_PROCESSES==0"));
 ck("exact R2 source filename staging guard",prepare.includes("source_name=short+('.r2.lean.txt' if index == 0 else '.lean.txt')"));
 ck("immutable Foundation copy is authenticated read-only and byte checked",prepare.includes("Unexpected Git-blob redirect")&&prepare.includes("pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}")&&prepare.includes("Only assigned hosted cohort branch may prepare"));
 ck("unchanged preflight precedes native",driver.indexOf("if args.prepare_only:")>=0&&driver.indexOf("if args.prepare_only:")<driver.indexOf("h.validate_runtime(args, control)"));
 ck("only exact assigned hosted branch can run native",driver.includes('os.environ.get("GITHUB_REF_NAME") == BRANCH')&&driver.includes('h.require(control["dependency_compilations"] == control["dependency_replays"] == 0'));
 ck("six new stages and three per target",driver.includes('h.require(h.NATIVE_PROCESSES == 6')&&driver.includes('h.require(result["native_processes"] == 3'));
 ck("strict compile replay and complete audit commands unchanged",driver.includes('[compiler, "-DwarningAsError=true", "-j1", "-o"')&&driver.includes('[checker, "-v", current]')&&driver.includes('[compiler, "-DwarningAsError=true", "-j1", str(audit)]'));
 ck("same object and dependency/runtime snapshots",driver.includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")')&&driver.includes('h.check_snapshots(snapshots)')&&driver.includes('h.validate_runtime(args, control)'));
 ck("physical gated on complete scalar three stages",driver.indexOf('records.append(h.run_stage("audit"')<driver.indexOf("accepted.append(item)")&&driver.includes('"accepted_prior_targets"')&&driver.includes('h.require(not obj.exists(), "New target object must be absent")'));
 ck("failure result keeps only separately completed prior targets",driver.includes('"accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES')&&driver.includes('"scope": "Only separately completed module results retain acceptance"'));
 const workflow=f("workflow.template.yml").replaceAll("__PAYLOAD_MANIFEST_SHA256__",P.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P.expected_prepared_control.sha256);
 ck("exact rendered full workflow",workflow===P.workflow.content&&equal(pin(workflow),{bytes:P.workflow.bytes,sha256:P.workflow.sha256,git_blob:P.workflow.git_blob}));
 ck("only fresh dedicated push branch and paths",workflow.includes("branches: ["+P.branch+"]")&&workflow.includes(P.directory)&&workflow.includes(P.workflow_path)&&!workflow.includes("workflow_dispatch:")&&!workflow.includes("contents: write"));
 ck("explicit bash and read-only job permissions",workflow.includes("defaults:\n  run:\n    shell: bash")&&workflow.includes("permissions:\n  contents: read\n  actions: read")&&workflow.includes("cancel-in-progress: false"));
 ck("unchanged workflow budgets and pinned actions",workflow.includes("timeout-minutes: 210")&&workflow.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&workflow.includes("persist-credentials: false"));
 ck("mandatory prepare and prepare-only before native",workflow.indexOf("/prepare_rows.py ")<workflow.indexOf("--prepare-only")&&workflow.indexOf("--prepare-only")<workflow.indexOf("id: native"));
 ck("exact original runtime artifact reused",workflow.includes("/actions/artifacts/17786433755/zip")&&f("consumer_runtime_hydrate.py")===old("consumer_runtime_hydrate.py"));
 ck("every compiled control invocation is pinned",count(workflow,P.expected_prepared_control.sha256)===3&&count(workflow,P.manifest.sha256)===1&&!workflow.includes("__"));
 ck("original outcomes exporter and artifact always retained",count(workflow,"if: always()")===3&&workflow.includes("save_job_outcomes.py")&&workflow.includes("export_console_evidence.py")&&workflow.includes("retention-days: 30"));
 ck("exporter scope is path/framing rename only with no native/network/ref",exporter.includes('P196_R91_Q5_NINE_ROWS_R2_BYTES_V1')&&functions(exporter).main===functions(old("export_console_evidence.py")).main&&exporter.includes('"native_processes": 0, "network_calls": 0, "file_writes": 0'));
 ck("historical metadata notes retained exactly",f("BASELINE_METADATA_NOTE.json")===old("BASELINE_METADATA_NOTE.json")&&f("ENDPOINT_PRINT_BINDING.json")===old("ENDPOINT_PRINT_BINDING.json"));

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
 ck("independent complete binary Git payload tree",tree.root==="48cb61652e04aa5bff69fc796089dccf92345480"&&tree.root===P.tree.root&&tree.file_count===58&&tree.tree_count===12);
 for(const t of tree.trees){const declared=P.tree.trees.find(x=>x.path===t.path);ck("exact nested binary tree: "+(t.path||"/"),!!declared&&equal(t,declared));}
 ck("full source authority and failure descriptors are data-only",P.native_executions===0&&P.old_native_executions===0&&P.provider_log_acquisitions===0&&P.provider_proof_archives_acquired===0&&D.python_execution===false);
 ck("copy model accurately discloses no native or generated execution",obj("PREPARATION_FILE_MAP.json").generated_preparer_executed===false&&obj("PREPARATION_FILE_MAP.json").generated_driver_executed===false&&obj("PREPARATION_FILE_MAP.json").original_foundation_bytes_reacquired===false);
 ck("data-only author builder identity",equal(pin(f("build_scalar_r2.js")),{bytes:P.builder.bytes,sha256:P.builder.sha256,git_blob:P.builder.git_blob}));
 findings.push(
  {topic:"Scope and exact baseline",result:"The 58-file R2 proposal is independently compared with the exact 37-file R1 controller. All37 original raw bodies are preserved; fifteen paths change, twenty-two remain identical and twenty-one custody/build paths are added."},
  {topic:"Complete executable delta",result:"Twenty explicitly reviewed replacement recipes reconstruct and reverse all changed executable/workflow texts exactly. Their counts are7 preparer,3 driver constants,2 exporter,1 recorder and7 workflow literals."},
  {topic:"Native implementation",result:"All four driver function bodies are identical to the independently reviewed R1 baseline. The original stage helper, hydrator, source policy, native command forms, caps and runtime identities remain exact."},
  {topic:"Current source authority",result:"The scalar is exactly5586/97bbfbb0 from source packet76f1b627 and genuine independent review33aed5a6. The .r2.lean.txt packet filename is checked before staging under its unchanged canonical module path."},
  {topic:"Review schema adaptation",result:"The preparer checks the actual R2 status,97 checks,13 findings and complete imported audit. It prepends only the fixed theorem-name line when comparing the review's public type to the exact original full1 review; every binder and logical field remains literal."},
  {topic:"Public audits",result:"Both full1 imported examples and axiom-print spellings are unchanged. The physical short name retains its exact namespace-opening resolution. The scalar proof repair does not alter either audited public statement."},
  {topic:"Physical dependency",result:"The entire physical source/packet/review/metadata stays byte-identical. Its execution remains blocked until the scalar completes strict compilation, same-object replay and full audit within the same new original run."},
  {topic:"Accepted dependency reuse",result:"Only the accepted Foundation source/object/trace are staged from their fixed carrier and Git blob descriptors. The complete accepted key and root acceptance locator are unchanged. No old object or trace was reacquired or executed for this review."},
  {topic:"Prepared-control model",result:"Independent JavaScript reconstruction reproduces both actual R1 control and the exact current14264-byte control. All20 prepared file descriptors and the893-byte Foundation copy receipt match, including current source/review provenance."},
  {topic:"Original R1 cross-check",result:"The reproduced R1 control and Foundation copy receipt equal the actual strings already retained in the original R1 failure custody. This is a byte comparison of existing evidence, not a second original intake."},
  {topic:"Resources",result:"The same compiler/checker/runtime and8GiB/1200second stage caps remain. Source maxHeartbeats4000000 and maxRecDepth100000 remain unchanged. No performance improvement is asserted."},
  {topic:"R0 history",result:"The earlier R0 heartbeat timeout remains separately preserved with27 exact projection files and19 explicit absences. It supplies no accepted prefix and is not relabeled as the R1 failure."},
  {topic:"R1 history",result:"The genuine R1 run51903096082/job160470932308 failed scalar compilation after359.35025857seconds with only INTERNAL PANIC: out of memory. All27 exact files and19 absences remain; no declaration/tactic location or physical execution is inferred."},
  {topic:"Workflow",result:"The rendered4790-byte workflow binds exact manifestd9ef18fd and control0129862c on the new dedicated R2 branch. Mandatory hosted Python preparation and prepare-only preflight precede all native stages. Explicit bash, pinned actions and read-only job permissions are retained."},
  {topic:"Failure evidence",result:"The recorder and bounded console exporter change only their R2 schema/path/frame labels. Their original collection limits, explicit absent/omitted statuses and no-acceptance behavior remain unchanged."},
  {topic:"Tree binding",result:"The complete58-leaf binary Git tree independently reconstructs48cb61652e04aa5bff69fc796089dccf92345480 across12 directory trees. Every current payload body is pinned; no proposed file is omitted from the manifest."},
  {topic:"Authority separation",result:"The packet's historical Root-review assignment is superseded externally by Root's delegation of this complete independent control review to Support. Verifier remains controller author; Root retains actual candidate binding, branch publication, sole activation and original acquisition."},
  {topic:"Limitations",result:"Only independent JavaScript byte/control/tree checks and manual source review ran here. No Python AST/preparer/driver/Lean/checker/provider/host/ref action occurred. This proposal verdict does not establish a current installed candidate, native success, mathematical acceptance or a global orbit conclusion."}
 );
 return{schema:"p196-independent-q5-scalar-r2-controller-review-v1",status:"PASS_INDEPENDENT_NARROW_R2_CONTROLLER_PROPOSAL_NATIVE_PENDING",reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",activation_owner:"/root",proposal:pin(packetText),baseline:pin(baselineText),prior_independent_review:pin(refs.baselineReview),repository:P.repository,directory:P.directory,branch:P.branch,workflow_path:P.workflow_path,proposed_primary_parent:P.proposed_primary_parent,candidate:null,scope,source_bindings:sourceBindings,manifest:pin(f("payload_manifest.json")),prepared_control:pin(controlText),workflow:pin(workflow),payload_subtree:tree.root,payload_trees:tree.trees,payload_file_pins:Object.fromEntries(Object.keys(P.files).sort().map(n=>[n,pin(f(n))])),exact_delta:{changed,unchanged,added,removed:[],recipes:expectedRecipes},python_function_spans:functionPins,preserved_failure_file_pins:failurePins,check_count:checks.length,checks,finding_count:findings.length,findings,execution:{javascript_data_checks:true,author_builder_executed:false,python_execution:false,host_calls:0,native_processes:0,old_native_processes:0,provider_log_acquisitions:0,provider_archive_acquisitions:0,ref_mutations:0},limitations:["Hosted Python preparation and prepare-only preflight are mandatory and not executed by this review.","Root must bind the actual candidate/parents/tree/installed workflow and fresh dedicated-branch activation separately.","No speedup, native success, accepted prefix or mathematical acceptance is claimed."]};
}
