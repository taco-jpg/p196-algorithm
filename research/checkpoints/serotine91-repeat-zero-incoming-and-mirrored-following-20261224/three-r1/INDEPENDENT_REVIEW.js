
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



function reviewCorrectedThreeController(packetText,baselineText,refs) {
 const memo=new Map(),P=t=>{if(memo.has(t))return memo.get(t);const b=utf8(t),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(t,p);return p;};
 const same=(a,b)=>canon(a)===canon(b),id=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}),body=d=>typeof d==="string"?d:d.content,dump=x=>JSON.stringify(x,null,2)+"\n";
 const checks=[],findings=[],ck=(name,ok)=>{if(!ok)throw Error("Review check failed: "+name);checks.push({name,passed:true});};
 const p=JSON.parse(packetText),base=JSON.parse(baselineText),B=n=>body(p.files[n]),old=n=>body(base.files[n]),J=n=>JSON.parse(B(n));
 const spec=J("input.json"),oldSpec=JSON.parse(old("input.json")),derive=J("CONTROLLER_DERIVATION.json"),custody=J("BASELINE_CUSTODY_MAP.json");
 ck("exact complete corrected proposal",same(P(packetText),{bytes:3878934,sha256:"e067e4c19f7d4ff297b5bcad1583fab950eb998dc8c07f6f5aa71bdf9d73d08b",git_blob:"6d542bfa9d222725fd1b067e7be208839810b94a"}));
 ck("exact previously reviewed complete baseline",same(P(baselineText),{bytes:1639674,sha256:"78e2107a28c9a74f1a0c8a6f9217aaaad34039036a921d20345d98a14ea94635",git_blob:"2bdcd83cd7aa285e58e06a6ecc18b28c1bb15c21"}));
 ck("prior independent full controller review raw",B("history/original-controller/INDEPENDENT_REVIEW.json")===refs.baselineReview&&P(refs.baselineReview).git_blob==="025be1f5ed624996b5dd97f381c5bb7c82e4acb7");
 const prior=JSON.parse(refs.baselineReview);
 ck("retained prior controller verdict binds baseline",prior.check_count===615&&prior.finding_count===20&&same(prior.proposal,P(baselineText)));
 ck("90 current and68 original raw bodies",Object.keys(p.files).length===90&&p.payload_file_count===90&&Object.keys(base.files).length===68);
 const filePins={};
 for(const[n,d]of Object.entries(p.files)){
  ck("safe relative payload member "+n,n!==""&&!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(x=>["",".",".."].includes(x)));
  filePins[n]=P(body(d));ck("full current raw body identity "+n,same(filePins[n],id(d)));
 }
 ck("complete old68 custody map",same(Object.keys(custody.files).sort(),Object.keys(base.files).sort())&&same(custody.baseline,P(baselineText))&&same(P(B("BASELINE_CUSTODY_MAP.json")),id(p.baseline_custody_map)));
 for(const[n,d]of Object.entries(base.files)){const c=custody.files[n];ck("original complete raw body retained "+n,!!p.files[c.current_path]&&B(c.current_path)===body(d)&&same(P(body(d)),id(c)));}
 const changed=Object.keys(base.files).filter(n=>p.files[n]&&old(n)!==B(n)).sort(),unchanged=Object.keys(base.files).filter(n=>p.files[n]&&old(n)===B(n)).sort(),added=Object.keys(p.files).filter(n=>!base.files[n]).sort(),removed=Object.keys(base.files).filter(n=>!p.files[n]).sort();
 const expectedChanged=["sources/ElevenFiveFourFiveRepeatZeroCenterGap.lean.txt","targets/ElevenFiveFourFiveRepeatZeroCenterGap/SOURCE_PACKET.json","targets/ElevenFiveFourFiveRepeatZeroCenterGap/support_source_review.json","prepare_zero_following.py","zero_following_three_gate.py","workflow.template.yml","export_console_evidence.py","save_job_outcomes.py","input.json","SOURCE_INVENTORY.json","CONTROLLER_DERIVATION.json","PREPARED_CONTROL_REPRODUCED.json","PREPARATION_FILE_MAP.json","README.md","BUILD_FACTS.json","payload_manifest.json"].sort();
 ck("exact whole delta and zero deletions",same(changed,expectedChanged)&&changed.length===16&&unchanged.length===52&&added.length===22&&removed.length===0);
 ck("outer delta declaration is exact",same(p.payload_delta.changed_paths.slice().sort(),changed)&&same(p.payload_delta.added_paths.slice().sort(),added)&&same(p.payload_delta.removed_paths,[])&&p.payload_delta.original_body_count===68);
 const manifest=J("payload_manifest.json");
 ck("exact89-member manifest plus self",manifest.schema==="p196-zero-following-three-payload-v1"&&same(Object.keys(manifest.files).sort(),Object.keys(p.files).filter(n=>n!=="payload_manifest.json").sort()));
 for(const[n,h]of Object.entries(manifest.files))ck("manifest body pin "+n,same(h,{bytes:filePins[n].bytes,sha256:filePins[n].sha256}));
 ck("outer manifest identity",same(P(B("payload_manifest.json")),p.manifest));
 const guardMarker="            for key in ('module','endpoints','audit_header','type_examples','audit_layout'): require(row[key]==metadata[key],'Complete intended type metadata differs')";
 const reviewGuard=[
 "            if index==0:",
 "                old_review_raw=payload['history/original-controller/'+prefix+'support_source_review.json']",
 "                require(pin(old_review_raw)['git_blob']=='c0c4eb87052ffc809e3e6ff887677f6dee7a7462','Original independent full1 review differs')",
 "                old_review=json.loads(old_review_raw)",
 "                require([old_review['status'],old_review['check_count'],old_review['mathematical_finding_count']]==['PASS_SOURCE_API_MATH_NATIVE_PENDING',64,13],'Original full1 review scope differs')",
 "                require(review['prior_independent_review']==pin(old_review_raw) and review['prior_source']==old_review['source'],'Repair original source/review binding differs')",
 "                require(all(old_review['audit'][k]==pin(audit)[k] for k in ('bytes','sha256','git_blob')),'Original full1 audit identity differs')",
 "                require(review['mathematical_finding_count']==8 and review['public_statement_unchanged'] is True and review['public_proof_unchanged'] is True and review['full_audit_unchanged'] is True and review['correction_requested'] is False,'Exact private alpha repair verdict differs')",
 "                require(review['full_imported_audit']==audit.decode() and old_review['full_imported_example']==row['type_examples'][0],'Complete original and current full1 type differs')",
 "                require(review['repair']['original_failure']=='ed59617a5bea714b62ccbc1ef2e9b7626f5c498b','Repair failure custody differs')",
 guardMarker].join("\n");
 const recipes=[
 ["prepare_zero_following.py",base.directory,p.directory,1],
 ["prepare_zero_following.py",base.branch,p.branch,1],
 ["prepare_zero_following.py","18a994c8e8afd61b9762fb259c81df9f3df56d0f","3c184c25634bb72ec99212d826f3f1ae503c842d",1],
 ["prepare_zero_following.py","c0c4eb87052ffc809e3e6ff887677f6dee7a7462","a7b7501d71bd84ddf63c1c363491465ebd3f2fca",1],
 ["prepare_zero_following.py",'["PASS_SOURCE_API_MATH_NATIVE_PENDING",64]','["PASS_EXACT_ONE_BYTE_PRIVATE_ALPHA_REPAIR_FULL1_UNCHANGED_NATIVE_PENDING",37]',1],
 ["prepare_zero_following.py",guardMarker,reviewGuard,1],
 ["zero_following_three_gate.py",base.branch,p.branch,1],
 ["zero_following_three_gate.py","18a994c8e8afd61b9762fb259c81df9f3df56d0f","3c184c25634bb72ec99212d826f3f1ae503c842d",1],
 ["zero_following_three_gate.py","c0c4eb87052ffc809e3e6ff887677f6dee7a7462","a7b7501d71bd84ddf63c1c363491465ebd3f2fca",1],
 ["workflow.template.yml","name: Serotine91 Zero Following Three Reviewed Modules","name: Serotine91 Zero Following Three R1 Reviewed Modules",1],
 ["workflow.template.yml",base.directory,p.directory,5],
 ["workflow.template.yml",base.branch,p.branch,1],
 ["workflow.template.yml",base.workflow_path,p.workflow_path,1],
 ["workflow.template.yml","r91-zero-following-three","r91-zero-following-three-r1",25],
 ["workflow.template.yml","group: serotine91-zero-following-three","group: serotine91-zero-following-three-r1",1],
 ["workflow.template.yml","name: serotine91-zero-following-three-","name: serotine91-zero-following-three-r1-",1],
 ["export_console_evidence.py","P196_R91_ZERO_FOLLOWING_THREE_BYTES_V1","P196_R91_ZERO_FOLLOWING_THREE_R1_BYTES_V1",1],
 ["export_console_evidence.py","r91-zero-following-three","r91-zero-following-three-r1",62],
 ["save_job_outcomes.py","p196-zero-following-three-original-job-outcomes-v1","p196-zero-following-three-r1-original-job-outcomes-v1",1]
 ].map(([path,before,after,count])=>({path,before,after,count}));
 ck("independently specified19 exact executable recipes",same(derive.control_recipes,recipes)&&same(derive.baseline,P(baselineText)));
 for(const name of [...new Set(recipes.map(x=>x.path))]){
  let forward=old(name),reverse=B(name);
  for(const r of recipes.filter(x=>x.path===name)){ck("forward literal count "+name+" "+r.before,forward.split(r.before).length-1===r.count);forward=forward.split(r.before).join(r.after);}
  ck("complete executable forward reconstruction "+name,forward===B(name));
  for(const r of recipes.filter(x=>x.path===name).reverse()){ck("inverse literal count "+name+" "+r.after,reverse.split(r.after).length-1===r.count);reverse=reverse.split(r.after).join(r.before);}
  ck("complete executable inverse reconstruction "+name,reverse===old(name));
 }
 function functions(raw){const matches=[...raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<matches.length;i++){let end=i+1<matches.length?matches[i+1].index:raw.length;const guard=raw.slice(matches[i].index,end).search(/^if __name__ ==|^if __name__==/m);if(guard>=0)end=matches[i].index+guard;out[matches[i][1]]=raw.slice(matches[i].index,end);}return out;}
 const functionPins={};
 for(const n of ["prepare_zero_following.py","zero_following_three_gate.py","export_console_evidence.py"]){const a=functions(old(n)),b=functions(B(n));ck("same complete function membership "+n,same(Object.keys(a),Object.keys(b)));functionPins[n]={};for(const fn of Object.keys(a)){functionPins[n][fn]={original:P(a[fn]),current:P(b[fn]),unchanged:a[fn]===b[fn]};if(n!=="prepare_zero_following.py"||fn!=="main")ck("exact unchanged whole function "+n+" "+fn,a[fn]===b[fn]);}}
 ck("all18 declared inherited spans",derive.preserved_functions.length===18);
 for(const d of derive.preserved_functions)ck("inherited span identity "+d.path+" "+d.function,functionPins[d.path][d.function].unchanged&&same(functionPins[d.path][d.function].current,id(d)));
 for(const n of derive.unchanged_whole_files)ck("whole old native/runtime/restorer file "+n,B(n)===old(n));
 ck("native driver main through entry guard unchanged",B(p.driver).slice(B(p.driver).indexOf("def main():"))===old(p.driver).slice(old(p.driver).indexOf("def main():")));


 const FOUNDATION="P196.Foundations.LychrelDigitSums",REPEAT="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero";
 const modules=["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter"];
 const scope={new_module_count:3,new_endpoint_count:4,new_native_processes:9,old_module_count:2,old_native_processes:0,project_import_closure_count:5};
 ck("unchanged exact new3 full4 stages9 old2 closure5",same(p.scope,scope)&&same(spec.scope,scope)&&same(base.scope,scope));
 ck("fixed repository isolated new directory and branch",p.repository==="taco-jpg/p196-algorithm"&&p.directory==="research/checkpoints/serotine91-zero-following-three-r1-verification-20261224"&&p.branch==="research/serotine91-zero-following-three-r1-verify-20261224"&&p.workflow_path===".github/workflows/serotine91-zero-following-three-r1.yml"&&p.driver==="zero_following_three_gate.py");
 ck("inactive proposal on actual failed primary",p.candidate===null&&p.proposed_primary_parent==="316a226c674e1b2a6190fe49c76912ece12d969c"&&same(p.proposed_additional_commit_parents,[])&&p.branch_created===false&&p.workflow_installed===false&&p.activated===false&&p.independent_controller_review===null);
 ck("author no native old native provider or ref claim",p.native_executions===0&&p.old_native_executions===0&&p.provider_proof_archives_acquired===0&&p.provider_log_acquisitions===0);
 ck("exact three module order and four distinct endpoints",same(spec.modules.map(r=>r.module),modules)&&same(spec.modules.map(r=>r.endpoints.length),[1,2,1])&&new Set(spec.modules.flatMap(r=>r.endpoints)).size===4);
 ck("current source-review packet agrees with independently held source",B("targets/ElevenFiveFourFiveRepeatZeroCenterGap/SOURCE_PACKET.json")===refs.sourcePacket&&P(refs.sourcePacket).git_blob==="3c184c25634bb72ec99212d826f3f1ae503c842d");
 ck("current independent source delta review held exactly",B("targets/ElevenFiveFourFiveRepeatZeroCenterGap/support_source_review.json")===refs.sourceReview&&P(refs.sourceReview).git_blob==="a7b7501d71bd84ddf63c1c363491465ebd3f2fca");
 const firstShort=modules[0].split(".").pop(),firstReview=J("targets/"+firstShort+"/support_source_review.json"),oldReview=JSON.parse(old("targets/"+firstShort+"/support_source_review.json"));
 ck("precise reviewed repair and complete original review statuses",firstReview.status==="PASS_EXACT_ONE_BYTE_PRIVATE_ALPHA_REPAIR_FULL1_UNCHANGED_NATIVE_PENDING"&&firstReview.check_count===37&&firstReview.mathematical_finding_count===8&&oldReview.status==="PASS_SOURCE_API_MATH_NATIVE_PENDING"&&oldReview.check_count===64&&oldReview.mathematical_finding_count===13);
 ck("repair review links exact prior full source and review",same(firstReview.prior_independent_review,P(old("targets/"+firstShort+"/support_source_review.json")))&&same(firstReview.prior_source,oldReview.source)&&firstReview.repair.original_failure==="ed59617a5bea714b62ccbc1ef2e9b7626f5c498b");
 ck("complete original theorem and full audit retained in delta verdict",firstReview.public_statement_unchanged===true&&firstReview.public_proof_unchanged===true&&firstReview.full_audit_unchanged===true&&firstReview.correction_requested===false&&firstReview.full_imported_audit===B(spec.modules[0].audit_path)&&oldReview.full_imported_example===spec.modules[0].type_examples[0]);
 const source0=B("sources/"+firstShort+".lean.txt"),oldSource0=old("sources/"+firstShort+".lean.txt");
 ck("sole source repair one private binder byte",oldSource0.split("(hb : b≤1)").length===2&&source0===oldSource0.replace("(hb : b≤1)","(_hb : b≤1)")&&P(source0).bytes===P(oldSource0).bytes+1);
 const endpointSuffix="theorem physical_repeat_zero_center_gap";
 ck("complete public source suffix unchanged",source0.slice(source0.indexOf(endpointSuffix))===oldSource0.slice(oldSource0.indexOf(endpointSuffix))&&source0.includes(endpointSuffix));
 const expectedOrigin=JSON.parse(JSON.stringify(oldSpec.modules[0].source_origin));
 Object.assign(expectedOrigin,{kind:"EXACT_REVIEWED_ONE_BYTE_PRIVATE_BINDER_REPAIR",packet_blob:"3c184c25634bb72ec99212d826f3f1ae503c842d",packet_bytes:865648,packet_sha256:"9eb3ca6598d6f8a9ba03b4febd6a52a2f4fef84f8ab6c68f5ff5c4f2036ddd4c",review_blob:"a7b7501d71bd84ddf63c1c363491465ebd3f2fca",review_bytes:19720,review_sha256:"5c85fc440257b0ec7fe4f093ff69589bfab4cb9ef4be4b8fe67f2c53bcf0326d",source_blob:"e31d9bb8da5879d75f5a837fc339760360292f34",prior_source_packet_blob:"18a994c8e8afd61b9762fb259c81df9f3df56d0f",original_full_review_blob:"c0c4eb87052ffc809e3e6ff887677f6dee7a7462"});
 const expectedSpec=JSON.parse(JSON.stringify(oldSpec));expectedSpec.expected_branch=p.branch;
 expectedSpec.modules[0].source_sha256=P(source0).sha256;expectedSpec.modules[0].source_bytes=P(source0).bytes;expectedSpec.modules[0].source_origin=expectedOrigin;expectedSpec.source_origins[modules[0]]=expectedOrigin;
 ck("whole input permits only new branch and first repaired source authority",same(spec,expectedSpec));
 const authorityPins=[
 {packet:"3c184c25634bb72ec99212d826f3f1ae503c842d",review:"a7b7501d71bd84ddf63c1c363491465ebd3f2fca",status:"PASS_EXACT_ONE_BYTE_PRIVATE_ALPHA_REPAIR_FULL1_UNCHANGED_NATIVE_PENDING",count:37,findings:8},
 {packet:"a3d785682db57fa2aa6fd33311d7f2e4b5e90de2",review:"845dd9e8616efeecf3ba0b68aec35cc82e45fa26",status:"PASS_SOURCE_API_MATH_ONLY_NATIVE_PENDING",count:112,findings:20},
 {packet:"766d9b7bbbed4254ea7523bc344395d032c3a2b0",review:"eb15cba6db1dad9babc0250268c32d5c738ad98e",status:"PASS_SOURCE_API_FULL1_NATIVE_PENDING",count:75,findings:18}
 ];
 const sourceBindings=[],available=new Set([FOUNDATION,REPEAT]);
 for(let index=0;index<modules.length;index++){
  const row=spec.modules[index],short=modules[index].split(".").pop(),prefix="targets/"+short+"/",s=B("sources/"+short+".lean.txt"),a=B(row.audit_path),rawPacket=B(prefix+"SOURCE_PACKET.json"),rawReview=B(prefix+"support_source_review.json"),sp=JSON.parse(rawPacket),review=JSON.parse(rawReview),meta=J(prefix+"ENDPOINTS.json"),expected=authorityPins[index];
  ck("exact frozen independent packet and review "+short,P(rawPacket).git_blob===expected.packet&&P(rawReview).git_blob===expected.review);
  ck("source and audit equal complete source packet "+short,body(sp.files[short+".lean.txt"])===s&&body(sp.files["ImportedAudit.lean.txt"])===a);
  ck("current row and independent review source and audit pins "+short,same(id(review.source),P(s))&&same(id(review.audit),P(a))&&row.source_bytes===P(s).bytes&&row.source_sha256===P(s).sha256&&row.audit_bytes===P(a).bytes&&row.audit_sha256===P(a).sha256);
  ck("actual independent review scope "+short,review.status===expected.status&&review.check_count===expected.count&&review.mathematical_finding_count===expected.findings);
  for(const key of ["module","endpoints","audit_header","type_examples","audit_layout"])ck("full imported metadata "+short+" "+key,same(row[key],meta[key]));
  const expectedAudit=row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join("");
  ck("literal full type and axiom audit reconstruction "+short,a===expectedAudit&&row.audit_layout==="batched"&&row.type_examples.length===[1,2,1][index]&&row.audit_print_names.join("\n")===row.endpoints.join("\n"));
  ck("all four full audited statements unchanged "+short,a===old(row.audit_path)&&same(row.type_examples,oldSpec.modules[index].type_examples)&&same(row.audit_header,oldSpec.modules[index].audit_header)&&same(row.endpoints,oldSpec.modules[index].endpoints));
  ck("exact metadata presentation retained "+short,B(prefix+"ENDPOINTS.json")===old(prefix+"ENDPOINTS.json")&&B(prefix+"ORIGINAL_ENDPOINTS.json")===old(prefix+"ORIGINAL_ENDPOINTS.json"));
  ck("current authority row is same immutable origin "+short,same(row.source_origin,spec.source_origins[row.module])&&row.original_source_commit===null&&row.source_origin.packet_blob===P(rawPacket).git_blob&&row.source_origin.review_blob===P(rawReview).git_blob);
  const imports=s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
  ck("literal fixed imports only and old closure available "+short,same(imports,row.imports)&&imports.every(m=>available.has(m)));
  available.add(row.module);
  ck("fixed Lean options in source and audit "+short,["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)&&a.includes(x)));
  const authority=p.source_authorities[index];
  ck("outer actual source authority pins "+short,authority.module===row.module&&same(authority.packet,P(rawPacket))&&same(authority.review,P(rawReview))&&authority.status===review.status&&authority.check_count===review.check_count&&authority.mathematical_finding_count===review.mathematical_finding_count);
  if(index>0)ck("whole later target body review packet unchanged "+short,s===old("sources/"+short+".lean.txt")&&rawPacket===old(prefix+"SOURCE_PACKET.json")&&rawReview===old(prefix+"support_source_review.json")&&same(row,oldSpec.modules[index]));
  sourceBindings.push({module:row.module,source:P(s),audit:P(a),packet:P(rawPacket),independent_review:P(rawReview),endpoints:row.endpoints,full_type_examples:row.type_examples});
 }
 ck("exact reachable closure five named modules",same([...available].sort(),[FOUNDATION,REPEAT,...modules].sort()));
 ck("original full source review is separate from delta review",same(p.source_authorities[0].original_full_review,P(old("targets/"+firstShort+"/support_source_review.json"))));
 ck("source inventory full raw and outer binding",same(J("SOURCE_INVENTORY.json").scope,scope)&&same(J("SOURCE_INVENTORY.json").reviews,p.source_authorities)&&same(J("SOURCE_INVENTORY.json"),p.source_inventory));
 for(let i=0;i<3;i++){const row=J("SOURCE_INVENTORY.json").included[i];ck("inventory complete source audit endpoint binding "+i,row.module===sourceBindings[i].module&&same(row.source,sourceBindings[i].source)&&same(row.audit,sourceBindings[i].audit)&&same(row.endpoints,sourceBindings[i].endpoints));}
 ck("all old dependency and runtime descriptors unchanged",same(spec.dependencies,oldSpec.dependencies)&&same(spec.accepted_repeat_zero,oldSpec.accepted_repeat_zero)&&same(spec.runtime,oldSpec.runtime)&&spec.checker_commit===oldSpec.checker_commit&&spec.toolchain===oldSpec.toolchain);
 const bound=spec.accepted_repeat_zero,origin=J("FOUNDATION_ORIGIN.json");
 ck("old exactly Foundation and accepted RepeatZero",same(Object.keys(spec.dependencies).sort(),[FOUNDATION,REPEAT].sort())&&same(spec.dependencies[REPEAT],bound.identity)&&same(spec.dependencies[FOUNDATION],origin.accepted_identity));
 ck("complete old original RepeatZero context unchanged",same(p.original_repeat_zero,bound)&&same(bound,base.original_repeat_zero)&&bound.original_batch_index===3&&same(bound.original_endpoint_counts,[1,1,2,2,2])&&bound.original_batch_modules.length===5&&bound.original_accepted_prefix.length===3&&bound.original_batch_native_processes===15&&bound.original_endpoint_count===2&&bound.native_reruns===0);
 ck("genuine old candidate carrier run and Root approval retained",bound.source_candidate==="4745e0a6c18319c934634f1482749f4b6c4d6b89"&&bound.carrier==="b58f695bf45521ae0d488f3d48eeaf3f8440b993"&&bound.workflow_run==="51901177548"&&bound.original_job===160464767267&&bound.original_attempt===1&&P(B("original-repeat-zero/root_acceptance.json")).git_blob==="59517667f8a62c16aa9486ac7023b0c05c0d1ca0");
 ck("only actual RepeatZero original object is staged",bound.object_bytes===1785360&&bound.files.object.git_blob==="1eff3a0a9043baada9c1e19a1241883bbe884cf3"&&bound.identity.object_sha256==="be644010455589310e111534861f293489e3584df374855b45a3cc286ce1eddb");
 for(const n of Object.keys(base.files).filter(n=>n.startsWith("original-repeat-zero/")||n.startsWith("repeat-zero/")))ck("complete accepted original body unchanged "+n,B(n)===old(n));
 ck("unchanged source policy and bounded copy-only fetch safeguards",B("lean_source.py")===old("lean_source.py")&&B("prepare_zero_following.py").includes("engine.NATIVE_PROCESSES==0")&&B("prepare_zero_following.py").includes("Original member size outside fixed bound")&&B("prepare_zero_following.py").includes("Unexpected Git-blob redirect")&&B("prepare_zero_following.py").includes("Frozen payload differs"));


 const roles={source:"source.lean.txt",audit:"audit.lean.txt",module_result:"module_result.json",root_result:"root_result.json",module_control:"module_control.json",prepared_control:"prepared_control.json",dependency_reuse:"dependency_reuse.json",compile:"compile.json",compile_log:"compile_log.log",replay:"replay.json",replay_log:"replay_log.log",audit_record:"audit_record.json",audit_log:"audit_log.log",runtime_receipt:"runtime_receipt.json",root_acceptance:"root_acceptance.json"};
 for(const[role,name]of Object.entries(roles))ck("exact actual accepted original descriptor "+role,same(P(B("original-repeat-zero/"+name)),id(bound.files[role])));
 const selectedReceipt={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module:REPEAT,identity:bound.identity,source_candidate:bound.source_candidate,workflow_run:bound.workflow_run,original_batch_index:bound.original_batch_index,original_batch_modules:bound.original_batch_modules,original_endpoint_counts:bound.original_endpoint_counts,original_accepted_prefix:bound.original_accepted_prefix,restored_modules:[FOUNDATION,REPEAT],original_files:Object.fromEntries(Object.entries(bound.files).map(([role,x])=>[role,id(x)])),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const foundationReceipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:[".lean",".olean",".trace"].map(suffix=>({suffix,...id(origin.material[suffix])})),native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 function rebuildControl(read,currentSpec){
  const staged={},shortPin=t=>{const q=P(t);return{bytes:q.bytes,sha256:q.sha256};};
  const put=(path,text)=>{if(path in staged)throw Error("Duplicate staged path "+path);staged[path]=shortPin(text);},putDescriptor=(path,d)=>{if(path in staged)throw Error("Duplicate descriptor path "+path);staged[path]={bytes:d.bytes,sha256:d.sha256};};
  for(const name of ["zero_following_three_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py"])put(name,read(name));
  for(const row of currentSpec.modules){const short=row.module.split(".").pop();put("work/"+row.module.replaceAll(".","/")+".lean",read("sources/"+short+".lean.txt"));put(row.audit_path,read(row.audit_path));for(const n of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"])put("provenance/targets/"+short+"/"+n,read("targets/"+short+"/"+n));}
  for(const suffix of [".lean",".olean",".trace"])putDescriptor("work/"+FOUNDATION.replaceAll(".","/")+suffix,origin.material[suffix]);
  for(const[role,suffix]of [["source",".lean"],["object",".olean"]])putDescriptor("work/"+REPEAT.replaceAll(".","/")+suffix,bound.files[role]);
  for(const[role,n]of Object.entries(roles))if(role!=="source")put("provenance/repeat-zero/"+role,read("original-repeat-zero/"+n));
  for(const n of ["input.json","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json"])put("provenance/"+n,read(n));
  put("provenance/REPEAT_ZERO_COPY_RECEIPT.json",dump(selectedReceipt));put("provenance/FOUNDATION_COPY_RECEIPT.json",dump(foundationReceipt));
  const files=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
  const control={schema:"p196-r91-zero-following-three-control-v1",status:currentSpec.status,modules:currentSpec.modules,dependencies:currentSpec.dependencies,accepted_repeat_zero:currentSpec.accepted_repeat_zero,toolchain:currentSpec.toolchain,checker_commit:currentSpec.checker_commit,runtime:currentSpec.runtime,source_origins:currentSpec.source_origins,dependency_compilations:0,dependency_replays:0,files};
  return{control,raw:dump(control),files,foundation_receipt:dump(foundationReceipt),selected_receipt:dump(selectedReceipt)};
 }
 const currentRebuilt=rebuildControl(B,spec),oldRebuilt=rebuildControl(old,oldSpec);
 ck("all44 current staged members reconstructed independently",Object.keys(currentRebuilt.files).length===44&&same(currentRebuilt.files,J("PREPARATION_FILE_MAP.json")));
 ck("exact current prepared control bytes and full pin",currentRebuilt.raw===B("PREPARED_CONTROL_REPRODUCED.json")&&same(P(currentRebuilt.raw),p.expected_prepared_control));
 ck("prior prepared control reconstruction exact",oldRebuilt.raw===old("PREPARED_CONTROL_REPRODUCED.json")&&same(oldRebuilt.files,JSON.parse(old("PREPARATION_FILE_MAP.json")).files));
 ck("prior two serialized copy receipts exact",oldRebuilt.foundation_receipt===JSON.parse(old("PREPARATION_FILE_MAP.json")).foundation_receipt.raw&&oldRebuilt.selected_receipt===JSON.parse(old("PREPARATION_FILE_MAP.json")).selected_receipt.raw);
 ck("only two accepted binary objects staged",Object.keys(currentRebuilt.files).filter(n=>n.endsWith(".olean")).length===2&&Object.keys(currentRebuilt.files).filter(n=>n.endsWith(".olean")).every(n=>[FOUNDATION,REPEAT].some(m=>n==="work/"+m.replaceAll(".","/")+".olean")));
 ck("no new target object in prepared inventory",modules.every(m=>!("work/"+m.replaceAll(".","/")+".olean" in currentRebuilt.files)));
 ck("current copy receipts unchanged from actual failed run model",currentRebuilt.foundation_receipt===oldRebuilt.foundation_receipt&&currentRebuilt.selected_receipt===oldRebuilt.selected_receipt);
 const failureRaw=B("history/original-three-module-failure/COMPLETE_CUSTODY.json"),failure=JSON.parse(failureRaw),fb=failure.binding;
 ck("entire original failure custody bound directly",same(P(failureRaw),{bytes:765539,sha256:"37defc08bb81debfa603673aba6afe51031fa2fd001a7a2eb6c0e4a3b5554925",git_blob:"ed59617a5bea714b62ccbc1ef2e9b7626f5c498b"})&&failureRaw===refs.failureRaw);
 const repairPacket=JSON.parse(refs.sourcePacket);
 ck("same original failure inside source repair packet",body(repairPacket.files["history/OriginalThreeModuleFailure.json"])===failureRaw);
 ck("actual failure identity and no accepted prefix",fb.candidate===p.proposed_primary_parent&&fb.run===51911898703&&fb.job===160498879486&&fb.attempt===1&&same(fb.accepted_prefix,[])&&same(failure.accepted_prefix,[])&&fb.new_native_executions===1&&fb.old_native_executions===0);
 ck("original failure only compile with fixed strict caps",fb.compile.exit_code===1&&fb.compile.status==="FAIL"&&fb.compile.seconds===1.5213496869999972&&same(fb.compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&fb.compile.command.includes("-DwarningAsError=true")&&fb.compile.command.includes("-j1")&&fb.compile.LEAN_NUM_THREADS==="1");
 ck("concrete unused private hb diagnostic and exact prior source",fb.raw_diagnostic.includes(":18:23: error: unused variable "+String.fromCharCode(96)+"hb"+String.fromCharCode(96))&&fb.raw_diagnostic.split(": error:").length===2&&fb.compile.source_sha256===P(oldSource0).sha256&&fb.compile.audit_source_sha256===P(B(spec.modules[0].audit_path)).sha256);
 ck("complete31 present31 absent original inventory",Object.keys(failure.original).length===31&&Object.keys(failure.absent).length===31&&failure.inventory.members.length===62);
 const inventoryByPath=Object.fromEntries(failure.inventory.members.map(x=>[x.path,x]));
 ck("whole original inventory partition unique",Object.keys(inventoryByPath).length===62&&same(Object.keys(inventoryByPath).sort(),[...Object.keys(failure.original),...Object.keys(failure.absent)].sort()));
 for(const[n,d]of Object.entries(failure.original)){ck("complete original raw member "+n,same(P(body(d)),id(d)));const inv=inventoryByPath[n];ck("present inventory pin "+n,inv.status==="EXACT"&&inv.bytes===d.bytes&&inv.sha256===d.sha256);}
 for(const[n,d]of Object.entries(failure.absent))ck("explicit original absent member "+n,d.path===n&&d.status==="ABSENT"&&inventoryByPath[n].status==="ABSENT"&&!(n in failure.original));
 for(const[n,d]of Object.entries(failure.files))ck("original complete custody auxiliary "+n,same(P(body(d)),id(d)));
 ck("no new provider acquisition inferred",failure.original_log_acquisitions===1&&failure.original_archive_acquisitions===0&&p.provider_log_acquisitions===0&&p.provider_proof_archives_acquired===0);
 const originalBody=n=>body(failure.original[n]),priorPrefix="r91-zero-following-three-prepare/packet/";
 ck("independently rebuilt old control equals actual original hosted bytes",oldRebuilt.raw===originalBody(priorPrefix+"control.json"));
 ck("actual old Foundation receipt exactly reconstructed",oldRebuilt.foundation_receipt===originalBody(priorPrefix+"provenance/FOUNDATION_COPY_RECEIPT.json"));
 ck("actual old RepeatZero receipt exactly reconstructed",oldRebuilt.selected_receipt===originalBody(priorPrefix+"provenance/REPEAT_ZERO_COPY_RECEIPT.json"));
 ck("actual old original input retained verbatim",old("input.json")===originalBody(priorPrefix+"provenance/input.json"));
 for(const row of oldSpec.modules){const short=row.module.split(".").pop();ck("old hosted source snapshot "+short,originalBody(priorPrefix+"work/"+row.module.replaceAll(".","/")+".lean")===old("sources/"+short+".lean.txt"));ck("old hosted whole intended audit snapshot "+short,originalBody(priorPrefix+row.audit_path)===old(row.audit_path));}


 const prepare=B("prepare_zero_following.py"),driver=B(p.driver),helper=B("successor_gate.py");
 for(const x of ["set(manifest['files'])|{'payload_manifest.json'}","pin(raw)['sha256']==args.expected_control","not output.exists()","Only assigned hosted cohort branch may prepare","Original independent full1 review differs","Repair original source/review binding differs"])ck("preserved or strengthened preparation guard "+x,prepare.includes(x));
 ck("review guard precedes metadata and lexical validation",prepare.indexOf("Original independent full1 review differs")<prepare.indexOf("Complete intended type metadata differs")&&prepare.indexOf("Repair failure custody differs")<prepare.indexOf("engine.validate_source(source,policy,row['imports'])"));
 ck("whole binding adapter data-only and exact",B("repeat_zero_binding.py")===old("repeat_zero_binding.py")&&!/\b(subprocess|Popen|os\.system)\b/.test(B("repeat_zero_binding.py")));
 ck("preflight exits before runtime and any native call",driver.indexOf("if args.prepare_only:")<driver.indexOf("h.validate_runtime(args, control)")&&driver.indexOf("if args.prepare_only:")<driver.indexOf('h.run_stage("compile"')&&driver.includes('"native_processes": 0, "accepted_modules": []'));
 ck("exact whole native stage helper identity",same(P(helper),{bytes:29007,sha256:"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6",git_blob:"1168180f307e7f4dd05e81a8a07198923e75fbac"}));
 ck("three stages in fixed loop and nine total only",driver.split('h.run_stage("compile"').length===2&&driver.split('h.run_stage("replay"').length===2&&driver.split('h.run_stage("audit"').length===2&&driver.includes('h.NATIVE_PROCESSES == 9')&&driver.includes('result["native_processes"] == 3'));
 ck("strict flags same-object replay single thread and snapshot checks",driver.includes('[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]')&&driver.includes('[checker, "-v", current]')&&driver.includes('[compiler, "-DwarningAsError=true", "-j1", str(audit)]')&&driver.includes('LEAN_NUM_THREADS="1"')&&driver.includes('digest(obj) == object_hash')&&driver.includes('h.check_snapshots(snapshots)'));
 ck("exact unchanged limits and fail-stop behavior",helper===old("successor_gate.py")&&helper.includes("SECONDS = 1200")&&driver.includes('"accepted_modules": accepted')&&driver.includes('raise\n\nif __name__'));
 const workflow=B("workflow.template.yml").replaceAll("__PAYLOAD_MANIFEST_SHA256__",p.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",p.expected_prepared_control.sha256);
 ck("complete rendered workflow exact and placeholders resolved",workflow===p.workflow.content&&same(P(workflow),id(p.workflow))&&!/__PAYLOAD_MANIFEST_SHA256__|__PREPARED_CONTROL_SHA256__/.test(workflow)&&p.workflow.path===p.workflow_path);
 ck("rendered workflow binds new manifest and control",workflow.includes("--expected-manifest "+p.manifest.sha256)&&workflow.split("--expected-control "+p.expected_prepared_control.sha256).length===4);
 ck("workflow dedicated push target read-only permissions and Bash",workflow.includes("branches: ["+p.branch+"]")&&workflow.includes("permissions:\n  contents: read\n  actions: read")&&workflow.includes("defaults:\n  run:\n    shell: bash")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 210"));
 ck("prepare and preflight precede runtime and native",workflow.indexOf("id: prepare")<workflow.indexOf("id: runtime")&&workflow.indexOf("--prepare-only")<workflow.indexOf("id: runtime")&&workflow.indexOf("id: runtime")<workflow.indexOf("id: native"));
 ck("unchanged runtime-only archive and all-outcome preservation",workflow.includes("actions/artifacts/17786433755/zip")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&workflow.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&workflow.split("if: always()").length===4&&workflow.includes("persist-credentials: false"));
 ck("no branch publisher or acceptance writer introduced",!/\bgit push\b|\bupdate_ref\b|\bcreate_ref\b|contents: write/.test(workflow));
 const nodes={};
 for(const n of Object.keys(p.files)){const pieces=n.split("/");let node=nodes;for(const d of pieces.slice(0,-1))node=node[d]||(node[d]={});node[pieces.at(-1)]={blob:filePins[n].git_blob};}
 const trees={};function tree(node,path){const entries=Object.keys(node).map(name=>node[name].blob?{name,type:"blob",sha:node[name].blob}:{name,type:"tree",sha:tree(node[name],path?path+"/"+name:name)}).sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});const bytes=[];for(const e of entries)bytes.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),...e.sha.match(/../g).map(x=>parseInt(x,16)));const sha=sha1([...utf8("tree "+bytes.length+"\0"),...bytes]);trees[path]={sha,entries};return sha;}
 const subtree=tree(nodes,"");
 ck("independent full90-leaf16-tree Git reconstruction",subtree==="3fd1795ecf8782774f0b1d4fc2d08b6c4e825adf"&&subtree===p.computed_payload_tree&&Object.keys(trees).length===16&&same(trees,p.computed_trees));
 const transfer=JSON.parse(refs.transferManifest);
 ck("exact lossless bounded transfer manifest",P(refs.transferManifest).git_blob==="123fda56712bf0940b56b1b091a9eb6080c1c9b8"&&same(transfer.original,P(packetText))&&transfer.parts.length===2&&transfer.payload_file_count===90&&transfer.payload_tree===subtree&&transfer.controller_changed===false);
 for(let i=0;i<2;i++)ck("exact whole UTF8 transfer part "+(i+1),same(P(refs.transferParts[i]),id(transfer.parts[i]))&&transfer.parts[i].order===i+1);
 ck("two parts concatenate to complete original proposal",refs.transferParts.join("")===packetText);
 const findingsText=[
 "The current proposal is an inactive corrected-three controller. Its sole planned primary is the actual failed 316a226c carrier; no candidate or activation is claimed.",
 "All 68 original payload bodies remain present. The exact current delta is 16 changed paths and 22 additions with no deletion; the 90 current raw bodies reconstruct the declared Git subtree.",
 "The only new mathematical source byte restores an underscore on the unused private hb binder. The public theorem suffix, premises, conclusion and complete full1 audit remain exact.",
 "The preparer binds the genuine 37-check/8-finding repair review and the separately retained 64-check/13-finding original complete review. It does not relabel the original review as a review of repaired bytes.",
 "The later incoming full2 and Q-column-filter full1 sources, their exact independent reviews, imported type examples and audit bodies remain unchanged. The current total is three modules and four full endpoints.",
 "The whole input is the prior input with only the new branch and first source/review authority changed. The same complete dependency identities, runtime and checker remain bound.",
 "Nineteen independently specified literal recipes exactly reproduce and invert all five modified executable texts. Eighteen inherited function spans and the complete native main body remain exact.",
 "The original compile-only failure remains complete: 31 present and 31 explicitly absent members, the sole unused-hb diagnostic, fixed strict caps, one new native process and no accepted target or old native process.",
 "The independent serializer reproduces the actual failed hosted control and both copy receipts before deriving the corrected 44-member staged control. Current serialized bytes equal the frozen expected control.",
 "The two restored dependencies are exact Foundation and accepted RepeatZero only. Original RepeatZero index3, all five original modules, endpoint counts, full accepted prefix, Root approval and original object descriptor remain intact.",
 "The original three prefix objects are retained as historical context but are not staged or executed. The original RepeatZero source imports Foundation only; current closure is exactly three new plus two old modules.",
 "No original object was reacquired for this review. The unchanged hosted copy-only adapter checks exact old source/object/trace and receipt descriptors before any new proof stage.",
 "Preparation and driver checks retain exact payload membership, source policy, per-file identities, import closure and absent new objects. Root review/publication metadata must remain outside the exact 90-file payload.",
 "The rendered workflow binds the new manifest and prepared-control hashes. Explicit Bash, read-only permissions, preparation/preflight ordering and retained failure preservation remain present.",
 "The whole native helper, strict warning flags, single thread, three stages per target, same-object replay and 1200-second/8-GiB limits remain unchanged. This review makes no new execution or performance claim.",
 "Runtime hydration retains the single approved runtime archive. No old proof archive download or old proof execution is introduced by this proposal.",
 "The complete proposal was recovered from two independently verified UTF8 parts after a whole-blob transport failure returned no content. Concatenation without a separator reproduces its exact original bytes and Git identity.",
 "This independent review executes only the supplied standalone pure-JavaScript byte, structure, inverse-delta, serializer and Git-tree checks. Python preparation, native proof stages, immutable candidate binding and Root activation remain future gates."
 ];
 findings.push(...findingsText.map((text,index)=>({id:index+1,finding:text})));
 return{schema:"p196-support-independent-corrected-three-controller-review-v1",status:"PASS_INDEPENDENT_NARROW_CORRECTED_THREE_CONTROLLER_NATIVE_PENDING",reviewer:"/root/support_witness_lean",controller_author:p.controller_author,proposal:P(packetText),baseline:P(baselineText),prior_independent_controller_review:P(refs.baselineReview),source_bindings:sourceBindings,scope,branch:p.branch,directory:p.directory,workflow_path:p.workflow_path,proposed_primary_parent:p.proposed_primary_parent,proposed_additional_commit_parents:[],candidate:null,activation_owner:"/root",check_count:checks.length,checks,finding_count:findings.length,findings,payload:{file_count:90,tree:subtree,tree_count:Object.keys(trees).length,files:filePins,whole_delta:{changed,unchanged,added,removed},baseline_raw_bodies_retained:68},exact_executable_recipes:recipes,inherited_functions:functionPins,prepared_control:P(currentRebuilt.raw),prepared_file_map:currentRebuilt.files,actual_old_control:P(oldRebuilt.raw),actual_old_copy_receipts:{foundation:P(oldRebuilt.foundation_receipt),repeat_zero:P(oldRebuilt.selected_receipt)},manifest:P(B("payload_manifest.json")),rendered_workflow:P(workflow),original_failure:{packet:P(failureRaw),candidate:fb.candidate,run:fb.run,job:fb.job,attempt:fb.attempt,present_count:31,absent_count:31,compile:fb.compile,accepted_prefix:[],new_native_processes:1,old_native_processes:0},old_dependency_context:{foundation:origin,repeat_zero:bound},transfer:{manifest:P(refs.transferManifest),parts:refs.transferParts.map(P),exact_reconstruction:true},publication_metadata_rule:"All new independent review, candidate-binding and Root metadata must remain outside the exact90-file payload directory.",correction_requested:false,execution:{pure_javascript_checks:true,generated_python_executed:false,python_ast_executed:false,host_probes:0,native_processes:0,old_native_processes:0,provider_log_acquisitions:0,provider_proof_archive_acquisitions:0,object_acquisitions:0,ref_changes:0},limitations:["Source-only and controller-only independent review; no new Lean acceptance or performance result.","All actual candidate/workflow/whole-tree bindings and fresh activation remain Root-owned.","The exact old object bodies are not reacquired or re-executed here; hosted copy-only validation remains mandatory.","Historical native failure is retained without a new cause beyond its recorded unused-private-variable diagnostic."]};
}

