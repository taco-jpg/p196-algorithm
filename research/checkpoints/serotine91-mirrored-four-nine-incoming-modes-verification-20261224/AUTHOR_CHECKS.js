// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}



function verifyModesR1Controller(input,draft,prepared) {
 const checks=[],findings=[],P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}},stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v),eq=(a,b)=>stable(a)===stable(b);
 const ok=(name,v,e)=>{checks.push({name,pass:v===true,...(e===undefined?{}:{evidence:e})});if(v!==true)throw Error(name)},body=v=>typeof v==="string"?v:v.content;
 const facts=input.facts,basePacket=JSON.parse(input.baseline.raw),base=Object.fromEntries(Object.entries(basePacket.files).map(([p,v])=>[p,body(v)])),files=draft.files,oldSpec=JSON.parse(base["input.json"]),spec=draft.spec,row=spec.modules[0],short=facts.short,target="targets/"+short+"/";
 const packet=JSON.parse(input.source_packet.raw),review=JSON.parse(input.source_review.raw),source=files["sources/"+short+".lean.txt"],audit=files["audits/"+short+".lean.txt"];
 const oldPacket=JSON.parse(base[target+"SOURCE_PACKET.json"]),oldReview=JSON.parse(base[target+"support_source_review.json"]),oldSource=base["sources/"+short+".lean.txt"];
 ok("exact immutable baseline",eq(P(input.baseline.raw),input.baseline.pin)&&input.baseline.pin.git_blob===facts.baseline_controller_blob);
 ok("exact current R1 packet",eq(P(input.source_packet.raw),input.source_packet.pin)&&input.source_packet.pin.git_blob===facts.source_packet_blob);
 ok("exact actual independent delta review",eq(P(input.source_review.raw),input.source_review.pin)&&input.source_review.pin.git_blob===facts.source_review_blob);
 const br=JSON.parse(input.baseline_controller_review.raw);
 ok("baseline independent1173+22",br.checks_passed===1173&&br.findings_count===22&&eq(br.packet,input.baseline.pin)&&br.correction_requests.length===0);
 ok("current R1 exact source packet body",source===body(packet.files[short+".lean.txt"])&&eq(P(source),review.source));
 ok("unchanged whole full1 audit",audit===body(packet.files["ImportedAudit.lean.txt"])&&audit===base["audits/"+short+".lean.txt"]&&eq(P(audit),review.audit));
 ok("actual Support source delta scope",review.status==="PASS_INDEPENDENT_SOURCE_DELTA_API_NATIVE_PENDING"&&review.reviewer==="/root/support_witness_lean"&&review.source_author==="/root/direct196_frontier"&&review.source_correction_requested===false);
 ok("all actual232 source checks",review.check_count===232&&review.checks.length===232&&review.all_checks_pass===true&&review.checks.every(c=>c.pass===true));
 ok("all actual9 findings",review.mathematical_finding_count===9&&review.findings.length===9);
 ok("source reviewer no native or original acquisition",["lean","checker","old_native","new_native","host","provider_original_acquisitions","ref_actions"].every(k=>review.execution[k]===0));
 ok("original full1 review retained separately",eq(P(base[target+"SOURCE_PACKET.json"]),review.original_packet)&&["bytes","sha256","git_blob"].every(k=>P(base[target+"support_source_review.json"])[k]===review.original_full_source_review[k]));
 ok("original full1 Root187+19 scope intact",oldReview.status==="PASS_SOURCE_API_NATIVE_PENDING"&&oldReview.check_count===187&&oldReview.checks.length===187&&oldReview.checks.every(c=>c.pass===true)&&oldReview.semantic_check_count===19&&oldReview.semantic_findings.length===19);
 ok("original review exact original source/audit",eq(oldReview.source,P(oldSource))&&eq(oldReview.audit,P(audit)));
 ok("same 13 public arguments and full public type",review.public_arguments.length===13&&source.includes(review.full_public_type)&&oldSource.includes(review.full_public_type));
 ok("exact full expanded audit retained",review.full_expanded_audit===audit);
 let rebuilt=oldSource;
 for(const [i,r] of review.exact_reversible_edits.entries()){ok("source delta forward cardinality "+i,rebuilt.split(r.before).length-1===1);rebuilt=rebuilt.replace(r.before,r.after);}
 ok("complete reviewed source delta",rebuilt===source);
 for(const [i,r] of review.exact_reversible_edits.slice().reverse().entries()){ok("source delta inverse cardinality "+i,rebuilt.split(r.after).length-1===1);rebuilt=rebuilt.replace(r.after,r.before);}
 ok("exact source inverse to original failed body",rebuilt===oldSource);
 ok("five added definitional change commands only",source.match(/^    change /gm).length-(oldSource.match(/^    change /gm)||[]).length===5&&P(source).bytes-P(oldSource).bytes===177);
 const publicMarker="theorem physical_mirrored_four_nine_incoming_modes";
 ok("whole private proof prefix unchanged",source.slice(0,source.indexOf(publicMarker))===oldSource.slice(0,oldSource.indexOf(publicMarker)));
 const oldMeta=JSON.parse(body(oldPacket.files["ENDPOINTS.json"]));
 for(const key of ["module","imports","endpoints","audit_header","type_examples","audit_layout"])ok("unchanged full metadata "+key,eq(draft.metadata[key],oldMeta[key]));
 ok("all input rows except exact source identity unchanged",eq(Object.fromEntries(Object.entries(row).filter(([k])=>!["source_sha256","source_bytes","source_origin"].includes(k))),Object.fromEntries(Object.entries(oldSpec.modules[0]).filter(([k])=>!["source_sha256","source_bytes","source_origin"].includes(k)))));
 for(const key of Object.keys(oldSpec).filter(k=>!["modules","source_origins"].includes(k)))ok("unchanged input "+key,eq(spec[key],oldSpec[key]));
 ok("complete literal full1 audit renderer",row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("")===audit);
 ok("only Foundation old1 and new1/full1/native3",Object.keys(spec.dependencies).length===1&&Object.keys(spec.dependencies)[0]==="P196.Foundations.LychrelDigitSums"&&spec.modules.length===1&&row.endpoints.length===1&&facts.scope.new_native_processes===3&&facts.scope.old_native_processes===0);
 ok("original and current source authority tuple",row.source_origin.packet_blob===facts.source_packet_blob&&row.source_origin.review_blob===facts.source_review_blob&&row.source_origin.original_packet_blob===facts.original_source_packet_blob&&row.source_origin.original_review_blob===facts.original_full_source_review_blob);
 ok("every126 baseline body retained",draft.retention.length===126);
 for(const r of draft.retention)ok("unchanged baseline body "+r.original_path,files[r.preserved_path]===base[r.original_path]&&eq(P(files[r.preserved_path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 ok("all32 original failure files retained",Object.keys(input.original_failure_files).length===32);
 for(const [path,record] of Object.entries(input.original_failure_files)){const rel=path.split("/51934994232_1/")[1];ok("exact original failure body "+rel,files["original-failure/"+rel]===record.content&&eq(P(record.content),{bytes:record.bytes,sha256:record.sha256,git_blob:record.git_blob}));}
 const fail=JSON.parse(files["original-failure/FAILURE.json"]),manifest=JSON.parse(files["original-failure/CUSTODY_MANIFEST.json"]),comp=files["original-failure/original/r91-mirrored-four-nine-incoming-modes-run/modules/00-"+short+"/evidence/compile.log"];
 ok("actual prior failure candidate/run/job",fail.source_candidate===facts.expected_original_failed_candidate&&fail.run===51934994232&&fail.job===160572408510&&fail.attempt===1);
 ok("actual original one failed compile preserved",fail.compile.status==="FAIL"&&fail.compile.exit_code===1&&fail.compile.seconds===6.934224348000001&&fail.compile.source_sha256===P(oldSource).sha256);
 ok("six exact actual diagnostics and full compile bytes",fail.diagnostics.length===6&&P(comp).sha256===fail.compile.log_sha256&&comp===review.original_failure.compile_log);
 ok("failed original sorryAx remains failure only",comp.includes("sorryAx")&&fail.status==="ORIGINAL_COMPILE_FAILED_NO_ACCEPTANCE"&&review.original_failure.accepted===0&&review.original_failure.object_created===false);
 ok("closed original provider budget preserved",fail.original_intake.log===1&&fail.original_intake.archive===0&&fail.original_intake.status==="CLOSED");
 ok("explicit absent original objects and later receipts preserved",manifest.explicit_absent_members===7&&Object.keys(JSON.parse(files["original-failure/ORIGINAL_ABSENT_MEMBERS.json"])).length===7&&Object.values(JSON.parse(files["original-failure/ORIGINAL_ABSENT_MEMBERS.json"])).every(x=>x.status==="ABSENT")&&Object.keys(JSON.parse(files["original-failure/ORIGINAL_ABSENT_MEMBERS.json"])).some(x=>x.endsWith(".olean")));
 for(const [file,expected] of Object.entries(manifest.files))ok("custody manifest exact member "+file,files["original-failure/"+file]!==undefined&&["bytes","sha256","git_blob"].every(k=>P(files["original-failure/"+file])[k]===expected[k]));
 ok("real custody commit only in ancestry",input.failure_locator.commit===facts.proposed_primary_parent&&input.failure_locator.commit==="9f8b3aca7d6df4d891a21aeb94f729a81fb58117"&&input.failure_locator.files.length===32);
 const baselineModel=new Function(input.hash_code+"\n"+base["reproduce_preparation.js"]+";return reproduceModesFoundationPreparation;")()(base,oldSpec,facts.driver,facts.control_schema);
 ok("actual original prepared control matches reviewed baseline",baselineModel.raw===input.baseline_actual_control.raw);
 ok("actual original Foundation copy receipt exact",baselineModel.foundationReceipt.raw===input.baseline_actual_copy.raw&&prepared.foundationReceipt.raw===input.baseline_actual_copy.raw);
 for(const file of [...new Set(draft.recipes.map(r=>r.file))]){let s=base[file];for(const r of draft.recipes.filter(r=>r.file===file)){ok("forward recipe count "+r.label,s.split(r.before).length-1===r.count);s=s.split(r.before).join(r.after);}ok("complete forward file "+file,s===files[file]);for(const r of draft.recipes.filter(r=>r.file===file).slice().reverse()){ok("inverse recipe count "+r.label,s.split(r.after).length-1===r.count);s=s.split(r.after).join(r.before);}ok("complete inverse file "+file,s===base[file]);}
 ok("exactly seven recorded controller recipes",draft.recipes.length===7);
 for(const file of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","export_console_evidence.py","save_job_outcomes.py"])ok("whole protected body "+file,files[file]===base[file]);
 function functions(s){const starts=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<starts.length;i++){const end=i+1<starts.length?starts[i+1].index:s.indexOf("\nif __name__",starts[i].index);out[starts[i][1]]=s.slice(starts[i].index,end<0?s.length:end).trimEnd()+"\n"}return out;}
 const preserved=[];for(const file of [facts.preparer,facts.driver]){const x=functions(files[file]),y=functions(base[file]);for(const [name,raw] of Object.entries(y))if(file!==facts.preparer||name!=="main"){ok("unchanged function "+file+" "+name,x[name]===raw);preserved.push({file,name,pin:P(raw)});}}
 const engine=functions(files["successor_gate.py"]),driver=files[facts.driver],native=driver.slice(driver.indexOf('            records.append(h.run_stage("compile"'),driver.indexOf("            axioms ="));
 ok("unchanged exact686 native call block",P(native).bytes===686&&P(native).sha256==="dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5");
 ok("unchanged exact2118 run_stage",P(engine.run_stage).bytes===2118&&P(engine.run_stage).sha256==="a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2");
 ok("whole native engine limits policy unchanged",P(files["successor_gate.py"]).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6");
 ok("new current object remains absent",!Object.keys(prepared.files).some(p=>p.endsWith(short+".olean"))&&Object.keys(prepared.files).filter(p=>p.endsWith(".olean")).length===1);
 ok("only new original authority provenance added to17 prepared files",Object.keys(prepared.files).length===17&&Object.keys(prepared.files).filter(x=>!Object.hasOwn(baselineModel.files,x)).sort().join("|")===["provenance/"+target+"original_full_source_review.json","provenance/"+target+"original_source_packet.json"].sort().join("|"));
 ok("current ready control contains no pending strings",!JSON.stringify(prepared.control).includes("PENDING"));
 ok("same branch and directory require Root fresh expected-head activation",facts.branch===JSON.parse(base["BUILD_FACTS.json"]).branch&&facts.directory===JSON.parse(base["BUILD_FACTS.json"]).directory);
 ok("unchanged installed workflow except title and derived pins",files["workflow.template.yml"].replace("Modes R1 Full1","Modes Full1")===base["workflow.template.yml"]);
 const prep=files[facts.preparer];
 for(const fragment of ["review['check_count']==232","original_review['check_count']==187","original_review['semantic_check_count']==19","review['mathematical_finding_count']==9","original_audit==audit","review['full_expanded_audit']==audit.decode()","Exact source/review authority differs","Payload membership differs","Exact prepared control differs"])ok("retained concrete preparer guard "+fragment,prep.includes(fragment));
 findings.push(
 "The retry is bound to the exact actual failed Modes source and six original local-let diagnostics; it is not a new theorem or an accepted-target rerun.",
 "The only source change is the independently reviewed five definitional alias commands in three reversible blocks; the entire public type, 13 arguments, old private helpers and full1 audit remain unchanged.",
 "Current Support232+9 delta authority and original Root187+19 full1 authority are both pinned and validated; neither is relabeled as native acceptance.",
 "All126 baseline bodies and all32 existing original failure custody files are retained byte-identically.",
 "Original LOG1/archive0 acquisition remains closed; all current custody transfer reads existing immutable Git bodies, not original provider endpoints.",
 "Only one exact accepted Foundation object/source/trace is copied; no accepted module is compiled or replayed.",
 "Driver main, native686, whole successor29007, run_stage2118, runtime, source policy and exporter are unchanged.",
 "Seven complete forward/inverse recipes cover one source-authority map, preparer review/provenance changes, pure preparation model and workflow documentary title.",
 "Prepared control is a pure data-only preview with17 exact staged file descriptors; current target has no object.",
 "Same original branch and actual failed custody parent require Root's fresh expected-head/no-run guards before the first R1 execution.",
 "Exact original failure output including sorryAx stays failed evidence and supplies no theorem acceptance."
 );
 return{schema:"p196-modes-r1-controller-author-checks-v1",status:"PASS_NARROW_SOURCE_RETRY_STATIC_BINDINGS_NO_NATIVE",author:"/root/verification_route",scope:facts.scope,source_packet:input.source_packet.pin,source_delta_review:input.source_review.pin,original_full_source_review:P(base[target+"support_source_review.json"]),source:P(source),audit:P(audit),baseline:input.baseline.pin,baseline_actual_control:input.baseline_actual_control.pin,baseline_original_copy:input.baseline_actual_copy.pin,
 prepared_control:prepared.pin,prepared_files:prepared.files,foundation_copy_receipt:prepared.foundationReceipt.pin,retained_baseline_files:draft.retention.length,original_failure_files:Object.keys(input.original_failure_files).length,
 recipes:draft.recipes.length,preserved_functions:preserved,native_stage_block:P(native),run_stage:P(engine.run_stage),check_count:checks.length,checks,findings_count:findings.length,findings,correction_requests:[],execution:{javascript_data_validation:true,host:0,python:0,generated_controller:0,lean:0,checker:0,old_native:0,provider_original:0,ref_mutations:0},limitations:["No successful R1 native compilation, replay or audit is claimed.","Old Foundation binary bodies were not reacquired by this controller author.","Independent controller review and Root candidate binding/activation remain outstanding."]};
}
