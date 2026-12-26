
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


function reviewOffsetPairController(input) {
 const checks=[],findings=[],cache=new Map();
 const P=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),v={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,v);return v;};
 const pinOnly=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const check=(id,pass,evidence)=>{checks.push({id,pass:!!pass,evidence});if(!pass)throw Error("Review failure: "+id);};
 const equal=(id,a,b)=>check(id,a===b,{actual:typeof a==="string"?P(a):a,expected:typeof b==="string"?P(b):b});
 const B=x=>typeof x==="string"?x:x.content;
 const packet=JSON.parse(input.proposalRaw),baseline=JSON.parse(input.baselineRaw),accepted=JSON.parse(input.acceptedControllerRaw);
 const F=Object.fromEntries(Object.entries(packet.files).map(([n,v])=>[n,B(v)]));
 const BF=Object.fromEntries(Object.entries(baseline.files).map(([n,v])=>[n,B(v)]));
 const AF=Object.fromEntries(Object.entries(accepted.files).map(([n,v])=>[n,B(v)]));
 const spec=JSON.parse(F["input.json"]),control=JSON.parse(packet.expected_prepared_control.content),manifest=JSON.parse(F["payload_manifest.json"]);
 const derivation=JSON.parse(F["CONTROLLER_DERIVATION.json"]),facts=JSON.parse(F["BUILD_FACTS.json"]);
 const foundation="P196.Foundations.LychrelDigitSums",repeat="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",incoming="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 const modules=["P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming","P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming"];
 const branch="research/serotine91-offset-seven-wrap-two-verify-20261224",dir="research/checkpoints/serotine91-offset-seven-wrap-two-verification-20261224",workflowPath=".github/workflows/serotine91-offset-seven-wrap-two.yml";
 const scope={new_module_count:2,new_endpoint_count:2,new_native_processes:6,old_module_count:3,old_native_processes:0,project_import_closure_count:5};
 for(const [label,raw,bytes,sha,g]of [
 ["proposal",input.proposalRaw,1692535,"5b6535f14a47487ba64e52192e6ad27a1c38521d9bbfcaf8982a74ec22c7b253","501abba62c2485e5cecb9cb17640f853386055ea"],
 ["baseline",input.baselineRaw,1639674,"78e2107a28c9a74f1a0c8a6f9217aaaad34039036a921d20345d98a14ea94635","2bdcd83cd7aa285e58e06a6ecc18b28c1bb15c21"],
 ["accepted_controller",input.acceptedControllerRaw,3878934,"e067e4c19f7d4ff297b5bcad1583fab950eb998dc8c07f6f5aa71bdf9d73d08b","6d542bfa9d222725fd1b067e7be208839810b94a"],
 ["incoming_root_approval",input.incomingApprovalRaw,59063,"35868e8168695c2aa9a1625ae618a7913618218787a9ffdf9d257aafe15a4bf2","0a40b5f7847186e5184d78b9165679d085c8363b"]])
  check("immutable_"+label,eq(P(raw),{bytes,sha256:sha,git_blob:g}),P(raw));
 check("exact_scope_all_layers",eq(packet.scope,scope)&&eq(spec.scope,scope)&&eq(facts.scope,scope),scope);
 check("dedicated_branch_and_paths",packet.branch===branch&&packet.directory===dir&&packet.workflow_path===workflowPath&&spec.expected_branch===branch&&facts.branch===branch,{branch,directory:dir,workflow:workflowPath});
 check("inactive_no_native_no_refs",packet.candidate===null&&packet.branch_created===false&&packet.workflow_installed===false&&packet.activated===false&&packet.native_executions===0&&packet.old_native_executions===0&&packet.provider_log_acquisitions===0&&packet.provider_proof_archives_acquired===0,{candidate:packet.candidate,activated:packet.activated});
 check("original_primary_parent",packet.proposed_primary_parent==="644911635ebfe5ce873e90a3e272bb16eeab30a6"&&eq(packet.proposed_additional_commit_parents,[]),{primary:packet.proposed_primary_parent});
 check("root_only_activation_and_intake",packet.activation_and_original_custody_owner==="/root"&&packet.controller_author==="/root/verification_route"&&packet.independent_controller_review===null&&packet.independent_controller_review_required===true,{author:packet.controller_author,owner:packet.activation_and_original_custody_owner});
 check("payload_member_count_95",Object.keys(F).length===95&&packet.payload_file_count===95,{count:Object.keys(F).length});
 for(const [n,s]of Object.entries(F)){
  check("payload_identity:"+n,typeof s==="string"&&eq(P(s),pinOnly(packet.files[n])),P(s));
  check("safe_payload_path:"+n,n.length>0&&!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(x=>x==="."||x===".."||x===""),{path:n});
 }
 check("manifest_exact_member_set",eq(Object.keys(manifest.files).sort(),Object.keys(F).filter(n=>n!=="payload_manifest.json").sort()),{manifest_entries:Object.keys(manifest.files).length});
 for(const [n,d]of Object.entries(manifest.files)){const q=P(F[n]);check("manifest_pin:"+n,eq(d,{bytes:q.bytes,sha256:q.sha256}),d);}
 check("manifest_schema_and_descriptor",manifest.schema==="p196-offset-seven-wrap-two-payload-v1"&&eq(packet.manifest,P(F["payload_manifest.json"])),packet.manifest);
 const treeMap={};
 function tree(prefix,names){
   const direct=new Map();
   for(const path of names){const tail=path.slice(prefix.length),slash=tail.indexOf("/"),n=slash<0?tail:tail.slice(0,slash);if(!direct.has(n))direct.set(n,{tree:slash>=0,paths:[]});direct.get(n).paths.push(path);}
   const entries=[...direct].map(([name,d])=>({name,type:d.tree?"tree":"blob",sha:d.tree?tree(prefix+name+"/",d.paths):P(F[d.paths[0]]).git_blob}));
   entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
   const bytes=[];for(const e of entries){bytes.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"));for(let j=0;j<40;j+=2)bytes.push(parseInt(e.sha.slice(j,j+2),16));}
   const sha=sha1([...utf8("tree "+bytes.length+"\0"),...bytes]);treeMap[prefix.replace(/\/$/,"")]={sha,entries};return sha;
 }
 const treeRoot=tree("",Object.keys(F));
 check("whole_payload_git_tree",treeRoot==="575d02a2d68e00c11e87ff9451f19d193bdc1b16"&&treeRoot===packet.computed_payload_tree,{root:treeRoot,trees:Object.keys(treeMap).length});
 for(const [path,t]of Object.entries(treeMap))check("tree_identity:"+path,eq(t,packet.computed_trees[path]),{sha:t.sha,entries:t.entries.length});
 check("no_unaccounted_tree",eq(Object.keys(treeMap).sort(),Object.keys(packet.computed_trees).sort()),{trees:Object.keys(treeMap).length});
 const rename={"prepare_offset_pair.py":"prepare_zero_following.py","offset_seven_wrap_two_gate.py":"zero_following_three_gate.py","workflow.template.yml":"workflow.template.yml","export_console_evidence.py":"export_console_evidence.py","save_job_outcomes.py":"save_job_outcomes.py"};
 const recipes=[...derivation.control_recipes,...derivation.support_recipes];
 check("exact_declared_recipe_counts",derivation.control_recipes.length===44&&derivation.support_recipes.length===14,{control:44,support:14});
 const grouped={};for(const r of recipes)(grouped[r.path]??=[]).push(r);
 for(const [path,list]of Object.entries(grouped)){
   const old=BF[rename[path]];equal("baseline_control_history:"+path,F["history/baseline-controls/"+rename[path]],old);
   let current=old; const inverseSteps=[];
   list.forEach((r,i)=>{
     const positions=[];for(let at=current.indexOf(r.from);at>=0;at=current.indexOf(r.from,at+r.from.length))positions.push(at);
     check("recipe_forward:"+path+":"+i,positions.length===r.count&&r.from!==r.to,{count:positions.length,expected:r.count,from:P(r.from),to:P(r.to)});
     const inserted=positions.map((at,j)=>at+j*(r.to.length-r.from.length));
     current=current.split(r.from).join(r.to);inverseSteps.push({recipe:r,positions:inserted});
   });
   equal("whole_forward_control:"+path,current,F[path]);
   for(let i=inverseSteps.length-1;i>=0;i--){
     const {recipe:r,positions}=inverseSteps[i];
     check("recipe_inverse:"+path+":"+i,positions.every(at=>current.slice(at,at+r.to.length)===r.to),{exact_insertions:positions});
     for(let j=positions.length-1;j>=0;j--){const at=positions[j];current=current.slice(0,at)+r.from+current.slice(at+r.to.length);}
   }
   equal("whole_inverse_control:"+path,current,old);
 }
 for(const n of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","validate_original_texts.js"]){
   equal("unchanged_baseline_body:"+n,F[n],BF[n]);equal("unchanged_accepted_body:"+n,F[n],AF[n]);
 }
 for(const n of Object.keys(BF).filter(n=>n.startsWith("original-repeat-zero/")))equal("unchanged_original_repeat_zero:"+n,F[n],BF[n]);
 function functions(s){const starts=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<starts.length;i++){const begin=starts[i].index,tail=s.slice(begin),m=tail.slice(1).search(/\n(?:def |class |if __name__)/);const end=m<0?s.length:begin+1+m;out[starts[i][1]]=s.slice(begin,end);}return out;}
 for(const span of derivation.inherited_function_spans){const a=functions(F[span.file])[span.name],b=functions(BF[rename[span.file]])[span.name];equal("inherited_function:"+span.file+":"+span.name,a,b);}
 const main=functions(F["offset_seven_wrap_two_gate.py"]).main,oldMain=functions(BF["zero_following_three_gate.py"]).main;
 const native=s=>{const a=s.indexOf('        for index, row in enumerate(rows):'),b=s.indexOf('        h.require(h.NATIVE_PROCESSES ==',a);if(a<0||b<=a)throw Error("Native loop boundary absent");return s.slice(a,b);};
 equal("complete_native_module_loop_unchanged",native(main),native(oldMain));

 equal("incoming_root_approval_direct_read",F["original-incoming/root_acceptance.json"],input.incomingApprovalRaw);
 const rootApproval=JSON.parse(input.incomingApprovalRaw),originalControl=JSON.parse(F["original-incoming/prepared_control.json"]),originalRun=JSON.parse(F["original-incoming/root_result.json"]),bound=spec.accepted_incoming;
 const expectedIncoming=JSON.parse(F["incoming/EXPECTED_ROW.json"]),adapter=F["incoming_binding.py"];
 const descriptorLiteral=adapter.match(/ORIGINAL_FILES = json\.loads\(r'''([\s\S]*?)'''\)/);
 check("incoming_descriptor_literal_json",!!descriptorLiteral,{found:!!descriptorLiteral});
 const descriptors=JSON.parse(descriptorLiteral[1]);
 check("incoming_all_31_descriptors",Object.keys(descriptors).length===31&&eq(descriptors,bound.files)&&eq(bound,packet.original_incoming)&&eq(bound,JSON.parse(F["original-incoming/COPY_DESCRIPTOR.json"])),{roles:Object.keys(descriptors)});
 const roleFile=role=>role==="source"?"source.lean.txt":role==="audit"?"audit.lean.txt":role==="prefix_source"?"prefix_source.lean.txt":role==="prefix_audit"?"prefix_audit.lean.txt":role.endsWith("_log")?role+".log":role+".json";
 const material={};
 for(const [role,d]of Object.entries(descriptors)){
   check("immutable_original_location:"+role,d.commit==="644911635ebfe5ce873e90a3e272bb16eeab30a6"&&d.path.startsWith("reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/")&&!d.path.includes("..")&&!d.path.includes("\\"),{commit:d.commit,path:d.path});
   if(role!=="object"){material[role]=F["original-incoming/"+roleFile(role)];check("original_incoming_raw:"+role,typeof material[role]==="string"&&eq(P(material[role]),pinOnly(d)),pinOnly(d));}
 }
 check("exact_30_original_texts_binary_descriptor_only",Object.keys(material).length===30&&!Object.hasOwn(material,"object")&&packet.actual_original_object_body_read_by_author===false&&packet.actual_original_object_bound_to_root_approval===true,{raw_text_count:30,binary_body_read_in_this_review:false});
 check("root_approval_actual_original_identity",rootApproval.schema==="p196-root-corrected-three-r1-original-acceptance-v1"&&rootApproval.status==="PASS_ROOT_ORIGINAL_NINE_STAGES_FULL4_SOURCE_TYPES_OBJECTS_AND_RUNTIME"&&rootApproval.candidate==="4dae1f189b95a90eada5f9ec0b7fde9a31fca584"&&String(rootApproval.run)==="51917488653"&&rootApproval.job===160516686019&&rootApproval.attempt===1,{candidate:rootApproval.candidate,run:rootApproval.run,job:rootApproval.job});
 check("root_actual_scope_and_recorded_checks",rootApproval.new_native_processes===9&&rootApproval.old_native_processes===0&&rootApproval.root_check_count===176&&rootApproval.checks.length===176&&rootApproval.checks.every(c=>c.passed===true)&&rootApproval.decoder_checks===924,{stages:9,root_checks:176,decoder_checks:924});
 check("root_original_acquisition_and_acceptance_accounting",rootApproval.original_log_acquisitions===1&&rootApproval.original_archive_acquisitions===0&&rootApproval.owned_groups_after===rootApproval.owned_groups_before+3,{logs:1,archives:0,accepted_delta:3});
 check("exact_original_controller_and_review",rootApproval.controller===P(input.acceptedControllerRaw).git_blob&&rootApproval.controller_review==="4bd00fafb0d40c26b6e3671d4883fc457908ee57",{controller:rootApproval.controller,review:rootApproval.controller_review});
 const originalNames=["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap",incoming,"P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter"],counts=[1,2,1];
 check("current_incoming_scope_and_original_index",spec.status==="READY_WITH_GENUINE_REPEAT_ZERO_AND_INCOMING_FULL2"&&bound.status==="ROOT_ACCEPTED_ORIGINAL_INCOMING_FULL2"&&bound.module===incoming&&bound.original_batch_index===1&&bound.original_endpoint_count===2&&bound.original_native_processes===3&&bound.native_reruns===0,{index:1,full_types:2,old_native_reruns:0});
 check("whole_original_batch_preserved",eq(bound.original_batch_modules,originalNames)&&eq(bound.original_endpoint_counts,counts)&&bound.original_batch_native_processes===9&&eq(originalControl.modules.map(r=>r.module),originalNames)&&eq(originalControl.modules.map(r=>r.endpoints.length),counts),{names:originalNames,counts});
 check("original_expected_row_exact",eq(expectedIncoming,originalControl.modules[1])&&eq(expectedIncoming,JSON.parse(material.module_control))&&eq(expectedIncoming.imports,[repeat]),{selected_module:expectedIncoming.module});
 check("original_prepare_run_values_equal_distinct_raws",eq(originalControl,JSON.parse(material.run_control))&&P(material.prepared_control).sha256!==P(material.run_control).sha256,{prepared:P(material.prepared_control),run:P(material.run_control)});
 check("original_full_control_pin_and_accepted_expected_control",eq(P(material.prepared_control),pinOnly(accepted.expected_prepared_control))&&eq(P(material.prepared_control),pinOnly(packet.actual_original_prepared_control_bound.pin)),P(material.prepared_control));
 const originalInput=JSON.parse(material.original_input);
 check("original_input_semantics",eq(originalInput.modules,originalControl.modules)&&eq(originalInput.dependencies,originalControl.dependencies)&&eq(originalInput.accepted_repeat_zero,originalControl.accepted_repeat_zero),{original_input:P(material.original_input)});
 check("original_old2_same_current_identities",eq(originalControl.dependencies,bound.original_dependencies)&&eq(originalControl.dependencies,{[foundation]:spec.dependencies[foundation],[repeat]:spec.dependencies[repeat]})&&originalControl.dependency_compilations===0&&originalControl.dependency_replays===0,originalControl.dependencies);
 check("same_repeat_zero_descriptor_across_original_and_current",eq(originalControl.accepted_repeat_zero,spec.accepted_repeat_zero)&&eq(spec.accepted_repeat_zero,JSON.parse(BF["input.json"]).accepted_repeat_zero)&&eq(spec.accepted_repeat_zero,packet.original_repeat_zero),{repeat_zero_original_index:spec.accepted_repeat_zero.original_batch_index});
 check("same_runtime_toolchain_original_current",eq(originalControl.runtime,spec.runtime)&&originalControl.toolchain===spec.toolchain&&originalControl.checker_commit===spec.checker_commit,{toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime});
 check("accepted_driver_hash_original",originalControl.files["zero_following_three_gate.py"].sha256===P(AF["zero_following_three_gate.py"]).sha256&&P(AF["zero_following_three_gate.py"]).sha256==="23ab4c0c9e160d29cba16877eaa579ab1afd45f957980b20622ee8d7bad20b49",{driver:P(AF["zero_following_three_gate.py"])});
 const auditOf=r=>r.audit_header+r.type_examples.join("\n")+"\n"+r.endpoints.map(e=>"#print axioms "+e+"\n").join("");
 equal("original_selected_full2_audit",material.audit,auditOf(expectedIncoming));
 const inventory=Object.fromEntries(rootApproval.text_inventory.map(d=>[d.path,d]));
 check("original_inventory_unique",Object.keys(inventory).length===rootApproval.text_inventory.length,{count:Object.keys(inventory).length});
 for(const [role,d]of Object.entries(descriptors))if(!["object","root_acceptance"].includes(role))check("root_inventory_binding:"+role,eq(pinOnly(inventory[d.original_path]),pinOnly(d)),{original_path:d.original_path,pin:pinOnly(d)});
 check("whole_original_root_result",originalRun.status==="THREE_MODULES_FOUR_ENDPOINTS_PASS"&&originalRun.source_commit===rootApproval.candidate&&String(originalRun.workflow_run)===String(rootApproval.run)&&originalRun.native_processes===9&&originalRun.dependency_compilations===0&&originalRun.dependency_replays===0&&originalRun.accepted_modules.length===3&&rootApproval.modules.length===3&&rootApproval.records.length===9&&eq(originalRun.endpoints,originalControl.modules.flatMap(r=>r.endpoints)),{modules:3,endpoints:4,stages:9});
 const work=JSON.parse(material.compile).cwd,compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker",limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200};
 check("original_work_path",work.startsWith("/")&&work.endsWith("/r91-zero-following-three-r1-run/work"),{cwd:work});
 for(let i=0;i<3;i++){
   const row=originalControl.modules[i],entry=rootApproval.modules[i],result=originalRun.accepted_modules[i],rel="modules/"+String(i).padStart(2,"0")+"-"+row.module.split(".").pop();
   check("original_module_identity:"+i,entry.module===row.module&&result.module===row.module&&eq(entry.endpoints,row.endpoints)&&eq(result.endpoints,row.endpoints)&&eq(entry.full_types,row.type_examples)&&eq(result.explicit_type_examples,row.type_examples),{module:row.module,full_types:row.endpoints.length});
   check("original_module_pins:"+i,entry.source.bytes===row.source_bytes&&entry.source.sha256===row.source_sha256&&result.source_sha256===row.source_sha256&&entry.audit.bytes===row.audit_bytes&&entry.audit.sha256===row.audit_sha256&&result.audit_sha256===row.audit_sha256&&result.object_sha256===entry.object.sha256&&result.object_bytes===entry.object.bytes&&result.result_sha256===entry.result.sha256,{source:entry.source,audit:entry.audit,object:entry.object,result:entry.result});
   check("original_module_result_context:"+i,result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.control_sha256===P(material.prepared_control).sha256&&result.driver_sha256===P(AF["zero_following_three_gate.py"]).sha256&&result.source_commit===rootApproval.candidate&&String(result.workflow_run)===String(rootApproval.run)&&result.full_type_examples===counts[i]&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0,{result_path:result.result_path});
   check("original_module_authorities:"+i,entry.original_source_packet===row.source_origin.packet_blob&&result.original_source_packet_blob===row.source_origin.packet_blob&&entry.independent_source_review===row.source_origin.review_blob&&result.independent_source_review_blob===row.source_origin.review_blob&&eq(entry.axioms,result.axioms),{packet:row.source_origin.packet_blob,review:row.source_origin.review_blob});
   check("original_module_paths:"+i,result.result_path===rel+"/result.json"&&entry.result_path==="r91-zero-following-three-r1-run/"+rel+"/result.json"&&entry.source_path==="r91-zero-following-three-r1-run/work/"+row.module.replaceAll(".","/")+".lean"&&entry.object_path===entry.source_path.slice(0,-5)+".olean"&&entry.audit_path==="r91-zero-following-three-r1-run/"+rel+"/ImportedAudit.lean",{module:row.module});
   const src=work+"/"+row.module.replaceAll(".","/")+".lean",obj=src.slice(0,-5)+".olean",au=work.slice(0,-5)+"/"+rel+"/ImportedAudit.lean";
   const commands=[[compiler,"-DwarningAsError=true","-j1","-o",obj,src],[checker,"-v",row.module],[compiler,"-DwarningAsError=true","-j1",au]];
   check("original_module_three_records:"+i,result.records.length===3,{records:result.records.length});
   ["compile","replay","audit"].forEach((stage,k)=>{const rec=result.records[k],summary=rootApproval.records[i*3+k],log=inventory["r91-zero-following-three-r1-run/"+rel+"/evidence/"+stage+".log"];
    check("original_stage_command:"+i+":"+stage,rec.stage===stage&&rec.status==="PASS"&&rec.exit_code===0&&eq(rec.command,commands[k])&&rec.cwd===work&&rec.LEAN_PATH===work&&rec.LEAN_NUM_THREADS==="1"&&eq(rec.limits,limits),{command:rec.command,limits:rec.limits});
    check("original_stage_same_object:"+i+":"+stage,rec.source_sha256===row.source_sha256&&rec.audit_source_sha256===row.audit_sha256&&rec.object_sha256===entry.object.sha256&&rec.object_bytes===entry.object.bytes&&rec.log_sha256===log.sha256&&(stage==="compile"?!Object.hasOwn(rec,"input_object_sha256"):rec.input_object_sha256===rec.object_sha256),{object:entry.object,log:pinOnly(log)});
    check("original_stage_root_summary:"+i+":"+stage,summary.module===row.module&&summary.stage===stage&&eq(summary.command,rec.command)&&summary.seconds===rec.seconds&&summary.source_sha256===rec.source_sha256&&eq(summary.object,entry.object)&&eq(summary.log,pinOnly(log))&&Number.isFinite(rec.seconds)&&rec.seconds>=0,{seconds:rec.seconds});
   });
 }

 function parseAxioms(text,endpoints,label){
   const re=/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g,records=[...text.matchAll(re)],out={};
   check("axiom_records:"+label,records.length===endpoints.length&&eq(records.map(m=>m[1]).sort(),[...endpoints].sort())&&text.replace(re,"").trim()==="",{endpoints});
   for(const m of records){out[m[1]]=m[2].split(",").map(s=>s.trim()).filter(Boolean);check("allowed_axioms:"+label+":"+m[1],out[m[1]].every(a=>["propext","Classical.choice","Quot.sound"].includes(a)),out[m[1]]);}return out;
 }
 const prefix=rootApproval.modules.slice(0,1).map(e=>({module:e.module,source_sha256:e.source.sha256,object_sha256:e.object.sha256,result_sha256:e.result.sha256}));
 check("same_original_center_prefix",eq(bound.original_accepted_prefix,prefix)&&eq(JSON.parse(material.dependency_reuse).accepted_prior_targets,prefix),prefix);
 check("selected_root_full2_binding",eq(bound.original_accepted_import,rootApproval.modules[1])&&eq(pinOnly(descriptors.object),rootApproval.modules[1].object)&&bound.object_bytes===2093992&&bound.identity.source_sha256===P(material.source).sha256&&bound.identity.object_sha256===descriptors.object.sha256&&eq(bound.identity,spec.dependencies[incoming]),{object:pinOnly(descriptors.object)});
 check("current_restore_scope_excludes_prefix",eq(bound.restoration_scope.semantic_source_imports,[repeat])&&eq(bound.restoration_scope.restored_modules,[foundation,repeat,incoming])&&eq(bound.restoration_scope.original_prefix_modules,[originalNames[0]])&&bound.restoration_scope.original_prefix_objects_restored===false,bound.restoration_scope);
 for(const [i,prefixKey]of [[0,"prefix_"],[1,""]]){
   const row=originalControl.modules[i],entry=rootApproval.modules[i],resultRole=i===0?"prefix_result":"module_result",res=JSON.parse(material[resultRole]),rr=originalRun.accepted_modules[i],reuse=JSON.parse(material[prefixKey+"dependency_reuse"]);
   check("raw_module_result_binding:"+i,Object.entries(res).every(([k,v])=>eq(v,rr[k]))&&rr.result_sha256===P(material[resultRole]).sha256&&eq(P(material[resultRole]),entry.result),{result:P(material[resultRole])});
   check("raw_full_source_audit_control:"+i,eq(P(material[prefixKey+"source"]),entry.source)&&eq(P(material[prefixKey+"audit"]),entry.audit)&&material[prefixKey+"audit"]===auditOf(row)&&eq(JSON.parse(material[prefixKey+"module_control"]),row),{source:P(material[prefixKey+"source"]),audit:P(material[prefixKey+"audit"])});
   check("raw_dependency_context:"+i,eq(reuse.original_dependencies,originalControl.dependencies)&&eq(reuse.accepted_prior_targets,rootApproval.modules.slice(0,i).map(e=>({module:e.module,source_sha256:e.source.sha256,object_sha256:e.object.sha256,result_sha256:e.result.sha256})))&&reuse.dependency_compilations===0&&reuse.dependency_replays===0,{prefix_length:reuse.accepted_prior_targets.length});
   const stageRecords=["compile","replay","audit_record"].map(n=>JSON.parse(material[prefixKey+n]));
   check("raw_stage_array_exact:"+i,eq(res.records,stageRecords),{records:3});
   stageRecords.forEach((r,k)=>{const logRole=["compile_log","replay_log","audit_log"][k];check("raw_stage_log_context:"+i+":"+k,r.log_sha256===P(material[prefixKey+logRole]).sha256&&r.dependency_reuse_sha256===P(material[prefixKey+"dependency_reuse"]).sha256,{log:P(material[prefixKey+logRole]),context:P(material[prefixKey+"dependency_reuse"])});});
   const axioms=parseAxioms(material[prefixKey+"audit_log"],row.endpoints,"original_"+i);check("raw_complete_axiom_map:"+i,eq(axioms,res.axioms)&&eq(axioms,entry.axioms),axioms);
 }
 const oldRuntime=JSON.parse(material.runtime_receipt),fc=JSON.parse(material.foundation_copy),rc=JSON.parse(material.repeat_zero_copy);
 check("actual_original_runtime_receipt",oldRuntime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&oldRuntime.artifact_id===17786433755&&oldRuntime.manifest_sha256===spec.runtime.manifest_sha256&&oldRuntime.export_receipt_sha256===spec.runtime.export_receipt_sha256&&oldRuntime.destination==="/workspace/scratch/ffba608bf883/native_runtime"&&["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"].every(k=>oldRuntime[k]===0),{runtime_receipt:P(material.runtime_receipt)});
 check("actual_foundation_copy_receipt",fc.status==="EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE"&&["native_processes","dependency_compilations","dependency_replays","provider_proof_archives_downloaded"].every(k=>fc[k]===0),fc);
 check("actual_repeat_zero_copy_receipt",rc.status==="EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY"&&rc.module===repeat&&eq(rc.identity,spec.dependencies[repeat])&&eq(rc.original_accepted_prefix,spec.accepted_repeat_zero.original_accepted_prefix)&&["native_processes","dependency_compilations","dependency_replays"].every(k=>rc[k]===0),{pin:P(material.repeat_zero_copy),prefix_length:rc.original_accepted_prefix.length});
 check("original_absent_traces_retained",eq(rootApproval.absent,originalNames.map(n=>({path:"r91-zero-following-three-r1-run/work/"+n.replaceAll(".","/")+".trace",status:"ABSENT"}))),rootApproval.absent);
 const constants=Object.fromEntries([...adapter.matchAll(/^(SOURCE_PIN|OBJECT_PIN|AUDIT_PIN|APPROVAL_PIN|CONTROL_PIN|ROOT_PIN|LIMITS) = (\{[^\n]*\})$/gm)].map(m=>[m[1],JSON.parse(m[2])]));
 for(const [c,role]of [["SOURCE_PIN","source"],["OBJECT_PIN","object"],["AUDIT_PIN","audit"],["APPROVAL_PIN","root_acceptance"],["CONTROL_PIN","prepared_control"],["ROOT_PIN","root_result"]])check("incoming_adapter_constant:"+c,eq(constants[c],pinOnly(descriptors[role])),constants[c]);
 check("incoming_adapter_unchanged_resource_limits",eq(constants.LIMITS,limits),constants.LIMITS);
 check("incoming_adapter_fixed_original_context",adapter.includes('ORIGINAL_INDEX = 1')&&adapter.includes('ORIGINAL_RUN = "51917488653"')&&adapter.includes('ORIGINAL_JOB = 160516686019')&&adapter.includes('ORIGINAL_CARRIER = "644911635ebfe5ce873e90a3e272bb16eeab30a6"')&&adapter.includes('ORIGINAL_COUNTS = [1, 2, 1]'),{index:1,counts:[1,2,1]});
 const adapterFns=functions(adapter);
 check("new_adapter_is_data_only",eq([...adapter.matchAll(/^(?:import|from) .+$/gm)].map(m=>m[0]),["import hashlib","import json","import math","from pathlib import PurePosixPath"])&&!/\b(?:subprocess|Popen|urlopen|requests|write_bytes|write_text|os\.system|exec\(|eval\()/.test(adapter)&&eq(Object.keys(adapterFns),["require","pin","identity","require_ready","repeat_zero_view","expected_audit","validate_incoming"]),{functions:Object.keys(adapterFns)});
 check("repeat_view_changes_only_status",adapterFns.repeat_zero_view.includes('    require_ready(spec)\n    view = dict(spec)\n    view["status"] = "READY_WITH_GENUINE_REPEAT_ZERO_FULL2"\n    return view'),{original_spec_mutated:false});
 const guardTexts=[
 'require(set(material) == set(REQUIRED)', 'require(pin(raw) == identity(descriptor)',
 'and control["modules"][1] == expected_row','and expected_row["imports"] == [REPEAT_ZERO]',
 'require(json.loads(material["run_control"]) == control',
 'reuse["accepted_prior_targets"] == bound["original_accepted_prefix"]',
 'require(bound["original_accepted_prefix"] == expected_prefix',
 'approval["modules"][1]["object"] == pin(material["object"])',
 'record["input_object_sha256"] == record["object_sha256"]',
 'and record["limits"] == LIMITS',
 'material[prefix+"audit"].decode() == expected_audit(row)',
 'result["axioms"] == entry["axioms"] == axioms',
 'and restoration.get("original_prefix_objects_restored") is False',
 '"prefix_objects_restored":False',
 '"native_processes":0,"dependency_compilations":0,"dependency_replays":0'
 ];
 for(let i=0;i<guardTexts.length;i++)check("new_adapter_mandatory_guard:"+i,adapter.includes(guardTexts[i]),{literal:guardTexts[i]});
 const repeatBound=spec.accepted_repeat_zero,repeatMaterial={};
 for(const [role,d]of Object.entries(repeatBound.files))if(role!=="object"){const raw=F["original-repeat-zero/"+roleFile(role)];repeatMaterial[role]=raw;check("repeat_zero_original_raw:"+role,typeof raw==="string"&&eq(P(raw),pinOnly(d)),pinOnly(d));}
 check("repeat_zero_whole_original_context",repeatBound.original_batch_index===3&&repeatBound.original_batch_modules.length===5&&eq(repeatBound.original_endpoint_counts,[1,1,2,2,2])&&repeatBound.original_batch_native_processes===15&&repeatBound.original_accepted_prefix.length===3&&repeatBound.native_reruns===0,{modules:repeatBound.original_batch_modules,counts:repeatBound.original_endpoint_counts,index:3});
 const repeatApproval=JSON.parse(repeatMaterial.root_acceptance),selectedRepeat=Object.values(repeatApproval.accepted).find(x=>x.module===repeat);
 check("repeat_zero_root_object_binding",!!selectedRepeat&&eq(selectedRepeat.object,pinOnly(repeatBound.files.object))&&eq(selectedRepeat.source,P(repeatMaterial.source))&&eq(selectedRepeat.audit,P(repeatMaterial.audit)),{object:pinOnly(repeatBound.files.object),raw_binary_read:false});
 check("only_three_current_dependencies",eq(Object.keys(spec.dependencies).sort(),[foundation,repeat,incoming].sort())&&eq(control.dependencies,spec.dependencies),spec.dependencies);

 const targetBindings=[];
 for(let i=0;i<modules.length;i++){
   const m=modules[i],short=m.split(".").pop(),base="targets/"+short+"/",row=spec.modules[i],sr=F["sources/"+short+".lean.txt"],au=F[row.audit_path],rawPacket=F[base+"SOURCE_PACKET.json"],rawReview=F[base+"support_source_review.json"],sp=JSON.parse(rawPacket),review=JSON.parse(rawReview),metadata=JSON.parse(F[base+"ENDPOINTS.json"]),authority=spec.source_origins[m];
   const expectedSourcePackets=["71a454b006f084fc4cac4bca157abcc1d9a8f9fc","f41b957a980bb73f0c5fe7d83cc6920f712d55f0"],expectedReviewBlobs=["c8c721fac8f952a803a142a944f5ecf5897d9212","c89c299b5b541b95da99ea2835ac91344eb7d7df"];
   check("target_authority:"+i,P(rawPacket).git_blob===expectedSourcePackets[i]&&P(rawReview).git_blob===expectedReviewBlobs[i]&&authority.packet_blob===expectedSourcePackets[i]&&authority.review_blob===expectedReviewBlobs[i]&&eq(authority,packet.source_authorities[m])&&eq(row.source_origin,authority)&&row.original_source_commit===null,{packet:P(rawPacket),review:P(rawReview)});
   equal("source_review_direct_immutable_read:"+i,rawReview,input.sourceReviewRaws[i]);
   equal("target_source_embedded_packet:"+i,sr,B(sp.files[short+".lean.txt"]));
   equal("target_audit_embedded_packet:"+i,au,B(sp.files["ImportedAudit.lean.txt"]));
   equal("target_metadata_embedded_packet:"+i,F[base+"ENDPOINTS.json"],B(sp.files["ENDPOINTS.json"]));
   check("target_review_scope:"+i,review.status==="PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING"&&review.check_count===[374,215][i]&&review.reviewer==="/root/verification_route"&&review.module===m&&eq(review.source,P(sr))&&eq(review.audit,P(au))&&review.correction_requested===false,{status:review.status,check_count:review.check_count,reviewer:review.reviewer});
   check("target_full1_row:"+i,row.module===m&&row.endpoints.length===1&&row.type_examples.length===1&&["module","endpoints","audit_header","type_examples","audit_layout"].every(k=>eq(row[k],metadata[k]))&&row.source_bytes===P(sr).bytes&&row.source_sha256===P(sr).sha256&&row.audit_bytes===P(au).bytes&&row.audit_sha256===P(au).sha256,{source:P(sr),audit:P(au),endpoints:row.endpoints});
   equal("target_exact_full1_audit_render:"+i,au,auditOf(row));
   const actualImports=[...sr.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
   check("target_direct_imports:"+i,eq(row.imports,actualImports)&&eq(actualImports,i===0?[foundation]:[incoming]),actualImports);
   const clean=sr.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
   check("target_protected_source_surface:"+i,!/\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac|elab|syntax|macro)\b|#eval/.test(clean)&&sr.includes("set_option maxHeartbeats 4000000"),{source_guard:"pass",maxHeartbeats:4000000});
   targetBindings.push({module:m,packet:P(rawPacket),review:P(rawReview),source:P(sr),audit:P(au),imports:actualImports,endpoints:row.endpoints});
 }
 check("two_rows_in_fixed_order",eq(spec.modules.map(r=>r.module),modules)&&eq(control.modules,spec.modules)&&spec.modules.flatMap(r=>r.endpoints).length===2,{modules});
 const sources={};
 for(const row of spec.modules)sources[row.module]=F["sources/"+row.module.split(".").pop()+".lean.txt"];
 sources[repeat]=repeatMaterial.source;sources[incoming]=material.source;sources[foundation]=input.foundationRaw;
 const origin=JSON.parse(F["FOUNDATION_ORIGIN.json"]);
 check("foundation_source_exact_cached_identity",eq(P(input.foundationRaw),pinOnly(origin.material[".lean"]))&&eq(origin.accepted_identity,spec.dependencies[foundation]),P(input.foundationRaw));
 const closure=new Set(),todo=[...modules];
 while(todo.length){const n=todo.pop();if(closure.has(n))continue;check("closure_source_present:"+n,typeof sources[n]==="string",{module:n});closure.add(n);for(const m of sources[n].matchAll(/^import\s+(P196\.[A-Za-z0-9_.]+)\s*$/gm))todo.push(m[1]);}
 check("exact_semantic_import_closure",eq([...closure].sort(),[...modules,foundation,repeat,incoming].sort())&&closure.size===5,{closure:[...closure]});
 const staged={},receipts={};
 const stage=(path,bodyOrPin)=>{check("unique_prepared_path:"+path,!Object.hasOwn(staged,path),{path});const pin=typeof bodyOrPin==="string"?P(bodyOrPin):bodyOrPin;staged[path]={bytes:pin.bytes,sha256:pin.sha256};};
 const save=v=>JSON.stringify(v,null,2)+"\n";
 for(const n of ["offset_seven_wrap_two_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py"])stage(n,F[n]);
 for(const row of spec.modules){
   const short=row.module.split(".").pop();
   stage("work/"+row.module.replaceAll(".","/")+".lean",F["sources/"+short+".lean.txt"]);
   stage(row.audit_path,F[row.audit_path]);
   for(const n of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]){const rel="targets/"+short+"/"+n;stage("provenance/"+rel,F[rel]);}
 }
 const copied=[];
 for(const [suffix,key]of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
   const desc=origin.material[suffix];
   check("foundation_copy_origin:"+suffix,desc.commit==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&desc.sha256===spec.dependencies[foundation][key]&&desc.path.endsWith("P196/Foundations/LychrelDigitSums"+suffix),pinOnly(desc));
   stage("work/"+foundation.replaceAll(".","/")+suffix,desc);copied.push({suffix,...pinOnly(desc)});
 }
 for(const [boundKey,folder]of [["accepted_repeat_zero","repeat-zero"],["accepted_incoming","incoming"]]){
   const old=spec[boundKey];
   for(const [role,suffix]of [["source",".lean"],["object",".olean"]])stage("work/"+old.module.replaceAll(".","/")+suffix,old.files[role]);
   for(const [role,desc]of Object.entries(old.files))if(!["source","object"].includes(role))stage("provenance/"+folder+"/"+role,desc);
 }
 for(const n of ["input.json","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","incoming/EXPECTED_ROW.json"])stage("provenance/"+n,F[n]);
 const filePins=b=>Object.fromEntries(Object.entries(b.files).map(([role,d])=>[role,pinOnly(d)]));
 const repeatReceipt={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module:repeat,identity:repeatBound.identity,source_candidate:repeatBound.source_candidate,workflow_run:String(repeatBound.workflow_run),original_batch_index:3,original_batch_modules:repeatBound.original_batch_modules,original_endpoint_counts:repeatBound.original_endpoint_counts,original_accepted_prefix:repeatBound.original_accepted_prefix,restored_modules:[foundation,repeat],original_files:filePins(repeatBound),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const incomingReceipt={status:"EXACT_ORIGINAL_INCOMING_FULL2_BATCH_PREFIX_VALIDATED_COPY_ONLY",module:incoming,identity:bound.identity,source_candidate:bound.source_candidate,workflow_run:String(bound.workflow_run),original_batch_index:1,original_batch_modules:bound.original_batch_modules,original_endpoint_counts:bound.original_endpoint_counts,original_dependencies:bound.original_dependencies,original_accepted_prefix:bound.original_accepted_prefix,restored_modules:[foundation,repeat,incoming],prefix_objects_restored:false,original_files:filePins(bound),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const foundationReceipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 equal("actual_original_foundation_receipt_reconstructed",save(foundationReceipt),material.foundation_copy);
 equal("actual_original_repeat_receipt_reconstructed",save(repeatReceipt),material.repeat_zero_copy);
 for(const [n,value]of [["REPEAT_ZERO_COPY_RECEIPT.json",repeatReceipt],["INCOMING_COPY_RECEIPT.json",incomingReceipt],["FOUNDATION_COPY_RECEIPT.json",foundationReceipt]]){const raw=save(value);stage("provenance/"+n,raw);receipts[n]={value,pin:P(raw)};}
 const files=Object.fromEntries(Object.keys(staged).sort().map(n=>[n,staged[n]]));
 const rebuilt={schema:"p196-r91-offset-seven-wrap-two-control-v1",status:spec.status,modules:spec.modules,dependencies:spec.dependencies,accepted_repeat_zero:repeatBound,accepted_incoming:bound,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files};
 const rebuiltRaw=save(rebuilt);
 equal("entire_prepared_control_independent_reconstruction",rebuiltRaw,packet.expected_prepared_control.content);
 check("prepared_control_pin",eq(P(rebuiltRaw),pinOnly(packet.expected_prepared_control)),P(rebuiltRaw));
 check("prepared_exact_73_file_members",Object.keys(files).length===73&&eq(Object.keys(control.files),Object.keys(files)),{files:73});
 for(const [n,d]of Object.entries(files))check("prepared_file_identity:"+n,eq(control.files[n],d),d);
 const oldObjects=Object.keys(files).filter(n=>n.startsWith("work/")&&n.endsWith(".olean"));
 check("exactly_three_old_objects_no_prefix_or_new",eq(oldObjects.sort(),[foundation,repeat,incoming].map(n=>"work/"+n.replaceAll(".","/")+".olean").sort())&&!Object.keys(files).some(n=>n.startsWith("work/")&&n.includes("CenterGap")),oldObjects);
 check("no_pending_current_control",!rebuiltRaw.includes("PENDING"),{control:P(rebuiltRaw)});

 const prep=F["prepare_offset_pair.py"],driver=F["offset_seven_wrap_two_gate.py"],helper=F["successor_gate.py"];
 const prepGuards=[
 "require({p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs')",
 "require(pin(manifest_raw)['sha256']==args.expected_manifest,'Exact manifest differs')",
 "incoming_binding=incoming_adapter.require_ready(spec)",
 "repeat_spec=incoming_adapter.repeat_zero_view(spec)",
 "incoming_receipt=incoming_adapter.validate_incoming(spec,incoming_originals,expected_incoming,engine.parse_axioms)",
 "require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs')",
 "require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')",
 "for role,suffix in [('source','.lean'),('object','.olean')]: install(packet/('work/'+INCOMING.replace('.','/')+suffix),incoming_originals[role])",
 "if role not in ('source','object'): install(packet/'provenance/incoming'/role,raw)"
 ];
 prepGuards.forEach((s,i)=>check("prepare_guard:"+i,prep.includes(s),{literal:s}));
 check("hosted_branch_repository_guard",prep.includes("os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY")&&driver.includes('os.environ.get("GITHUB_ACTIONS") == "true"')&&driver.includes('os.environ.get("GITHUB_REF_NAME") == BRANCH'),{branch});
 check("copy_only_git_fetch_and_size_guard",prep.includes("'https://api.github.com/repos/'+REPOSITORY+'/git/blobs/'+git")&&prep.includes("descriptor['bytes']<=32*1024*1024")&&prep.includes("Unexpected Git-blob redirect")&&prep.includes("base64.b64decode(''.join(blob['content'].split()),validate=True)")&&prep.includes("pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}")&&!/actions\/(?:runs|jobs)|\/logs\b|\/artifacts\//.test(prep),{provider_archive_or_log_fetch:false});
 check("no_old_native_launcher_in_preparer",!/\b(?:subprocess|Popen|os\.system|exec\(|eval\()/.test(prep)&&prep.includes("dependency_compilations=0,dependency_replays=0"),{native_launcher:false});
 check("fresh_output_and_safe_write_controls",prep.includes("require(not output.exists(),'Fresh output required')")&&prep.includes("with path.open('xb')")&&prep.includes("Symlink rejected")&&driver.includes('h.require(not output.exists(), "Each attempt needs a fresh output directory")'),{fresh_only:true});
 const driverGuards=[
 'if actual != set(control["files"]) | {"control.json"}:',
 'if f.is_symlink() or not f.resolve().is_relative_to(packet):',
 'if digest(__file__) != control["files"]["offset_seven_wrap_two_gate.py"]["sha256"]:',
 'h.require(h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs")',
 'h.require(control["dependency_compilations"] == control["dependency_replays"] == 0,',
 'h.require(not (packet / rel).with_suffix(".olean").exists(), "New object present before execution")',
 'h.require(digest(obj) == object_hash, "Target object changed between proof stages")',
 'h.require(result["native_processes"] == 3, "Exactly three stages for this target required")',
 'h.require(h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required")',
 'incoming_adapter.validate_incoming(control, incoming_material, expected_incoming, h.parse_axioms)'
 ];
 driverGuards.forEach((s,i)=>check("driver_guard:"+i,driver.includes(s),{literal:s}));
 check("preflight_returns_before_native_runtime",driver.indexOf("if args.prepare_only:")<driver.indexOf('h.require(os.environ.get("GITHUB_ACTIONS")')&&driver.slice(driver.indexOf("if args.prepare_only:"),driver.indexOf('h.require(os.environ.get("GITHUB_ACTIONS")')).includes("return 0"),{new_native_before_return:false});
 check("exact_three_stage_calls_per_new_module",(native(main).match(/h\.run_stage\(/g)||[]).length===3&&native(main).includes('[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]')&&native(main).includes('[checker, "-v", current]')&&native(main).includes('[compiler, "-DwarningAsError=true", "-j1", str(audit)]'),{order:["compile","replay","audit"],module_count:2});
 check("stop_after_failure_preserve_partial_prefix",driver.includes('"accepted_modules": accepted')&&driver.includes('"scope": "Only separately completed module results retain acceptance"')&&driver.includes('except Exception as error:')&&driver.trimEnd().endsWith("sys.exit(main())"),{later_target_requires_prior_pass:true});
 check("single_thread_same_runtime",driver.includes('LEAN_NUM_THREADS="1"')&&driver.includes('os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})')&&driver.includes("h.validate_runtime(args, control)")&&helper.includes("memory_bytes")&&F["consumer_runtime_hydrate.py"]===BF["consumer_runtime_hydrate.py"],{toolchain:spec.toolchain,runtime:spec.runtime});
 const template=F["workflow.template.yml"],rendered=template.replaceAll("__PAYLOAD_MANIFEST_SHA256__",P(F["payload_manifest.json"]).sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P(rebuiltRaw).sha256);
 equal("rendered_workflow_exact",packet.workflow.content,rendered);
 check("rendered_workflow_identity",eq(P(rendered),pinOnly(packet.workflow))&&packet.workflow.path===workflowPath,packet.workflow?pinOnly(packet.workflow):null);
 check("workflow_exact_branch_no_manual_dispatch",rendered.includes("branches: ["+branch+"]")&&!/\bworkflow_dispatch\b|\bpull_request\b|\bschedule\b/.test(rendered),{branch});
 check("workflow_read_only_permissions",rendered.includes("permissions:\n  contents: read\n  actions: read\n")&&!/\bcontents:\s*write\b/.test(rendered),{contents:"read",actions:"read"});
 check("workflow_explicit_bash_and_no_continued_native_failure",rendered.includes("defaults:\n  run:\n    shell: bash\n")&&!rendered.includes("continue-on-error")&&!/\|\|\s*true/.test(rendered),{shell:"bash",pipeline_failure_propagation:"explicit GitHub Actions bash shell"});
 check("workflow_prepare_preflight_runtime_native_order",rendered.indexOf("id: prepare")<rendered.indexOf("--prepare-only")&&rendered.indexOf("--prepare-only")<rendered.indexOf("id: runtime")&&rendered.indexOf("id: runtime")<rendered.indexOf("id: native"),{order:["prepare","preflight","runtime","native"]});
 check("workflow_runtime_artifact_only",rendered.includes("/actions/artifacts/17786433755/zip")&&(rendered.match(/\/actions\/artifacts\//g)||[]).length===1&&!/\/actions\/(?:jobs|runs)\/[^ ]+\/logs/.test(rendered),{runtime_artifact:17786433755,proof_provider_acquisitions:0});
 check("workflow_all_original_outcomes_preserved",(rendered.match(/if: always\(\)/g)||[]).length===3&&rendered.includes("cancel-in-progress: false")&&rendered.includes("fetch-depth: 1")&&rendered.includes("persist-credentials: false")&&rendered.includes("retention-days: 30"),{always_steps:3});
 const listMatch=F["export_console_evidence.py"].match(/ALLOWLIST = \(\n([\s\S]*?)\n\)/),allow=[...listMatch[1].matchAll(/^    \("([^"]+)", (\d+)\),$/gm)].map(x=>[x[1],Number(x[2])]);
 check("console_exact_48_unique_paths",allow.length===48&&new Set(allow.map(x=>x[0])).size===48&&allow.every(([n,lim])=>n.startsWith("r91-offset-seven-wrap-two-")&&!n.includes("..")&&lim>0),{members:48});
 check("new_incoming_copy_receipt_exported",allow.some(([n,lim])=>n==="r91-offset-seven-wrap-two-prepare/packet/provenance/INCOMING_COPY_RECEIPT.json"&&lim===131072),{incoming_receipt:true});
 for(let i=0;i<2;i++){const short=modules[i].split(".").pop(),matches=allow.filter(([n])=>n.includes(short));check("console_full_target_scope:"+i,matches.length===15&&["compile","replay","audit"].every(stage=>matches.some(([n])=>n.endsWith("/evidence/"+stage+".json"))&&matches.some(([n])=>n.endsWith("/evidence/"+stage+".log")))&&matches.some(([n])=>n.endsWith(short+".olean"))&&matches.some(([n])=>n.endsWith(short+".trace"))&&matches.some(([n])=>n.includes("/modules/"+String(i).padStart(2,"0")+"-"+short+"/")), {module:modules[i],members:matches.length});}
 check("console_excludes_accepted_old_objects",!allow.some(([n])=>n.includes("LychrelDigitSums")||n.includes("ElevenFiveFourFiveRepeatZero.olean")||n.includes("ElevenFiveFourFiveRepeatZeroIncoming.olean")||n.includes("CenterGap")), {accepted_old_objects_exported:false});
 check("console_bounds_and_truthful_omission",F["export_console_evidence.py"].includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&F["export_console_evidence.py"].includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&F["export_console_evidence.py"].includes('"omitted_or_absent_files_are_not_claimed_as_exported": True')&&F["export_console_evidence.py"].includes('"complete_original_archive_remains_authoritative": True'),{raw_limit:25165824,console_limit:37748736});
 check("outcome_recorder_does_not_accept_or_publish",F["save_job_outcomes.py"].includes('"canonical_acceptance_claimed": False')&&F["save_job_outcomes.py"].includes('"publisher_executed": False')&&F["save_job_outcomes.py"].includes('"native_processes_launched_by_this_recorder": 0'),{acceptance:false,publication:false});
 check("historical_failures_and_blocked_draft_preserved",JSON.parse(F["history/ORIGINAL_CONTROL_SOURCE_FAILURE.json"]).git_blob==="ed59617a5bea714b62ccbc1ef2e9b7626f5c498b"&&JSON.parse(F["history/INITIAL_BLOCKED_DRAFT.json"]).packet.git_blob==="630bc8cca9c652b4f4efcbee1046d98105038ac2",{original_failure:"ed59617a5bea714b62ccbc1ef2e9b7626f5c498b",blocked_draft:"630bc8cca9c652b4f4efcbee1046d98105038ac2"});
 check("metadata_outside_strict_payload_documented",F["README.md"].includes("outside this exact payload directory")&&F["README.md"].includes("historical filename")&&F["README.md"].includes("does not claim Support authored"),{review_slots:"Verifier-authored source reports; independent controller review outside payload"});

 findings.push(
 {id:"scope",finding:"The frozen proposal has exactly two new modules, one full endpoint audit each, and six new proof stages. Three accepted imports are copied; the semantic project closure has five modules.",evidence:scope},
 {id:"immutable_payload",finding:"All 95 payload bodies, all manifest entries and the complete nested Git tree were independently recomputed. The expected payload root is 575d02a2d68e00c11e87ff9451f19d193bdc1b16."},
 {id:"controller_derivation",finding:"All 44 preparation/driver substitutions and 14 supporting-file substitutions reconstruct their entire current files. Recorded insertion positions reverse every recipe, including overlapping workflow prefixes, to the exact reviewed baseline controls."},
 {id:"source_authorities",finding:"Both target source packets and both actual Verifier source reports are bound by complete byte/SHA256/Git identities. Each metadata type example reproduces the exact full1 audit. No source-owner commit is invented.",evidence:targetBindings},
 {id:"independent_roles",finding:"Root authored the new mathematical sources; Verifier authored their source reviews and this controller. This separate Support review evaluates the controller. The historical support_source_review.json slot contains the exact disclosed Verifier report."},
 {id:"incoming_original_identity",finding:"Incoming is the genuine accepted original at index 1 of candidate 4dae1f189b95a90eada5f9ec0b7fde9a31fca584, run 51917488653, job 160516686019, attempt 1. Its complete Root approval was independently read and matches the embedded raw body."},
 {id:"incoming_full_context",finding:"The original ordered three-module/full4/nine-stage context, original Foundation and RepeatZero identities, source/review authorities and selected full2 row remain exact. Raw prepare/run controls have different JSON encodings but equal complete values."},
 {id:"accepted_prefix",finding:"The original CenterGap source, full audit, same-object stage receipts, logs and exact result are validated as the selected Incoming prefix. CenterGap is not an Incoming semantic import and its object is not staged."},
 {id:"text_binary_distinction",finding:"Thirty complete Incoming text bodies were independently rehashed. The 2,093,992-byte Incoming binary is bound to Root's published exact byte/SHA256/Git descriptor; its raw bytes were not reacquired or rehashed during this review. Hosted prepare and preflight require the exact binary pin.",evidence:{object:pinOnly(descriptors.object),binary_read_in_review:false}},
 {id:"old_repeat_zero",finding:"The entire existing RepeatZero descriptor, original index-3 five-module/full8 context and copy validator remain byte-identical to the reviewed baseline. Its fifteen available raw text roles remain exact; its three historical prefix objects are not staged."},
 {id:"foundation",finding:"Foundation source/object/trace are copied from the exact existing immutable carrier. The current accepted identity is unchanged, and the cached Foundation source reproduces the declared project-import closure."},
 {id:"pure_data_adapter",finding:"The new Incoming adapter imports only hashlib, json, math and PurePosixPath. It validates material, original roles, full types, all nine recorded stages, selected/prefix raw receipts, logical axioms, runtime and copy receipts. It contains no process, network, ref or acceptance action."},
 {id:"original_not_current_context",finding:"The adapter keeps the original old-two dependency context separate from the new old-three staged map. Its RepeatZero compatibility view changes only the readiness status on a shallow copy, preserving the complete accepted descriptor."},
 {id:"original_actual_reconstruction",finding:"The original 47,223-byte prepared control matches the accepted corrected controller. The original Foundation and RepeatZero copy receipt bytes are independently reconstructed from the exact current descriptor values."},
 {id:"new_preparation_reconstruction",finding:"An independent data model reproduces the complete new 73-file staged map, all three copy receipts and the exact 73,359-byte expected control. This is JavaScript reconstruction, not execution of the Python preparer.",evidence:{prepared_control:P(rebuiltRaw),prepared_file_count:Object.keys(files).length}},
 {id:"unchanged_execution",finding:"The entire stage helper, runtime hydrator, lexical source policy, RepeatZero adapter and complete new-module native loop remain exact. Only the two selected new modules can enter compile, same-object replay and imported-type/axiom audit."},
 {id:"runtime_and_limits",finding:"The accepted Lean 4.19.0 compiler/checker manifest, single-thread execution, strict warning policy, memory and stage limits are unchanged. No performance conclusion follows from this static review.",evidence:{runtime:spec.runtime,limits}},
 {id:"fail_closed_execution",finding:"Prepare and preflight validate exact file membership and every pin before proof execution. New object files must be absent, later modules require prior completion, and failures preserve the exact completed prefix without automatically granting acceptance."},
 {id:"workflow",finding:"The rendered workflow matches its declared identity, uses the dedicated push branch with read-only repository/actions permissions, explicit bash shell, preparation/preflight before runtime/native, and always-preserved outcome/evidence steps. It downloads only the unchanged runtime artifact, not a proof-result archive."},
 {id:"custody",finding:"The 48-path console allowlist covers both full new target stage records and objects plus the Incoming copy receipt. Its inherited byte budgets and explicit omitted/absent statuses remain honest; the complete uploaded artifact remains authoritative."},
 {id:"publication_boundary",finding:"Root retains sole candidate publication, branch activation and original custody. All independent review and Root metadata must stay outside the strict 95-file payload. This review does not bind a future candidate commit or authorize an altered payload."},
 {id:"review_limit",finding:"The independent JavaScript checks actually executed. No generated Python, Python AST compiler, Lean/checker, provider log/archive acquisition, old proof execution or ref operation occurred. The original acceptance is reused, not reissued; canonical success of the two new targets remains pending."}
 );
 return {schema:"p196.support.independent_controller_review.v1",status:"PASS_INDEPENDENT_INACTIVE_CONTROLLER_ONLY_NO_NATIVE",reviewer:"/root/support_witness_lean",controller_author:packet.controller_author,activation_and_original_custody_owner:"/root",
 proposal:P(input.proposalRaw),baseline:P(input.baselineRaw),accepted_baseline:P(input.acceptedControllerRaw),root_incoming_approval:P(input.incomingApprovalRaw),scope,branch,directory:dir,workflow_path:workflowPath,
 payload:{files:Object.fromEntries(Object.entries(F).map(([n,s])=>[n,P(s)])),file_count:95,git_tree:treeRoot,trees:treeMap},
 prepared_control:P(rebuiltRaw),prepared_files:files,copy_receipts:receipts,manifest:P(F["payload_manifest.json"]),workflow:P(rendered),target_bindings:targetBindings,
 original_incoming:{candidate:rootApproval.candidate,carrier:bound.carrier,run:rootApproval.run,job:rootApproval.job,index:1,full_endpoints:2,raw_text_roles:Object.keys(material),object:pinOnly(descriptors.object),binary_read_in_review:false,prefix,restoration_scope:bound.restoration_scope},
 checks_passed:checks.length,checks,findings_count:findings.length,findings,correction_requested:false,
 execution:{independent_javascript_executed:true,author_program_executed:false,generated_python_executed:false,python_ast_claim:false,native_executions:0,old_native_executions:0,provider_acquisitions:0,ref_changes:0},
 final_candidate_binding:{status:"PENDING_ROOT_PUBLICATION_AND_FRESH_BINDING",metadata_must_be_outside_payload:true,required_payload_tree:treeRoot},
 private_claim:{live:false,status:"expired; no private identity or new claim asserted"}};
}
