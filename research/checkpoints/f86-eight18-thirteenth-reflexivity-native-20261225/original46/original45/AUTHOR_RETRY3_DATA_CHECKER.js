
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}



function verifyTenthRepair3DATA(input) {
  const checks=[];
  function check(name,ok){checks.push({name,passed:!!ok});}
  function canon(x){return x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";}
  const same=(a,b)=>canon(a)===canon(b),body=input.bodies,parse=p=>JSON.parse(body[p]),cur=Object.fromEntries(input.current_rows.map(r=>[r.path,r])),old=Object.fromEntries(input.baseline_rows.map(r=>[r.path,r]));
  const basePins=JSON.parse(input.baseline_pins),pins=input.pin_config,c=body["run_gate.py"],w=body["WORKFLOW.yml"];
  check("current1507 rows unique",input.current_rows.length===1507&&Object.keys(cur).length===1507);
  check("baseline1443 rows unique",input.baseline_rows.length===1443&&Object.keys(old).length===1443);
  for(const r of input.current_rows){check("mode/hash metadata "+r.path,r.mode==="100644"&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));}
  for(const [p,t]of Object.entries(body)){if(input.generated_exclusions.includes(p))continue;const q=fingerprint(t),r=cur[p];check("whole current text "+p,!!r&&r.bytes===q.bytes&&r.sha256===q.sha256&&r.git_blob_sha1===q.git_blob_sha1);}
  const preservation=parse("BASELINE_PRESERVATION.json"),over=input.overwritten_paths;
  check("exact preservation counts",preservation.baseline_files===1443&&preservation.unchanged_current_paths===1424&&preservation.overwritten_original_copies===19&&over.length===19&&preservation.rows.length===1443);
  for(const r of input.baseline_rows){const p=over.includes(r.path)?"prior/retry2_actual/"+r.path:r.path,a=cur[p],q=preservation.rows.find(x=>x.original_path===r.path);check("old body exact "+r.path,!!a&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);check("old preservation row "+r.path,!!q&&q.current_path===p&&q.bytes===r.bytes&&q.sha256===r.sha256&&q.git_blob_sha1===r.git_blob_sha1&&q.mode===r.mode);}
  const prior=JSON.parse(input.baseline_control_review),oldImmutable=Object.fromEntries(Object.entries(basePins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
  check("genuine exact activeR2 root status",prior.schema===1&&prior.status==="PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE"&&prior.reviewer==="root64 /root");
  check("genuine full old approval scope",same(prior.approved_scope,basePins.new_scope)&&same(prior.approved_limits,basePins.limits));
  check("genuine full old approval all1441",Object.keys(oldImmutable).length===1441&&same(prior.approved_immutable_input_sha256,oldImmutable));
  check("genuine old review descriptor",same(basePins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:fingerprint(input.baseline_control_review).sha256}));
  for(const [p,sha]of Object.entries(prior.approved_code_sha256))check("genuine old code "+p,basePins.files[p]===sha&&old[p].sha256===sha);
  check("genuine old workflow/handoff",prior.approved_workflow_sha256===old["WORKFLOW.yml"].sha256&&prior.approved_input_handoff_sha256===old["ACCEPTED44_HANDOFF.json"].sha256);
  check("R2 actualenabled andR3 inactive",basePins.enabled===true&&pins.enabled===false&&pins.activation_blockers.length===2);
  check("scope44/1/1/3 exact",same(pins.new_scope,{accepted_inputs:44,new_modules:1,new_endpoints:1,native_stages:3})&&same(pins.new_scope,basePins.new_scope));
  check("same resources/runtime/closure",same(pins.limits,basePins.limits)&&same(pins.runtime,basePins.runtime)&&same(pins.closure,basePins.closure)&&pins.toolchain==="leanprover/lean4:v4.19.0");
  check("original44 manifest exact",cur["accepted_imports.json"].sha256===old["accepted_imports.json"].sha256&&input.accepted_manifest_text===body["repair3_source/reference/ACCEPTED_INPUTS44.json"]);
  const inputs=JSON.parse(input.accepted_manifest_text);
  check("all44 exact original records count",inputs.imports.length===44&&new Set(inputs.imports.map(r=>r.module)).size===44);
  check("all exact accepted handoff/closure/endpoint records unchanged",["ACCEPTED44_HANDOFF.json","EXACT_SOURCE_CLOSURE.json","ENDPOINTS.json","EIGHT18_ACCEPTED_COMPONENT.json","INTAKE44_INTERFACE.json","ACTUAL_NATIVE_CLAIM.json"].every(p=>cur[p].git_blob_sha1===old[p].git_blob_sha1));
  check("genuine exact fence2 snapshot unchanged",pins.native_task_fence===2&&pins.native_task_fence===basePins.native_task_fence&&same(input.actual_claim,JSON.parse(input.baseline_claim).task));
  check("strict owner task and fence source retained",c.includes('claim.get("taskId") == TASK')&&c.includes('claim.get("agentNumber") == 64')&&c.includes('claim.get("owner") == "bowen"')&&c.includes('claim["fence"] == pins.get("native_task_fence")')&&c.slice(c.indexOf('    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")'),c.indexOf('    helper, restore = load_helper(packet, "runtime_helpers")'))===input.baseline_controller.slice(input.baseline_controller.indexOf('    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")'),input.baseline_controller.indexOf('    helper, restore = load_helper(packet, "runtime_helpers")')));
  check("enabled guard unchanged",c.includes('pins.get("enabled") is True')&&c.includes('pins.get("activation_blockers") == []'));
  function inverse(label,delta,current,baseline,count){check(label+" group count",delta.groups.length===count);let f=baseline,b=current;for(const g of delta.groups){check(label+" unique before "+g.label,f.split(g.before).length-1===g.count);f=f.split(g.before).join(g.after);}for(const g of [...delta.groups].reverse()){check(label+" unique after "+g.label,b.split(g.after).length-1===g.count);b=b.split(g.after).join(g.before);}check(label+" complete forward",f===current);check(label+" complete inverse",b===baseline);check(label+" before identity",same(delta.before,fingerprint(baseline)));check(label+" after identity",same(delta.after,fingerprint(current)));}
  inverse("controller",parse("CONTROLLER_DELTA.json"),c,input.baseline_controller,5);
  inverse("workflow",parse("WORKFLOW_DELTA.json"),w,input.baseline_workflow,8);
  const cd=parse("CONFIG_DELTA.json");check("config nine groups",cd.groups.length===9);
  const restored=JSON.parse(JSON.stringify(pins));for(const g of cd.groups){check("config before "+g.key,same(basePins[g.key],g.before));check("config after "+g.key,same(pins[g.key],g.after));restored[g.key]=g.before;}restored.files=basePins.files;check("config complete inverse except generated files",same(restored,basePins));
  const stage=x=>x.slice(x.indexOf("        def stage("),x.indexOf('        need(len(record["targets"])',x.indexOf("        def stage(")));
  const suffix=x=>x.slice(x.indexOf("def bind_restored"));
  check("native3921 exact",stage(c)===stage(input.baseline_controller)&&fingerprint(stage(c)).bytes===3921&&fingerprint(stage(c)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  check("full bind_restored throughmain exact16772",suffix(c)===suffix(input.baseline_controller)&&fingerprint(suffix(c)).bytes===16772&&fingerprint(suffix(c)).sha256==="dca9e65cce7cba042414c664ec6234f67f85c0294180872179d3952f494efa70");
  const names=x=>[...x.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(m=>({name:m[1],at:m.index}));
  const functions=x=>{const n=names(x);return Object.fromEntries(n.map((m,i)=>[m.name,x.slice(m.at,n[i+1]?.at??x.length)]));};
  const cf=functions(c),bf=functions(input.baseline_controller);check("controller no new function",same(Object.keys(cf),Object.keys(bf)));for(const n of Object.keys(bf).filter(n=>n!=="preflight"))check("unchanged function "+n,cf[n]===bf[n]);
  check("one target three stages unchanged",c.includes('len(record["targets"]) == 1 and len(record["stages"]) == 3')&&c.includes('record["native_processes_started"] == 3')&&c.includes('record["native_launch_attempts"] == 3'));
  check("stop on failed native result preserved",suffix(c).includes('need(result["status"] == "passed"')||suffix(c).includes('need(record["status"] == "passed"'));
  for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])check("helper/runtime byteexact "+p,cur[p].sha256===old[p].sha256&&cur[p].git_blob_sha1===old[p].git_blob_sha1);
  const rv=parse("repair3_review/INDEPENDENT_SOURCE_REVIEW.json"),binding=parse("repair3_review/INDEPENDENT_BINDINGS.json"),pub=parse("repair3_source/FULL_PUBLIC_TYPES.json"),oldpub=JSON.parse(input.historical_public),olddecl=JSON.parse(input.historical_endpoint);
  const t=pins.targets[0],authority=pins.source_authorities[t.module],s=body[t.source_file],a=input.audit_text;
  check("genuine review exact bytes/hash",fingerprint(body[authority.file]).bytes===21101&&fingerprint(body[authority.file]).sha256==="a8ab6b643bd1175416c7e45884fb2546f1d98967af1b585c834fdf45dd38b7cf");
  check("genuine current source/review commits",rv.candidate.commit===pins.new_source_commit&&rv.candidate_commit===pins.new_source_commit&&pins.new_source_commit==="eea8b17d9b9557bd6cd4db8a5dac056f57695483"&&pins.new_source_review_commit==="e56cd6d5657c35a61e5bb1ee47a4ad7b720f00ef"&&same(authority,input.review_authority));
  check("genuine schema current scope",rv.schema===1&&rv.status==="PASS_UNCOMPILED"&&same(rv.exact_source_scope,{new_modules:1,endpoints:1})&&rv.scope.accepted_inputs===44&&rv.scope.pending_inputs===0&&rv.scope.new_modules===1&&rv.scope.new_endpoints===1&&rv.scope.native_stages===3&&rv.scope.original_binders===17&&rv.scope.original_premises===14&&rv.scope.branch_conditions_as_implications===5&&rv.scope.public_quadruples===33&&rv.scope.new_public_premises===0);
  check("source identity30956",fingerprint(s).bytes===30956&&fingerprint(s).sha256===rv.source.sha256&&rv.source.sha256===t.source_sha256&&t.source_bytes===30956);
  check("audit unchanged2432",fingerprint(a).bytes===2432&&fingerprint(a).sha256===rv.audit.sha256&&rv.audit.sha256===t.audit_sha256&&cur[t.audit_file].git_blob_sha1===old[t.audit_file].git_blob_sha1);
  check("new exact source-copy",s===body["repair3_source/draft/OuterElevenTenEightEighteenTenthSupport.lean.txt"]);
  check("audit exact current-copy",a===body["repair3_source/draft/FullTypeAudit.lean.txt"]);
  const marker="theorem "+rv.endpoint.split(".").at(-1),raw=s.split(marker)[1].split(" := by")[0],araw=a.split("\nexample")[1].split(" :=")[0],literal=raw.slice(1),alit=araw.slice(1);
  check("one unique public source and audit",s.split(marker).length===2&&a.split("\nexample\n").length===2&&rv.module===t.module&&rv.endpoint===t.endpoints[0]);
  check("exactly one initialLF",raw.startsWith("\n")&&!raw.startsWith("\n\n")&&araw.startsWith("\n")&&!araw.startsWith("\n\n"));
  check("complete unchanged source type",literal===rv.complete_source_type&&literal===pub.full_type&&literal===oldpub.full_type&&literal===olddecl.full_type);
  check("complete unchanged literal audit",alit===rv.complete_literal_audit_type&&alit===pub.literal_expanded_audit_type&&alit===oldpub.literal_expanded_audit_type&&alit===olddecl.literal_expanded_audit_type);
  check("genuine current telescope trailingcolon exact",rv.public_telescope===oldpub.public_telescope+" :"&&oldpub.public_telescope===literal.split(" :\n")[0]);
  const tupleText=x=>[...x.matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)].map(m=>m.slice(1));
  check("literal33 correlations unchanged no model",tupleText(oldpub.support_definitions).length===33&&same(tupleText(oldpub.support_definitions),tupleText(alit))&&s.split(oldpub.support_definitions).length===2);
  check("actual current review446 not historical726",rv.static_verification.status==="PASS_STATIC_DATA"&&rv.static_verification.check_count===446&&rv.static_verification.failed.length===0&&Object.values(rv.reviewer_execution_counts).every(n=>n===0));
  check("actual current17 completebody review",rv.whole_body_evidence.current_packet_complete_bodies===17&&rv.whole_body_evidence.current_packet_distinct_blobs===16&&rv.whole_body_evidence.current_packet_total_UTF8_bytes===425058);
  check("genuine binding status/currentcandidate",binding.status==="PASS_STATIC_SOURCE_BINDINGS_UNCOMPILED"&&same(binding.candidate,rv.candidate)&&binding.files.length===17&&new Set(binding.files.map(r=>r.git_blob_sha1)).size===16&&binding.files.reduce((n,r)=>n+r.bytes,0)===425058);
  for(const r of binding.files){const p="repair3_source/"+r.path,q=fingerprint(body[p]);check("genuine complete17 binding "+p,q.bytes===r.bytes&&q.sha256===r.sha256&&q.git_blob_sha1===r.git_blob_sha1&&r.mode==="100644"&&cur[p].git_blob_sha1===r.git_blob_sha1);}
  const ig=rv.input_and_closure_review,sg=parse("repair3_source/EXACT_SOURCE_CLOSURE.json"),cg=JSON.parse(input.current_graph_text);
  check("actual44 admission and sourcegraph",ig.source_dependency_accepted===true&&ig.current_Eight18_admission==="6227c257f5ffbfbd92660e735a7a4580e35deb9e"&&ig.current_target_object_available===false&&ig.nodes===45&&ig.project_edges===81&&ig.standard_edges===5&&same(ig.current_repair_source_freeze,{accepted_inputs:44,pending_inputs:0})&&same(sg.graph,cg.graph)&&sg.accepted_inputs===44&&sg.new_object_available===false);
  check("actual accepted manifest review binding",ig.accepted_manifest.sha256===fingerprint(input.accepted_manifest_text).sha256&&ig.accepted_manifest.bytes===fingerprint(input.accepted_manifest_text).bytes&&ig.all44_original_provider_records_preserved===true&&ig.historical_unknown_modes_trace_keys_and_compiler_inventory_preserved===true);
  const sd=parse("repair3_source/SOURCE_DELTA.json");let recovered=s;for(const g of [...sd.groups].reverse()){check("source inverse unique "+g.label,recovered.split(g.after).length-1===g.count);recovered=recovered.split(g.after).join(g.before);}check("source exact original failed body",recovered===body["repair3_source/prior/OriginalSource.lean.txt"]&&fingerprint(recovered).sha256===basePins.targets[0].source_sha256);
  const failure=parse("ACTUAL_RETRY2_BINDING.json"),fr=parse("prior/retry2_failure/FAILURE_AND_PRESERVATION.json"),run=parse("prior/retry2_failure/projected_original/r64-eight18-tenth-native/evidence/run.json");
  check("original failure actual identity",fr.original.run===51920698736&&fr.original.job===160526993168&&fr.original.head===input.baseline_commit&&failure.original_run===51920698736&&failure.original_job===160526993168);
  check("one captured log noartifactrequest claim",fr.original.log.attempts===1&&fr.original.artifact_requests===0&&failure.original_log_requests_at_capture===1&&failure.artifact_requests_at_capture===0&&failure.artifact_id===17901328519);
  check("original failed stage preserved",run.native_processes_started===1&&run.stages.length===1&&run.stages[0].returncode===1&&run.targets.length===0);
  check("no original newobject/replay/audit acceptance",failure.new_object_available===false&&failure.replay_or_audit_reached===false&&failure.compile_returncode===1);
  for(const r of failure.retained_original_bodies){const p="prior/retry2_failure/"+r.path,q=fingerprint(body[p]);check("complete original capture body "+p,q.bytes===r.bytes&&q.sha256===r.sha256&&q.git_blob_sha1===r.git_blob_sha1);}
  const projection=parse("ORIGINAL_BYTE_PROJECTION.json");
  check("projection exact newsource/currentworkflow",projection.source.sha256===t.source_sha256&&projection.source.git_blob_sha1===fingerprint(s).git_blob_sha1&&projection.source.bytes===30956&&projection.workflow.sha256===fingerprint(w).sha256&&projection.workflow.git_blob_sha1===fingerprint(w).git_blob_sha1);
  check("fullaudit projection unchanged",projection.audit.sha256===t.audit_sha256&&projection.audit.bytes===2432);
  check("nine projectionmembers/unchanged limits",Object.keys(projection.expected_paths).length===9&&projection.sealed_archive_first===true&&projection.total_bytes===16777216&&projection.per_file_bytes===16777216);
  check("fresh route and exact source projection",w.includes("branches: [research/f86-eight18-tenth-correlated-retry3-native-20261225]")&&w.includes("timeout-minutes: 90")&&w.includes('"bytes":30956,"sha256":"'+t.source_sha256+'"')&&!w.includes("correlated-retry2-native"));
  check("workflow mandatory AST and metadata preflight",w.includes("ast.parse")&&w.includes(' --check')&&w.indexOf(' --check')<w.indexOf('native-cache"'));
  for(const r of input.baseline_rows.filter(r=>r.path.startsWith("object_cache_carrier/")||r.path.startsWith("object_cache_transport/")||r.path.startsWith("object_cache_transport_review/")))check("strict cache unit/carrier unchanged "+r.path,cur[r.path].git_blob_sha1===r.git_blob_sha1&&cur[r.path].sha256===r.sha256);
  check("source/object preseed no current modifications",w.includes("p196-exact-accepted-source-cache-preseed-v1")&&w.includes("p196-exact-accepted-object-cache-preseed-v1")&&parse("WORKFLOW_DELTA.json").cache_source_object_body_unchanged===true);
  const req=parse("CONTROL_REVIEW_REQUIREMENTS.json");
  check("required current full map/counts",req.required_status==="PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE"&&req.current_packet_files===1507&&req.required_pin_count===1506&&req.required_immutable_approvals===1505&&req.required_code_hash_count===8);
  for(const [p,h]of Object.entries(req.approved_code_sha256))check("current exact code approval "+p,cur[p].sha256===h);
  check("required current workflow/handoff",req.approved_workflow_sha256===fingerprint(w).sha256&&req.approved_input_handoff_sha256===old["ACCEPTED44_HANDOFF.json"].sha256);
  check("current receipt placeholder honest",parse("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_INDEPENDENT_TENTH44_REPAIR3_CONTROL_REVIEW"&&parse("INDEPENDENT_CONTROL_REVIEW.json").current_approval===false);
  check("exact twofield descriptor",same(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.sha256===fingerprint(body["INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
  check("root sole activation authorzero",parse("FINALIZATION_CONTRACT.json").author_activation===false&&Object.values(parse("RETRY3_PROVENANCE.json").execution).every(n=>n===0));
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_REPAIR3_DATA_ONLY_PENDING_INDEPENDENT_CONTROLS":"FAIL_AUTHOR_REPAIR3_DATA",check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,coverage:{current_tree_rows:1507,original_R2_rows:1443,exact_original_copies:19,new_complete_texts:Object.keys(body).length,source_packet_complete_bodies:17,genuine_source_review_complete_bodies:5,actual_failure_complete_bodies:13,generated_identity_exclusions:input.generated_exclusions,qualifications:"Inherited bodies are exact original mode/size/blob/SHA bindings with genuine prior controls; no fresh reread of all1443 is claimed. Current new or changed whole bodies and final actual Git tree receive explicit readbacks after serialization."},execution:{Lean:0,Python_AST:0,controller:0,helper:0,model:0,provider_or_original:0,refs:0}};
}
