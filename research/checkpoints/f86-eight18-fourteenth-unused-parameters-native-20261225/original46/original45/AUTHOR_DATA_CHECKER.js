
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

function treeIdentity(files){
 const root={children:{}};
 for(const r of files){let n=root;const p=r.path.split("/");for(let i=0;i<p.length;i++){const k=p[i];if(!k||k==="."||k==="..")throw new Error("Unsafe tree path");if(i===p.length-1){if(n.children[k])throw new Error("Duplicate tree leaf");n.children[k]={sha:r.git_blob_sha1,mode:r.mode||"100644"};}else{if(!n.children[k])n.children[k]={children:{}};if(!n.children[k].children)throw new Error("Tree path collision");n=n.children[k];}}}
 const walk=n=>{const data=[];for(const k of Object.keys(n.children).sort((a,b)=>{const x=a+(n.children[a].children?"/":""),y=b+(n.children[b].children?"/":"");return x<y?-1:x>y?1:0;})){const x=n.children[k],sha=x.children?walk(x):x.sha,mode=x.children?"40000":x.mode;data.push(...utf8(mode+" "+k+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(sha.slice(i,i+2),16));}return sha1bytes([...utf8("tree "+data.length+"\0"),...data]);};return walk(root);
}
function verifyQFiveSixGate(input,hash){
 const {config:c,files,rows,baseline_rows,baseline_pins,controller_deltas,workflow_deltas}=input;
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const text=p=>{if(typeof files[p]!=="string")throw Error("Missing complete DATA body "+p);return files[p];};
 const obj=p=>JSON.parse(text(p));const rowMap=Object.fromEntries(rows.map(r=>[r.path,r]));
 const pins=input.pins,controller=text("run_gate.py"),workflow=text("WORKFLOW.yml");
 function inverse(name,current,groups,baseline){let t=current;for(const g of [...groups].reverse()){check(name+"."+g.label+".after_count",t.split(g.after).length-1===g.count);t=t.split(g.after).join(g.before);}check(name+".complete_inverse",t===baseline);}
 inverse("controller_delta",controller,controller_deltas,input.baseline_controller);
 inverse("workflow_delta",workflow,workflow_deltas,input.baseline_workflow);
 check("controller.no_pending_stop",!controller.includes("DRAFT ONLY")&&!controller.includes("PENDING_GENUINE_SOURCE_REVIEW"));
 check("controller.current_task",controller.includes("TASK = '"+c.claim.taskId+"'"));
 check("controller.current_schema",controller.includes("SCHEMA = '"+c.schema+"'"));
 check("controller.current_route",controller.includes("BRANCH = '"+c.branch+"'"));
 check("controller.full_control_status",controller.includes(c.required_status));
 check("controller.strict_claim_fence",controller.includes('claim["fence"] == pins.get("native_task_fence")'));
 check("controller.strict_owner",controller.includes('claim.get("owner") == "bowen"')&&controller.includes('claim.get("agentNumber") == 64'));
 check("controller.strict_active_first_attempt",controller.includes('claim.get("status") == "active"')&&controller.includes('claim.get("resultEventId") is None')&&controller.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 check("controller.disabled_guard",controller.includes('pins.get("enabled") is True'));
 check("pins.disabled",pins.enabled===false&&pins.activation_blockers.length>0);
 check("pins.scope45_1_1_3",same(pins.new_scope,{accepted_inputs:45,new_modules:1,new_endpoints:1,native_stages:3}));
 check("pins.limits_unchanged",same(pins.limits,baseline_pins.limits));
 check("pins.runtime_unchanged",same(pins.runtime,baseline_pins.runtime));
 check("pins.closure_unchanged",same(pins.closure,baseline_pins.closure));
 check("pins.source_candidate",pins.new_source_commit===c.source_commit);
 check("pins.source_review",pins.new_source_review_commit===c.source_review_commit);
 check("pins.source_authority",same(pins.source_authorities,input.source_authorities));
 check("pins.fence1",pins.native_task_fence===1&&c.claim.fence===1);
 const claim=obj("ACTUAL_NATIVE_CLAIM.json").task;check("claim.exact_genuine_snapshot",same(claim,c.claim));
 check("claim.duration",claim.expiresAt-claim.updatedAt===900000);
 check("claim.not_live_by_implication",obj("CURRENT_TASK_QUALIFICATION.json").status==="GENUINE_ISSUANCE_SNAPSHOT_NOT_LIVE_BY_IMPLICATION");
 const oldReview=obj("prior/three_row_current/GENUINE_CONTROL_REVIEW.json");
 check("baseline.genuine_review_hash",hash(text("prior/three_row_current/GENUINE_CONTROL_REVIEW.json")).sha256==="e0a0ab7481c78f3310ca88667f0c9a366ce9f71baba24aa37928cc913c91eca2");
 check("baseline.genuine_status",oldReview.status==="PASS_EIGHT18_THREEROW45_SOURCE_CONTROL_REVIEW_INACTIVE");
 check("baseline.genuine_candidate",oldReview.candidate.commit===c.baseline);
 check("baseline.genuine_scope",same(oldReview.approved_scope,c.scope));
 check("baseline.prior_pins_raw",hash(text("prior/three_row_current/gate_pins.json")).sha256==="bcbba651f376e5d592e04ac43134610913f1b3f73018955bd9a9abbdd3ddd46f");
 check("baseline.prior_pins_exact",same(obj("prior/three_row_current/gate_pins.json"),baseline_pins));
 const pres=obj("BASELINE45_PRESERVATION.json");
 check("baseline.preservation_count1631",pres.files.length===1631&&baseline_rows.length===1631);
 check("baseline.preservation_origin",pres.baseline_commit===c.baseline&&pres.baseline_review_commit===c.baseline_review);
 const oldMap=Object.fromEntries(baseline_rows.map(r=>[r.path,r]));
 check("baseline.preservation_path_set",same(pres.files.map(r=>r.original_path).sort(),baseline_rows.map(r=>r.path).sort()));
 for(const r of pres.files){
  const b=oldMap[r.original_path],current=rowMap[r.current_path];
  for(const key of ["bytes","sha256","git_blob_sha1","mode"])check("baseline."+r.original_path+"."+key,!!current&&r[key]===b[key]&&current[key]===b[key]);
  if(typeof files[r.current_path]==="string")check("baseline.full_body."+r.original_path,hash(files[r.current_path]).sha256===b.sha256);
 }
 const oldImmutable=Object.fromEntries(Object.entries(baseline_pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
 check("baseline.actual_immutable_approval",same(oldReview.approved_immutable_input_sha256,oldImmutable));
 const manifest=obj("accepted_imports.json");
 check("manifest.entire_exact_bytes",hash(text("accepted_imports.json")).sha256===baseline_pins.files["accepted_imports.json"]);
 check("manifest.schema",manifest.schema==="p196-r71-global-accepted-provider-manifest-v1");
 check("manifest.count45",manifest.imports.length===45);
 const sourceSpec=obj("qfive_source/INPUT_SPEC45.json");
 for(let i=0;i<45;i++)check("manifest.row"+i+".exact_original_authority",same(manifest.imports[i],sourceSpec.imports[i]));
 check("manifest.provider_context",same(manifest.providers,input.baseline_manifest.providers));
 check("manifest.pending_empty",manifest.pending_roots.length===0&&manifest.pending_producers.length===0&&manifest.context_conflicts.length===0);
 const closure=obj("EXACT_SOURCE_CLOSURE.json"),sg=obj("qfive_source/EXACT_SOURCE_CLOSURE.json");
 check("closure.complete_current_graph",same(closure.graph,sg.graph));
 check("closure.46_82_5",closure.total_nodes===46&&closure.project_edges===82&&closure.standard_edges===5);
 check("closure.no_pending_ThreeRow",!Object.keys(closure.graph).some(k=>k.includes("QTenFiveTwelfth")));
 const source=text(c.new_source),audit=text(c.new_audit),pub=obj("qfive_source/PUBLIC_TYPES.json"),target=pins.targets[0],ep=obj("ENDPOINTS.json").endpoints;
 check("target.only1",pins.targets.length===1&&ep.length===1);
 check("target.source_exact",hash(source).sha256===c.source_identity.sha256&&source===text("qfive_source/draft/OuterElevenTenEightEighteenQFiveSixSupport.lean.txt"));
 check("target.audit_exact",hash(audit).sha256===c.audit_identity.sha256&&audit===text("qfive_source/draft/FullTypeAudit.lean.txt"));
 check("target.exact_metadata",target.module===c.new_module&&target.source_file===c.new_source&&target.audit_file===c.new_audit&&same(target.endpoints,[c.new_endpoint]));
 check("target.only_accepted_Tenth_import",source.startsWith("import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport\n"));
 check("target.audit_import",audit.startsWith("import "+c.new_module+"\n"));
 const marker="theorem "+c.new_endpoint.split(".").at(-1),literal=source.split(marker)[1].split(" := by")[0],alit=audit.split("\nexample")[1].split(" :=")[0];
 check("target.original17_14",pub.original_binders===17&&pub.original_premises===14&&pub.conclusion_implications===5);
 check("target.source_literal",literal===pub.complete_source_type&&literal===ep[0].literal_type);
 check("target.audit_literal",alit===pub.complete_literal_audit_type&&alit===ep[0].audit_literal_type);
 check("target.telescope_exact",literal.split(" :\n")[0]===pub.public_telescope&&alit.split(" :\n")[0]===pub.public_telescope);
 check("target.literal64_quadruples",([...alit.matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)]).length===64);
 check("target.deleted_exact2",same(pub.deleted_rows,[[9,9,5,0],[9,9,6,0]]));
 check("target.current31_retained33",pub.current_support_rows===31&&pub.retained_accepted_rows===33);
 const sourceReview=obj("qfive_review/INDEPENDENT_SOURCE_REVIEW.json");
 check("source_review.actual_complete_body",hash(text("qfive_review/INDEPENDENT_SOURCE_REVIEW.json")).sha256===input.source_review_identity.sha256);
 check("source_review.genuine_uncompiled",sourceReview.schema===1&&sourceReview.status==="PASS_UNCOMPILED");
 for(const expectation of input.source_review_expectations){let v=sourceReview;for(const key of expectation.path)v=v[key];check("source_review.actual_field."+expectation.path.join("."),same(v,expectation.value));}
 const sb=obj("QFIVESIX_SOURCE_BODY_BINDINGS.json");
 check("source_body_map.count85",sb.files.length===85);
 for(const r of sb.files){const body=text("qfive_source/"+r.path),h=hash(body),current=rowMap["qfive_source/"+r.path];for(const key of ["bytes","sha256","git_blob_sha1","mode"])check("current_source."+r.path+"."+key,h[key]===r[key]&&current[key]===r[key]);}
 check("workflow.route",workflow.includes("branches: ["+c.branch+"]")&&workflow.includes("'refs/heads/"+c.branch+"'")&&workflow.includes("Path('"+c.workflow+"')"));
 check("workflow.controller_preflight",workflow.includes('run_gate.py" "$P196_TEN_CONTINUATIONS_PACKET" "$RUNNER_TEMP/r64-eight18-qfive-six-native" --check'));
 check("workflow.source_projection",workflow.includes(JSON.stringify({bytes:c.source_identity.bytes,sha256:c.source_identity.sha256})));
 check("workflow.audit_projection",workflow.includes(JSON.stringify({bytes:c.audit_identity.bytes,sha256:c.audit_identity.sha256})));
 check("workflow.old_provider_cache_group_exact",workflow.includes(input.tenth_preseed));
 check("workflow.Tenth_cache5911",hash(input.tenth_preseed).bytes===5911&&hash(input.tenth_preseed).sha256==="f0335e9e71f076db6c08d48bd70b0c91eb07a8501cf693548582bc0e3c3e1f4a");
 const stage=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])',s.indexOf("        def stage(")));
 const ns=stage(controller),bs=stage(input.baseline_controller);
 check("native.exact_stage",ns===bs&&hash(ns).bytes===3921&&hash(ns).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const suffix=controller.slice(controller.indexOf("def bind_restored")).replace("Only one full-type same-history Eight18 QFiveSix symbolic consumer; forty-five accepted inputs unchanged, no canonical ledger/key or main publication.","Only one full-type same-history Eight18 QTenFive twelfth consumer; forty-five accepted inputs unchanged, no canonical ledger/key or main publication.");
 check("native.complete_suffix_inverse",suffix===input.baseline_controller.slice(input.baseline_controller.indexOf("def bind_restored")));
 check("native.no_new_stages",same(pins.new_scope,baseline_pins.new_scope));
 for(const [p,h] of Object.entries(oldReview.immutable_native_components.helpers))check("helper."+p+".unchanged",rowMap[p].sha256===h&&pins.files[p]===h);
 check("runtime.manifest_unchanged",rowMap["runtime_manifest.json"].sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 const ctrl=obj("INDEPENDENT_CONTROL_REVIEW.json");
 check("control.approval_honestly_pending",ctrl.status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW"&&ctrl.candidate===null);
 check("control.descriptor_exact",same(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json");
 const requirements=obj("CONTROL_REVIEW_REQUIREMENTS.json");
 check("control.required_current_status",requirements.required_status===c.required_status);
 for(const [p,h] of Object.entries(requirements.approved_code_sha256))check("control.code_hash."+p,rowMap[p].sha256===h&&pins.files[p]===h);
 check("control.code_count9",Object.keys(requirements.approved_code_sha256).length===9);
 check("control.scope_exact",same(requirements.approved_scope,pins.new_scope));
 check("control.limits_exact",same(requirements.approved_limits,pins.limits));
 check("control.outer_limit_actual",requirements.outer_job_minutes===Number(workflow.match(/timeout-minutes:\s*(\d+)/)[1])&&requirements.outer_job_minutes===90);
 check("control.workflow_hash",requirements.approved_workflow_sha256===hash(workflow).sha256);
 check("control.handoff_hash",requirements.approved_input_handoff_sha256===hash(text("ACCEPTED45_HANDOFF.json")).sha256);
 check("control.manifest_hash",same(requirements.approved_operative_closure,pins.closure));
 check("control.required_counts",requirements.current_packet_files===input.expected_total&&requirements.required_pin_count===input.expected_total-1&&requirements.required_immutable_approvals===input.expected_total-2);
 check("control.actual_claim",same(requirements.current_task_snapshot,c.claim));
 check("control.actual_source_review",requirements.genuine_source_review.commit===c.source_review_commit&&requirements.genuine_source_review.sha256===input.source_review_identity.sha256);
 check("control.source_full_review_body_count",requirements.source_review_actual_schema.whole_source_bodies===85&&requirements.source_review_actual_schema.review_bodies===8);
 const cd=obj("CURRENT_CONFIG_DELTA.json"),reverted=JSON.parse(JSON.stringify(pins));
 for(const ch of [...cd.changes].reverse()){check("config."+ch.field+".after",ch.after_exists===(ch.field in reverted)&&(!ch.after_exists||same(reverted[ch.field],ch.after)));if(ch.before_exists)reverted[ch.field]=ch.before;else delete reverted[ch.field];}
 reverted.files=baseline_pins.files;
 check("config.complete_inverse",JSON.stringify(reverted,null,2)+"\n"===text("prior/three_row_current/gate_pins.json"));
 check("config.group_count",cd.groups===cd.changes.length);
 const pr=obj("ORIGINAL_BYTE_PROJECTION.json");
 check("projection.workflow_actual",pr.workflow.sha256===hash(workflow).sha256);
 check("projection.source_actual",pr.source.bytes===hash(source).bytes&&pr.source.sha256===hash(source).sha256&&pr.source.git_blob_sha1===hash(source).git_blob_sha1);
 check("projection.audit_actual",pr.audit.bytes===hash(audit).bytes&&pr.audit.sha256===hash(audit).sha256&&pr.audit.git_blob_sha1===hash(audit).git_blob_sha1);
 check("projection.only_new_target_object",pr.new_object_allowed.endsWith(c.new_module.replaceAll(".","/")+".olean")&&pr.old_objects_exported===false);
 const cr=obj("CODE_REUSE.json"),oldSuffix=input.baseline_controller.slice(input.baseline_controller.indexOf("def bind_restored"));
 check("reuse.exact_baseline_suffix",same(cr.complete_bind_restored_through_main.baseline,hash(oldSuffix)));
 check("reuse.runtime_manifest",cr.runtime_manifest.sha256===pins.runtime.inventory.sha256);
 check("reuse.stage3921",cr.native_stage.bytes===3921&&cr.native_stage.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const readiness=obj("READINESS.json");
 check("readiness.current_source_review",readiness.source_review===c.source_review_commit&&readiness.independent_control_review==="PENDING"&&readiness.enabled===false);
 check("readiness.no_execution",readiness.native_processes===0&&readiness.controller_or_helper_execution===0&&readiness.local_metadata_check==="NOT_EXECUTED");

 check("body_map.unique_paths",new Set(rows.map(r=>r.path)).size===rows.length);
 for(const [p,t] of Object.entries(files)){if(!rowMap[p])continue;const h=hash(t);for(const key of ["bytes","sha256","git_blob_sha1","mode"])check("complete_current_body."+p+"."+key,h[key]===rowMap[p][key]);}
 check("publication.no_active_workflow",rows.every(r=>!r.path.startsWith(".github/")));
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_CURRENT_AUTHOR_DATA_ONLY":"FAILED_CURRENT_AUTHOR_DATA_ONLY",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,qualification:"This is current author text/JSON/hash/whole-delta verification only. No Python/Lean/helper/controller/model/provider or ref execution. Opaque unchanged old payloads are bound to actual baseline Git identities and genuine prior review, not freshly downloaded."};
}
