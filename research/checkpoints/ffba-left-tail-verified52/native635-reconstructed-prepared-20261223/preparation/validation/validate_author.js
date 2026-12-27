
function utf8(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}return a;}
function padded(a){let b=a.slice(),bits=a.length*8;b.push(128);while(b.length%64!==56)b.push(0);for(let x of[Math.floor(bits/4294967296),bits>>>0])for(let i=3;i>=0;i--)b.push((x>>>(i*8))&255);return b;}
function hex32(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Bytes(a){let b=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80),rot=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|((~B)&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}let t=(rot(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rot(B,30);B=A;A=t;}for(let i=0;i<5;i++)h[i]=(h[i]+[A,B,C,D,E][i])|0;}return hex32(h);}


function sha256Bytes(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let b=padded(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=((rr(x,7)^rr(x,18)^(x>>>3))+w[i-16]+(rr(y,17)^rr(y,19)^(y>>>10))+w[i-7])|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){let t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^((~E)&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}for(let i=0;i<8;i++)h[i]=(h[i]+[A,B,C,D,E,F,G,H][i])|0;}return hex32(h);}
function pin(text){let b=utf8(text);return {bytes:b.length,sha256:sha256Bytes(b),computed_git_blob:sha1Bytes(utf8("blob "+b.length+"\0").concat(b))};}
function jtext(x){return JSON.stringify(x,null,2)+"\n";}


function decode64(s){const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,v=0;for(const c of s){if(c==="=")break;let q=abc.indexOf(c);if(q<0)continue;v=(v<<6)|q;n+=6;if(n>=8){n-=8;a.push((v>>>n)&255);}}let r="";for(let i=0;i<a.length;){let c=a[i++],cp;if(c<128)cp=c;else if(c<224)cp=((c&31)<<6)|(a[i++]&63);else if(c<240)cp=((c&15)<<12)|((a[i++]&63)<<6)|(a[i++]&63);else cp=((c&7)<<18)|((a[i++]&63)<<12)|((a[i++]&63)<<6)|(a[i++]&63);r+=String.fromCodePoint(cp);}return r;}
function unwrap(r){if(r.isError)throw Error(JSON.stringify(r));if(r.structuredContent)return r.structuredContent;const t=(r.content||[]).filter(x=>x.type==="text").map(x=>x.text).join("\n");try{return JSON.parse(t);}catch{return {content:t};}}

function need(x,m){if(!x)throw Error(m);}
function cp(x){return JSON.parse(JSON.stringify(x));}
function identity(s){let p=pin(s);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};}
function literalMap(s,m){const esc=x=>x.replace(/[\^$.*+?()[\]{}|\\]/g,"\\$&");const re=new RegExp(Object.keys(m).sort((a,b)=>b.length-a.length).map(esc).join("|"),"g");return s.replace(re,x=>m[x]);}
function integerMap(s,m){return s.replace(/\b[0-9]+\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?String(m[x]):x);}
function lineInverse(before,after){const a=before.match(/[^\n]*\n|[^\n]+$/g)||[],b=after.match(/[^\n]*\n|[^\n]+$/g)||[];need(a.length===b.length,"Line counts differ");let edits=[];for(let i=0;i<a.length;i++)if(a[i]!==b[i])edits.push({line:i+1,before:a[i],after:b[i]});let f=a.slice(),r=b.slice();for(const e of edits){need(f[e.line-1]===e.before&&r[e.line-1]===e.after,"Line mismatch");f[e.line-1]=e.after;r[e.line-1]=e.before;}need(f.join("")===after&&r.join("")===before,"Whole inverse");return {before:identity(before),after:identity(after),edits,forward_exact:true,inverse_exact:true};}

function validateNative635(P,B,E){
 const checks=[];function ck(name,pass,detail){checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})});}
 const J=JSON.parse,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),has=(s,x)=>s.includes(x);
 const provider=P.provider,controls=P.controls,S=E.scope,oldPlan=J(B.plan),plan=J(controls["target_plan.json"]),spec=J(provider["copy634_spec.json"]),oldSpec=J(B.spec),core=J(provider["core648.json"]),accept=J(provider["original634_acceptance.json"]),selected=J(provider["selected313_pairs.json"]),prior=J(provider["prior_selected310_pairs.json"]),closure=J(controls["accepted313_closure.json"]),rootScope=J(controls["root_authority/ROOT_SCOPE.json"]),catalog=J(controls["provider_catalog.json"]),manifest=J(controls["controls_manifest.json"]),inputManifest=J(controls["provider_inputs/original634.json"]);
 const source=provider["copy_original634_selected313.py"],harness=controls["run_new_targets.py"],runtime=controls["restore_runtime36.py"],workflow=controls["workflow.template.yml.txt"];
 ck("Fixed authority648 and exact Root core",core.accepted_count===648&&core.pairs.length===648&&pin(provider["core648.json"]).sha256==="5a5dfd9503a3fd696da49fca9da1d26f4be78c53485dbb015a9a4225c42707f4");
 ck("Core bytes literal in both inputs",provider["core648.json"]===controls["core648.json"]);
 ck("Exact Root acceptance retained",pin(provider["original634_acceptance.json"]).sha256==="5ec07c5f1e6ea5b6399159de8172e8a45883b753b8ee8551414b3266a109deac");
 ck("Exactly original prefix646-648",eq(accept.accepted_ordinals,[646,647,648])&&accept.previous_accepted_count===645&&accept.accepted_count===648&&accept.successful_targets.length===3);
 ck("Both whole-batch flags are explicit False",accept.whole_batch_passed===false&&accept.whole_batch_acceptance===false);
 ck("All three source/object tuples appended literally",eq(accept.new_pairs,core.pairs.slice(645,648))&&accept.accepted_prefix_unchanged===true);
 ck("No failed target accepted",accept.failed_target.position===4&&!core.pairs.some(x=>x.module===accept.failed_target.module));
 ck("Exact original candidate/run/job/attempt",accept.original_candidate===S.original.candidate&&accept.original_tree===S.original.tree&&accept.run===S.original.run&&accept.job===S.original.job&&accept.attempt===1);
 ck("Root5/30/313 scope retained literally",controls["root_authority/ROOT_SCOPE.json"]===E.root_scope_text&&eq(rootScope.targets,oldPlan.targets.slice(3))&&eq(rootScope.counts,{targets:5,audits:30,accepted_pairs:313}));
 ck("Standalone closure copies exact Root pairs",eq(closure.pairs,rootScope.accepted_pairs)&&closure.pairs.length===313);
 ck("Prior310 tuple prefix literal",eq(closure.pairs.slice(0,-3),J(B.closure).pairs)&&eq(closure.pairs.slice(-3).map(x=>x.ordinal),[646,647,648]));
 ck("Executed634 full plan retained",provider["original634_target_plan.json"]===B.plan);
 ck("Prior selected310 and spec retained",provider["prior_selected310_pairs.json"]===B.selection&&provider["prior_copy633_spec.json"]===B.spec);
 ck("Original workflow/harness/runtime retained",provider["evidence/original_workflow.yml.txt"]===B.workflow&&provider["evidence/original_run_new_targets.py.txt"]===B.harness&&provider["evidence/original_restore_runtime36.py.txt"]===B.runtime);
 ck("Actual634 owner gate retained",provider["evidence/original_candidate_binding.json"]===E.actual_candidate_text);
 for(const[path,p]of Object.entries(spec.input_pins)){const text=provider[path];ck("Provider input exists "+path,typeof text==="string");if(typeof text==="string")ck("Exact provider input "+path,p.bytes===pin(text).bytes&&p.sha256===pin(text).sha256&&p.git_blob===pin(text).computed_git_blob);}
 ck("Spec selected313 manifest literal",spec.selected_manifest.path==="selected313_pairs.json"&&eq(identity(provider["selected313_pairs.json"]),{bytes:spec.selected_manifest.bytes,sha256:spec.selected_manifest.sha256,git_blob:spec.selected_manifest.git_blob}));
 ck("Recovered selected313 matches former local pin",pin(provider["selected313_pairs.json"]).sha256==="dbae924e1cea3bfce4cbad528fde358c8a8f174ef46c7f137334d422de698547");


 ck("All first645 catalog tuples literal",eq(core.pairs.slice(0,645),J(B.core645).pairs));
 const artifact=J(provider["retained_artifact_metadata.json"]).artifacts[0],fullArtifact=spec.artifact;
 ck("Exact original634 artifact size/hash/id",artifact.id===17944036992&&artifact.size_in_bytes===1022114576&&artifact.digest==="sha256:"+S.original.artifact_sha256&&eq(fullArtifact,{id:artifact.id,size_in_bytes:artifact.size_in_bytes,sha256:S.original.artifact_sha256,workflow_run:artifact.workflow_run}));
 ck("Artifact run/head exact",artifact.workflow_run.id===52030549422&&artifact.workflow_run.head_sha===S.original.candidate);
 ck("Authority core and publication exact",spec.authority.accepted_count===648&&spec.authority.core_sha256===pin(provider["core648.json"]).sha256&&spec.authority.accepted_publication===S.base.commit);
 ck("Exact new prefix source ordinals",eq(spec.original.successful_prefix_ordinals,[646,647,648])&&spec.original.failed_target_position===4&&spec.original.no_failed_target_object_selected===true);
 ck("Proof input and runtime counts",selected.length===313&&spec.selected_pairs===313&&spec.selected_source_object_members===626&&spec.opened_member_body_limit===627);
 ck("Exact selected byte totals",spec.selected_pair_bytes===227523964&&spec.selected_total_bytes===787940542);
 ck("Prefix and CRC remain unobserved",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false);
 const allowedGuardDelta=new Set(["max_archive_expanded_bytes","transport_disk_free_minimum_bytes"]);
 for(const[k,v]of Object.entries(oldSpec.guards))ck("Guard "+k,allowedGuardDelta.has(k)?spec.guards[k]===(k==="max_archive_expanded_bytes"?1022114576:1877163982):eq(spec.guards[k],v));
 ck("No guard removed or extra guard changed",eq(Object.keys(spec.guards),Object.keys(oldSpec.guards)));
 ck("Native resource and acceptance rules literal",eq(plan.resources,oldPlan.resources)&&eq(plan.acceptance,oldPlan.acceptance));
 const r=spec.auxiliary_runtime_archive,oldR=oldSpec.auxiliary_runtime_archive;
 for(const k of Object.keys(oldR))ck("Runtime retained field "+k,["original_absolute_path","archive_suffix"].includes(k)?r[k]===(k==="archive_suffix"?S.original.runtime_suffix:"/home/runner/work/_temp/"+S.original.runtime_suffix):eq(r[k],oldR[k]));
 ck("One unchanged runtime and exact transport",r.bytes===560416578&&r.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&r.full_archive_member===null);
 const priorBy=new Map(prior.map(x=>[x.module,x])),successBy=new Map(accept.successful_targets.map(x=>[x.module,x])),seen=new Set();let total=0,last=0,newCount=0,oldCount=0;
 for(const row of selected){const prefix=row.ordinal+" "+row.module,a=core.pairs[row.ordinal-1];ck(prefix+" unique ordered authority",row.ordinal>last&&row.ordinal<=648&&!seen.has(row.module)&&a&&a.module===row.module);last=row.ordinal;
  for(const k of["module","imports","source_sha256","object_sha256"])ck(prefix+" tuple "+k,eq(row[k],a[k]));
  ck(prefix+" true staged root",row.original_location===S.original.proof_suffix);
  const successful=successBy.has(row.module),origin=successful?successBy.get(row.module):priorBy.get(row.module);ck(prefix+" known origin",!!origin);if(successful)newCount++;else oldCount++;
  ck(prefix+" provenance",row.provenance===(successful?"ORIGINAL634_ACCEPTED_PREFIX_TARGET":"ORIGINAL634_SELECTED310_INPUT"));
  if(successful){ck(prefix+" original ordinal",row.ordinal===645+origin.position);ck(prefix+" actual source/object hashes",row.source_sha256===origin.source_sha256&&row.object_sha256===origin.object_sha256);ck(prefix+" successful original",origin.original_builder_result.passed===true&&origin.original_builder_result.source_unchanged===true);}
  else for(const k of["ordinal","module","imports","source_sha256","object_sha256"])ck(prefix+" original310 "+k,eq(row[k],origin[k]));
  for(const[k,ext]of[["source",".lean"],["object",".olean"]]){const x=row[k],relative=row.module.replaceAll(".","/")+ext,size=successful?(k==="source"?oldPlan.targets[origin.position-1].source_bytes:origin.object_bytes):origin[k].bytes;
   ck(prefix+" "+k+" exact size/hash",x.bytes===size&&x.bytes>0&&x.bytes<=67108864&&x.sha256===row[k+"_sha256"]);
   ck(prefix+" "+k+" exact path",x.relative===relative&&x.archive_suffix===S.original.proof_suffix+"/"+relative&&x.original_absolute_path==="/home/runner/work/_temp/"+S.original.proof_suffix+"/"+relative);
   ck(prefix+" "+k+" readonly no fabricated prefix",x.mode==="0444"&&x.full_archive_member===null);
   if(successful)ck(prefix+" "+k+" actual original command path",x.original_absolute_path===(k==="source"?origin.original_builder_result.source:origin.object_path));
   total+=x.bytes;
  }
  ck(prefix+" accepted import order",row.imports.every(x=>!x.startsWith("P196.")||seen.has(x)));seen.add(row.module);
 }
 ck("Only old310 plus3 exact accepted originals",oldCount===310&&newCount===3&&eq(spec.selected_groups,{ORIGINAL634_SELECTED310_INPUT:310,ORIGINAL634_ACCEPTED_PREFIX_TARGET:3}));
 ck("Pair total/runtime total/disk minimum exact",total===227523964&&total+r.bytes===787940542&&1022114576+787940542+64*1024*1024===spec.guards.transport_disk_free_minimum_bytes);
 ck("Selection equals exact313 closure",eq(selected.map(x=>({ordinal:x.ordinal,imports:x.imports,module:x.module,object_sha256:x.object_sha256,source_sha256:x.source_sha256})),closure.pairs.map(x=>({ordinal:x.ordinal,imports:x.imports,module:x.module,object_sha256:x.object_sha256,source_sha256:x.source_sha256}))));


 const authority=new Map(core.pairs.map((row,i)=>[row.module,{ordinal:i+1,...row}])),needed=new Set(),previousTargets=new Set();
 function visit(m){if(!m.startsWith("P196.")||needed.has(m))return;ck("Dependency accepted "+m,authority.has(m));if(!authority.has(m))return;needed.add(m);for(const d of authority.get(m).imports)visit(d);}
 ck("Exact5 targets30 audits313 inputs",plan.targets.length===5&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===30&&plan.authority.accepted_pairs===313&&plan.accepted_catalog_unchanged===648);
 ck("Only repaired first target and source review changed",eq(plan.targets.slice(1),oldPlan.targets.slice(4)));
 ck("Target1 full imports/audits/options metadata unchanged",eq(plan.targets[0].direct_imports,oldPlan.targets[3].direct_imports)&&eq(plan.targets[0].expected_audits,oldPlan.targets[3].expected_audits)&&plan.targets[0].module===oldPlan.targets[3].module);
 let sourceBytes=0;
 for(let i=0;i<plan.targets.length;i++){const t=plan.targets[i],s=controls[t.source_file],p=pin(s);
  ck("Target"+(i+1)+" exact source",p.bytes===t.source_bytes&&p.sha256===t.source_sha256&&p.computed_git_blob===t.source_git_blob);
  ck("Target"+(i+1)+" is unaccepted",!authority.has(t.module)&&!previousTargets.has(t.module));
  const imports=[...s.matchAll(/^import\s+([A-Za-z_0-9.']+)\s*$/gm)].map(m=>m[1]),audits=s.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14).trim());
  ck("Target"+(i+1)+" full direct imports",eq(imports,t.direct_imports));
  ck("Target"+(i+1)+" exact audit names and order",audits.length===t.expected_audits.length&&audits.every((a,k)=>t.expected_audits[k]===a||t.expected_audits[k].endsWith("."+a)));
  ck("Target"+(i+1)+" no proof holes",!/\bsorry\b|\badmit\b|^\s*axiom\s/m.test(s));
  ck("Target"+(i+1)+" frozen4M heartbeat option",s.includes("set_option maxHeartbeats 4000000"));
  if(i>0)ck("Target"+(i+1)+" literal old source",s===B.target_sources[i]);
  for(const dep of t.direct_imports)if(!previousTargets.has(dep))visit(dep);previousTargets.add(t.module);sourceBytes+=p.bytes;
 }
 ck("Exact55208 source bytes",sourceBytes===55208);
 ck("Independent transitive313 closure",eq([...authority.values()].filter(x=>needed.has(x.module)),closure.pairs));
 ck("Exact first151be current source",pin(controls[plan.targets[0].source_file]).sha256==="151be6389733cf16cd504973331e966f94b715989d63773a09e525c2efe71b4b");
 ck("Exact full Cap108 recovery report",pin(controls["adopted_peers/target_01_repair_cap_peer.json"]).sha256==="74ab00ffc602686aa1c2b609441a2cdd80693fcbeca0a29ea47525ccf6dbd1c4");
 ck("Complete current source peer attached",plan.targets[0].source_review.checks===108&&plan.targets[0].source_review.complete_report_read===true&&plan.reuse_history.independent_source_repair_peer_attached===true);
 ck("Full prior Cap218 report unchanged",controls["adopted_peers/target_01_prior_cap218.json"]===E.peer218_text);
 ck("Complete predecessor Cap2935 and Root733 retained",controls["adopted_peers/native634_cap_full_review.json"]===E.cap634_text&&provider["adopted_peers/native634_cap_full_review.json"]===E.cap634_text&&controls["adopted_peers/native634_root_gate.json"]===E.root634_text);
 ck("One provider exact313 catalog",plan.providers.length===1&&plan.providers[0].id==="original634"&&catalog.union_pairs===313&&catalog.selected_pairs===313&&eq(catalog.providers.original634,selected)&&eq(catalog.excluded_superset_modules,[]));
 const pp=plan.providers[0],expected=pp.receipt_expected;
 ck("Provider script/spec/manifest identities bind actual texts",pp.script_sha256===pin(source).sha256&&expected.copy_spec_sha256===pin(provider["copy634_spec.json"]).sha256&&pp.input_manifest_sha256===pin(controls["provider_inputs/original634.json"]).sha256);
 ck("Exact expected typed receipt values",expected.provider_authority_count===648&&expected.copied_pairs===313&&expected.copied_source_files===313&&expected.copied_object_files===313&&expected.selected_pair_bytes===227523964&&expected.selected_bytes===787940542&&expected.opened_archive_member_bodies===627&&expected.new_acceptance_claim===false&&expected.original634_gate_or_intake_reexecuted===false&&expected.ready_for_new_proof_gate===false);
 ck("Historical runtime transport correctly identified",plan.runtime.transport.kind==="ORIGINAL634_PROVIDER_SAVED_RUNTIME_ZIP"&&plan.runtime.transport.transport_artifact_id===17944036992&&plan.runtime.transport.transport_zip_sha256===S.original.artifact_sha256&&plan.runtime.transport.additional_downloads===0&&eq(pp.runtime_archive,r));
 ck("Builder invocation count and original guard",plan.builder.invocation_count===5&&plan.paths.provider_work_children.original634===S.copy.provider_work&&plan.paths.new_target_work_child===S.copy.target_work);
 for(const[k,v]of Object.entries(oldPlan.builder))if(!["invocation_count","invocation_scope"].includes(k))ck("Builder unchanged "+k,eq(plan.builder[k],v));
 for(const[k,v]of Object.entries(oldPlan.runtime))if(k!=="transport")ck("Runtime unchanged "+k,eq(plan.runtime[k],v));
 ck("Root current base fixed",plan.authority.current_native_acceptance_commit===S.base.commit&&plan.scope_revision.proposed_parent===S.base.commit&&plan.activation_branch===S.branch);


 for(const row of inputManifest.files){const s=provider[row.path];ck("Input manifest exact "+row.path,typeof s==="string"&&row.bytes===pin(s).bytes&&row.sha256===pin(s).sha256&&row.git_blob===pin(s).computed_git_blob);}
 ck("Input manifest exact expected set",eq(inputManifest.files.map(x=>x.path).sort(),[...Object.keys(spec.input_pins),"copy634_spec.json","copy_original634_selected313.py"].sort()));
 ck("Only two provider Python parse subjects",eq(inputManifest.python_asts,["copy_original634_selected313.py","historical_inventory_downloader.py"])&&inputManifest.subject_imports_or_execution===false);
 const excludedControl=new Set(["controls_manifest.json","workflow.template.yml.txt","SECTION_MANIFEST.json"]);
 ck("Controls manifest exact path set",eq(manifest.files.map(x=>x.path).sort(),Object.keys(controls).filter(x=>!excludedControl.has(x)).sort()));
 for(const row of manifest.files){const s=controls[row.path];ck("Controls manifest exact "+row.path,typeof s==="string"&&row.bytes===pin(s).bytes&&row.sha256===pin(s).sha256);ck("Controls path canonical "+row.path,!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(x=>x==="."||x===".."||x===""));}
 ck("Preflight Python AST subjects unchanged",eq(manifest.python_asts,J(B.manifest).python_asts));
 ck("No author execution in manifest",manifest.compiler_calls===0&&manifest.checker_calls===0&&manifest.provider_calls===0&&manifest.ref_actions===0);
 ck("One provider input manifest",eq(manifest.provider_input_manifests,["provider_inputs/original634.json"]));
 ck("Plan hash in both executables",has(harness,'PLAN_SHA = "'+pin(controls["target_plan.json"]).sha256+'"')&&has(runtime,'PLAN_SHA = "'+pin(controls["target_plan.json"]).sha256+'"'));
 ck("Core hash in harness",has(harness,'CORE_SHA = "'+pin(controls["core648.json"]).sha256+'"'));
 ck("Spec hash in provider",has(source,'SPEC_SHA = "'+pin(provider["copy634_spec.json"]).sha256+'"'));
 const constants={ARTIFACT_ID:17944036992,ARTIFACT_BYTES:1022114576,ARTIFACT_SHA:S.original.artifact_sha256,CORE_SHA:pin(controls["core648.json"]).sha256,PAIR_BYTES:227523964,MAX_TOTAL:787940542,MAIN_ROOT:S.original.proof_suffix,RUNTIME_SUFFIX:S.original.runtime_suffix,ORIGINAL_HEAD:S.original.candidate};
 for(const[k,v]of Object.entries(constants))ck("Provider constant "+k,has(source,k+" = "+(typeof v==="string"?JSON.stringify(v):v)));


 const trueProviderLiterals=[
 'acceptance["accepted_ordinals"] == [646, 647, 648]','acceptance["whole_batch_passed"] is False','acceptance["whole_batch_acceptance"] is False',
 'core["pairs"][645:648]','plan["accepted_catalog_unchanged"] == 645','len(plan["targets"]) == 8','== 39,',
 'len(prior) == 310','prior_spec["selected_pair_bytes"] == 226184290','len(originals) == 3',
 '[row["position"] for row in originals] == [1, 2, 3]','plan["targets"][:3]',
 'acceptance["failed_target"]["position"] == 4','ordinal == 645 + origin["position"]',
 '"ORIGINAL634_SELECTED310_INPUT": 310, "ORIGINAL634_ACCEPTED_PREFIX_TARGET": 3',
 'spec["selected_source_object_members"] == 626','spec["opened_member_body_limit"] == 627','len(resolved) == 627',
 '"copied_source_files": 313, "copied_object_files": 313','plan["providers"][0]["id"] == "original633"',
 'download = work / "P196_Original634_52030549422.zip"'
 ];for(const x of trueProviderLiterals)ck("Exact provider semantic literal "+x,has(source,x));
 for(const x of['len(targets) == 5','targets}) == 5','== 30,','== 227523964','len(actual_staged) == 626','PASS_5_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING','all313_provider_pairs_runtime_zip_and_receipts_unchanged','all313_and5_sources_tools_and_verified_prefix_unchanged','ORIGINAL634_PROVIDER_SAVED_RUNTIME_ZIP'])ck("Exact harness semantic literal "+x,has(harness,x));
 ck("Runtime transport artifact current",has(runtime,'rec["transport_artifact_id"] = 17944036992')&&has(runtime,"ORIGINAL634_PROVIDER_SAVED_RUNTIME_ZIP"));
 ck("UTF-8 and import regex retained",has(harness,'encoding="utf-8"')&&has(runtime,'encoding="utf-8"')&&has(harness,"[A-Za-z_0-9.']*")&&!has(harness,"[A-Za-z_0-5.']*"));
 for(const name of["validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])ck("Unchanged tool/action file "+name,controls[name]===B.unchanged[name]);


 const inv=J(controls["inherited67_workflow_inventory.json"]),obs=J(E.actual_base_text),obsMap=new Map(obs.workflows.map(x=>[x.path,x]));
 ck("Actual35140 base commit/tree",inv.commit===S.base.commit&&inv.tree===S.base.tree&&E.base_commit.sha===S.base.commit&&E.base_commit.tree.sha===S.base.tree);
 ck("Exact67 inventory and68 prospective total",inv.count===67&&inv.files.length===67&&inv.expected_total_after_one_new635_workflow===68&&obs.workflows.length===67);
 for(const x of inv.files){const rr=obsMap.get(x.path);ck("Actual base workflow "+x.path,!!rr&&x.git_blob===rr.sha&&x.bytes===rr.size);}
 ck("Only67 prior workflows, no628 or635",!inv.files.some(x=>x.path===".github/workflows/ffba-target-pairs-native628.yml"||x.path===S.workflow));
 ck("Workflow only intended branch twice",(workflow.split(S.branch).length-1)===2&&has(workflow,"github.run_attempt == 1")&&has(workflow,"github.repository == 'taco-jpg/p196-algorithm'")&&has(workflow,"ref: "+"$"+"{{ github.sha }}"));
 ck("Current manifest hash exact in workflow",has(workflow,"--manifest-sha "+pin(controls["controls_manifest.json"]).sha256));
 ck("Exact two sparse siblings",has(workflow,"research/checkpoints/ffba-left-tail-verified52/native635-five-ten-sources-runtime-controls-20261223")&&has(workflow,"research/checkpoints/ffba-left-tail-verified52/original634-selected313-byte-provider-20261223"));
 const exclusion="            !"+"$"+"{{ runner.temp }}/"+S.copy.provider_work+"/"+S.copy.download_basename+"\n";
 ck("One exact new enclosing-ZIP upload exclusion",workflow.split(exclusion).length===2&&(workflow.match(/^\s*!/gm)||[]).length===1);
 for(const x of["if: always()","include-hidden-files: true","compression-level: 0","retention-days: 90","cancel-in-progress: false","persist-credentials: false","fetch-depth: 1","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])ck("Workflow inherited guard "+x,has(workflow,x));
 ck("No resource budget increase in workflow",eq([...workflow.matchAll(/timeout-minutes: (\d+)/g)].map(m=>m[1]),[...B.workflow.matchAll(/timeout-minutes: (\d+)/g)].map(m=>m[1])));
 const actual=J(E.actual_candidate_text),prefix="research/checkpoints/ffba-left-tail-verified52/";
 const baselinePinRows=[
 ["original633-selected310-byte-provider-20261223/copy_original633_selected310.py",B.provider],
 ["original633-selected310-byte-provider-20261223/copy633_spec.json",B.spec],
 ["original633-selected310-byte-provider-20261223/selected310_pairs.json",B.selection],
 ["native634-phase42-preimages-runtime-controls-20261223/run_new_targets.py",B.harness],
 ["native634-phase42-preimages-runtime-controls-20261223/restore_runtime36.py",B.runtime],
 ["native634-phase42-preimages-runtime-controls-20261223/target_plan.json",B.plan],
 ["native634-phase42-preimages-runtime-controls-20261223/controls_manifest.json",B.manifest],
 ["native634-phase42-preimages-runtime-controls-20261223/workflow.template.yml.txt",B.workflow]
 ];
 for(const[path,text]of baselinePinRows)ck("Actual executed baseline "+path,eq(actual.files[prefix+path],identity(text)));
 ck("Actual executed workflow byte identity",eq(actual.files[".github/workflows/ffba-phase42-preimages-native634.yml"],identity(B.workflow)));
 ck("Actual634 candidate/tree/cardinality",actual.commit===S.original.candidate&&actual.tree===S.original.tree&&actual.candidate_workflows===67);


 function checkLineInverse(name,oldText,newText,d){
  ck(name+" exact endpoint pins",eq(d.before,identity(oldText))&&eq(d.after,identity(newText)));
  const before=oldText.match(/[^\n]*\n|[^\n]+$/g)||[],after=newText.match(/[^\n]*\n|[^\n]+$/g)||[];
  ck(name+" same line count",before.length===after.length);const f=before.slice(),r=after.slice(),seenLines=new Set();
  for(const edit of d.edits){ck(name+" unique edit "+edit.line,!seenLines.has(edit.line)&&edit.line>=1&&edit.line<=before.length);seenLines.add(edit.line);ck(name+" complete old line "+edit.line,before[edit.line-1]===edit.before);ck(name+" complete new line "+edit.line,after[edit.line-1]===edit.after);f[edit.line-1]=edit.after;r[edit.line-1]=edit.before;}
  ck(name+" complete forward",f.join("")===newText);ck(name+" complete inverse",r.join("")===oldText);
  ck(name+" no omitted changed line",before.every((v,i)=>v===after[i]||seenLines.has(i+1)));
 }
 const d=E.execution_delta;
 for(const[name,oldText,newText]of[["run_new_targets.py",B.harness,harness],["restore_runtime36.py",B.runtime,runtime],["workflow.template.yml.txt",B.workflow,workflow]])checkLineInverse(name,oldText,newText,d.files[name]);
 const pdoc=J(provider["source_delta.json"]),pdelta=pdoc.line_inverse;
 ck("Provider source delta exact baseline and successor",eq(pdelta.before,identity(B.provider))&&eq(pdelta.after,identity(source)));
 checkLineInverse("copy_original634_selected313.py",B.provider,source,pdelta);
 for(const[name,oldText,newText]of[["run_new_targets.py",E.recovered_harness,harness],["restore_runtime36.py",E.recovered_runtime,runtime],["workflow.template.yml.txt",E.recovered_workflow,workflow]]){
  checkLineInverse("Recovered local "+name,oldText,newText,d.reconstruction_rebindings[name]);
  ck("Only metadata pin rebind "+name,d.reconstruction_rebindings[name].edits.length===1);
 }
 const oldProviderLine=E.recovered_provider.match(/^SPEC_SHA = .+$/m)[0],newProviderLine=source.match(/^SPEC_SHA = .+$/m)[0];
 ck("Recovered provider only current spec pin rebind",E.recovered_provider.replace(oldProviderLine,newProviderLine)===source);
 for(const[name,text,sha]of[
 ["provider",E.recovered_provider,"7aeeac1e9b7c84ade3c59133e3e30eb2eb39376c9d73e36e3e056a73a1cd15d0"],
 ["harness",E.recovered_harness,"fa1fc5374b468adee3ddaa8c0108086aeabbfb3525ba6bc849a06a65405aaab5"],
 ["runtime",E.recovered_runtime,"f6e6385eeb2b63eb95f31fc46d4fb183f9280b14bf1aea377030bbaed56880cc"],
 ["workflow",E.recovered_workflow,"b77eebe4be869beda5fd7b63bcae09d0fe92fd9060e93cef0b3a1193eb0032ab"]])ck("Recovered former local pin "+name,pin(text).sha256===sha);
 function functions(text){const matches=[...text.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out={};for(let i=0;i<matches.length;i++)out[matches[i][1]]=text.slice(matches[i].index,i+1<matches.length?matches[i+1].index:text.length);return out;}
 const of=functions(B.provider),nf=functions(source);
 for(const name of["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"])ck("Literal provider utility "+name,nf[name]===of[name]);
 ck("Twelve complete provider functions retained",Object.keys(nf).length===12&&Object.keys(of).length===12);
 ck("No native resources changed",eq(d.resources_literal,plan.resources)&&d.no_current_execution===true);
 ck("AST-only check PASS no subject execution",E.ast_validation.status==="PASS"&&E.ast_validation.checks.every(x=>x.pass)&&E.ast_validation.subject_execution===0&&E.ast_validation.subject_imports===0&&E.ast_validation.provider_execution===0&&E.ast_validation.lean===0&&E.ast_validation.checker===0);
 for(const row of E.ast_validation.checks)ck("AST evidence "+row.name,row.pass);
 const repair=E.repair_delta,oldS=B.target_sources[0],newS=controls[plan.targets[0].source_file];
 ck("Repair exact old and current identities",eq(repair.old,pin(oldS))&&eq(repair.current,pin(newS)));
 ck("One repair fragment only",repair.edits.length===1&&oldS.split(repair.edits[0].before).length===2&&newS.split(repair.edits[0].after).length===2);
 ck("Exact source forward",oldS.replace(repair.edits[0].before,repair.edits[0].after)===newS);
 ck("Exact source inverse",newS.replace(repair.edits[0].after,repair.edits[0].before)===oldS);
 const rm=E.repair_peer_map,rb=J(rm.files["BINDING.json"]),rr=J(rm.files["review.json"]);
 ck("Complete new Cap108 peer source-only",rr.scope.independent_data_checks===108&&rr.status==="NEW_DISCLOSED_RECOVERY_REVISION_SOURCE_ONLY_UNCOMPILED"&&rr.subject.sha256===pin(newS).sha256&&rr.findings.length===6);
 ck("Complete peer reports attached literally",rm.files["review.json"]===controls["adopted_peers/target_01_repair_cap_peer.json"]&&rm.files["BINDING.json"]===controls["adopted_peers/target_01_repair_cap_binding.json"]);
 for(const v of rb.files){const s=rm.files[v.path];ck("Cap108 complete bound file "+v.path,typeof s==="string"&&eq(identity(s),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}));}
 ck("Exact accepted648 full core in source peer",Object.values(rm.files).some(s=>s===provider["core648.json"]));
 ck("No final candidate or native acceptance claimed",E.subject_execution===0&&E.candidate_created===false&&plan.reuse_history.successful_old_prefix_reused_without_replay.length===3);
 return {schema:"p196-native635-author-static-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,check_count:checks.length,failed_checks:checks.filter(x=>!x.pass),scope:{accepted_count:648,targets:5,audits:30,selected_pairs:313,proof_bodies:626,selected_bodies:627,source_bytes:55208,pair_bytes:227523964,selected_bytes:787940542},execution:{subject_imports:0,subject_execution:0,provider:0,lean:0,kernel_checker:0,original_endpoint:0,payload:0,object:0,ref:0,workflow_activation:0},method:"Exact text/hash/data/import/whole-inverse checks and separate AST-only source parsing; no executable subject was imported or run."};
}
