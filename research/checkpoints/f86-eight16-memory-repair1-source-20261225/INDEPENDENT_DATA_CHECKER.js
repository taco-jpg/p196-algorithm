/* Independent pure DATA/source review checker. No Lean, model, native, project helper, provider or ref operation. */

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


function treeIdentity(entries){
 const out=[];const es=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 for(const e of es){out.push(...utf8(parseInt(e.mode,8).toString(8)+" "+e.path+"\0"));for(let i=0;i<40;i+=2)out.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1bytes(utf8("tree "+out.length+"\0").concat(out));
}
function verifyEight16MemoryRepair(D) {
 const checks=[], ck=(id,ok,detail=null)=>checks.push({id,passed:!!ok,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])]))):x;
 const same=(a,b)=>eq(norm(a),norm(b));
 const {config:cfg,files,tree,commit,compare}=D, rows=tree.tree.filter(e=>e.type==="blob"), fps={};
 ck("actual_commit",commit.sha===cfg.commit);ck("actual_tree",commit.tree.sha===cfg.tree);ck("sole_parent",commit.parents.length===1&&commit.parents[0].sha===cfg.parent);
 ck("actual_packet",tree.sha==="f6a302c49544f0f61d02467eed5cb915734084fd");ck("tree_untruncated",tree.truncated===false);ck("57_files",rows.length===57&&Object.keys(files).length===57);
 for(const r of rows){const b=files[r.path];ck("whole:"+r.path,typeof b==="string");if(typeof b!=="string")continue;const f=fingerprint(b);fps[r.path]=f;ck("mode:"+r.path,r.mode==="100644");ck("size:"+r.path,f.bytes===r.size);ck("blob:"+r.path,f.git_blob_sha1===r.sha);}
 ck("total_1419088",Object.values(fps).reduce((s,f)=>s+f.bytes,0)===1419088);
 const trees={};
 for(const dir of ["",...tree.tree.filter(e=>e.type==="tree").map(e=>e.path)]){const pre=dir?dir+"/":"";const direct=tree.tree.filter(e=>e.path.startsWith(pre)&&!e.path.slice(pre.length).includes("/")).map(e=>({...e,path:e.path.slice(pre.length)}));const sha=treeIdentity(direct);trees[dir]=sha;ck("tree:"+dir,sha===(dir?tree.tree.find(e=>e.path===dir).sha:tree.sha));}
 ck("compare_complete",!compare.too_large);ck("57_additions",compare.files.length===57&&compare.files.every(f=>f.status==="added"));ck("delta_paths",eq(compare.files.map(f=>f.filename).sort(),rows.map(r=>cfg.root+"/"+r.path).sort()));
 const manifest=JSON.parse(files["SOURCE_MANIFEST.json"]);ck("source_only_manifest",manifest.status==="SOURCE_ONLY_UNCOMPILED");ck("56_payloads",manifest.files.length===56);
 ck("manifest_paths",eq(manifest.files.map(f=>f.path).sort(),rows.map(r=>r.path).filter(p=>p!=="SOURCE_MANIFEST.json").sort()));
 for(const r of manifest.files)for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("manifest_"+k+":"+r.path,fps[r.path]?.[k]===r[k]);
 ck("43_source_reuses",manifest.accepted_source_blob_reuse===43);ck("no_model_proof_reexecution",manifest.proof_or_model_reexecution===false||manifest.proof_or_model_reexecution===0);
 const old=files["prior/OriginalFailedSource.lean.txt"],src=files["draft/OuterElevenTenEightFourNineSixteen.lean.txt"],audit=files["draft/FullTypeAudit.lean.txt"],delta=JSON.parse(files["SOURCE_DELTA.json"]),contract=JSON.parse(files["EXACT_ENDPOINT_CONTRACT.json"]),prior=JSON.parse(files["prior/INDEPENDENT_SOURCE_REVIEW.json"]);
 ck("old_source",old===D.original_source&&fingerprint(old).sha256==="7e958092e5a53bf91066f0d70b22ebb2bc071ce8d5d9254b4549da758147889f");
 ck("new_source",fingerprint(src).bytes===41854&&fingerprint(src).sha256==="7769c1f7cf3279c7b11a50a33b0e6c864747bc066db114a6b61bddd6b298c2e7");
 ck("whole_unchanged_audit",audit===D.original_audit&&audit===files["prior/OriginalFullTypeAudit.lean.txt"]&&fingerprint(audit).sha256==="f45a20d91219c17b5bbae18bd86ba79c83658bae42d7ae0683a960156a9819aa");
 ck("exact_before_span",delta.proof_change.before==="  all_goals unfold SixteenTenthSupport\n  all_goals omega\n");
 ck("exact_after_span",delta.proof_change.after==="  all_goals unfold SixteenTenthSupport\n  all_goals revert hallowed hnot\n  all_goals decide\n");
 const headers=s=>[...s.matchAll(/^(private\s+)?theorem\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>({name:m[2],private:!!m[1],start:m.index,header:s.slice(m.index,s.indexOf(" :=",m.index))}));
 const oh=headers(old),nh=headers(src);ck("44_theorem_headers",oh.length===44&&nh.length===44);ck("43_private",oh.filter(h=>h.private).length===43);ck("one_public",oh.filter(h=>!h.private).length===1);
 for(const h of oh){const n=nh.find(n=>n.name===h.name);ck("header:"+h.name,n&&n.private===h.private&&n.header===h.header);}
 const names=[...src.matchAll(/^#check ([A-Za-z_][A-Za-z_0-9]*)$/gm)].map(m=>m[1]);
 ck("43_checks",names.length===43);ck("check_private_order",eq(names,oh.filter(h=>h.private).map(h=>h.name)));ck("declared_checks",eq(names,delta.diagnostic_only_checks));
 let stripped=src;
 for(const name of names){const token="\n#check "+name+"\n";ck("check_once:"+name,stripped.split(token).length===2);const p=src.indexOf(token),h=nh.find(h=>h.name===name),next=nh[nh.indexOf(h)+1];ck("check_after_declaration:"+name,h&&p>h.start&&(!next||p<next.start));stripped=stripped.replace(token,"");}
 ck("one_proof_span",stripped.split(delta.proof_change.after).length===2);const inverse=stripped.replace(delta.proof_change.after,delta.proof_change.before);ck("exact_whole_inverse",inverse===old);
 const op=oh.find(h=>!h.private),np=nh.find(h=>!h.private);ck("public_suffix",old.slice(op.start)===src.slice(np.start));
 const type=src.slice(np.start+("theorem "+np.name).length,src.indexOf(" := by",np.start));
 const ax=audit.indexOf("example"),literal=audit.slice(ax+"example".length,audit.indexOf(" := by",ax)),tel=type.slice(0,type.indexOf(" :\n")+3);
 ck("contract_schema_status",contract.schema===1&&contract.status==="SOURCE_ONLY_UNCOMPILED_MEMORY_REPAIR");ck("prior_schema_status",prior.schema===1&&prior.status==="PASS_UNCOMPILED");
 ck("prior_genuine_commit",contract.prior_genuine_source_review==="6ccb26a20b552a1a83f6b612d95543e7625fffe9"&&prior.candidate.commit==="54a57cea712ce712974982d01094af3a2ae992a7");
 ck("same_endpoint",contract.endpoint===contract.module+"."+np.name&&contract.endpoint===prior.endpoint);
 ck("current_source_type",contract.complete_source_type===type);ck("prior_source_type",prior.complete_source_type===type);ck("current_literal_type",contract.complete_literal_audit_type===literal);ck("prior_literal_type",prior.complete_literal_audit_type===literal);
 ck("current_telescope",contract.public_telescope===tel);ck("prior_telescope",prior.public_telescope.trimEnd()===tel.trimEnd());
 let depth=0,binderCount=0;for(const ch of tel){if(ch==="("){if(depth===0)binderCount++;depth++;}else if(ch===")")depth--;}
 ck("17_binders",binderCount===17&&contract.original_binders===17);ck("14_premises",contract.original_premises===14&&prior.original_premises===14);
 const conclusion=type.slice(tel.length);ck("five_conclusion_implications",conclusion.slice(0,conclusion.indexOf("17 ≤ L")).split("→").length-1===5&&contract.branch_conditions_as_implications===5);
 ck("source_scope",same(contract.exact_source_scope,{new_modules:1,endpoints:1}));

 ck("options_unchanged",eq(src.split("\n").filter(l=>l.startsWith("set_option ")),old.split("\n").filter(l=>l.startsWith("set_option "))));
 ck("imports_unchanged",eq(src.split("\n").filter(l=>l.startsWith("import ")),old.split("\n").filter(l=>l.startsWith("import "))));
 ck("no_oracle_or_hole_tokens",!/\b(sorry|admit|axiom|native_decide)\b/.test(src));
 const defStart=old.indexOf("def SixteenTenthSupport"),defEnd=old.indexOf("\nprivate theorem",defStart),defNewStart=src.indexOf("def SixteenTenthSupport"),defNewEnd=src.indexOf("\nprivate theorem",defNewStart);
 ck("complete_support_definition_exact",old.slice(defStart,defEnd)===src.slice(defNewStart,defNewEnd));
 ck("only_one_definition",([...old.matchAll(/^def /gm)]).length===1&&([...src.matchAll(/^def /gm)]).length===1);
 const sc=src.slice(src.indexOf("private theorem twelve_pair_scalar"),src.indexOf("\n#check twelve_pair_scalar"));
 ck("same_ten_explicit_w_cases",sc.includes("w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨\n      w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18"));
 for(const bit of ["u","s","r"])ck("existing_bit_split:"+bit,sc.includes("all_goals rcases bit_cases "+bit+" h"+bit+" with rfl | rfl"));
 ck("six_substitutions",eq([...sc.matchAll(/all_goals subst ([A-Za-z_][A-Za-z_0-9]*)/g)].map(m=>m[1]),["a","v","b","x","c","q"]));
 ck("unfold_and_two_reverts",sc.includes(delta.proof_change.after));ck("header_preserves_hallowed_hnot",sc.includes("(hallowed : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 14 ∨ q = 15 ∨ q = 16)")&&sc.includes("(hnot : q ≠ 9)"));
 const log=files["prior/ORIGINAL_COMPILE.log"],failure=JSON.parse(files["prior/ACTUAL_FAILURE.json"]),run=JSON.parse(files["prior/ORIGINAL_NATIVE_RUN.json"]);
 ck("exact_failure_log",log==="INTERNAL PANIC: out of memory\n"&&log===D.original_log);
 ck("exact_original_run",files["prior/ORIGINAL_NATIVE_RUN.json"]===D.original_run);ck("exact_failure_receipt",files["prior/ACTUAL_FAILURE.json"]===D.failure_receipt);
 ck("unlocalized_failure",failure.failure_declaration_not_identified_by_original_log===true&&delta.declaration_failure_location_unknown===true);
 ck("first_compile_failed",run.status==="failed"&&run.native_processes_started===1&&run.stages.length===1&&run.stages[0].stage==="compile"&&run.stages[0].returncode===1&&run.stages[0].seconds===380.849834249&&run.targets.length===0);
 const post=run.stages[0].postcheck;ck("no_new_object",Object.keys(post.new_object_hashes).length===0&&failure.new_objects===0);
 ck("43_inputs_preserved",post.status==="passed"&&post.accepted_import_count===43&&post.restored_objects.status==="passed"&&post.mode_failures.length===0);
 ck("5151_runtime_preserved",post.runtime.status==="passed"&&post.runtime.actual_entries===5151&&post.runtime.changed.length===0);
 ck("two_later_targets_unstarted",failure.unstarted_modules.length===2&&failure.completed_new_targets===0);
 ck("original_custody_qualification",failure.full_archive_custody_pending===true&&failure.original_log.endpoint_attempts===1&&failure.original_artifact.endpoint_attempts===0);
 ck("resource_bounds",same(contract.limits_unchanged,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 const input=JSON.parse(files["authority/ACCEPTED_INPUTS43.json"]),graph=JSON.parse(files["EXACT_SOURCE_CLOSURE.json"]);
 ck("exact_prior_manifest_identity",same(fps["authority/ACCEPTED_INPUTS43.json"],Object.fromEntries(Object.entries(prior.input_authority.manifest).filter(([k])=>k!=="path"))));
 ck("43_original_records",input.imports.length===43&&input.records.length===0);
 ck("no_pending",input.pending_roots.length===0&&input.pending_producers.length===0&&contract.accepted_inputs===43&&contract.pending_inputs===0);
 ck("no_old_execution_keys",input.canonical_key_updates===0&&input.old_source_compilations===0&&input.old_replays===0);
 ck("graph_scope",graph.new_root===contract.module&&graph.accepted_inputs===43&&graph.pending_inputs===0&&graph.new_modules===1&&graph.new_endpoints===1&&graph.source_nodes===44);
 ck("44_unique_nodes",graph.nodes.length===44&&new Set(graph.nodes.map(n=>n.module)).size===44);
 const edges=[];
 for(const node of graph.nodes){const body=files[node.source_file];ck("node_source:"+node.module,typeof body==="string"&&same(node.source,fps[node.source_file]));
  if(typeof body==="string")for(const m of body.matchAll(/^import\s+([^\n]+)$/gm))for(const imp of m[1].split("--")[0].trim().split(/\s+/).filter(Boolean))edges.push({from:node.module,to:imp,kind:imp.startsWith("P196.")?"project":"standard"});
  if(node.module!==contract.module){const r=input.imports.find(r=>r.module===node.module);ck("node_source_record:"+node.module,r&&same(node.original_source_record,r.source));ck("node_object_record:"+node.module,r&&same(node.original_object_record,r.object));ck("node_receipt:"+node.module,r&&same(node.original_receipt,r.original_acceptance));}
  else ck("target_source_only",node.status==="NEW_SOURCE_ONLY_UNCOMPILED"&&!node.original_object_record);
 }
 const sorted=a=>a.map(e=>[e.from,e.to,e.kind].join("|")).sort();
 ck("exact_actual_import_graph",eq(sorted(edges),sorted(graph.edges)));
 ck("80_project_edges",edges.filter(e=>e.kind==="project").length===80&&graph.project_edges===80);ck("5_standard_edges",edges.filter(e=>e.kind==="standard").length===5&&graph.standard_edges===5);
 const adj=new Map(graph.nodes.map(n=>[n.module,edges.filter(e=>e.kind==="project"&&e.from===n.module).map(e=>e.to)])),seen=new Set(),active=new Set();let cycle=false;
 function visit(n){if(active.has(n)){cycle=true;return;}if(seen.has(n))return;seen.add(n);active.add(n);for(const x of adj.get(n)||[])visit(x);active.delete(n);}visit(contract.module);
 ck("acyclic",!cycle&&graph.cycle===false);ck("all_reachable",seen.size===44&&graph.unreachable.length===0);
 ck("no_execution_claim",graph.runtime_execution===false&&contract.new_lean_execution===false&&contract.new_model_execution===false&&contract.original_provider_actions===0&&contract.ref_actions===0);
 const failed=checks.filter(c=>!c.passed);
 return {schema:1,status:failed.length?"FAIL":"PASS",check_count:checks.length,failed:failed.length,failures:failed,checks,body_bindings:rows.map(r=>({path:r.path,...fps[r.path]})),computed_trees:trees,source_type:type,literal_type:literal,public_telescope:tel,public_suffix:fingerprint(src.slice(np.start)),headers:oh.map(h=>({name:h.name,private:h.private,header:h.header})),diagnostic_names:names,inverse_identity:fingerprint(inverse),proof_span:{before:fingerprint(delta.proof_change.before),after:fingerprint(delta.proof_change.after)},scope:{accepted_inputs:43,pending_inputs:0,new_modules:1,endpoints:1},qualification:"Pure DATA and exact source review. No historical finite model, Lean proof, native stage, original provider or ref action. The memory-failure declaration remains unknown."};
}

