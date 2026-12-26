(function () {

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


function decl(text,name){const ds=[...text.matchAll(/^(?:private )?(?:theorem|def|structure|abbrev)\s+([A-Za-z0-9_']+)/gm)].map(m=>({name:m[1],start:m.index}));const i=ds.findIndex(d=>d.name===name); if(i<0)return null;return text.slice(ds[i].start,i+1<ds.length?ds[i+1].start:text.length).trimEnd();}
function check(input) {
  const F = input.files, rows = input.rows, R = new Map(rows.map(r => [r.path, r]));
  const checks = [];
  function C(id, passed, details) { checks.push({id, passed: !!passed, ...(details === undefined ? {} : {details})}); }
  function J(p) { if (typeof F[p] !== "string") throw Error("missing whole body " + p); return JSON.parse(F[p]); }
  function I(body) { return fingerprint(body); }
  function same(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
  const P = "historical/prior_four_source_repair/";
  const targets = J("TARGETS.json"), delta = J("SOURCE_DELTA.json");
  const oldTargets = J(P+"TARGETS.json");
  const oldInputs = J(P+"INPUT_BINDINGS.json"), inputs = J("INPUT_BINDINGS.json");
  const oldGraph = J(P+"EXACT_SOURCE_CLOSURE.json"), graph = J("EXACT_SOURCE_CLOSURE.json");
  const seven = J("authority/seven_admission/ROOT_NATIVE_ACCEPTANCE.json");
  const run = J("authority/selected_custody/run.json");
  const binding = J("ACTUAL_FAILURE_BINDING.json"), copy = J("COPY_PROPAGATION.json");
  const sourceTypes = J("PUBLIC_TYPES.json"), declarations = J("DECLARATION_BINDINGS.json");
  const recordNames = ["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
  C("target_order",same(targets.map(t=>t.name),["zero","thirteenth","exclusion","joint"]));
  C("group_counts",same(targets.map(t=>t.groups),[17,3,2,2]));
  C("twenty_four_inverse_groups",delta.groups.length===24);
  C("seventeen_actual_sites",delta.observed_diagnostic_sites===17 && delta.actual_error_messages===19);
  const errors=[...F["original_failure/TwelfthZero.compile.log"].matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>Number(m[1]));
  C("original_log_nineteen_errors",errors.length===19);
  C("exact_actual_site_map",same([...new Set(errors)].sort((a,b)=>a-b),delta.groups.filter(g=>g.target==="zero").flatMap(g=>g.diagnostic_lines).sort((a,b)=>a-b)));
  C("failed_source_identity",I(F["original_failure/TwelfthZero.Source.lean.txt"]).sha256==="861c595b2d0eba6c45e5548fea26ec01b5d13597f916e01b1869be0dee07c557");
  C("failed_log_identity",I(F["original_failure/TwelfthZero.compile.log"]).sha256==="e09a8a55111f63eff6e70b0503c5d9f2feb1168deae579a1f00dee0acffe7839");
  for (const t of targets) {
    const old=F[P+t.prior_current_source.file], cur=F[t.source.file], audit=F[t.audit.file];
    C(t.name+"_old_source_hash",I(old).sha256===t.prior_current_source.sha256);
    C(t.name+"_current_source_hash",same(I(cur),(( {file,...r})=>r)(t.source)));
    C(t.name+"_audit_hash",same(I(audit),(( {file,...r})=>r)(t.audit)));
    C(t.name+"_audit_original_bytes",audit===F[P+t.audit.file]);
    const gs=delta.groups.filter(g=>g.target===t.name);
    let forward=old;
    for (const g of gs) {
      const d=decl(forward,g.declaration);
      C(t.name+"_"+g.id+"_unique_forward",d!==null && d.split(g.old).length===2);
      if (d!==null && d.split(g.old).length===2) forward=forward.replace(d,d.replace(g.old,g.new));
      C(t.name+"_"+g.id+"_old_declaration",I(decl(old,g.declaration)).sha256===g.full_original_declaration_sha256);
    }
    C(t.name+"_whole_forward",forward===cur);
    let reverse=cur;
    for (const g of [...gs].reverse()) {
      const d=decl(reverse,g.declaration);
      C(t.name+"_"+g.id+"_unique_inverse",d!==null && d.split(g.new).length===2);
      if (d!==null && d.split(g.new).length===2) reverse=reverse.replace(d,d.replace(g.new,g.old));
    }
    C(t.name+"_whole_inverse",reverse===old);
    const ns=[...old.matchAll(/^(?:private )?(?:theorem|def|structure|abbrev)\s+([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
    const cs=[...cur.matchAll(/^(?:private )?(?:theorem|def|structure|abbrev)\s+([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
    C(t.name+"_declaration_order",same(ns,cs));
    for (const n of ns) {
      const od=decl(old,n),nd=decl(cur,n),oi=od.indexOf(":="),ni=nd.indexOf(":=");
      const oh=oi<0?od:od.slice(0,oi);
      let nh=ni<0?nd:nd.slice(0,ni);
      if(n==="incoming_prefix")nh=nh.replace("(_hLW :","(hLW :").replace("(_hU :","(hU :");
      if(n==="two_next_upper")nh=nh.replace("(_hb :","(hb :");
      C(t.name+"_unchanged_header_"+n,oh===nh);
      const dr=declarations.declarations.find(x=>x.target===t.name&&x.name===n);
      C(t.name+"_declaration_binding_"+n,!!dr && same(I(od),dr.original) && same(I(nd),dr.current));
      if(!gs.some(g=>g.declaration===n)) C(t.name+"_unchanged_declaration_"+n,od===nd);
    }
    const os=old.search(/^theorem actual196_/m),nsuffix=cur.search(/^theorem actual196_/m);
    C(t.name+"_full_public_suffix",os>=0 && old.slice(os)===cur.slice(nsuffix));
    const ep=t.endpoint.split(".").pop(),si=cur.indexOf("theorem "+ep)+("theorem "+ep).length,ei=cur.indexOf(":= by",si);
    C(t.name+"_full_source_type",cur.slice(si,ei).trimEnd()===t.full_public_type);
    const ai=audit.indexOf("example")+7,ae=audit.indexOf(":= by",ai);
    C(t.name+"_full_literal_audit_type",audit.slice(ai,ae).trimEnd()===t.full_literal_audit_type);
    C(t.name+"_seventeen_binders",same([...t.public_telescope.matchAll(/\(([A-Za-z_][A-Za-z0-9_']*)\s*:/g)].map(m=>m[1]),recordNames));
    C(t.name+"_contract_numbers",t.original_binders===17 && t.original_premises===14 && t.conclusion_implications===5);
    const ty=sourceTypes.targets.find(x=>x.name===t.name);
    C(t.name+"_public_types_record",!!ty && ty.complete_source_type===t.full_public_type && ty.complete_literal_audit_type===t.full_literal_audit_type);
    C(t.name+"_imports",same(cur.split("\n").filter(x=>x.startsWith("import ")),old.split("\n").filter(x=>x.startsWith("import "))));
    C(t.name+"_options",same(cur.split("\n").filter(x=>x.startsWith("set_option ")),old.split("\n").filter(x=>x.startsWith("set_option "))));
    C(t.name+"_source_stdout",(cur.match(/^#print axioms /gm)||[]).length===t.compile_print_axioms);
    C(t.name+"_audit_stdout",(audit.match(/^#print axioms /gm)||[]).length===t.audit_print_axioms);
    C(t.name+"_no_prohibited_proof",!(/\b(?:sorry|admit|native_decide|axiom)\b/.test(cur)));
    C(t.name+"_current_review_pending",t.current_source_review===null && t.object===null && t.native_receipt===null);
    const priorReview=J("prior_reviews/"+t.name+"/INDEPENDENT_SOURCE_REVIEW.json");
    C(t.name+"_prior_review_candidate",priorReview.candidate.commit==="d9e136349acd69b5fe62822f8d880e8873009590" && priorReview.status==="PASS_UNCOMPILED");
    C(t.name+"_prior_review_old_source",priorReview.source.sha256===I(old).sha256 && priorReview.audit.sha256===I(audit).sha256);
    C(t.name+"_prior_review_contract",priorReview.complete_source_type===t.full_public_type && priorReview.complete_literal_audit_type===t.full_literal_audit_type);
    C(t.name+"_prior_review_not_relabelled",priorReview.source.sha256!==t.source.sha256);
    for(const g of gs.filter(g=>g.kind.startsWith("preventative_"))) {
      const oldZero=F["original_failure/TwelfthZero.Source.lean.txt"];
      C(t.name+"_"+g.id+"_exact_failed_copy",decl(old,g.declaration)===decl(oldZero,g.declaration));
      C(t.name+"_"+g.id+"_fixed_copy_matches",decl(cur,g.declaration)===decl(F[targets[0].source.file],g.declaration));
    }
  }
  C("current_accepted48",inputs.accepted_records.length===48 && inputs.accepted_inputs===48);
  C("original47_rows_unchanged",same(inputs.accepted_records.slice(0,47),oldInputs.accepted_records));
  C("original_provider_maps_unchanged",same(inputs.accepted_provider_maps,oldInputs.accepted_provider_maps));
  C("accepted_module_unique",new Set(inputs.accepted_records.map(r=>r.module)).size===48);
  C("seven_genuine_prefix_status",seven.status==="GENUINE_ROOT_ORIGINAL_NATIVE_PREFIX_ADMISSION");
  C("seven_original_identity",seven.original_run.run===51995445634 && seven.original_run.job===160763127793 && seven.original_run.attempt===1);
  const sr=inputs.accepted_records[47],st=seven.targets[0];
  C("seven_exact_target_record",same(sr.original_target_record,st));
  C("seven_source_provider_unchanged",same(sr.source,st.source));
  C("seven_object_identity",sr.object.sha256===st.object.sha256 && sr.object.bytes===st.object.bytes && sr.object.git_blob_sha1===st.object.git_blob_sha1);
  C("seven_original_mode",sr.object.original_mode===st.object.original_zip_mode && st.object.original_zip_mode===420);
  C("seven_unknowns_preserved",sr.trace_sha256===null && sr.canonical_replay_key===null);
  C("seven_native_scope",seven.admitted_scope.new_modules===1 && seven.admitted_scope.new_endpoints===1 && seven.admitted_scope.native_stages===3);
  C("seven_not_current_target",!targets.some(t=>t.module===st.module));
  C("original_failed_aggregate",run.status==="failed" && run.native_processes_started===4 && run.stages.length===4);
  C("successful_prefix_three_stages",run.stages.slice(0,3).every(x=>x.module===st.module && x.returncode===0));
  C("only_zero_failed",run.stages[3].module===targets[0].module && run.stages[3].returncode===1);
  C("failed_log_bound",run.stages[3].log_sha256===I(F["original_failure/TwelfthZero.compile.log"]).sha256);
  C("original47_restore_passed",run.failure_postcheck.status==="passed" && run.failure_postcheck.accepted_import_count===47);
  C("original_modes_passed",run.failure_import_modes.status==="passed");
  C("original_runtime_passed",run.failure_runtime_postcheck.status==="passed" && run.failure_runtime_postcheck.actual_entries===5151);
  C("original_only_accepted_prefix_object",Object.keys(run.latest_postcheck.new_object_hashes).length===1 && Object.values(run.latest_postcheck.new_object_hashes)[0]===st.object.sha256);
  C("no_failed_object_or_results",binding.failed_target_object===null && binding.failed_target_replay===null && binding.failed_target_audit===null);
  C("no_child_original_requests",binding.child_requests===0);
  C("original_requests_remain_one_zero",binding.root_requests.log===1 && binding.root_requests.artifact===0);
  C("graph_unchanged",same(graph.graph,oldGraph.graph) && same(graph.edges,oldGraph.edges));
  C("graph_counts",graph.nodes===52 && graph.project_edges===88 && graph.standard_edges===5 && graph.accepted_inputs===48 && graph.selected_new_modules===4);
  const moduleSet=new Set([...inputs.accepted_records.map(r=>r.module),...targets.map(t=>t.module)]);
  C("graph_exact_module_union",same([...moduleSet].sort(),Object.keys(graph.graph).sort()));
  for(const r of inputs.accepted_records) {
    C("imports_"+r.module,same(graph.graph[r.module],r.imports));
    const b=graph.accepted_source_bindings[r.module],row=b?R.get(b.file):null;
    C("source_copy_"+r.module,!!row && row.sha256===r.source.sha256 && row.sha256===b.sha256 && row.bytes===b.bytes && row.git_blob_sha1===b.git_blob_sha1);
  }
  for(const t of targets)C("current_import_"+t.name,same(graph.graph[t.module],F[t.source.file].split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/))));
  const edges=Object.entries(graph.graph).flatMap(([from,is])=>is.map(to=>({from,to,kind:moduleSet.has(to)?"project":"standard"})));
  C("all_edges_exact",same(edges.map(e=>JSON.stringify(e)).sort(),graph.edges.map(e=>JSON.stringify(e)).sort()));
  const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const q of graph.graph[n]||[])if(moduleSet.has(q))visit(q);}
  for(const t of targets)visit(t.module);
  C("closure_reaches52",seen.size===52);
  const inherited=J("INHERITED_BODY_BINDINGS.json");
  C("all121_original_bodies_retained",inherited.rows.length===121);
  for(const r of inherited.rows){const x=R.get(r.path);C("retained_"+r.path,!!x&&x.sha256===r.sha256&&x.bytes===r.bytes&&x.git_blob_sha1===r.git_blob_sha1&&x.mode===r.mode);}
  for(const s of copy.later_exact_named_helper_scan) {
    const body=F[s.local_copy.file];C("later_copy_"+s.target,I(body).sha256===s.source.sha256 && s.source_edit===0);
    for(const c of s.copies) {
      const d=decl(body,c.name),old=decl(F["original_failure/TwelfthZero.Source.lean.txt"],c.name);
      C("later_"+s.target+"_"+c.name+"_record",same(I(d),c.identity));
      C("later_"+s.target+"_"+c.name+"_already_fixed",c.only_prior_label_correction===true && d===old.replace("(hLW :","(_hLW :").replace("(hU :","(_hU :"));
    }
  }
  C("all_later_current_sources_unedited",copy.later_exact_named_helper_scan.every(s=>s.source_edit===0));
  for(const a of J("API_BINDINGS.json").private_apis)C("unchanged_API_"+a.name,decl(F[a.original_file],a.name)===decl(F[a.current_file],a.name) && same(I(decl(F[a.current_file],a.name)),a.whole_declaration));
  const scope=J("ROOT_SCOPE.json");
  C("scope_uncompiled",scope.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_REPAIR_PACKET" && scope.independent_source_review===null);
  C("scope48_4_4_12",scope.accepted_inputs===48 && scope.new_modules===4 && scope.endpoints===4 && scope.prospective_native_stages===12);
  C("zero_execution",scope.native_processes_started===0 && scope.models_executed===0 && scope.ref_changes===0);
  for(const [p,b]of Object.entries(F)) {
    const r=R.get(p);C("complete_current_body_"+p,!!r && same(I(b),(({path,origin,coverage,...q})=>q)(r)));
  }
  return {schema:1,status:checks.every(c=>c.passed)?"PASS_DATA_ONLY_NOT_NATIVE":"FAIL_DATA",check_count:checks.length,checks,failed:checks.filter(c=>!c.passed),execution:{lean:0,models:0,project_helpers:0,providers:0,refs:0}};
}
return {check};
})()
