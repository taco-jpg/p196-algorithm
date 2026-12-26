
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

function verifyZeroTailSource(input, fingerprint, treeIdentity) {
  const files=input.files, rows=input.rows, checks=[];
  const ok=(name,passed,detail)=>checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const parse=p=>{if(typeof files[p]!=="string")throw new Error("Missing text: "+p);return JSON.parse(files[p]);};
  const sourcePath="draft/OuterElevenTenEightEighteenQFiveNineZeroTail.lean.txt";
  const source=files[sourcePath],audit=files["draft/FullTypeAudit.lean.txt"];
  const pub=parse("PUBLIC_TYPES.json"),oldpub=parse("reference/pending_qfive/PUBLIC_TYPES.json");
  const spec=parse("reference/pending_qfive/INPUT_SPEC45.json"),inputBindings=parse("INPUT_BINDINGS.json");
  const graph=parse("EXACT_SOURCE_CLOSURE.json"),oldGraph=parse("reference/pending_qfive/EXACT_SOURCE_CLOSURE.json");
  const sourceReview=parse("reference/pending_qfive/INDEPENDENT_SOURCE_REVIEW.json");
  const sourceReviewBindings=parse("reference/pending_qfive/INDEPENDENT_BINDINGS.json");
  const reuse=parse("REUSE_BINDINGS.json"),composition=parse("SOURCE_COMPOSITION.json");
  const readiness=parse("READINESS.json"),status=parse("FINAL_STATUS.json");
  const rowMap=new Map(rows.map(x=>[x.path,x]));
  ok("unique_paths",rowMap.size===rows.length);
  ok("mode_census",rows.every(x=>x.mode==="100644"));
  ok("no_active_workflow_or_object_path",rows.every(x=>!x.path.startsWith(".github/")&&!/\.(olean|zip|trace)$/.test(x.path)));
  for(const [path,text] of Object.entries(files).sort((a,b)=>a[0].localeCompare(b[0]))){
    const row=rowMap.get(path),fp=fingerprint(text);
    ok("complete_body_row:"+path,!!row);
    ok("complete_body_bytes:"+path,!!row&&row.bytes===fp.bytes);
    ok("complete_body_sha256:"+path,!!row&&row.sha256===fp.sha256);
    ok("complete_body_git:"+path,!!row&&row.git_blob_sha1===fp.git_blob_sha1);
  }
  ok("source_frozen_hash",fingerprint(source).sha256==="737d4d7d2aab71ea9e0cad1468701890b79b52dbc4a7ed1fd521cda05bddbd8d");
  ok("source_frozen_bytes",fingerprint(source).bytes===28012);
  ok("audit_frozen_hash",fingerprint(audit).sha256==="874eabf232df94b8b80704ac1244f3b104c4f4dd0bae2f4001a3ecd2c7301611");
  ok("audit_frozen_bytes",fingerprint(audit).bytes===3769);
  ok("source_exact_public_type",source.includes("theorem "+pub.endpoint.split(".").pop()+pub.complete_source_type+" := by"));
  ok("literal_audit_type",audit.includes("example"+pub.complete_literal_audit_type+" := by"));
  ok("literal_audit_calls_current_endpoint",audit.includes("exact "+pub.endpoint+"\n"));
  ok("original_telescope",pub.public_telescope===oldpub.public_telescope);
  const binderNames=[...pub.public_telescope.matchAll(/\(([A-Za-z_][A-Za-z0-9_]*)\s*:/g)].map(x=>x[1]);
  ok("original17_names",eq(binderNames,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  ok("original14_premises",binderNames.filter(x=>!["t","d","L"].includes(x)).length===14);
  ok("original_five_main_implications",pub.conclusion_implications===5&&source.includes("columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"));
  ok("no_new_premise",pub.new_premises===0);
  ok("full_old_conclusion_retained",source.includes("    (\n"+pub.retained_prior_conclusion+"\n    ) ∧"));
  ok("full_old_literal_retained",audit.includes("    (\n"+pub.retained_literal_prior_conclusion+"\n    ) ∧"));
  const split=" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →\n";
  ok("old_source_tail_exact",oldpub.complete_source_type===pub.public_telescope+split+pub.retained_prior_conclusion);
  ok("old_literal_tail_exact",oldpub.complete_literal_audit_type===pub.public_telescope+split+pub.retained_literal_prior_conclusion);
  ok("conditional_trigger_exact",eq(pub.conditional_tail.trigger,[9,5,9,0]));
  ok("six_new_conditional_conclusions",pub.conditional_tail.conclusions.length===6&&source.includes(pub.new_conditional)&&audit.includes(pub.new_conditional));
  ok("no_tuple_exclusion",pub.tuple_exclusions.length===0&&parse("NOVELTY_AND_SCOPE.json").new_tuple_exclusions.length===0);
  ok("retained33_and31",pub.retained_accepted_rows===33&&pub.retained_pending_rows===31);
  const code=source.replace(/\/-[\s\S]*?-\//g,"");
  ok("no_forbidden_proof_escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(code));
  ok("one_public_theorem",(code.match(/^theorem /gm)||[]).length===1);
  ok("thirty_private_theorems",(code.match(/^private theorem /gm)||[]).length===30);
  ok("no_new_definition_or_table",!/^def |^private def |^instance /m.test(code));
  ok("no_new_Fin_model",!/\bFin\b|List\.range/.test(code));
  for(const setting of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ok("option:"+setting,source.includes(setting));
  ok("only_pending_qfive_import",eq([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport"]));
  ok("prior_source_review_PASS",sourceReview.schema===1&&sourceReview.status==="PASS_UNCOMPILED");
  ok("prior_source_review_candidate",sourceReview.candidate.commit==="dd42853afb65d9a117fe4703cc37cbabe97d3c5f");
  ok("prior_source_review_source",sourceReview.source.sha256===fingerprint(files["reference/pending_qfive/Source.lean.txt"]).sha256);
  ok("prior_source_review_audit",sourceReview.audit.sha256===fingerprint(files["reference/pending_qfive/FullTypeAudit.lean.txt"]).sha256);
  ok("prior_source_review_type",sourceReview.complete_source_type===oldpub.complete_source_type);
  ok("prior_source_review_literal",sourceReview.complete_literal_audit_type===oldpub.complete_literal_audit_type);
  ok("prior_review_not_current_approval",readiness.independent_source_review===null&&status.independent_source_review===null);
  ok("exact_original45_records",eq(inputBindings.accepted_records,spec.imports)&&spec.imports.length===45);
  ok("exact_original_provider_maps",eq(inputBindings.accepted_provider_maps,spec.providers));
  ok("exact_original_authority",eq(inputBindings.original_authority,spec.original_authority));
  ok("current45_plus_pending1",inputBindings.accepted_inputs===45&&inputBindings.pending_inputs===1&&inputBindings.new_modules===1);
  ok("accepted_modules_unique",new Set(spec.imports.map(x=>x.module)).size===45);
  ok("pending_not_accepted",!spec.imports.some(x=>x.module===sourceReview.module));
  ok("target_not_accepted",!spec.imports.some(x=>x.module===pub.module));
  const pending=parse("PENDING_DEPENDENCY.json");
  ok("pending_null_original_object",pending.original_object===null&&pending.original_native_receipt===null&&pending.admission===null);
  ok("pending_source_binding",pending.source.sha256===sourceReview.source.sha256&&pending.audit.sha256===sourceReview.audit.sha256);
  ok("pending_review_binding",pending.independent_source_review.sha256===fingerprint(files["reference/pending_qfive/INDEPENDENT_SOURCE_REVIEW.json"]).sha256);
  ok("pending_exact_old_gate",pending.control_candidate_only==="896cec1541721adbfa6d7b9b96d9571581537588"&&pending.control_candidate_unchanged===true);
  ok("accepted_source_bindings_unchanged",eq(graph.accepted_source_bindings,oldGraph.source_bindings));
  const allReuse=[...reuse.rows,...reuse.authority_rows];
  for(const r of allReuse){
    const current=rowMap.get(r.path),old=sourceReviewBindings.all_current_files.find(x=>x.path===r.path);
    ok("reuse_present:"+r.path,!!current&&!!old);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])ok("reuse_exact_"+k+":"+r.path,!!current&&!!old&&current[k]===r[k]&&old[k]===r[k]);
    ok("prior_whole_body_coverage:"+r.path,!!old&&old.whole_body_coverage.git_blob_sha1===r.git_blob_sha1&&old.whole_body_coverage.sha256===r.sha256);
    ok("prior_actual_mode:"+r.path,!!old&&old.actual_git_mode===r.mode&&old.actual_git_blob===r.git_blob_sha1);
    ok("current_text_coverage_honest:"+r.path,r.current_whole_text_recovered===(typeof files[r.path]==="string"));
  }
  ok("accepted_source_census",reuse.rows.length===45);
  ok("authority_census",reuse.authority_rows.length===7);
  for(const r of spec.imports){
    const binding=graph.accepted_source_bindings[r.module];
    ok("accepted_graph_imports:"+r.module,eq(graph.graph[r.module],r.imports));
    ok("accepted_source_record:"+r.module,!!binding&&binding.bytes===r.source.bytes&&binding.sha256===r.source.sha256);
    ok("accepted_object_record_preserved:"+r.module,eq(inputBindings.accepted_records.find(x=>x.module===r.module).object,r.object));
    ok("accepted_mode_nulls_preserved:"+r.module,eq(inputBindings.accepted_records.find(x=>x.module===r.module),r));
  }
  const observed=new Set(),visit=n=>{if(n==="Std"||observed.has(n))return;observed.add(n);if(!graph.graph[n])throw new Error("Missing graph node:"+n);for(const d of graph.graph[n])visit(d);};visit(pub.module);
  ok("47_actual_graph_nodes",Object.keys(graph.graph).length===47&&observed.size===47&&graph.nodes===47);
  const edges=Object.entries(graph.graph).flatMap(([from,imports])=>imports.map(to=>({from,to,kind:to==="Std"?"standard":"project"})));
  ok("exact_graph_edges",eq(edges,graph.edges));
  ok("83_project_edges",edges.filter(x=>x.kind==="project").length===83&&graph.project_edges===83);
  ok("5_Std_edges",edges.filter(x=>x.kind==="standard").length===5&&graph.standard_edges===5);
  ok("reachable_nodes_exact",eq([...observed].sort(),graph.reachable_nodes));
  for(const e of edges)ok("closed_edge:"+e.from+"->"+e.to,e.to==="Std"||observed.has(e.to));
  for(const [module,binding] of Object.entries(graph.accepted_source_bindings)){
    if(typeof files[binding.file]==="string"){
      const actual=[...files[binding.file].matchAll(/^import ([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
      ok("fresh_source_imports:"+module,eq(actual,graph.graph[module]));
    }
  }
  ok("pending_import_edge",eq(graph.graph[sourceReview.module],["P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport"]));
  ok("target_import_edge",eq(graph.graph[pub.module],[sourceReview.module]));
  ok("exact_private_copy_count",composition.copies.length===19);
  for(const c of composition.copies){
    const provider=files[c.provider],fp=fingerprint(c.exact_declaration);
    ok("copy_exact_provider:"+c.name,provider.slice(c.provider_start_utf16,c.provider_start_utf16+c.exact_declaration.length)===c.exact_declaration);
    ok("copy_exact_current:"+c.name,source.slice(c.current_start_utf16,c.current_start_utf16+c.exact_declaration.length)===c.exact_declaration);
    ok("copy_bytes:"+c.name,fp.bytes===c.bytes);
    ok("copy_hash:"+c.name,fp.sha256===c.sha256&&fp.git_blob_sha1===c.git_blob_sha1);
    ok("copy_provider_source:"+c.name,fingerprint(provider).sha256===c.provider_source.sha256);
  }
  const a=composition.adapted_tail;
  let fw=a.original_declaration;for(const span of a.spans){ok("tail_unique_forward:"+span.label,fw.split(span.before).length===2);fw=fw.replace(span.before,span.after);}
  let bw=a.current_declaration;for(const span of a.spans.slice().reverse()){ok("tail_unique_inverse:"+span.label,bw.split(span.after).length===2);bw=bw.replace(span.after,span.before);}
  ok("tail_forward_exact",fw===a.current_declaration);
  ok("tail_inverse_exact",bw===a.original_declaration);
  ok("tail_current_in_source",source.includes(a.current_declaration));
  ok("tail_original_in_accepted",files[a.provider].includes(a.original_declaration));
  ok("only_four_tail_spans",a.spans.length===4);
  const api=parse("API_BINDINGS.json");
  ok("nineteen_project_API_headers",api.apis.length===19);
  for(const a of api.apis){const s=files[a.provider_source.file];ok("API_header_exact:"+a.declaration_name,typeof s==="string"&&s.slice(a.start_utf16,a.start_utf16+a.header.length)===a.header);ok("API_header_hash:"+a.declaration_name,fingerprint(a.header).sha256===a.header_sha256);ok("API_source_hash:"+a.declaration_name,fingerprint(s).sha256===a.provider_source.sha256);}
  ok("Compatible_decidable_full_body",api.compatible_definitions.complete_text.includes("instance (x y : Nat) : Decidable (Compatible x y)")&&files[api.compatible_definitions.file].includes(api.compatible_definitions.complete_text));
  for(const a of api.standard_constant_use_evidence)ok("accepted_standard_use:"+a.name,a.accepted_source_occurrences.length>0&&a.accepted_source_occurrences.every(r=>files[r.file].includes(a.name)&&fingerprint(files[r.file]).sha256===r.sha256));
  const decl=parse("DECLARATION_BINDINGS.json");ok("all31_headers",decl.declarations.length===31&&decl.public_declarations===1&&decl.private_declarations===30);
  for(const d of decl.declarations){ok("current_header:"+d.name,source.slice(d.start_utf16,d.start_utf16+d.header.length)===d.header);ok("current_header_hash:"+d.name,fingerprint(d.header).sha256===d.header_sha256);}
  ok("same_public_argument_calls",(source.match(/t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree/g)||[]).length===3);
  ok("derived_width_only",source.includes("obtain ⟨hLseventeen, _hQsix, _hQseven, hQeight, _hPaired, _history⟩ := hEarlier"));
  ok("actual_adjacent10",source.includes("have hAdjacent10 := hFuture.1 10")&&source.includes("hUten hQnine hQten hk hAdjacent10"));
  ok("actual_global_rows_no_local_model_alias",!/\blet (?:U|T|R|Q|B)\s*[:=]/.test(source));
  ok("small_Compatible_decide_only",source.includes("private theorem not_compatible_fourteen_seventeen : ¬ Compatible 14 17 := by\n  decide"));
  ok("no_source_execution_claim",readiness.source_compilation===false&&readiness.native_execution===false&&readiness.object===null);
  ok("no_model_run",readiness.model_runs===0&&parse("NOVELTY_AND_SCOPE.json").new_model_evaluations===0);
  ok("no_new_gate",readiness.gate_changes===false);
  const claim=parse("ACTUAL_TASK_CLAIM.json");
  ok("exact_root_claim",claim.taskId==="p196-r64-eight18-qfive-nine-zero-tail-symbolic"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.updatedAt===1798290896187&&claim.expiresAt===1798291796187&&claim.resultEventId===null);
  const early=parse("history/EARLY_SOURCE_READBACK.json");
  ok("exact_early_commit",early.candidate==="6abaadf216885ef159dada25a413dd572c77cc09"&&early.sole_parent==="e6a9f33056a42e7f078ab87d2756d18a5822a787");
  ok("early_outside_unchanged",Object.values(early.outside_packet_unchanged).every(x=>x===true));
  for(const r of early.complete_bodies){const current=rowMap.get(r.path);ok("early_body_unchanged:"+r.path,!!current&&current.git_blob_sha1===r.git_blob_sha1&&current.bytes===r.bytes&&current.sha256===r.sha256);}
  ok("early_packet_reconstructed",treeIdentity(early.complete_bodies)===early.packet_tree);
  ok("source_claim_not_activation",status.native_acceptance===false&&pending.not_accepted_input===true);
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_DATA_ONLY":"FAIL_AUTHOR_DATA_ONLY",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,execution_scope:"Pure source/string/JSON/hash/graph verification only; no Lean, helper, controller, model, provider, or ref action."};
}

