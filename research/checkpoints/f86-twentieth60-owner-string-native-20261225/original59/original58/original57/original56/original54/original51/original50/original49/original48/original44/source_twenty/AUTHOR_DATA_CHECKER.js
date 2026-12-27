
function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}


function canonical(x) {
  if (x === null || typeof x !== "object") return JSON.stringify(x);
  if (Array.isArray(x)) return "[" + x.map(canonical).join(",") + "]";
  return "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + canonical(x[k])).join(",") + "}";
}
function verifySourcePacket(files) {
  const checks = [];
  function need(name, ok, detail) {
    checks.push({name, passed: !!ok, ...(detail === undefined ? {} : {detail})});
  }
  const parse = path => JSON.parse(files[path]);
  const source = files["draft/OuterElevenTenEightSeventeenTwentySupport.lean.txt"];
  const audit = files["draft/FullTypeAudit.lean.txt"];
  const oldSource = files["reference/accepted/Eleventh33.lean.txt"];
  const types = parse("PUBLIC_TYPES.json"), binding = parse("INPUT_BINDINGS.json");
  const closure = parse("EXACT_SOURCE_CLOSURE.json");
  const oldInputs = parse("authority/ACCEPTED_INPUTS43.json");
  const oldClosure = parse("authority/PRIOR_EXACT_SOURCE_CLOSURE.json");
  const admission = parse("authority/ELEVENTH33_NATIVE_ACCEPTANCE.json");
  const run = parse("authority/ELEVENTH33_ORIGINAL_RUN.json");
  const status = parse("FINAL_STATUS.json"), reuse = parse("SOURCE_REUSE.json");
  const selected = parse("authority/ORIGINAL_SELECTED_IDENTITIES.json");
  const api = parse("API_BINDINGS.json"), reads = parse("READ_PROVENANCE.json");
  const eq = (a,b) => canonical(a) === canonical(b);
  need("SHA256 empty known vector", pins("").sha256 === "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  need("Git empty known vector", pins("").git_blob_sha1 === "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","DATA hash implementation only");
  need("source exact early body", pins(source).sha256 === "9c2e71f184dfebad40e1b42051474efe2518bbd9bd2395825edae98742ce6a7c" && pins(source).bytes === 33079);
  need("literal audit exact early body", pins(audit).sha256 === "b0a4d8e444e311fec0bb1d65af7772c782976233f4506a5cc83605990274bd5c" && pins(audit).bytes === 3010);
  need("one direct accepted import", eq(source.split("\n").filter(x=>x.startsWith("import ")), ["import "+admission.accepted_modules[0]]));
  need("one public theorem", (source.match(/^theorem /gm)||[]).length === 1);
  need("twenty endpoint exact", source.includes("theorem "+status.endpoint.split(".").at(-1)+types.full_type+" := by\n"));
  need("current endpoint exact", types.endpoint === status.endpoint && binding.current_target.endpoint === status.endpoint);
  need("full audit expansion present", audit.includes("example"+types.full_literal_type+" :=\n"));
  need("audit uses exact endpoint", audit.includes("\n  "+types.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  const oldStart = oldSource.indexOf("theorem actual196_0001000_ten_eight_seventeen_eleventh_support");
  const oldEnd = oldSource.indexOf("    (hUthree : columnSum d L 3 = 10) :",oldStart) + "    (hUthree : columnSum d L 3 = 10) :".length;
  const oldTel = oldSource.slice(oldSource.indexOf("\n",oldStart),oldEnd);
  need("original telescope byte exact", oldTel === types.public_telescope);
  need("source and literal type share telescope", types.full_type.startsWith(oldTel) && types.full_literal_type.startsWith(oldTel));
  let depth=0, begin=-1, binders=[];
  for(let i=0;i<oldTel.length;i++){if(oldTel[i]==="("){if(depth===0)begin=i;depth++;}else if(oldTel[i]===")"){depth--;if(depth===0)binders.push(oldTel.slice(begin+1,i).split(":")[0].trim());}}
  need("17 original named binders", eq(binders,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  need("14 original premises", binders.filter(x=>!["t","d","L"].includes(x)).length === 14);
  const branch = "columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
  need("five conditions remain implications", types.full_type.includes(branch) && types.full_literal_type.includes(branch));
  need("no new public width or predecessor premise", oldTel === reuse.public_input_preservation.original_telescope && reuse.public_input_preservation.added_premises === 0);
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])need("option:"+option,source.includes(option));
  need("no other source option", source.split("\n").filter(x=>x.startsWith("set_option ")).length===4);
  for(const forbidden of ["sorry","admit","axiom","native_decide","run_tac","run_cmd"])need("forbidden token absent:"+forbidden,!new RegExp("\\b"+forbidden+"\\b").test(source));
  need("no eval command",!/^\s*#eval\b/m.test(source));
  function listRows(body,start,end){
    const v=body.slice(body.indexOf(start),body.indexOf(end,body.indexOf(start)));
    return [...v.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));
  }
  const oldRows=listRows(oldSource,"def eleventhRows","def SeventeenEleventhSupport");
  const rows=listRows(source,"def twentyRows","def TwentySupport");
  need("accepted list exactly33", oldRows.length===33 && eq(oldRows,admission.literal_support));
  need("new list exactly20", rows.length===20 && eq(rows,types.retained_quadruples));
  need("twenty distinct rows", new Set(rows.map(canonical)).size===20);
  const kept=new Set(rows.map(canonical)), oldSet=new Set(oldRows.map(canonical));
  need("new rows are subset of accepted literal list", rows.every(r=>oldSet.has(canonical(r))));
  need("exact13 deletions",eq(oldRows.filter(r=>!kept.has(canonical(r))),types.removed_quadruples) && types.removed_quadruples.length===13);
  need("seventeen non4 rows unchanged",eq(oldRows.filter(r=>r[1]!==4),rows.filter(r=>r[1]!==4)) && rows.filter(r=>r[1]!==4).length===17);
  need("three Q9=4 rows exact",eq(rows.filter(r=>r[1]===4),[[17,4,5,0],[17,4,9,1],[18,4,14,1]]));
  need("closed old-list filter proof present",source.includes("twentyRows := by\n  rfl"));
  need("closed old-list bound proof present",source.includes("(fun p => decide (p.2.2.1 % 10 + p.2.1 + p.2.2.2 ≤ 14)) = true := by\n  rfl"));
  need("new symbolic scalar proof names", ["four_small_forces","two_high_cuts_force","same_zero_four_plateau","physical_grown_forms","actual_growing_data"].every(n=>source.includes("private theorem "+n)));
  need("canonical small-row use present",source.includes("have hsmall := canonical_three_nongrowth_small"));
  need("width derived through actual symmetry",source.includes("have hLeleven : 11 ≤ L := by") && source.includes("rw [hIndex, hUzero, hUnine] at hs"));
  need("plateau is actual B C D", source.includes("NinePlateau (nextColumns (Q (columnSum d L) L) L) (L + 1)"));
  need("four SAME cuts retained", [10,11].every(i=>source.includes("carry B (W - "+i+") = 1") && source.includes("carry (nextColumns B W) (W - "+i+") = 1")));
  need("literal audit has no opaque support predicate", !audit.includes("TwentySupport (") && !audit.includes("NinePlateau ("));
  const blockStart=oldSource.indexOf("private structure Ten where"),blockEnd=oldSource.indexOf("/-- A physical two-column bridge;",blockStart),block=oldSource.slice(blockStart,blockEnd);
  need("entire copied prefix block exact",source.includes(block) && pins(block).bytes===reuse.exact_prefix_block.bytes && pins(block).sha256===reuse.exact_prefix_block.sha256);
  need("copied block origin offset",pins(oldSource.slice(0,blockStart)).bytes===reuse.exact_prefix_block.start_utf8);
  need("copied block new offset",pins(source.slice(0,source.indexOf(block))).bytes===reuse.exact_prefix_block.new_utf8_offset);
  need("complete accepted44 count",binding.inputs.length===44 && binding.accepted_input_count===44 && binding.pending_input_count===0);
  need("all43 old input records exact",eq(binding.inputs.slice(0,43),oldInputs.imports));
  need("all old providers exact",eq(binding.providers,oldInputs.providers));
  need("all old authority fields exact",eq(binding.original43_authority,oldInputs.authority));
  for(let i=0;i<43;i++){
    need("old record exact:"+i,eq(binding.inputs[i],oldInputs.imports[i]));
    need("old source exact:"+i,eq(binding.inputs[i].source,oldInputs.imports[i].source));
    need("old object exact:"+i,eq(binding.inputs[i].object,oldInputs.imports[i].object));
  }
  const extra=binding.inputs[43],target=run.targets[0];
  need("one added accepted module",extra.module===admission.accepted_modules[0] && extra.module===target.module);
  need("new direct input genuinely accepted",admission.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
  need("genuine input source exact",extra.source.sha256===admission.source.sha256 && extra.source.bytes===admission.source.bytes && extra.source.sha256===pins(oldSource).sha256);
  need("genuine input object exact",extra.object.sha256===admission.object.sha256 && extra.object.bytes===admission.object.bytes && extra.object.git_blob===admission.object.git_blob_sha1);
  need("original null trace preserved",extra.original_acceptance.original_trace_sha256===target.trace_sha256 && target.trace_sha256===null);
  need("original null replay key preserved",extra.original_acceptance.original_canonical_replay_key===target.canonical_replay_key && target.canonical_replay_key===null);
  need("original native stages preserved",eq(extra.original_acceptance.original_native_stages,run.stages) && run.stages.length===3);
  for(const st of run.stages)need("original successful stage:"+st.stage,st.status==="passed"&&st.returncode===0&&st.postcheck.status==="passed");
  need("original object mode preserved",extra.object.original_mode===420 && extra.object.original_mode===admission.object.original_zip_mode);
  for(const [field,archivePath]of [["source",admission.source.archive_path],["object",admission.object.archive_path]]){
    const r=selected.rows.find(x=>x.path===archivePath);
    need("archive identity:"+field,!!r&&r.bytes===extra[field].bytes&&r.sha256===extra[field].sha256&&r.git_blob_sha1===extra[field].git_blob&&r.zip_unix_mode===extra[field].original_mode);
  }
  need("no new object or acceptance",closure.new_object===null&&closure.new_acceptance===null&&binding.current_target.native_acceptance===null);
  need("source-only union disabled",binding.enabled===false);
  need("old graph preserved as accepted",eq(closure.accepted_graph,oldClosure.graph));
  need("only new target edge",eq(closure.target_graph,{[status.module]:[extra.module]}));
  need("45 total nodes",Object.keys(closure.graph).length===45&&closure.total_nodes===45);
  const edges=Object.values(closure.graph).flat();
  need("81 project edges",edges.filter(x=>Object.hasOwn(closure.graph,x)).length===81&&closure.project_edges===81);
  need("five Std edges",edges.filter(x=>x==="Std").length===5&&closure.standard_edges===5);
  need("no undeclared imports",edges.every(x=>x==="Std"||Object.hasOwn(closure.graph,x)));
  const visited=new Set(),active=new Set();let cyclic=false;
  function walk(n){if(active.has(n)){cyclic=true;return;}if(visited.has(n)||n==="Std")return;active.add(n);for(const dep of closure.graph[n]||[])walk(dep);active.delete(n);visited.add(n);}
  walk(status.module);
  need("whole graph reachable and acyclic",!cyclic&&visited.size===45);
  const order=closure.topological_order;
  need("topological order complete",order.length===45&&new Set(order).size===45);
  for(const [n,deps]of Object.entries(closure.graph))need("topological:"+n,deps.every(d=>d==="Std"||order.indexOf(d)<order.indexOf(n)));
  for(const row of api.rows){
    const body=files[row.provider_file],pos=body.indexOf(row.header);
    need("API header exact:"+row.name,pos>=0&&pins(body.slice(0,pos)).bytes===row.utf8_offset&&pins(row.header).sha256===row.sha256&&pins(row.header).bytes===row.bytes);
    need("API provider exact:"+row.name,eq(pins(body),row.provider_identity));
  }
  for(const row of reads.files){
    const body=files[row.file],pin=pins(body);
    need("fresh authority identity:"+row.file,pin.bytes===row.bytes&&pin.sha256===row.sha256&&pin.git_blob_sha1===row.git_blob_sha1);
  }
  need("current full status exact",status.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_INPUT_AUTHORITY"&&status.accepted_inputs===44&&status.pending_inputs===0);
  need("source review genuinely pending",status.genuine_new_source_review===null&&status.new_native_acceptance===null);
  need("zero delegated native/model/provider/ref actions",Object.values(status.actions).every(x=>x===0));
  return {schema:1,kind:"Author DATA-only source/type/authority checks; not Lean verification or independent approval",checks:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),all_pass:checks.every(x=>x.passed),details:checks,source:pins(source),audit:pins(audit),scope:{accepted_inputs:44,new_modules:1,endpoints:1,total_nodes:45,project_edges:81,standard_edges:5},new_model_executions:0,Lean_executions:0,old_native_repeats:0};
}
