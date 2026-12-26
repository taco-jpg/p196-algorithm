
function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}


function verifyNineteenSourcePacket(files, priorFiles, earlyRows) {
  const checks = [];
  const check = (name, ok, details) => checks.push({name, pass:!!ok, ...(details===undefined?{}:{details})});
  const eq = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const J = path => JSON.parse(files[path]);
  const compact = s => s.replace(/\s+/g,"");
  const source = files["draft/OuterElevenTenEightSeventeenNineteenSupport.lean.txt"];
  const audit = files["draft/FullTypeAudit.lean.txt"];
  const types = J("PUBLIC_TYPES.json"), inputs=J("INPUT_BINDINGS.json"), closure=J("EXACT_SOURCE_CLOSURE.json");
  const oldInputs=J("authority/ACCEPTED_INPUT_BINDINGS44.json"), oldClosure=J("authority/PRIOR_SOURCE_CLOSURE.json");
  const review=J("authority/TWENTY_INDEPENDENT_SOURCE_REVIEW.json"), reuse=J("SOURCE_REUSE.json"), api=J("API_BINDINGS.json");
  const oldTypes=JSON.parse(priorFiles["PUBLIC_TYPES.json"]);
  const oldSource=files["reference/TWENTY_SOURCE.lean.txt"];
  const module=types.module, short=types.endpoint.slice(module.length+1);
  const bad=[17,4,9,1];
  const identity=(s,p)=>{const h=pins(s);return ["bytes","sha256","git_blob_sha1"].every(k=>h[k]===p[k]);};
  check("hash empty SHA256",pins("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  check("hash abc SHA256",pins("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  check("Git empty blob",pins("").git_blob_sha1==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  check("exact source",identity(source,{bytes:11105,sha256:"0b6943af7d6aad3b8133a9443adad35d8677ef0dfc79910cc594e3b25c41d7ff",git_blob_sha1:"5750b2ae9d3e2281339db8332c33d3a665598043"}));
  check("exact literal audit",identity(audit,{bytes:2999,sha256:"d352c44b71d5231c8b2ea2de7d2df8e9dfcd492c3a9fb04e5c24c89efa0865a0",git_blob_sha1:"847505109e93671ec5c7bf1330314337ff0f9092"}));
  for(const row of earlyRows) check("early frozen body preserved:"+row.path,typeof files[row.path]==="string"&&identity(files[row.path],row));
  const declarationStart=source.indexOf("theorem "+short);
  const typeStart=declarationStart+("theorem "+short).length;
  const sourceType=source.slice(typeStart,source.indexOf(" := by",typeStart));
  check("literal source full type",sourceType===types.full_type);
  check("original exact telescope",types.public_telescope===oldTypes.public_telescope);
  check("source telescope prefix",sourceType.startsWith(types.public_telescope));
  check("17 original binders",types.original_binders===17&&(types.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17);
  check("14 original premise names",(types.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14&&types.original_premises===14);
  const implications="columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
  check("five unchanged branch implications",sourceType.includes(implications)&&types.branch_implications===5);
  const literalStart=audit.indexOf("example")+7,literalEnd=audit.indexOf(" :=\n",literalStart);
  check("full expanded literal audit",audit.slice(literalStart,literalEnd)===types.full_literal_type);
  check("literal audit original telescope",types.full_literal_type.startsWith(types.public_telescope));
  check("literal audit direct exact application",audit.includes(types.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("source and audit axiom-print names",source.includes("#print axioms "+short)&&audit.includes("#print axioms "+types.endpoint));
  const rowParse=(s,name)=>{const at=s.indexOf("def "+name+" :");const m=s.slice(at).match(/:=\s*\[([\s\S]*?)\]/);if(!m)throw Error("row declaration missing");return [...m[1].matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)].map(x=>x.slice(1).map(Number));};
  const newRows=rowParse(source,"nineteenRows"),oldRows=rowParse(oldSource,"twentyRows"),filtered=oldRows.filter(x=>!eq(x,bad));
  check("20 predecessor rows",oldRows.length===20);
  check("19 current rows",newRows.length===19);
  check("exact one-tuple deletion",eq(newRows,filtered)&&oldRows.filter(x=>eq(x,bad)).length===1);
  check("all remaining literal rows",eq(newRows,types.retained_quadruples));
  check("no duplicate row",new Set(newRows.map(JSON.stringify)).size===19);
  check("two remaining Q9-four rows",eq(newRows.filter(x=>x[1]===4),[[17,4,5,0],[18,4,14,1]]));
  check("all other17 rows unchanged",eq(newRows.filter(x=>x[1]!==4),oldRows.filter(x=>x[1]!==4))&&newRows.filter(x=>x[1]!==4).length===17);
  const oldLit=oldTypes.full_literal_type.replace(/\s*\(17,\s*4,\s*9,\s*1\),/,"");
  check("literal conclusion changes only one tuple",compact(oldLit)===compact(types.full_literal_type));
  check("retained u-not-fifteen",source.includes("(u, q9, q10, k) ∈ nineteenRows ∧ u ≠ 15 ∧"));
  check("retained implication",source.includes("(u = 17 → q9 = 4 → q10 = 9 → k = 1)"));
  check("retained SAME plateau",sourceType.includes("OuterElevenTenEightSeventeenTwentySupport.NinePlateau")&&source.includes("hTwenty.2 hq9")&&source.includes("hTwenty.1 hne, hTwenty.2"));
  check("single pending import",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),inputs.direct_imports)&&inputs.direct_imports.length===1);
  for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])check("unchanged source option:"+line,source.includes(line));
  check("no proof bypass token",!/\b(?:sorry|admit|axiom|native_decide|run_tac|run_cmd|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
  check("no context-wide simplifier",!/\bsimp_all\b/.test(source));
  check("no recursive simp pair",!source.includes("[Nat.add_succ, Nat.succ_eq_add_one]"));
  for(const fragment of [
    "q i = 9 ∧ carry q i = 0 ∧\n  carry q (L - i) = 1 ∧ carry B (L - i) = 1",
    "private theorem nine_state_step",
    "(hB : Admissible (L + 1) (nextColumns q L))",
    "(hstate : NineState q (nextColumns q L) L i)",
    "folded_carry_transition q L i hi0 hq.2.2.2.1",
    "folded_delay_update q L i hi0 hq.2.2.2.1",
    "folded_emission_overflow q L (i + 1) hi hg",
    "folded_carry_transition B (L + 1) (i + 1)",
    "residue_nine_cut (q (i + 1)) (carry B (L - (i + 1)))",
    "exact ⟨hqnine, hlownext, hqnext, hBnextcut⟩",
    "private theorem growth_nine_impossible",
    "have hprop : ∀ n, i + n < L → NineState q (nextColumns q L) L (i + n)",
    "induction n with","have hlast : i + (L - 1 - i) = L - 1",
    "have hsym := hq.2.2.2.1 0 hq.1",
    "rw [Nat.sub_zero, hq0, hlastnine] at hsym",
    "exact (by decide : (11 : Nat) ≠ 9) hsym",
    "congrArg (fun p : Nat × Nat × Nat × Nat => p.2.1) heq",
    "congrArg (fun p : Nat × Nat × Nat × Nat => p.2.2.1) heq",
    "congrArg (fun p : Nat × Nat × Nat × Nat => p.2.2.2) heq",
    "rcases ten_width_cases L hLten with hLteneq | hLeleven",
    "have hindex : L - 1 - 0 = 9 := by rw [hLteneq]",
    "exact four_low_zero _ hbit",
    "simpa only [width_sub_eleven] using hplateau.2.2.2.1",
    "10 hi10 ⟨hq10, hlow, hcut, hBcut⟩"
  ])check("same-row proof anchor:"+fragment,source.includes(fragment));
  check("accepted count44",inputs.inputs.length===44&&inputs.accepted_input_count===44);
  check("pending count1",inputs.pending_dependencies.length===1&&inputs.pending_input_count===1);
  for(let n=0;n<44;n++){
    const a=inputs.inputs[n],b=oldInputs.inputs[n];
    check("accepted complete row:"+a.module,eq(a,b));
    for(const k of ["source","object","original_acceptance","imports"])check("accepted "+k+":"+a.module,eq(a[k],b[k]));
  }
  check("all original providers exact",eq(inputs.providers,oldInputs.providers));
  check("all original runtime fields exact",eq(inputs.runtime,oldInputs.runtime));
  check("all original accepted roots exact",eq(inputs.accepted_roots,oldInputs.accepted_roots));
  check("historical relative authority root",inputs.inherited_authority.commit==="d2945fc3545807bc9c9b9005ca53b1aa4ab66722"&&inputs.inherited_authority.root==="research/checkpoints/f86-eight17-eleventh-twenty-symbolic-support-source-20261225");
  check("pending source review actual schema",review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="d2945fc3545807bc9c9b9005ca53b1aa4ab66722");
  check("pending source review full source binding",identity(oldSource,review.source));
  check("pending source review full audit binding",identity(files["reference/TWENTY_FULL_TYPE_AUDIT.lean.txt"],review.audit));
  check("pending review body identity",identity(files["authority/TWENTY_INDEPENDENT_SOURCE_REVIEW.json"],inputs.pending_dependencies[0].genuine_source_review));
  check("pending scope1/1",review.exact_source_scope.new_modules===1&&review.exact_source_scope.endpoints===1);
  check("pending actual review count945",review.static_verification.independent_DATA_checks===945);
  check("pending actual telescope",review.public_telescope===types.public_telescope);
  check("pending remains unaccepted",inputs.pending_dependencies[0].native_acceptance===null&&inputs.pending_dependencies[0].object===null&&inputs.pending_dependencies[0].trace===null&&inputs.pending_dependencies[0].canonical_replay_key===null);
  check("new target remains unaccepted",inputs.current_target.native_acceptance===null&&closure.new_object===null&&closure.new_acceptance===null);
  check("44 accepted graph exact",eq(closure.accepted_graph,oldClosure.accepted_graph));
  check("pending graph equals prior target graph",eq(closure.pending_graph,oldClosure.target_graph));
  check("one new graph edge",eq(closure.target_graph,{[module]:inputs.direct_imports}));
  check("whole graph exact union",eq(closure.graph,{...oldClosure.graph,[module]:inputs.direct_imports}));
  const nodes=Object.keys(closure.graph),order=closure.topological_order,index=new Map(order.map((x,i)=>[x,i]));
  check("46 nodes",nodes.length===46&&closure.total_nodes===46);
  check("44 plus1 plus1",closure.accepted_inputs===44&&closure.pending_inputs===1&&closure.required_inputs===45&&closure.new_modules===1&&closure.endpoints===1);
  check("complete topological keys",order.length===46&&new Set(order).size===46&&nodes.every(n=>index.has(n)));
  check("topological exact extension",eq(order,[...oldClosure.topological_order,module]));
  let project=0,std=0;
  for(const [n,imports] of Object.entries(closure.graph))for(const d of imports){
    if(d==="Std"){std++;check("standard edge:"+n,true);}
    else{project++;check("project edge resolved and earlier:"+n+"->"+d,index.has(d)&&index.get(d)<index.get(n));}
  }
  check("82 project edges",project===82&&closure.project_edges===82);
  check("5 standard edges",std===5&&closure.standard_edges===5);
  const seen=new Set();function visit(n){if(seen.has(n)||n==="Std")return;seen.add(n);for(const d of closure.graph[n]||[])visit(d);}visit(module);
  check("all46 reachable",seen.size===46&&nodes.every(n=>seen.has(n))&&closure.all_nodes_reachable===true);
  check("target source metadata",identity(source,inputs.current_target.source)&&identity(source,closure.current_target.source));
  check("target audit metadata",identity(audit,inputs.current_target.audit)&&identity(audit,closure.current_target.audit));
  const providerText=row=>{
    if(row.provider_file&&files[row.provider_file]!==undefined)return files[row.provider_file];
    const root="research/checkpoints/f86-eight17-eleventh-twenty-symbolic-support-source-20261225/";
    if(row.provider_origin.path.startsWith(root))return priorFiles[row.provider_origin.path.slice(root.length)];
    throw Error("Unbound API provider: "+row.name);
  };
  for(const row of api.rows){
    const provider=providerText(row),at=provider.indexOf(row.header);
    check("API whole provider:"+row.name,identity(provider,row.provider_identity));
    check("API exact excerpt:"+row.name,at>=0&&identity(row.header,row));
    check("API UTF8 offset:"+row.name,at>=0&&pins(provider.slice(0,at)).bytes===row.utf8_offset);
  }
  for(const row of api.definition_shapes){
    const provider=providerText(row),at=provider.indexOf(row.definition);
    check("definition whole provider:"+row.name,identity(provider,row.provider_identity));
    check("definition exact shape:"+row.name,at>=0&&identity(row.definition,row)&&pins(provider.slice(0,at)).bytes===row.utf8_offset);
  }
  for(const row of reuse.prior_packet.all35_original_body_bindings)check("prior complete body reused:"+row.path,typeof priorFiles[row.path]==="string"&&identity(priorFiles[row.path],row));
  check("all35 prior complete bindings",reuse.prior_packet.all35_original_body_bindings.length===35);
  check("source-only gate disabled",inputs.enabled===false);
  const status=J("FINAL_STATUS.json");
  check("current exact source status",status.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_INPUT_AUTHORITY"&&status.genuine_new_source_review===null&&status.new_native_acceptance===null);
  for(const [name,count] of Object.entries(status.actions))check("zero action:"+name,count===0);
  for(const [path,body] of Object.entries(files))check("current text body available:"+path,typeof body==="string"&&body.length>0&&!path.includes("TRANSFER_PRIVATE"));
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_AUTHOR_DATA_CHECKS_SOURCE_ONLY":"FAIL_AUTHOR_DATA_CHECKS",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,source:pins(source),audit:pins(audit),scope:{accepted_inputs:44,pending_source_inputs:1,new_modules:1,endpoints:1,total_nodes:46,project_edges:82,standard_edges:5},qualification:"Author DATA checks establish exact metadata, text and graph bindings. They do not execute or certify Lean proofs, original finite models, native stages or independent review.",actions:{model:0,Lean:0,helper:0,controller:0,original_endpoints:0,refs:0}};
}
