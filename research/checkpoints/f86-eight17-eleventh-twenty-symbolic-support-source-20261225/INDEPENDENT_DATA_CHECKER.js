/* Independent DATA-only source/API/authority checker. No Lean, model, controller, provider or native invocation. The function consumes authenticated complete texts and recorded Git responses; it is not a native acceptance mechanism. */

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
function verifyEleventhTwenty(D){
  const checks=[],failures=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,ok,details)=>{const r={name,passed:!!ok};if(details!==undefined)r.details=details;checks.push(r);if(!ok)failures.push(r);};
  const files=D.files, j=p=>JSON.parse(files[p]), fp=p=>fingerprint(files[p]);
  const tree=D.actual_tree, rows=tree.tree.filter(x=>x.type==="blob"), rowMap=Object.fromEntries(rows.map(x=>[x.path,x]));
  const manifest=j("SOURCE_MANIFEST.json"),input=j("INPUT_BINDINGS.json"),old=j("authority/ACCEPTED_INPUTS43.json");
  const graph=j("EXACT_SOURCE_CLOSURE.json"),priorGraph=j("authority/PRIOR_EXACT_SOURCE_CLOSURE.json");
  const run=j("authority/ELEVENTH33_ORIGINAL_RUN.json"),accept=j("authority/ELEVENTH33_NATIVE_ACCEPTANCE.json");
  const types=j("PUBLIC_TYPES.json"),scope=j("ROOT_SCOPE.json"),status=j("FINAL_STATUS.json"),reuse=j("SOURCE_REUSE.json");
  const ids=j("authority/ORIGINAL_SELECTED_IDENTITIES.json"),external=JSON.parse(D.original_data_verification);
  const sourcePath="draft/OuterElevenTenEightSeventeenTwentySupport.lean.txt",auditPath="draft/FullTypeAudit.lean.txt";
  const source=files[sourcePath],audit=files[auditPath],oldSource=files["reference/accepted/Eleventh33.lean.txt"];
  check("candidate.commit",D.commit.sha==="d2945fc3545807bc9c9b9005ca53b1aa4ab66722");
  check("candidate.tree",D.commit.tree.sha==="5fe6a7f6ce860d490f1eb0f7eed42098954eccb1");
  check("candidate.sole_parent",eq(D.commit.parents.map(x=>x.sha),["6287a23c6ab426594685d23f13ba1d1b3de8d081"]));
  check("packet.actual_tree",tree.sha==="59b2fd3061f53939167dfff5350c0f282f672702"&&!tree.truncated);
  check("packet.file_count",rows.length===35);
  check("packet.complete_bodies",eq(Object.keys(files).sort(),rows.map(x=>x.path).sort()));
  const bodyRows=[];
  for(const r of rows){
    const f=fp(r.path);bodyRows.push({path:r.path,...f});
    check("body.mode:"+r.path,r.mode==="100644");
    check("body.bytes:"+r.path,f.bytes===r.size);
    check("body.git:"+r.path,f.git_blob_sha1===r.sha);
  }
  check("packet.total_bytes",bodyRows.reduce((s,r)=>s+r.bytes,0)===1489701);
  const dirs=new Set([""]);for(const r of rows){const p=r.path.split("/");p.pop();while(p.length){dirs.add(p.join("/"));p.pop();}}
  const trees={};
  for(const d of [...dirs].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length)){
    const prefix=d?d+"/":"",entries=[];
    for(const r of rows){if(r.path.startsWith(prefix)&&!r.path.slice(prefix.length).includes("/"))entries.push({path:r.path.slice(prefix.length),mode:r.mode,type:"blob",sha:r.sha});}
    for(const k of Object.keys(trees)){if(k.startsWith(prefix)&&k!==d&&!k.slice(prefix.length).includes("/"))entries.push({path:k.slice(prefix.length),mode:"040000",type:"tree",sha:trees[k]});}
    trees[d]=treeIdentity(entries);
    const actual=d?tree.tree.find(x=>x.type==="tree"&&x.path===d)?.sha:tree.sha;
    check("tree.reconstructed:"+(d||"."),trees[d]===actual);
  }
  check("manifest.exact_path_set",eq(manifest.files.map(x=>x.path).sort(),rows.map(x=>x.path).filter(x=>x!=="SOURCE_MANIFEST.json").sort()));
  for(const m of manifest.files){const f=fp(m.path),r=rowMap[m.path];
    check("manifest.bytes:"+m.path,m.bytes===f.bytes);
    check("manifest.sha256:"+m.path,m.sha256===f.sha256);
    check("manifest.git:"+m.path,m.git_blob_sha1===f.git_blob_sha1&&m.git_blob_sha1===r.sha);
    check("manifest.mode:"+m.path,m.mode===r.mode);
  }
  check("manifest.payload_count",manifest.payload_files===34);
  check("manifest.payload_bytes",manifest.payload_bytes===manifest.files.reduce((n,r)=>n+r.bytes,0));
  check("delta.thirty_additions",D.compare.files.length===30&&D.compare.files.every(x=>x.status==="added"&&x.filename.startsWith(D.root+"/")));
  for(const [p,b] of Object.entries(D.early_bodies))check("early_byte_preservation:"+p,files[p]===b);
  check("source.exact",fp(sourcePath).bytes===33079&&fp(sourcePath).sha256==="9c2e71f184dfebad40e1b42051474efe2518bbd9bd2395825edae98742ce6a7c");
  check("audit.exact",fp(auditPath).bytes===3010&&fp(auditPath).sha256==="b0a4d8e444e311fec0bb1d65af7772c782976233f4506a5cc83605990274bd5c");
  check("accepted.source.exact",fp("reference/accepted/Eleventh33.lean.txt").sha256==="47864e415e128a6c41086f6c5785e248bb50a9e131e0046924e5174f3fa93c53");
  check("accepted.audit.exact",fp("reference/accepted/Eleventh33FullTypeAudit.lean.txt").sha256==="44a82a759a9b1129a4cf940100816c4f5a61fbc7fde45c21fef08df776dafe71");
  check("accepted.receipt.exact",fp("authority/ELEVENTH33_NATIVE_ACCEPTANCE.json").sha256==="814b91a08e8ad60507b6e6a6535f28ffec32803d9bd68eb2191cac00a0f35aad");
  check("accepted.receipt.whole_independent_body",files["authority/ELEVENTH33_NATIVE_ACCEPTANCE.json"]===D.independent_acceptance);
  const module="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwentySupport";
  const oldModule="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport";
  const name="actual196_0001000_ten_eight_seventeen_twenty_support",oldName="actual196_0001000_ten_eight_seventeen_eleventh_support";
  function typeOf(s,n){const k=s.indexOf("theorem "+n);return s.slice(k+("theorem "+n).length,s.indexOf(" := by",k));}
  const type=typeOf(source,name),oldType=typeOf(oldSource,oldName),tel=type.slice(0,type.indexOf(" :\n")+2),oldTel=oldType.slice(0,oldType.indexOf(" :\n")+2);
  const a0=audit.indexOf("example"),literal=audit.slice(a0+7,audit.indexOf(" :=\n",a0));
  check("types.full_source",types.full_type===type);
  check("types.full_literal",types.full_literal_type===literal);
  check("types.public_telescope",types.public_telescope===tel&&tel===oldTel);
  check("types.audit_telescope",literal.slice(0,literal.indexOf(" :\n")+2)===tel);
  const binderNames=[];let depth=0,start=0;for(let i=0;i<tel.length;i++){if(tel[i]==="("){if(!depth)start=i;depth++;}else if(tel[i]===")"){depth--;if(!depth)binderNames.push(tel.slice(start+1,i).split(":")[0].trim());}}
  check("types.original_17_binders",eq(binderNames,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  check("types.original_14_premises",types.original_premises===14&&types.original_binders===17&&scope.original_premises===14&&status.original_premises===14);
  const branches=type.slice(type.indexOf(" :\n")+3,type.indexOf("    TwentySupport"));
  check("types.five_conclusion_implications",(branches.match(/→/g)||[]).length===5&&types.branch_implications===5);
  check("source.only_accepted_import",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import "+oldModule]));
  check("audit.only_target_import",eq(audit.split("\n").filter(x=>x.startsWith("import ")),["import "+module]));
  check("source.one_public_endpoint",(source.match(/^theorem /gm)||[]).length===1);
  check("source.theorem_count",(source.match(/^(?:private )?theorem /gm)||[]).length===24);
  check("source.definition_count",(source.match(/^(?:private )?def /gm)||[]).length===12);
  check("source.fixed_options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 1024\nset_option maxHeartbeats 8000000"));
  const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  for(const token of ["sorry","admit","axiom","native_decide","unsafe"])check("source.no_"+token,!new RegExp("\\b"+token+"\\b").test(clean));
  function literalRows(s,n,end){const b=s.slice(s.indexOf("def "+n),s.indexOf("\ndef "+end));return [...b.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));}
  const oldRows=literalRows(oldSource,"eleventhRows","SeventeenEleventhSupport"),newRows=literalRows(source,"twentyRows","TwentySupport");
  const keySet=new Set(newRows.map(JSON.stringify)),oldSet=new Set(oldRows.map(JSON.stringify)),removed=oldRows.filter(x=>!keySet.has(JSON.stringify(x)));
  check("rows.old33_new20",oldRows.length===33&&newRows.length===20&&keySet.size===20);
  check("rows.no_new_alternative",newRows.every(x=>oldSet.has(JSON.stringify(x))));
  check("rows.exact13_removed",removed.length===13&&eq(removed,scope.removed_rows)&&eq(removed,types.removed_quadruples));
  check("rows.unaffected17_exact",eq(newRows.filter(x=>x[1]!==4),oldRows.filter(x=>x[1]!==4)));
  check("rows.Q9_four_exact3",eq(newRows.filter(x=>x[1]===4),[[17,4,5,0],[17,4,9,1],[18,4,14,1]]));
  check("rows.metadata_exact",eq(newRows,types.retained_quadruples));
  const auditRows=[...audit.slice(audit.indexOf("    ["),audit.indexOf("    ]")).matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));
  check("rows.literal_audit_exact",eq(auditRows,newRows));
  for(const [n,b] of Object.entries(types.public_predicates))check("predicate.exact:"+n,source.includes(b));
  let support=types.public_predicates.TwentySupport.split(":=")[1].trim(),plateau=types.public_predicates.NinePlateau.split(":=")[1].trim();
  const l0=source.indexOf("[",source.indexOf("def twentyRows")),list=source.slice(l0,source.indexOf("]",l0)+1);
  const sub={u:"columnSum d L 10",q9:"Q (columnSum d L) L 9",q10:"Q (columnSum d L) L 10",k:"carry (Q (columnSum d L) L) (L - 10)"};
  support=support.replace(/\btwentyRows\b/g,list).replace(/\b(u|q9|q10|k)\b/g,k=>sub[k]);
  const B="nextColumns (Q (columnSum d L) L) L";
  plateau=plateau.replace(/\bB\s+(\d+)/g,(_,n)=>B+" "+n).replace(/\bB\b/g,"("+B+")").replace(/\bW\b/g,"(L + 1)");
  const expanded=type.slice(0,type.indexOf("    TwentySupport"))+"    ("+support+") ∧\n    ("+sub.q9+" = 4 →\n      "+plateau+")";
  const norm=x=>x.replace(/\s+/g," ").trim();
  check("audit.independent_literal_expansion",norm(expanded)===norm(literal));
  check("plateau.nine_exact_conjuncts",(types.public_predicates.NinePlateau.match(/∧/g)||[]).length===8);
  check("audit.exact_endpoint_application",audit.includes(module+"."+name+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  const block=reuse.exact_prefix_block,oldBytes=utf8(oldSource),newBytes=utf8(source);
  const os=oldBytes.slice(block.start_utf8,block.start_utf8+block.bytes),ns=newBytes.slice(block.new_utf8_offset,block.new_utf8_offset+block.bytes);
  check("reuse.prefix_10865_bytes",block.bytes===10865&&eq(os,ns));
  check("reuse.prefix_sha256",sha256bytes(os)===block.sha256);
  check("reuse.prefix_git",sha1bytes(utf8("blob "+os.length+"\0").concat(os))===block.git_blob_sha1);
  check("reuse.public_telescope",reuse.public_input_preservation.original_telescope===tel);
  check("reuse.no_new_premises",reuse.public_input_preservation.added_premises===0);
  const apis=j("API_BINDINGS.json");
  check("api.lean419_commit",apis.primary_lean_commit==="6caaee842e9495688c1567e78c0e68dbb96942aa");
  for(const row of apis.rows){
    const p=fp(row.provider_file),h=fingerprint(row.header),bytes=utf8(files[row.provider_file]);
    check("api.provider_bytes:"+row.name,p.bytes===row.provider_identity.bytes);
    check("api.provider_sha:"+row.name,p.sha256===row.provider_identity.sha256);
    check("api.provider_git:"+row.name,p.git_blob_sha1===row.provider_identity.git_blob_sha1);
    check("api.literal_utf8_span:"+row.name,eq(bytes.slice(row.utf8_offset,row.utf8_offset+row.bytes),utf8(row.header)));
    check("api.header_identity:"+row.name,h.bytes===row.bytes&&h.sha256===row.sha256&&h.git_blob_sha1===row.git_blob_sha1);
    check("api.header_named:"+row.name,new RegExp("^(theorem|def) "+row.name+"(?:\\s|\\()").test(row.header));
  }
  for(const p of ["reference/core/ListLemmas.lean.txt","reference/core/Prelude.lean.txt","reference/core/SimpLemmas.lean.txt"]){
    const o=D.official[p];check("api.independent_primary_read:"+p,!!o&&o.whole_body_exact&&o.commit===apis.primary_lean_commit&&eq(o.identity,fp(p)));
  }
  check("input.old43_current44",old.imports.length===43&&input.inputs.length===44&&input.accepted_input_count===44&&input.pending_input_count===0);
  check("input.providers_exact",eq(input.providers,old.providers));
  check("input.project_prefixes_exact",eq(input.project_prefixes,old.project_prefixes));
  check("input.standard_imports_exact",eq(input.standard_imports,old.standard_imports));
  check("input.original_authority_exact",eq(input.original43_authority,old.authority));
  for(const [k,v] of Object.entries(old).filter(([k])=>k.endsWith("_extension_authority")))check("input.extension_exact:"+k,eq(input.original43_extension_fields[k],v));
  const selected=Object.fromEntries(ids.rows.map(x=>[x.path,x])),memberMap=Object.fromEntries(external.original_archive_member_map.map(x=>[x.path,x]));
  for(let i=0;i<43;i++){
    const row=old.imports[i],cur=input.inputs[i],stem=row.module.replace(/\./g,"/");
    check("input.full_old_record:"+row.module,eq(cur,row));
    check("input.old_object_snapshot:"+row.module,run.accepted_import_snapshot[stem+".olean"]===row.object.sha256);
    check("input.old_link_hash:"+row.module,run.accepted_import_links[stem+".olean"]?.object_sha256===row.object.sha256);
    const obs=selected["r64-eight17-eleventh-native/evidence/imports/"+stem+".lean"];
    check("input.old_source_observation:"+row.module,!!obs&&obs.bytes===row.source.bytes&&obs.sha256===row.source.sha256);
  }
  check("input.unique_modules",new Set(input.inputs.map(x=>x.module)).size===44);
  const last=input.inputs[43];
  check("input.newly_reused_module",last.module===oldModule&&eq(last.imports,[old.imports.at(-1).module]));
  for(const kind of ["source","object"]){
    const spec=last[kind],expected=accept[kind];
    check("input.admitted_"+kind+"_identity",spec.bytes===expected.bytes&&spec.sha256===expected.sha256);
    check("input.admitted_"+kind+"_git",spec.git_blob===(kind==="source"?fp("reference/accepted/Eleventh33.lean.txt").git_blob_sha1:expected.git_blob_sha1));
    check("input.admitted_"+kind+"_provider",spec.kind==="repository_file"&&spec.commit===accept.custody.commit&&spec.path===accept.custody.root+"/selected_originals/"+expected.archive_path);
    check("input.admitted_"+kind+"_original_mode",spec.original_mode===420);
  }
  const oa=last.original_acceptance;
  check("input.admitted_receipt_commit",oa.root_acceptance.commit==="496903af3393a47a383c60525e34cf0777065646");
  check("input.admitted_receipt_identity",oa.root_acceptance.sha256===fp("authority/ELEVENTH33_NATIVE_ACCEPTANCE.json").sha256&&oa.root_acceptance.bytes===14029);
  check("input.admitted_target_exact",eq(oa.original_target,run.targets[0]));
  check("input.admitted_stages_exact",eq(oa.original_native_stages,run.stages));
  check("input.admitted_full_type",oa.full_declaration===accept.full_declaration&&oa.literal_full_type===accept.full_literal_audit_type);
  check("input.admitted_null_trace_key",oa.trace_provider===null&&oa.original_provider_replay_key===null&&oa.original_trace_sha256===null&&oa.original_canonical_replay_key===null);
  check("input.admitted_unknown_fields",oa.original_compiler_binary_sha256===run.original_compiler_binary_sha256&&oa.original_full_std_inventory===run.original_full_std_inventory&&oa.original_unknown_runtime_fields_preserved===true);
  check("input.source_only_disabled",input.enabled===false&&input.old_source_compilations===0&&input.old_replays===0&&input.canonical_key_updates===0&&input.current_target.native_acceptance===null);
  check("input.runtime_exact",eq(input.runtime,accept.runtime));
  check("acceptance.passed",accept.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
  check("acceptance.original_identity",accept.original_run.run_id===51916256586&&accept.original_run.job_id===160512746735&&accept.original_run.head===run.source_commit);
  check("acceptance.standard_axioms",eq(run.targets[0].endpoint_axioms,accept.endpoint_axioms));
  check("acceptance.stage_order",eq(run.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
  check("acceptance.exact_three_starts",run.native_processes_started===3&&run.native_launch_attempts===3&&run.targets.length===1);
  for(const stage of run.stages){
    check("acceptance.stage_pass:"+stage.stage,stage.status==="passed"&&stage.returncode===0);
    check("acceptance.postcheck:"+stage.stage,stage.postcheck.status==="passed"&&stage.postcheck.accepted_import_count===43&&stage.postcheck.actual_link_count===43&&stage.postcheck.restored_objects.status==="passed");
    check("acceptance.runtime:"+stage.stage,stage.postcheck.runtime.status==="passed"&&stage.postcheck.runtime.actual_entries===5151&&stage.postcheck.runtime.expected_records_sha256===stage.postcheck.runtime.actual_records_sha256);
    check("acceptance.same_object:"+stage.stage,Object.values(stage.postcheck.new_object_hashes).length===1&&Object.values(stage.postcheck.new_object_hashes)[0]===accept.object.sha256);
  }
  const exfp=fingerprint(D.original_data_verification);
  check("custody.external_body_identity",exfp.bytes===ids.source_full_body.bytes&&exfp.sha256===ids.source_full_body.sha256&&exfp.git_blob_sha1===ids.source_full_body.git_blob_sha1);
  check("custody.original_ids",external.original_run_id===accept.original_run.run_id&&external.original_job_id===accept.original_run.job_id&&external.original_artifact_id===accept.original_run.artifact_id&&external.original_head===run.source_commit);
  check("custody.selected47",ids.rows.length===47);
  for(const row of ids.rows)check("custody.exact_original_metadata_row:"+row.path,eq(row,memberMap[row.path]));
  for(const entry of j("READ_PROVENANCE.json").files){const p=fp(entry.file);check("provenance.full_body:"+entry.file,p.bytes===entry.bytes&&p.sha256===entry.sha256&&p.git_blob_sha1===entry.git_blob_sha1);}
  check("graph.accepted44",Object.keys(graph.accepted_graph).length===44&&graph.accepted_inputs===44&&graph.pending_inputs===0);
  check("graph.exact_original_44_graph",eq(graph.accepted_graph,run.source_graph)&&eq(graph.accepted_graph,priorGraph.graph));
  check("graph.no_pending",Object.keys(graph.pending_graph).length===0&&graph.pending_dependency_modules.length===0);
  check("graph.single_target",eq(graph.target_graph,{[module]:[oldModule]}));
  check("graph.total45",Object.keys(graph.graph).length===45&&graph.total_nodes===45);
  check("graph.exact_extension",eq(graph.graph,{...graph.accepted_graph,...graph.target_graph}));
  check("graph.root_import",eq(graph.direct_imports,[oldModule])&&eq(input.direct_imports,[oldModule])&&eq(input.accepted_roots,[oldModule]));
  const pos=Object.fromEntries(graph.topological_order.map((x,i)=>[x,i]));
  check("graph.topological_node_set",graph.topological_order.length===45&&eq(Object.keys(pos).sort(),Object.keys(graph.graph).sort()));
  let projectEdges=0,stdEdges=0;
  for(const [m,deps] of Object.entries(graph.graph)){
    const record=input.inputs.find(x=>x.module===m);
    if(record)check("graph.input_imports:"+m,eq(deps,record.imports));
    for(const dep of deps){
      if(dep==="Std"){stdEdges++;continue;}
      projectEdges++;check("graph.edge_present:"+m+"->"+dep,Object.hasOwn(graph.graph,dep));
      check("graph.topological_edge:"+m+"->"+dep,pos[dep]<pos[m]);
    }
  }
  check("graph.edge_census",projectEdges===81&&stdEdges===5&&graph.project_edges===81&&graph.standard_edges===5);
  const reached=new Set();function visit(m){if(m==="Std"||reached.has(m))return;reached.add(m);for(const d of graph.graph[m]||[])visit(d);}visit(module);
  check("graph.all_reachable",reached.size===45&&graph.all_nodes_reachable===true);
  check("current.no_acceptance",graph.new_object===null&&graph.new_acceptance===null&&status.new_native_acceptance===null&&status.new_object===null&&status.genuine_new_source_review===null);
  check("current.original_scope",status.original_binders===17&&status.original_premises===14&&status.branch_implications===5&&eq(status.exact_source_scope,{new_modules:1,endpoints:1}));
  check("current.complete_status",status.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_INPUT_AUTHORITY"&&status.accepted_inputs===44&&status.pending_inputs===0&&status.total_nodes===45);
  for(const [k,v] of Object.entries(status.actions))check("current.zero_action:"+k,v===0);
  return {schema:1,status:failures.length?"FAIL":"PASS",check_count:checks.length,failed:failures.length,checks,failures,body_bindings:bodyRows,computed_trees:trees,source_type:type,literal_type:literal,public_telescope:tel,removed_rows:removed,retained_rows:newRows,scope:{accepted_inputs:44,pending_inputs:0,new_modules:1,endpoints:1,prospective_native_stages:3},qualification:"Independent pure DATA and source-text checks only; no Lean, model, accepted-proof replay, original provider or ref action."};
}
