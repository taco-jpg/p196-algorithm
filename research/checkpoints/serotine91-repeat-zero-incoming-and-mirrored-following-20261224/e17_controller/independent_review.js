function reviewMirroredSeventeenController(input,H) {
 const {utf8,sha256,sha1,gitBlob}=H;
 const checks=[], findings=[], pinsCache=new Map();
 const body=x=>typeof x==="string"?x:x.content;
 const J=x=>JSON.stringify(x),same=(a,b)=>J(a)===J(b);
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>J(k)+":"+canon(x[k])).join(",")+"}":J(x);
 const semantic=(a,b)=>canon(a)===canon(b);
 const P=s=>{if(pinsCache.has(s))return pinsCache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};pinsCache.set(s,p);return p;};
 const ck=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error("REVIEW_CHECK_FAILED "+name);};
 const pin=(name,raw,expected)=>{const p=P(raw);ck(name,p.bytes===expected.bytes&&p.sha256===expected.sha256&&p.git_blob===expected.git_blob,{actual:p,expected:{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob}});return p;};
 const count=(s,t)=>s.split(t).length-1;
 function treeOf(map) {
  const root={},trees={};
  for(const[path,p]of Object.entries(map)){
   ck("Ordinary safe payload path "+path,!path.startsWith("/")&&!path.includes("\\")&&path.split("/").every(x=>x&&x!=="."&&x!==".."));
   const a=path.split("/");let q=root;
   for(const k of a.slice(0,-1)){if(q[k]?.sha)throw Error("File/tree conflict");q[k]??={children:{}};q=q[k].children;}
   ck("Unique tree leaf "+path,!Object.hasOwn(q,a.at(-1)));q[a.at(-1)]={sha:p.git_blob};
  }
  function build(node,path){
   const entries=Object.entries(node).map(([name,v])=>({name,type:v.children?"tree":"blob",sha:v.children?build(v.children,path?path+"/"+name:name):v.sha}));
   entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
   const bytes=[];
   for(const e of entries){for(const v of utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"))bytes.push(v);for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
   const head=utf8("tree "+bytes.length+"\0"),all=new Uint8Array(head.length+bytes.length);all.set(head);all.set(bytes,head.length);
   const sha=sha1(all);trees[path]={sha,entries};return sha;
  }
  return {root:build(root,""),trees};
 }
 function topFunctions(s){
  const starts=[...s.matchAll(/^(def|class) ([A-Za-z_]\w*)[(:]/gm)],out={};
  for(let i=0;i<starts.length;i++){const from=starts[i].index,next=starts[i+1]?.index??s.indexOf("\nif __name__",from);out[starts[i][2]]=s.slice(from,next<0?s.length:next).replace(/\n+$/,"\n");}
  return out;
 }
 function cleanLean(s) {
  let o="",i=0,depth=0;
  while(i<s.length){
   if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{o+=s[i]==="\n"?"\n":"";i++;}continue;}
   if(s.slice(i,i+2)==="/-"){depth=1;i+=2;continue;}
   if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}
   if(s[i]==='"'){o+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}continue;}
   o+=s[i++];
  }
  if(depth)throw Error("Unterminated Lean comment");return o;
 }
 function modelPrepared(F,spec,driver,schema,provenanceNames){
  const m={},stage=(path,x)=>{if(Object.hasOwn(m,path))throw Error("Duplicate staged member");const p=typeof x==="string"?P(x):x;m[path]={bytes:p.bytes,sha256:p.sha256};};
  [driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"].forEach(p=>stage(p,F[p]));
  for(const r of spec.modules){
   const short=r.module.split(".").at(-1);stage("work/"+r.module.replaceAll(".","/")+".lean",F["sources/"+short+".lean.txt"]);stage(r.audit_path,F[r.audit_path]);
   for(const n of provenanceNames){const p="targets/"+short+"/"+n;stage("provenance/"+p,F[p]);}
  }
  const origin=JSON.parse(F["FOUNDATION_ORIGIN.json"]),copied=[];
  for(const suffix of [".lean",".olean",".trace"]){
   const p=origin.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,p);copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  }
  for(const n of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+n,F[n]);
  const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  const receiptRaw=JSON.stringify(receipt,null,2)+"\n";stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
  const files=Object.fromEntries(Object.keys(m).sort().map(k=>[k,m[k]]));
  const control={schema,status:spec.status,modules:spec.modules,dependencies:spec.dependencies,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files};
  return {raw:JSON.stringify(control,null,2)+"\n",control,files,receiptRaw,receipt};
 }


 const E={
  proposal:{bytes:4853351,sha256:"0d4d8a18fb21b197033fd6e1d416cf4ffb1ad87d608690883b710d71332f5b13",git_blob:"f2c3b5c41877fffa713976499c500ff7a3736a8b"},
  reconstruction:{bytes:4908100,sha256:"bd103610215cb36a09ae6827207476e92218bf9c45a65059bc4c167b73c433a2",git_blob:"0526469a8943d90adcd83fd14d725cf96277f91e"},
  transfer:{bytes:3482,sha256:"819c8a78c2677c0c3277ecad7c80184c20c41e0c7964095e2d9bca0949ea20c9",git_blob:"99077b6652aa0e7bdda21a0355cfbeef04723397"},
  baseline:{bytes:3771682,sha256:"322184bd78a32aeaf956e7985096048edfbd752bbe12bbce1b60e760169eabe8",git_blob:"e2c24723ced6fcd5836297df4d43b0883a7a7cf1"},
  baselineReview:{bytes:437133,sha256:"790eade1898a6e019170fdd28441f7fde80a7a3f685ee3b6de0f03437560785b",git_blob:"b9038ac891ec5663cb1c5db10e769e9cc99d3d71"},
  sourcePacket:{bytes:104913,sha256:"d2acb6a678d623cac9944758de0cbdf5e6377878e1493db016a47ee493d6c60d",git_blob:"7ac333aebbff616dfea0911360ac7abb58027f00"},
  sourceReview:{bytes:116857,sha256:"6b1f0783930939b088b4cbb9e0fab0a8d755899f0bb72d69a0af48cd1a53e3e3",git_blob:"32102c161a6b7ba73e30409a1ff00097ecf84257"},
  actualControl:{bytes:9272,sha256:"d79f9ca1749328814e27919470a875aadc00282feccc365721fd7d4752134a28",git_blob:"2128349fee8bcbe506b4392357bbc98de4b07597"},
  copy:{bytes:893,sha256:"ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14",git_blob:"3ed43053bd1da4b9903b50079c32074d65c5f60b"},
  failureReport:{bytes:9849,sha256:"c0bbe95a0f6155fec5b41b536607b04a134f1ff123ed3f32b5ddddf1f666cdb2",git_blob:"7642b4b7b4eb2c05705665b8592785b877ece886"},
  failureManifest:{bytes:8673,sha256:"5bb813f3747687c0200ee9eee70ca8dfe5bff5f261c35ee70fe0578f3972bc1f",git_blob:"c2ea37dc795b6c3a3867b34715eb23f7f215c877"},
  compileLog:{bytes:3859,sha256:"41142571e12cdbe6371c1e3322db6ec20afbb0c15a67ae2b2196fe6ee346ccfa",git_blob:"35ce8300e8e5dff7203639693ac8e8aa2dffaa67"},
  source:{bytes:13874,sha256:"5b4512f5b9347c77da6f6665266b4a033883e7ab7cf2cf491ed520dd125053f2",git_blob:"146a6334566518310771155f6d1c0a1152706bb4"},
  audit:{bytes:3630,sha256:"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4",git_blob:"cceb8c735315aa47574dbf707e2c315db7d849d6"},
  prepared:{bytes:10046,sha256:"3ee28964384cdbc90a99aa79e0fc40a906e3c3265fec639cc4907f53a4d1f2c1",git_blob:"e46c9629cf0bdfdce84212eebca58dab574a0a9c"},
  manifest:{bytes:38317,sha256:"33364723d79f385a14e95aea363181f840c1fd35620c32f5796d1d18a493efac",git_blob:"4212701f885e2a62b510ad8316f6d5de7da5e28c"},
  workflow:{bytes:5407,sha256:"5fd3c77a52613f3357c63634a3e195901a152e941ec71509a269ea438b1ceab2",git_blob:"d4deb7b664d08924fe6ca95ccfe10d076993fd86"},
  module:"P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming",
  endpoint:"P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming",
  foundation:"P196.Foundations.LychrelDigitSums",
  directory:"research/checkpoints/serotine91-mirrored-seventeen-nine-incoming-verification-20261224",
  branch:"research/serotine91-mirrored-seventeen-nine-incoming-verify-20261224",
  workflowPath:".github/workflows/serotine91-mirrored-seventeen-nine-incoming.yml",
  driver:"mirrored_seventeen_nine_gate.py",preparer:"prepare_mirrored_seventeen_nine.py",
  scope:{new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2},
  tree:"074efddc79eb475b8bd2b095fee7fb2c09701cbc",primary:"9f8b3aca7d6df4d891a21aeb94f729a81fb58117"
 };
 pin("Full frozen controller proposal",input.proposal_raw,E.proposal);
 pin("Complete original author reconstruction inputs",input.reconstruction_raw,E.reconstruction);
 pin("Lossless bounded transfer",input.transfer_raw,E.transfer);
 const K=JSON.parse(input.proposal_raw),R=JSON.parse(input.reconstruction_raw).input,T=JSON.parse(input.transfer_raw);
 for(const [field,e] of [["baseline",E.baseline],["source_packet",E.sourcePacket],["source_review",E.sourceReview],["baseline_controller_review",E.baselineReview],["baseline_actual_control",E.actualControl],["baseline_actual_copy",E.copy],["baseline_failure_report",E.failureReport],["baseline_failure_manifest",E.failureManifest],["baseline_compile_log",E.compileLog]]){
   pin("Reconstruction authority "+field,R[field].raw,e);ck("Reconstruction descriptor "+field,semantic(R[field].pin,e));
 }
 for(const kind of ["proposal","reproduction_inputs"]){
  const parts=T.parts.filter(x=>x.kind===kind).sort((a,b)=>a.index-b.index);
  ck("Four consecutive raw parts "+kind,same(parts.map(x=>x.index),[0,1,2,3]));
  let joined="";
  for(const p of parts){const raw=input.parts[kind][p.index];pin("Raw transfer "+kind+"/"+p.index,raw,p);joined+=raw;}
  ck("Lossless raw concatenation "+kind,joined===(kind==="proposal"?input.proposal_raw:input.reconstruction_raw));
 }
 ck("Transfer authorities match",semantic(T.proposal,E.proposal)&&semantic(T.reproduction_inputs,E.reconstruction)&&T.payload_tree===E.tree&&T.payload_file_count===159);
 ck("Own held source review exact",input.held_source_review_raw===R.source_review.raw);
 ck("Own held prior controller review exact",input.held_baseline_review_raw===R.baseline_controller_review.raw);
 ck("Held source packet exact",input.held_source_packet_raw===R.source_packet.raw);
 ck("Held baseline packet exact",input.held_baseline_raw===R.baseline.raw);
 const F=Object.fromEntries(Object.entries(K.files).map(([p,v])=>[p,body(v)])),B=JSON.parse(R.baseline.raw),BF=Object.fromEntries(Object.entries(B.files).map(([p,v])=>[p,body(v)]));
 const D=JSON.parse(F["CONTROLLER_DERIVATION.json"]),retention=JSON.parse(F["BASELINE_RETENTION.json"]),spec=JSON.parse(F["input.json"]),oldSpec=JSON.parse(BF["input.json"]);
 ck("Exact 159 current payloads",K.payload_file_count===159&&Object.keys(F).length===159);
 ck("Exact 126 original payloads",Object.keys(BF).length===126&&retention.original_files===126&&retention.entries.length===126);
 const pins={};
 for(const [path,raw]of Object.entries(F)){pins[path]=pin("Payload exact bytes "+path,raw,K.files[path]);}
 const manifest=JSON.parse(F["payload_manifest.json"]);
 pin("Current exact payload manifest",F["payload_manifest.json"],E.manifest);
 ck("Manifest object retained in proposal",semantic(K.manifest,E.manifest));
 ck("Manifest schema",manifest.schema==="p196-mirrored-seventeen-nine-incoming-payload-v1");
 ck("Strict manifest member set",same(Object.keys(manifest.files).sort(),Object.keys(F).filter(x=>x!=="payload_manifest.json").sort()));
 for(const [path,p]of Object.entries(manifest.files))ck("Manifest member pin "+path,semantic(p,pins[path]),pins[path]);
 const currentTree=treeOf(pins);
 ck("Independent binary Git tree root",currentTree.root===E.tree&&K.computed_payload_tree===E.tree,{root:currentTree.root,trees:Object.keys(currentTree.trees).length});
 ck("All nested tree entries match",semantic(currentTree.trees,K.computed_trees));
 const priorReview=JSON.parse(R.baseline_controller_review.raw);
 ck("Own baseline review scope/root",priorReview.checks_passed===1173&&priorReview.findings_count===22&&priorReview.payload_tree===B.computed_payload_tree&&semantic(priorReview.packet,E.baseline));
 ck("Unique exhaustive retention original names",same(retention.entries.map(x=>x.original_path).sort(),Object.keys(BF).sort()));
 for(const e of retention.entries){
  ck("Retained baseline body "+e.original_path,F[e.preserved_path]===BF[e.original_path],{preserved_path:e.preserved_path,pin:P(BF[e.original_path])});
  ck("Retained descriptor "+e.original_path,semantic({bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob},P(BF[e.original_path])));
 }


 ck("Current routing names",K.repository==="taco-jpg/p196-algorithm"&&K.directory===E.directory&&K.branch===E.branch&&K.workflow_path===E.workflowPath&&K.driver===E.driver&&K.preparer===E.preparer);
 ck("Exact current scope",semantic(K.scope,E.scope)&&semantic(spec.scope,E.scope)&&semantic(R.facts.scope,E.scope));
 ck("Independent author/reviewer roles",K.controller_author==="/root/verification_route"&&K.source_author==="/root"&&K.source_independent_reviewer==="/root/support_witness_lean"&&K.activation_and_original_custody_owner==="/root");
 ck("Proposal explicitly inactive",K.candidate===null&&K.branch_created===false&&K.workflow_installed===false&&K.activated===false&&K.independent_controller_review===null);
 ck("No execution claims by proposal",K.native_executions===0&&K.old_native_executions===0&&K.provider_proof_archives_acquired===0&&K.provider_log_acquisitions===0&&K.host_executed===false&&K.python_ast_executed===false&&K.generated_controller_executed===false);
 ck("Proposed custody parent exact",K.proposed_primary_parent===E.primary&&same(K.proposed_additional_commit_parents,[]));
 ck("29 bounded reversible recipes",D.recipes.length===29);
 const mappings={ [E.preparer]:"prepare_incoming_modes.py",[E.driver]:"mirrored_incoming_modes_gate.py" };
 const recipeFiles=[...new Set(D.recipes.map(r=>r.file))],forward={},reverse={},recipeEvidence=[];
 for(const file of recipeFiles){
  const prior=mappings[file]??file;let raw=BF[prior];
  ck("Recipe original file "+file,typeof raw==="string");
  for(const r of D.recipes.filter(r=>r.file===file)){
   ck("Forward literal occurrence "+file+" / "+r.label,count(raw,r.before)===r.count,{count:r.count,before:P(r.before),after:P(r.after)});
   raw=raw.split(r.before).join(r.after);
   recipeEvidence.push({file,label:r.label,count:r.count,before:P(r.before),after:P(r.after)});
  }
  ck("Complete forward controller text "+file,raw===F[file],P(raw));forward[file]=P(raw);
  for(const r of D.recipes.filter(r=>r.file===file).reverse()){
   ck("Reverse literal occurrence "+file+" / "+r.label,count(raw,r.after)===r.count);
   raw=raw.split(r.after).join(r.before);
  }
  ck("Complete inverse original text "+file,raw===BF[prior],P(raw));reverse[file]=P(raw);
 }
 const protectedFiles=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json"];
 const protectedPins={};
 for(const file of protectedFiles){ck("Whole protected file unchanged "+file,F[file]===BF[file]);protectedPins[file]=P(F[file]);}
 const preservedFunctions={};
 for(const [newFile,oldFile]of [[E.preparer,"prepare_incoming_modes.py"],[E.driver,"mirrored_incoming_modes_gate.py"],["export_console_evidence.py","export_console_evidence.py"],["save_job_outcomes.py","save_job_outcomes.py"],["successor_gate.py","successor_gate.py"],["consumer_runtime_hydrate.py","consumer_runtime_hydrate.py"],["lean_source.py","lean_source.py"]]){
  const a=topFunctions(F[newFile]),b=topFunctions(BF[oldFile]);ck("Same top-level declaration names "+newFile,same(Object.keys(a),Object.keys(b)));
  const result={};for(const name of Object.keys(a)){if(name==="main"&&[E.preparer,E.driver,"save_job_outcomes.py"].includes(newFile))continue;ck("Exact inherited function "+newFile+"."+name,a[name]===b[name]);result[name]=P(a[name]);}preservedFunctions[newFile]=result;
 }
 const nativeStart=F[E.driver].indexOf('            records.append(h.run_stage("compile"'),nativeEnd=F[E.driver].indexOf('            axioms =',nativeStart),native=F[E.driver].slice(nativeStart,nativeEnd);
 pin("Exact native compile replay audit span",native,{bytes:686,sha256:"dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5",git_blob:"d710b30e5b33686c0fdab07a1006b7f6aaa08aca"});
 pin("Exact bounded run_stage",topFunctions(F["successor_gate.py"]).run_stage,{bytes:2118,sha256:"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2",git_blob:"3c2e6b3470bc02babcb41ac9e3ed7653fb22d9a7"});
 const short=E.module.split(".").at(-1),target="targets/"+short+"/",source=F["sources/"+short+".lean.txt"],audit=F["audits/"+short+".lean.txt"];
 pin("New exact source",source,E.source);pin("New complete full1 audit",audit,E.audit);
 ck("Embedded source authority byte exact",F[target+"SOURCE_PACKET.json"]===R.source_packet.raw);
 ck("Embedded actual independent source review exact",F[target+"support_source_review.json"]===R.source_review.raw);
 const sourcePacket=JSON.parse(R.source_packet.raw),S=JSON.parse(R.source_review.raw),meta=JSON.parse(F[target+"ENDPOINTS.json"]),row=spec.modules[0];
 ck("Packet exact source and audit bodies",body(sourcePacket.files[short+".lean.txt"])===source&&body(sourcePacket.files["ImportedAudit.lean.txt"])===audit);
 ck("One current module",spec.modules.length===1&&row.module===E.module&&same(row.endpoints,[E.endpoint])&&same(row.audit_print_names,[E.endpoint]));
 ck("Actual source review status and identity",S.status==="PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING"&&S.reviewer==="/root/support_witness_lean"&&S.source_author==="/root"&&S.module===E.module&&same(S.endpoints,[E.endpoint]));
 ck("Actual complete source checks and findings",S.check_count===210&&S.checks.length===210&&S.checks.every(x=>x.pass===true)&&S.all_checks_pass===true&&S.mathematical_finding_count===17&&S.findings.length===17);
 ck("Actual source review pins",semantic(S.source,E.source)&&semantic(S.audit,E.audit)&&semantic(S.packet,E.sourcePacket)&&S.source_correction_requested===false);
 ck("Source-only original review execution",["lean_invocations","checker_invocations","old_native_invocations","new_native_invocations","provider_original_acquisitions","ref_mutations"].every(k=>S.execution[k]===0));
 ck("Full unchanged independently reviewed example",same(row.type_examples,[S.full_expanded_example])&&S.full_audit===audit);
 ck("Metadata is derived from exact review and audit",meta.schema==="p196-complete-literal-full1-source-review-derived-metadata-v1"&&same(meta.imports,[E.foundation])&&semantic(meta.source,E.source)&&semantic(meta.audit,E.audit));
 for(const key of ["module","endpoints","audit_header","type_examples","audit_layout"])ck("Complete metadata field "+key,semantic(meta[key],row[key]));
 ck("Metadata authority exact",semantic(meta.metadata_origin,{kind:"EXACT_UNCHANGED_AUDIT_AND_INDEPENDENT_REVIEW",source_packet:E.sourcePacket,independent_source_review:E.sourceReview,full_example_field:"full_expanded_example",full_audit_field:"full_audit"}));
 const renderedAudit=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
 ck("Both preparer/driver audit renderers exact",renderedAudit===audit&&row.audit_layout==="batched"&&meta.audit_query_order==="examples_then_queries");
 ck("Full1 literal audit counts",cleanLean(audit).split("\n").filter(s=>s==="example"||s.startsWith("example ")||s.startsWith("example:")).length===1&&cleanLean(audit).split("\n").filter(s=>s.startsWith("#print axioms ")).length===1);
 const sourceImports=cleanLean(source).split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7).trim());
 ck("Exact reachable Foundation-only closure",same(sourceImports,[E.foundation])&&same(row.imports,[E.foundation])&&same(Object.keys(spec.dependencies),[E.foundation]));
 ck("Honest immutable packet source authority",row.original_source_commit===null&&row.source_origin.source_owner_commit===null&&row.source_origin.packet_blob===E.sourcePacket.git_blob&&row.source_origin.review_blob===E.sourceReview.git_blob&&row.source_origin.source_blob===E.source.git_blob&&row.source_origin.audit_blob===E.audit.git_blob&&semantic(spec.source_origins,{[E.module]:row.source_origin}));
 ck("Source inventory matches full1 target",K.source_inventory.length===1&&semantic(K.source_inventory[0].source,E.source)&&semantic(K.source_inventory[0].audit,E.audit)&&K.source_inventory[0].full_endpoints===1);
 const origin=JSON.parse(F["FOUNDATION_ORIGIN.json"]);
 ck("Unchanged exact dependency identities",semantic(spec.dependencies,oldSpec.dependencies)&&semantic(origin.accepted_identity,spec.dependencies[E.foundation]));
 ck("Unchanged compiler checker runtime context",semantic(spec.runtime,oldSpec.runtime)&&spec.toolchain===oldSpec.toolchain&&spec.checker_commit===oldSpec.checker_commit);
 for(const suffix of [".lean",".olean",".trace"]){const d=origin.material[suffix];ck("Original Foundation descriptor "+suffix,d.commit==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&d.path.endsWith("P196/Foundations/LychrelDigitSums"+suffix));}


 const currentModel=modelPrepared(F,spec,E.driver,"p196-r91-mirrored-seventeen-nine-incoming-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]);
 const oldModel=modelPrepared(BF,oldSpec,"mirrored_incoming_modes_gate.py","p196-r91-mirrored-four-nine-incoming-modes-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]);
 pin("Independent complete current prepared control",currentModel.raw,E.prepared);
 ck("Exact promised current control body",currentModel.raw===K.expected_prepared_control.content);
 pin("Independent previous actual prepared control",oldModel.raw,E.actualControl);
 ck("Model reproduces actual previous prepare bytes",oldModel.raw===R.baseline_actual_control.raw);
 pin("Unchanged actual Foundation copy receipt",currentModel.receiptRaw,E.copy);
 ck("Both preparation models reproduce actual copy receipt",currentModel.receiptRaw===oldModel.receiptRaw&&currentModel.receiptRaw===R.baseline_actual_copy.raw&&semantic(P(currentModel.receiptRaw),K.expected_foundation_copy_receipt));
 ck("Exactly 15 staged members",Object.keys(currentModel.files).length===15);
 ck("No new target object staged",!Object.hasOwn(currentModel.files,"work/"+E.module.replaceAll(".","/")+".olean")&&!Object.hasOwn(currentModel.files,"work/"+E.module.replaceAll(".","/")+".trace"));
 ck("Only Foundation reused object staged",same(Object.keys(currentModel.files).filter(x=>/\.(?:olean|trace)$/.test(x)),["work/P196/Foundations/LychrelDigitSums.olean","work/P196/Foundations/LychrelDigitSums.trace"]));
 ck("No prior target source staged",!Object.keys(currentModel.files).some(x=>/MirroredFourNineIncomingModes|MirroredFourSmallFollowing/.test(x)));
 const prep=F[E.preparer],driver=F[E.driver],engine=F["successor_gate.py"],policy=F["lean_source.py"],runtime=F["consumer_runtime_hydrate.py"];
 const requiredPrep=[
  "require(not output.exists(),'Fresh output required')",
  "os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY",
  "set(manifest['files'])|{'payload_manifest.json'}",
  "require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')",
  "review['status']=='PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING'",
  "review['reviewer']=='/root/support_witness_lean' and review['source_author']=='/root'",
  "review['check_count']==210 and len(review['checks'])==210",
  "review['all_checks_pass'] is True and all(item['pass'] is True for item in review['checks'])",
  "review['mathematical_finding_count']==17 and len(review['findings'])==17",
  "review['source_correction_requested'] is False",
  "('lean_invocations','checker_invocations','old_native_invocations','new_native_invocations','provider_original_acquisitions','ref_mutations')",
  "review['module']==row['module'] and review['endpoints']==row['endpoints'] and review['packet']==pin(raw_packet)",
  "review['full_audit']==audit.decode() and metadata['type_examples']==[review['full_expanded_example']]",
  "metadata['schema']=='p196-complete-literal-full1-source-review-derived-metadata-v1'",
  "metadata['source']==pin(source) and metadata['audit']==pin(audit)",
  "source_packet=pin(raw_packet),independent_source_review=pin(raw_review),full_example_field='full_expanded_example',full_audit_field='full_audit'",
  "row['audit_print_names']==row['endpoints']",
  "engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])",
  "require(origin['accepted_identity']==spec['dependencies'][FOUNDATION]",
  "descriptor['commit']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3'",
  "require(pin(raw)['sha256']==args.expected_control",
  "with path.open('xb') as f: f.write(raw)",
  "require(path.read_bytes()==raw,'Exact staged readback differs')"
 ];
 for(const s of requiredPrep)ck("Preparer critical guard "+s,prep.includes(s));
 const requiredDriver=[
  "if digest(packet / \"control.json\") != args.expected_control:",
  'if actual != set(control["files"]) | {"control.json"}:',
  'if f.is_symlink() or not f.resolve().is_relative_to(packet):',
  'h.require(control["dependencies"][FOUNDATION] == FOUNDATION_IDENTITY,',
  'h.require(control["dependency_compilations"] == control["dependency_replays"] == 0,',
  'and row["original_source_commit"] is None,',
  "h.validate_source(body, policy, row[\"imports\"])",
  'h.require(audit.read_text() == expected_audit(row),',
  'h.require(not (packet / rel).with_suffix(".olean").exists(),',
  'h.require(closure == set(sources) == set(MODULES) | {FOUNDATION}',
  'and len(closure) == 2,',
  'h.require(not output.exists(),',
  'if args.prepare_only:',
  '"native_processes": 0, "accepted_modules": []',
  'h.require(os.environ.get("GITHUB_ACTIONS") == "true"',
  'and os.environ.get("GITHUB_REF_NAME") == BRANCH,',
  'h.validate_runtime(args, control)',
  'LEAN_PATH=str(work), LEAN_NUM_THREADS="1"',
  'h.require(digest(obj) == object_hash,',
  'h.check_snapshots(snapshots)',
  'h.require(result["native_processes"] == 3,',
  'h.require(h.NATIVE_PROCESSES == 3,',
  '"scope": "Only separately completed module results retain acceptance"'
 ];
 for(const s of requiredDriver)ck("Driver critical guard "+s,driver.includes(s));
 ck("No extra native run_stage call sites",count(driver,'h.run_stage("')===3);
 ck("Preparer has no proof process launch",!/(?:subprocess\.|os\.system|Popen\(|h\.run_stage|engine\.run_stage)/.test(prep));
 ck("Unchanged source policy includes no new allowances",policy===BF["lean_source.py"]);
 const stripped=cleanLean(source+"\n"+audit);
 ck("Actual source/audit no bypass declaration",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(stripped)&&!/^elab\b/m.test(stripped));
 ck("Four-million source/audit heartbeat unchanged",count(source,"set_option maxHeartbeats 4000000")===1&&count(audit,"set_option maxHeartbeats 4000000")===1);
 ck("Kernel diagnostic compiler options retained",native.includes('"-DwarningAsError=true", "-j1"')&&driver.includes('os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'));


 const rendered=F["workflow.template.yml"].replaceAll("__PAYLOAD_MANIFEST_SHA256__",E.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",E.prepared.sha256);
 pin("Exact rendered workflow",rendered,E.workflow);
 ck("Frozen rendered workflow agrees",rendered===K.workflow.content);
 ck("No unbound workflow placeholders",!rendered.includes("__PAYLOAD_")&&!rendered.includes("__PREPARED_"));
 ck("Workflow branch trigger exact",rendered.includes("branches: ["+E.branch+"]")&&rendered.includes("'"+E.directory+"/**'")&&rendered.includes("'"+E.workflowPath+"'"));
 ck("Explicit bash pipefail semantics",rendered.includes("defaults:\n  run:\n    shell: bash\n")&&!rendered.includes("continue-on-error:"));
 ck("Read-only workflow permissions",rendered.includes("permissions:\n  contents: read\n  actions: read\n")&&!rendered.includes("contents: write"));
 ck("No shared-ref mutation workflow command",!/(?:git push|gh api.*refs|create_ref|update_ref)/.test(rendered));
 ck("Pinned actions",rendered.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&rendered.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&rendered.includes("persist-credentials: false"));
 ck("Dedicated noncanceling concurrency",rendered.includes("group: serotine91-mirrored-seventeen-nine-incoming\n  cancel-in-progress: false"));
 ck("Exact existing runtime artifact only",count(rendered,"/actions/artifacts/17786433755/zip")===1&&count(rendered,"/actions/artifacts/")===1);
 ck("Exact prepare preflight native workflow control",count(rendered,"--expected-control "+E.prepared.sha256)===3&&count(rendered,"--expected-manifest "+E.manifest.sha256)===1&&count(rendered,"--prepare-only")===1);
 ck("Exactly one native driver execution plus one preflight",count(rendered,"/packet/"+E.driver+'" --packet')===2);
 ck("Evidence export/outcomes/artifact always",count(rendered,"if: always()")===3&&rendered.includes("save_job_outcomes.py")&&rendered.includes("export_console_evidence.py"));
 ck("Every original output retained in artifact",["-prepare","-preflight","-runtime-receipt.json","-run","-prepare.log","-preflight.log","-runtime.log","-gate.log","-job-outcomes.json"].every(s=>rendered.includes("$"+"{{ runner.temp }}/r91-mirrored-seventeen-nine-incoming"+s)));
 const exporter=F["export_console_evidence.py"],allowlist=[...exporter.matchAll(/^\s+\("([^"]+)", (\d+)\),$/gm)].map(m=>({path:m[1],max_bytes:Number(m[2])}));
 ck("31 unique exact original evidence paths",allowlist.length===31&&new Set(allowlist.map(x=>x.path)).size===31);
 ck("No other target in allowlist",allowlist.every(x=>x.path.startsWith("r91-mirrored-seventeen-nine-incoming-"))&&!allowlist.some(x=>/MirroredFourNineIncomingModes|MirroredFourSmallFollowing/.test(x.path)));
 ck("All three original stage receipts/logs retained",["compile","replay","audit"].every(s=>[".json",".log"].every(ext=>allowlist.some(x=>x.path.endsWith("/evidence/"+s+ext)))));
 ck("Current source object type audit retained",allowlist.some(x=>x.path.endsWith("/"+short+".olean"))&&allowlist.some(x=>x.path.endsWith("/"+short+".lean"))&&allowlist.some(x=>x.path.endsWith("/ImportedAudit.lean")));
 ck("Fixed bounded exporter limits unchanged",exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&exporter.includes('"status": "ABSENT"')&&exporter.includes('"status": "OMITTED"'));
 const directReads={};
 for(const [name,field,e]of [["actual_prepared_control","baseline_actual_control",E.actualControl],["failure_root_report","baseline_failure_report",E.failureReport],["failure_manifest","baseline_failure_manifest",E.failureManifest]]){
  pin("Independent immutable read "+name,input.direct_reads[name].raw,e);
  ck("Independent read matches supplied authority "+name,input.direct_reads[name].raw===R[field].raw);
  directReads[name]={...e,kind:"DIRECT_IMMUTABLE_GIT_BLOB_READ"};
 }
 pin("Previously independently read exact copy receipt",input.cached_copy_receipt_raw,E.copy);
 ck("Cached copy receipt matches actual baseline",input.cached_copy_receipt_raw===R.baseline_actual_copy.raw);
 const actualCommit=JSON.parse(input.direct_reads.failure_commit.raw),loc=R.failure_locator;
 ck("Actual primary is existing immutable commit",actualCommit.sha===E.primary&&actualCommit.commit.tree.sha===loc.tree&&same(actualCommit.parents.map(x=>x.sha),loc.parents));
 ck("Exact failure commit scope",actualCommit.files.length===32&&loc.files.length===32&&loc.original_candidate==="9d12472a5fce2c13ee4e9744da6363704b0b522b"&&loc.run===51934994232&&loc.job===160572408510);
 for(const expectedFile of loc.files){
  const actual=actualCommit.files.filter(x=>x.filename===expectedFile.path);
  ck("Actual custody commit member "+expectedFile.path,actual.length===1&&actual[0].sha===expectedFile.git_blob&&actual[0].status===expectedFile.status,expectedFile);
 }
 const fm=JSON.parse(R.baseline_failure_manifest.raw),fr=JSON.parse(R.baseline_failure_report.raw);
 ck("Exact original failure status",fr.status==="ORIGINAL_COMPILE_FAILED_NO_ACCEPTANCE"&&fr.source_candidate===loc.original_candidate&&fr.run===loc.run&&fr.job===loc.job&&fr.compile.exit_code===1&&fr.compile.status==="FAIL");
 ck("Original diagnostic identity retained",fr.compile.log_sha256===E.compileLog.sha256&&fr.compile.source_sha256===oldSpec.modules[0].source_sha256&&fr.compile.audit_source_sha256===oldSpec.modules[0].audit_sha256&&fr.diagnostics.length===6);
 ck("Original intake closed no reacquisition",fr.original_intake.log===1&&fr.original_intake.archive===0&&fr.original_intake.status==="CLOSED"&&loc.author_provider_acquisitions===0&&loc.original_files_reacquired_from_provider===false);
 ck("Original 31 allowlist/24 present/7 absent preserved",fm.original_member_count===31&&fm.exact_original_files===24&&fm.explicit_absent_members===7);
 ck("Original failure ledger independently read unchanged",F["history/modes-original/MODES_ORIGINAL_FAILURE.json"]===R.baseline_failure_report.raw&&F["history/modes-original/MODES_ORIGINAL_CUSTODY_MANIFEST.json"]===R.baseline_failure_manifest.raw&&F["history/modes-original/MODES_ORIGINAL_COMPILE.log"]===R.baseline_compile_log.raw);
 ck("Original actual prepare/copy bytes held in payload",F["history/modes-original/MODES_ACTUAL_PREPARED_CONTROL.json"]===R.baseline_actual_control.raw&&F["history/modes-original/MODES_ACTUAL_FOUNDATION_COPY_RECEIPT.json"]===R.baseline_actual_copy.raw);
 ck("Original complete commit locator retained",semantic(JSON.parse(F["history/modes-original/COMPLETE_CUSTODY_LOCATOR.json"]),loc));
 ck("Current target has no accepted or native receipt",loc.current_target_native_executions===0&&loc.accepted_increment===0&&K.source_inventory[0].source_native_executions===0);
 directReads.failure_commit={kind:"DIRECT_IMMUTABLE_COMMIT_API_RESPONSE",commit:actualCommit.sha,tree:actualCommit.commit.tree.sha,parents:actualCommit.parents.map(x=>x.sha),response:P(input.direct_reads.failure_commit.raw),file_count:actualCommit.files.length};
 const authorCheck=JSON.parse(F["AUTHOR_CHECKS.json"]);
 pin("Retained author check report identity",F["AUTHOR_CHECKS.json"],K.author_checks);
 ck("Author/freeze execution remains separate",K.final_freeze_checks.check_count===330&&K.final_freeze_checks.status.includes("PASS"));


 findings.push(
  {topic:"Exact proposal",finding:"All 159 payload bodies, manifest members 和 nested binary Git trees were independently reconstructed from the four complete raw proposal parts. The root is 074efddc79eb475b8bd2b095fee7fb2c09701cbc."},
  {topic:"Review chain",finding:"The source author is Root, the source reviewer is Support, the controller author is Verification, 和 this controller review is Support. Root retains sole candidate publication, activation 和 original collection."},
  {topic:"Source authority",finding:"The current 13,874-byte R1 source is the exact independently reviewed 7ac333 packet. Its 210 checks, 17 findings, full expanded example 和 unchanged 3,630-byte audit are retained verbatim."},
  {topic:"Derived metadata",finding:"The source packet has no invented commit-owner metadata. ENDPOINTS is derived only from the exact full audit 和 the independent source review; preparer guards bind that derivation, complete example 和 both source/audit identities."},
  {topic:"Complete full1",finding:"One fully qualified endpoint is queried after its complete literal imported type example. All 33 original arguments, four actual incoming profiles 和 conditional seven-row Q profile remain in the audit."},
  {topic:"Baseline history",finding:"Every one of the 126 previous Modes-controller bodies is retained exactly. The unchanged engine was used by that original preparation; the failed Modes mathematical target is absent from the new staged import closure."},
  {topic:"Delta completeness",finding:"All 29 literal forward substitutions 和 their exact inverses were checked over complete preparer, driver, workflow, exporter, outcome 和 data-model texts. Only the new source-review schema adaptation adds executable validation logic."},
  {topic:"Source review guard",finding:"The new preparer requires the actual independent R1 status, identity, complete check/finding arrays, zero source-review native activity, exact packet pin 和 full audit. It does not relabel an old source review as covering different bytes."},
  {topic:"Hosted preparation",finding:"Preparation requires the assigned repository/branch, a fresh output, safe ordinary paths, exact strict manifest membership 和 a pinned expected control. It imports only unchanged data-validation helpers; no proof stage executes during preparation."},
  {topic:"Foundation",finding:"Only accepted Foundation source/object/trace are copied from their original immutable Git descriptors. The exact original copy receipt is reproduced byte-for-byte; no old module is compiled or replayed."},
  {topic:"Preparation model",finding:"An independent data-only staging model reproduces both the genuine 9,272-byte Modes prepared control 和 the proposed 10,046-byte E17 control. It stages 15 members, with no new target object or unrelated target source."},
  {topic:"Exact closure",finding:"The target imports only Foundation. The runtime driver verifies reachable project closure equals exactly the new target plus Foundation, with one distinct full endpoint and three new stages."},
  {topic:"Native implementation",finding:"The entire successor helper, runtime hydrator, source policy, 686-byte native stage span 和 2,118-byte run_stage remain exact. Compiler/checker hashes, warning-as-error, single-thread execution 和 fixed caps are inherited unchanged."},
  {topic:"Same object",finding:"The driver compiles the new source, replays that exact object, audits the full intended type/axioms, then checks object identity, snapshots 和 runtime identity. No current proof outcome is inferred from static review."},
  {topic:"Workflow",finding:"The rendered workflow binds the exact manifest/control hashes on a dedicated branch, uses explicit bash, pinned checkout/upload actions 和 read-only contents/actions permissions. It executes preparation/preflight before one native pass."},
  {topic:"Evidence completeness",finding:"The bounded exporter retains exactly 31 target-specific paths with explicit absence/omission states; complete original output directories remain in the artifact. Current source, object, full audit 和 every stage receipt/log are covered."},
  {topic:"Existing failure",finding:"The actual 9f8b3aca commit was independently read: its tree, original parent 和 all 32 paths match the preserved custody locator. The manifest records 24 present/7 absent among 31 original members; compile failed at six local alias sites, accepted increment zero."},
  {topic:"Custody distinction",finding:"The full 32 original failure files remain in the proposed primary custody commit. The new payload embeds its locator, manifest, Root report, exact compile log 和 actual prepare/copy receipts; no claim is made that all 32 raw bodies are newly duplicated in this payload."},
  {topic:"No original reacquisition",finding:"Root's original Modes log1/archive0 intake is closed. This review used immutable Git custody, a previously held exact Foundation receipt 和 the frozen source/control packets; it did not reacquire provider logs, artifacts or Foundation binaries."},
  {topic:"Publication boundary",finding:"The proposal is inactive and has no candidate SHA. Exact candidate/tree/ordered-parent/workflow readback 和 fresh branch guards remain Root's responsibility before activation. Review metadata must be archived outside the strict 159-file payload."},
  {topic:"Static scope",finding:"No generated Python, author builder, Lean, checker, shell, native process or source reproof was executed. The independent JavaScript checks establish byte/delta/model/custody consistency; hosted preparation/preflight 和 original three-stage proof evidence remain necessary."}
 );
 return {
  schema:"p196-support-independent-mirrored-seventeen-nine-controller-review-v1",
  status:"PASS_INDEPENDENT_COMPLETE_INACTIVE_CONTROLLER_REVIEW",
  reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",source_author:"/root",source_independent_reviewer:"/root/support_witness_lean",
  packet:E.proposal,reconstruction_inputs:E.reconstruction,transfer:E.transfer,scope:E.scope,
  module:E.module,endpoints:[E.endpoint],source:E.source,audit:E.audit,full_type_examples:row.type_examples,full_audit:audit,
  source_packet:E.sourcePacket,source_independent_review:E.sourceReview,
  baseline:E.baseline,baseline_independent_review:E.baselineReview,baseline_actual_control:E.actualControl,baseline_actual_foundation_copy:E.copy,
  source_authorities:K.source_authorities,payload_file_count:159,payload_pins:pins,payload_tree:currentTree.root,computed_trees:currentTree.trees,tree_count:Object.keys(currentTree.trees).length,
  retained_baseline_files:retention.entries,directory:E.directory,branch:E.branch,workflow_path:E.workflowPath,rendered_workflow:E.workflow,
  manifest:E.manifest,prepared_control:E.prepared,prepared_control_full:currentModel.control,staged_file_count:Object.keys(currentModel.files).length,staged_files:currentModel.files,
  foundation_origin:P(F["FOUNDATION_ORIGIN.json"]),foundation_copy_receipt:E.copy,
  recipes:recipeEvidence,forwarded_controls:forward,reversed_controls:reverse,preserved_functions:preservedFunctions,protected_bodies:protectedPins,
  native_stage_block:P(native),run_stage:P(topFunctions(engine).run_stage),export_allowlist:allowlist,
  original_failure:{commit:E.primary,tree:loc.tree,parents:loc.parents,original_candidate:loc.original_candidate,run:loc.run,job:loc.job,files:loc.files,manifest:E.failureManifest,root_report:E.failureReport,compile_log:E.compileLog,present:24,absent:7,allowlist:31,accepted_increment:0,original_log:1,original_archive:0,custody_closed:true},
  independent_immutable_reads:directReads,cached_actual_copy_receipt:{pin:E.copy,previous_independent_read:true,new_provider_acquisition:false},
  proposed_primary_parent:E.primary,proposed_additional_commit_parents:[],candidate:null,actual_candidate_binding_performed:false,
  check_count:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,correction_requests:[],
  source_reproof_performed:false,author_program_executed:false,generated_python_executed:false,python_ast_executed:false,host_executed:false,
  native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,binary_Foundation_reacquired:false,assignment_searches:0,
  artifact_placement:"Archive review/program/reproduction outside the frozen 159-file payload.",
  limitations:[
   "This is an independent static controller review, not current-target Lean acceptance or a native performance result.",
   "The existing source review covers precisely the current R1 source; its prior preventive API repair remains separately preserved.",
   "No candidate commit was supplied or bound in this review; Root must bind the actual installed workflow and exact payload before activation.",
   "The original Modes compile failure is preserved as a distinct mathematical target. Its exact prepared control and copied Foundation receipt establish preparation provenance only.",
   "A JavaScript data-only staging model was executed; generated Python preparation and preflight remain mandatory on the assigned hosted branch.",
   "Original full failure bodies were not re-downloaded from the provider; exact custody commit membership was independently verified."
  ],
  reviewer_harness_history:input.reviewer_history
 };
}

