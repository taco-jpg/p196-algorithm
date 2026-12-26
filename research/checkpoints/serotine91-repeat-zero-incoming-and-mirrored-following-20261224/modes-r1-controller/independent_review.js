function reviewModesR1Controller(input,H) {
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
  "proposal": {
    "bytes": 5956195,
    "sha256": "af77f3e7175457c79a6a64a46e21a5abed747ec86307c51d7adab91b2684082b",
    "git_blob": "8bae92ad22dd0ba8e3ad4f48214dd4e19a9e1684"
  },
  "reconstruction": {
    "bytes": 5735612,
    "sha256": "cf47e862b42031fb56a6ca644f1cf2793b9cee070a582ddf0d7b5506ca27e226",
    "git_blob": "f92be430fd69d32c4602e4b70104811bda346796"
  },
  "transfer": {
    "bytes": 4076,
    "sha256": "5fd93615bfc41ce10a2df2d7720c6a09953342e42ccdc2f94eddeb8b5217d196",
    "git_blob": "1081b44a4afcf27c3d37b6ccbee9e18f016c55d1"
  },
  "baseline": {
    "bytes": 3771682,
    "sha256": "322184bd78a32aeaf956e7985096048edfbd752bbe12bbce1b60e760169eabe8",
    "git_blob": "e2c24723ced6fcd5836297df4d43b0883a7a7cf1"
  },
  "baselineReview": {
    "bytes": 437133,
    "sha256": "790eade1898a6e019170fdd28441f7fde80a7a3f685ee3b6de0f03437560785b",
    "git_blob": "b9038ac891ec5663cb1c5db10e769e9cc99d3d71"
  },
  "sourcePacket": {
    "bytes": 499081,
    "sha256": "ce618059b84a879341d748983ae39b817bb42a087a4b3072c086f9bcec509bf9",
    "git_blob": "82d70305babaae9454b036b16a5d435fca950dac"
  },
  "sourceReview": {
    "bytes": 159747,
    "sha256": "c53054727b9719c9da02cd23c9ff1a38da345a7bc39369f0d292db4521c30fc0",
    "git_blob": "75388b4ab89c9fe716af05ece9cbfa5a9149f04e"
  },
  "originalSourcePacket": {
    "bytes": 219090,
    "sha256": "802033d167bd7618a16a8441465a167b5206a54fc46d707940964cbd19f2db2b",
    "git_blob": "05cf7cb287a752ba134a84b113a0b6e4687b1524"
  },
  "originalSourceReview": {
    "bytes": 47317,
    "sha256": "af7cfd697bfaa5de1ef459917cabe0b909a1db639045c6b8fc034290b780128e",
    "git_blob": "e05b62ec00d0594752491f575ea24a1c4228a4a0"
  },
  "actualControl": {
    "bytes": 9272,
    "sha256": "d79f9ca1749328814e27919470a875aadc00282feccc365721fd7d4752134a28",
    "git_blob": "2128349fee8bcbe506b4392357bbc98de4b07597"
  },
  "copy": {
    "bytes": 893,
    "sha256": "ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14",
    "git_blob": "3ed43053bd1da4b9903b50079c32074d65c5f60b"
  },
  "source": {
    "bytes": 28260,
    "sha256": "0e31c65d3e503cf845df976c8d064d89bba67ed5f1d0a5b32aa439dfd1a63afd",
    "git_blob": "16b9489d40233afb075473833f4fed2210b323d3"
  },
  "audit": {
    "bytes": 2853,
    "sha256": "ecdd337aca03842aeabcff8344f1498204cb5539e8224848ea9165f40d597e69",
    "git_blob": "b5f49a9e019826276cab2431fc1e263d13513772"
  },
  "prepared": {
    "bytes": 10035,
    "sha256": "6b261743ce73fcead2188c2355147747d31ca62f277f712c886b80c7cdbea185",
    "git_blob": "c8d765a816fe78199ea1f66aed560aa703adc45e"
  },
  "manifest": {
    "bytes": 45468,
    "sha256": "c189aa903b23c0928389bda3156a948573e8703c68409e0dd883ef1a698cd8d5",
    "git_blob": "6000402ffd50a1f1edbc8a210a267d80e3ea1706"
  },
  "workflow": {
    "bytes": 5436,
    "sha256": "543673d303c62e0f3103bf446ca36fef4aaee7cf937389b672ae1d62d0660232",
    "git_blob": "9b379d70250d9d6a54eb064e023af0a318c2dd9b"
  },
  "failureReport": {
    "bytes": 9849,
    "sha256": "c0bbe95a0f6155fec5b41b536607b04a134f1ff123ed3f32b5ddddf1f666cdb2",
    "git_blob": "7642b4b7b4eb2c05705665b8592785b877ece886"
  },
  "failureManifest": {
    "bytes": 8673,
    "sha256": "5bb813f3747687c0200ee9eee70ca8dfe5bff5f261c35ee70fe0578f3972bc1f",
    "git_blob": "c2ea37dc795b6c3a3867b34715eb23f7f215c877"
  },
  "compileLog": {
    "bytes": 3859,
    "sha256": "41142571e12cdbe6371c1e3322db6ec20afbb0c15a67ae2b2196fe6ee346ccfa",
    "git_blob": "35ce8300e8e5dff7203639693ac8e8aa2dffaa67"
  },
  "module": "P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes",
  "endpoint": "P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes.physical_mirrored_four_nine_incoming_modes",
  "foundation": "P196.Foundations.LychrelDigitSums",
  "directory": "research/checkpoints/serotine91-mirrored-four-nine-incoming-modes-verification-20261224",
  "branch": "research/serotine91-mirrored-four-nine-incoming-modes-verify-20261224",
  "workflowPath": ".github/workflows/serotine91-mirrored-four-nine-incoming-modes.yml",
  "driver": "mirrored_incoming_modes_gate.py",
  "preparer": "prepare_incoming_modes.py",
  "scope": {
    "new_module_count": 1,
    "new_endpoint_count": 1,
    "new_native_processes": 3,
    "old_module_count": 1,
    "old_native_processes": 0,
    "project_import_closure_count": 2
  },
  "tree": "3aba9ca3cbe8c7fd7c141bc32985a0a80754eea3",
  "primary": "9f8b3aca7d6df4d891a21aeb94f729a81fb58117",
  "failed_candidate": "9d12472a5fce2c13ee4e9744da6363704b0b522b",
  "reused_e17_review": {
    "bytes": 542242,
    "sha256": "3c0b0a78afc0dc8ac0dd0f3c8a6b61428a585c5c4f2fb674d1095d4bbafe133c",
    "git_blob": "ecdb5d1bfaf8725c41e8f2b9ffabaa09a78beb74"
  },
  "reused_e17_reproduction": {
    "bytes": 224208,
    "sha256": "fbe6ec03a8bfd7ad20c1f1bfec9903f41700d7b5965eacd77f7a91d01153a143",
    "git_blob": "4317ba3a0eaaaf0fd5cee2be45da2a3ff4f39044"
  }
};
 pin("Full frozen Modes R1 proposal",input.proposal_raw,E.proposal);
 pin("Complete reconstruction inputs",input.reconstruction_raw,E.reconstruction);
 pin("Lossless transfer manifest",input.transfer_raw,E.transfer);
 const K=JSON.parse(input.proposal_raw),R=JSON.parse(input.reconstruction_raw).input,T=JSON.parse(input.transfer_raw);
 for(const [field,e]of [["baseline",E.baseline],["source_packet",E.sourcePacket],["source_review",E.sourceReview],["baseline_controller_review",E.baselineReview],["baseline_actual_control",E.actualControl],["baseline_actual_copy",E.copy]]){
  pin("Input authority "+field,R[field].raw,e);ck("Authority descriptor "+field,semantic(R[field].pin,e));
 }
 for(const kind of ["proposal","reproduction_inputs"]){
  const raw=kind==="proposal"?input.proposal_raw:input.reconstruction_raw,parts=T.parts.filter(x=>x.kind===kind).sort((a,b)=>a.index-b.index),bytes=utf8(raw);let offset=0;
  ck("Five consecutive lossless parts "+kind,same(parts.map(x=>x.index),[0,1,2,3,4]));
  for(const p of parts){const part=bytes.slice(offset,offset+p.bytes),actual={bytes:part.length,sha256:sha256(part),git_blob:gitBlob(part)};
   ck("Bounded raw transfer identity "+kind+"/"+p.index,semantic(actual,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),actual);offset+=p.bytes;}
  ck("Transfer exact extent "+kind,offset===bytes.length);
 }
 ck("Transfer matches complete proposal and tree",semantic(T.proposal,E.proposal)&&semantic(T.reproduction_inputs,E.reconstruction)&&T.payload_file_count===185&&T.payload_tree===E.tree);
 ck("Current source review equals own recovered raw report",R.source_review.raw===input.held_source_review_raw);
 pin("Cached independent E17 control review",input.cached_e17_review_raw,E.reused_e17_review);
 pin("Cached independent original-custody read reproduction",input.cached_e17_reproduction_raw,E.reused_e17_reproduction);
 const priorE17=JSON.parse(input.cached_e17_review_raw),priorReplay=JSON.parse(input.cached_e17_reproduction_raw);
 ck("Previously independently bound shared baseline",semantic(priorE17.baseline,E.baseline)&&semantic(priorE17.baseline_independent_review,E.baselineReview)&&semantic(priorE17.baseline_actual_control,E.actualControl)&&semantic(priorE17.baseline_actual_foundation_copy,E.copy));
 const F=Object.fromEntries(Object.entries(K.files).map(([p,v])=>[p,body(v)])),B=JSON.parse(R.baseline.raw),BF=Object.fromEntries(Object.entries(B.files).map(([p,v])=>[p,body(v)]));
 const D=JSON.parse(F["CONTROLLER_DERIVATION.json"]),retention=JSON.parse(F["BASELINE_RETENTION.json"]),spec=JSON.parse(F["input.json"]),oldSpec=JSON.parse(BF["input.json"]);
 ck("Exactly185 payload files",K.payload_file_count===185&&Object.keys(F).length===185);
 ck("Exactly126 baseline bodies",Object.keys(BF).length===126&&retention.original_files===126&&retention.entries.length===126);
 const pins={};for(const[path,raw]of Object.entries(F))pins[path]=pin("Exact payload "+path,raw,K.files[path]);
 const manifest=JSON.parse(F["payload_manifest.json"]);pin("Exact payload manifest",F["payload_manifest.json"],E.manifest);
 ck("Manifest descriptor current",semantic(K.manifest,E.manifest));
 ck("Manifest exact membership",same(Object.keys(manifest.files).sort(),Object.keys(F).filter(x=>x!=="payload_manifest.json").sort()));
 ck("Manifest fixed schema",manifest.schema==="p196-mirrored-four-nine-incoming-modes-payload-v1");
 for(const[path,p]of Object.entries(manifest.files))ck("Manifest member "+path,semantic(p,pins[path]),pins[path]);
 const tree=treeOf(pins);ck("Independent binary Git tree root",tree.root===E.tree&&K.computed_payload_tree===E.tree,{root:tree.root,nested:Object.keys(tree.trees).length-1});
 ck("All computed nested trees exact",semantic(tree.trees,K.computed_trees));
 const previousReview=JSON.parse(R.baseline_controller_review.raw);
 ck("Original independent baseline verdict",previousReview.checks_passed===1173&&previousReview.findings_count===22&&previousReview.payload_tree===B.computed_payload_tree&&semantic(previousReview.packet,E.baseline));
 ck("Exhaustive unique baseline retention",same(retention.entries.map(x=>x.original_path).sort(),Object.keys(BF).sort()));
 for(const e of retention.entries){
  ck("Exact retained baseline "+e.original_path,F[e.preserved_path]===BF[e.original_path],{preserved_path:e.preserved_path,pin:P(BF[e.original_path])});
  ck("Retention descriptor "+e.original_path,semantic({bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob},P(BF[e.original_path])));
 }
 ck("Same assigned repository and branch",K.repository==="taco-jpg/p196-algorithm"&&K.directory===E.directory&&K.branch===E.branch&&K.workflow_path===E.workflowPath&&K.driver===E.driver&&K.preparer===E.preparer&&B.branch===K.branch);
 ck("Exact one/full1/three/old1native0/closure2",semantic(K.scope,E.scope)&&semantic(spec.scope,E.scope)&&semantic(R.facts.scope,E.scope));
 ck("Separate source/control author and reviewer",K.controller_author==="/root/verification_route"&&K.source_author==="/root/direct196_frontier"&&K.source_independent_reviewer==="/root/support_witness_lean"&&K.original_full_source_reviewer==="/root"&&K.activation_and_original_custody_owner==="/root");
 ck("Proposal remains inactive",K.candidate===null&&K.branch_created===false&&K.workflow_installed===false&&K.activated===false&&K.independent_controller_review===null);
 ck("No R1/native/provider/host execution claim",K.new_r1_native_executions===0&&K.old_native_executions===0&&K.provider_proof_archives_acquired===0&&K.provider_log_acquisitions===0&&K.host_executed===false&&K.python_ast_executed===false&&K.generated_controller_executed===false);
 ck("Exact existing failure primary",K.proposed_primary_parent===E.primary&&same(K.proposed_additional_commit_parents,[])&&K.required_existing_failed_source_candidate===E.failed_candidate);
 ck("Exactly seven declared recipes",D.recipes.length===7);
 const recipeEvidence=[],forward={},reverse={};
 for(const file of [...new Set(D.recipes.map(x=>x.file))]){
  let raw=BF[file];ck("Complete baseline recipe source "+file,typeof raw==="string");
  for(const r of D.recipes.filter(x=>x.file===file)){ck("Forward occurrence "+file+"/"+r.label,count(raw,r.before)===r.count,{count:r.count,before:P(r.before),after:P(r.after)});raw=raw.split(r.before).join(r.after);recipeEvidence.push({file,label:r.label,count:r.count,before:P(r.before),after:P(r.after)});}
  ck("Whole forward result "+file,raw===F[file],P(raw));forward[file]=P(raw);
  for(const r of D.recipes.filter(x=>x.file===file).reverse()){ck("Inverse occurrence "+file+"/"+r.label,count(raw,r.after)===r.count);raw=raw.split(r.after).join(r.before);}
  ck("Whole inverse baseline "+file,raw===BF[file],P(raw));reverse[file]=P(raw);
 }
 ck("Recipe scope exactly four texts",same([...new Set(D.recipes.map(x=>x.file))].sort(),[E.preparer,E.driver,"reproduce_preparation.js","workflow.template.yml"].sort()));
 ck("Four preparer plus one driver one model one title recipe",D.recipes.filter(x=>x.file===E.preparer).length===4&&D.recipes.filter(x=>x.file===E.driver).length===1&&D.recipes.filter(x=>x.file==="reproduce_preparation.js").length===1&&D.recipes.filter(x=>x.file==="workflow.template.yml").length===1);
 const protectedFiles=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","export_console_evidence.py","save_job_outcomes.py"],protectedBodies={};
 for(const file of protectedFiles){ck("Whole inherited protected body "+file,F[file]===BF[file]);protectedBodies[file]=P(F[file]);}
 const preservedFunctions={};
 for(const file of [E.preparer,E.driver,"export_console_evidence.py","save_job_outcomes.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"]){
  const a=topFunctions(F[file]),b=topFunctions(BF[file]);ck("Same top-level definitions "+file,same(Object.keys(a),Object.keys(b)));const out={};
  for(const name of Object.keys(a)){if(file===E.preparer&&name==="main")continue;ck("Unchanged implementation "+file+"."+name,a[name]===b[name]);out[name]=P(a[name]);}
  preservedFunctions[file]=out;
 }
 const prep=F[E.preparer],driver=F[E.driver],engine=F["successor_gate.py"],policy=F["lean_source.py"],runtime=F["consumer_runtime_hydrate.py"];
 const nativeStart=driver.indexOf('            records.append(h.run_stage("compile"'),nativeEnd=driver.indexOf('            axioms =',nativeStart),native=driver.slice(nativeStart,nativeEnd);
 pin("Unchanged 686-byte native stage span",native,{bytes:686,sha256:"dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5",git_blob:"d710b30e5b33686c0fdab07a1006b7f6aaa08aca"});
 pin("Unchanged 2118-byte run_stage",topFunctions(engine).run_stage,{bytes:2118,sha256:"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2",git_blob:"3c2e6b3470bc02babcb41ac9e3ed7653fb22d9a7"});
 const changedKeys=(a,b)=>[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!semantic(a[k],b[k])).sort();
 ck("Only current source authorities in input delta",same(changedKeys(spec,oldSpec),["modules","source_origins"]));
 ck("Only source pin/origin in row delta",same(changedKeys(spec.modules[0],oldSpec.modules[0]),["source_bytes","source_origin","source_sha256"]));
 const short=E.module.split(".").at(-1),target="targets/"+short+"/",source=F["sources/"+short+".lean.txt"],audit=F["audits/"+short+".lean.txt"],meta=JSON.parse(F[target+"ENDPOINTS.json"]),row=spec.modules[0];
 pin("Exact repaired source",source,E.source);pin("Exact unchanged full1 audit",audit,E.audit);
 ck("Full original audit retained unchanged",audit===BF["audits/"+short+".lean.txt"]);
 ck("Embedded current source packet exact",F[target+"SOURCE_PACKET.json"]===R.source_packet.raw);
 ck("Embedded own source delta review exact",F[target+"support_source_review.json"]===R.source_review.raw);
 const SP=JSON.parse(R.source_packet.raw),S=JSON.parse(R.source_review.raw);
 pin("Original source packet raw",F[target+"original_source_packet.json"],E.originalSourcePacket);
 pin("Original complete Root review raw",F[target+"original_full_source_review.json"],E.originalSourceReview);
 const OP=JSON.parse(F[target+"original_source_packet.json"]),OS=JSON.parse(F[target+"original_full_source_review.json"]),OM=JSON.parse(body(OP.files["ENDPOINTS.json"]));
 ck("Original authority equals exact baseline source packet",F[target+"original_source_packet.json"]===BF[target+"SOURCE_PACKET.json"]);
 ck("Original review equals exact baseline full source review",F[target+"original_full_source_review.json"]===BF[target+"support_source_review.json"]);
 ck("Packet current source/audit exact",body(SP.files[short+".lean.txt"])===source&&body(SP.files["ImportedAudit.lean.txt"])===audit);
 ck("Current metadata equals exact packet",F[target+"ENDPOINTS.json"]===body(SP.files["ENDPOINTS.json"]));
 ck("Own repaired-source review actual status",S.status==="PASS_INDEPENDENT_SOURCE_DELTA_API_NATIVE_PENDING"&&S.reviewer==="/root/support_witness_lean"&&S.source_author==="/root/direct196_frontier"&&S.module===E.module&&same(S.endpoints,[E.endpoint]));
 ck("Own review complete232+9 arrays",S.check_count===232&&S.checks.length===232&&S.checks.every(x=>x.pass===true)&&S.all_checks_pass===true&&S.mathematical_finding_count===9&&S.findings.length===9&&S.source_correction_requested===false);
 ck("Current source review pins exact",semantic(S.source,E.source)&&semantic(S.audit,E.audit)&&semantic(S.packet,E.sourcePacket)&&semantic(S.original_packet,E.originalSourcePacket));
 ck("Current original full review binding",["bytes","sha256","git_blob"].every(k=>S.original_full_source_review[k]===E.originalSourceReview[k]));
 ck("Current source review no native",["lean","checker","old_native","new_native","host","provider_original_acquisitions","ref_actions"].every(k=>S.execution[k]===0));
 ck("Current review whole expanded audit",S.full_expanded_audit===audit);
 ck("Original Root187+19 full source status",OS.status==="PASS_SOURCE_API_NATIVE_PENDING"&&OS.reviewer==="Root / Serotine129"&&OS.source_author==="Direct196 frontier"&&OS.check_count===187&&OS.checks.length===187&&OS.checks.every(x=>x.pass===true)&&OS.semantic_check_count===19&&OS.semantic_findings.length===19&&OS.native_executions===0&&OS.proof_acceptance===false&&OS.corrections.length===0);
 ck("Original source/public audit identity",OS.module===E.module&&same(OS.endpoints,[E.endpoint])&&semantic(OS.packet,E.originalSourcePacket)&&semantic(OS.source,P(body(OP.files[short+".lean.txt"])))&&semantic(OS.audit,E.audit)&&body(OP.files["ImportedAudit.lean.txt"])===audit);
 ck("Exactly one current full1 target",spec.modules.length===1&&row.module===E.module&&same(row.endpoints,[E.endpoint])&&same(row.audit_print_names,[E.endpoint]));
 for(const key of ["module","imports","endpoints","audit_header","type_examples","audit_layout"]){ck("Unchanged complete public metadata "+key,semantic(meta[key],OM[key]));if(key!=="imports")ck("Current prepared row metadata "+key,semantic(row[key],meta[key]));}
 const auditRender=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
 ck("Both full1 audit renderers exact",auditRender===audit&&row.audit_layout==="batched"&&row.type_examples.length===1);
 ck("Exactly full literal example and axiom query",cleanLean(audit).split("\n").filter(s=>s==="example"||s.startsWith("example ")||s.startsWith("example:")).length===1&&cleanLean(audit).split("\n").filter(s=>s.startsWith("#print axioms ")).length===1);
 const imports=cleanLean(source).split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7).trim());
 ck("Foundation-only import closure",same(imports,[E.foundation])&&same(row.imports,[E.foundation])&&same(Object.keys(spec.dependencies),[E.foundation]));
 ck("No new source guard bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(cleanLean(source+"\n"+audit))&&!/^elab\b/m.test(cleanLean(source)));
 ck("Unchanged heartbeat/warning policy",count(source,"set_option maxHeartbeats 4000000")===1&&count(audit,"set_option maxHeartbeats 4000000")===1&&native.includes('"-DwarningAsError=true", "-j1"'));
 const authority={packet_blob:E.sourcePacket.git_blob,review_blob:E.sourceReview.git_blob,original_packet_blob:E.originalSourcePacket.git_blob,original_review_blob:E.originalSourceReview.git_blob};
 ck("Driver exact four-source authority mapping",driver.includes("SOURCE_AUTHORITIES = "+JSON.stringify({[E.module]:authority})));
 ck("Prepared provenance includes all four authorities",Object.entries(authority).every(([k,v])=>row.source_origin[k]===v)&&row.source_origin.source_blob===E.source.git_blob&&row.source_origin.audit_blob===E.audit.git_blob&&row.original_source_commit===null&&row.source_origin.source_owner_commit===null&&semantic(spec.source_origins,{[E.module]:row.source_origin}));
 ck("Current inventory source state honest",K.source_inventory.length===1&&semantic(K.source_inventory[0].source,E.source)&&semantic(K.source_inventory[0].audit,E.audit)&&K.source_inventory[0].full_endpoints===1&&K.source_inventory[0].r1_native_executions===0&&K.source_inventory[0].prior_source_native_executions===1&&K.source_inventory[0].prior_source_accepted===false);
 const origin=JSON.parse(F["FOUNDATION_ORIGIN.json"]);
 ck("Accepted Foundation identities unchanged",semantic(spec.dependencies,oldSpec.dependencies)&&semantic(origin.accepted_identity,spec.dependencies[E.foundation]));
 ck("Compiler checker runtime limits unchanged",semantic(spec.runtime,oldSpec.runtime)&&spec.toolchain===oldSpec.toolchain&&spec.checker_commit===oldSpec.checker_commit);
 for(const suffix of [".lean",".olean",".trace"]){const d=origin.material[suffix];ck("Exact original Foundation descriptor "+suffix,d.commit==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&d.path.endsWith("P196/Foundations/LychrelDigitSums"+suffix));}
 const currentModel=modelPrepared(F,spec,E.driver,"p196-r91-mirrored-four-nine-incoming-modes-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_source_packet.json","original_full_source_review.json"]);
 const oldModel=modelPrepared(BF,oldSpec,E.driver,"p196-r91-mirrored-four-nine-incoming-modes-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]);
 pin("Independent current prepared control",currentModel.raw,E.prepared);ck("Exact promised prepared body",currentModel.raw===K.expected_prepared_control.content);
 pin("Independent genuine baseline prepared control",oldModel.raw,E.actualControl);ck("Actual original prepare reproduced",oldModel.raw===R.baseline_actual_control.raw);
 pin("Exact original Foundation copy receipt",currentModel.receiptRaw,E.copy);ck("Current and original copy identical",currentModel.receiptRaw===oldModel.receiptRaw&&currentModel.receiptRaw===R.baseline_actual_copy.raw);
 ck("Exactly17 staged members",Object.keys(currentModel.files).length===17);
 ck("Only old Foundation object/trace staged",same(Object.keys(currentModel.files).filter(x=>/\.(?:olean|trace)$/.test(x)),["work/P196/Foundations/LychrelDigitSums.olean","work/P196/Foundations/LychrelDigitSums.trace"]));
 ck("No other target in staged work closure",same(Object.keys(currentModel.files).filter(x=>x.startsWith("work/")&&x.endsWith(".lean")).sort(),["work/"+E.module.replaceAll(".","/")+".lean","work/P196/Foundations/LychrelDigitSums.lean"].sort()));


 const requiredPrep=[
  "require(not output.exists(),'Fresh output required')",
  "os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY",
  "set(manifest['files'])|{'payload_manifest.json'}",
  "require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')",
  "==AUTHORITIES[row['module']][:2]",
  "review['status']=='PASS_INDEPENDENT_SOURCE_DELTA_API_NATIVE_PENDING'",
  "review['reviewer']=='/root/support_witness_lean' and review['source_author']=='/root/direct196_frontier'",
  "review['check_count']==232 and len(review['checks'])==232 and review['all_checks_pass'] is True",
  "review['mathematical_finding_count']==9 and len(review['findings'])==9 and review['source_correction_requested'] is False",
  "('lean','checker','old_native','new_native','host','provider_original_acquisitions','ref_actions')",
  "review['packet']==pin(raw_packet)",
  "review['full_expanded_audit']==audit.decode()",
  "==AUTHORITIES[row['module']][2:]",
  "original_review['status']=='PASS_SOURCE_API_NATIVE_PENDING'",
  "original_review['check_count']==187 and len(original_review['checks'])==187",
  "original_review['semantic_check_count']==19 and len(original_review['semantic_findings'])==19",
  "original_review['corrections']==[] and original_review['native_executions']==0 and original_review['proof_acceptance'] is False",
  "review['original_packet']==pin(original_packet_raw)",
  "original_audit==audit and original_review['source']==pin(original_source) and original_review['audit']==pin(original_audit)",
  "('module','imports','endpoints','audit_header','type_examples','audit_layout')",
  "metadata==json.loads(file_body(packet['files']['ENDPOINTS.json']))",
  "('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json','original_source_packet.json','original_full_source_review.json')",
  "row['audit_print_names']==row['endpoints']",
  "engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])",
  "require(origin['accepted_identity']==spec['dependencies'][FOUNDATION]",
  "descriptor['commit']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3'",
  "require(pin(raw)['sha256']==args.expected_control",
  "with path.open('xb') as f: f.write(raw)",
  "require(path.read_bytes()==raw,'Exact staged readback differs')"
 ];for(const s of requiredPrep)ck("Preparer validation "+s,prep.includes(s));
 const requiredDriver=[
  "if digest(packet / \"control.json\") != args.expected_control:",
  'if actual != set(control["files"]) | {"control.json"}:',
  'if f.is_symlink() or not f.resolve().is_relative_to(packet):',
  'h.require(control["dependencies"][FOUNDATION] == FOUNDATION_IDENTITY,',
  'h.require(control["dependency_compilations"] == control["dependency_replays"] == 0,',
  'for key, value in SOURCE_AUTHORITIES[name].items()',
  'and row["original_source_commit"] is None,',
  'h.validate_source(body, policy, row["imports"])',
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
  'h.require(h.NATIVE_PROCESSES == 3,'
 ];for(const s of requiredDriver)ck("Unchanged driver guard "+s,driver.includes(s));
 ck("Only three native stage call sites",count(driver,'h.run_stage("')===3);
 ck("Preparation imports data helpers without native launch",!/(?:subprocess\.|os\.system|Popen\(|h\.run_stage|engine\.run_stage)/.test(prep));
 ck("Fixed single-thread/affinity implementation",driver.includes('os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})')&&native.includes('"-DwarningAsError=true", "-j1"'));

 const rendered=F["workflow.template.yml"].replaceAll("__PAYLOAD_MANIFEST_SHA256__",E.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",E.prepared.sha256);
 pin("Exact rendered Modes R1 workflow",rendered,E.workflow);ck("Frozen workflow complete content",rendered===K.workflow.content);
 const oldRendered=BF["workflow.template.yml"].replaceAll("__PAYLOAD_MANIFEST_SHA256__",B.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",E.actualControl.sha256);
 ck("Original rendered workflow exact",oldRendered===B.workflow.content);
 const expectedWorkflow=oldRendered.replace("name: Serotine91 Mirrored Four Nine Incoming Modes Full1","name: Serotine91 Mirrored Four Nine Incoming Modes R1 Full1").replaceAll(B.manifest.sha256,E.manifest.sha256).replaceAll(E.actualControl.sha256,E.prepared.sha256);
 ck("Rendered workflow only title/manifest/control updates",rendered===expectedWorkflow&&count(oldRendered,B.manifest.sha256)===1&&count(oldRendered,E.actualControl.sha256)===3);
 const oldLines=oldRendered.split("\n"),newLines=rendered.split("\n"),workflowDelta=[];
 ck("Rendered workflow line count unchanged",oldLines.length===newLines.length);
 for(let i=0;i<oldLines.length;i++)if(oldLines[i]!==newLines[i])workflowDelta.push({line:i+1,before:oldLines[i],after:newLines[i]});
 ck("Exactly four rendered workflow lines differ",same(workflowDelta.map(x=>x.line),[1,36,37,50]),workflowDelta);
 ck("Template only documentary title",F["workflow.template.yml"]===BF["workflow.template.yml"].replace("name: Serotine91 Mirrored Four Nine Incoming Modes Full1","name: Serotine91 Mirrored Four Nine Incoming Modes R1 Full1"));
 ck("No workflow placeholders remain",!rendered.includes("__PAYLOAD_")&&!rendered.includes("__PREPARED_"));
 ck("Workflow exact assigned branch/paths",rendered.includes("branches: ["+E.branch+"]")&&rendered.includes("'"+E.directory+"/**'")&&rendered.includes("'"+E.workflowPath+"'"));
 ck("Explicit bash and fail-propagation policy",rendered.includes("defaults:\n  run:\n    shell: bash\n")&&!rendered.includes("continue-on-error:"));
 ck("Read-only actions permissions",rendered.includes("permissions:\n  contents: read\n  actions: read\n")&&!rendered.includes("contents: write"));
 ck("No workflow ref mutation",!/(?:git push|gh api.*refs|create_ref|update_ref)/.test(rendered));
 ck("Pinned actions and credentials policy",rendered.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&rendered.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&rendered.includes("persist-credentials: false"));
 ck("Same branch noncanceling concurrency",rendered.includes("group: serotine91-mirrored-four-nine-incoming-modes\n  cancel-in-progress: false"));
 ck("Only unchanged runtime artifact acquisition",count(rendered,"/actions/artifacts/17786433755/zip")===1&&count(rendered,"/actions/artifacts/")===1);
 ck("Three actual control guards and one manifest guard",count(rendered,"--expected-control "+E.prepared.sha256)===3&&count(rendered,"--expected-manifest "+E.manifest.sha256)===1&&count(rendered,"--prepare-only")===1);
 ck("One prepare-only and one native execution",count(rendered,"/packet/"+E.driver+'" --packet')===2);
 ck("Always preserve outcomes/export/original artifact",count(rendered,"if: always()")===3&&rendered.includes("save_job_outcomes.py")&&rendered.includes("export_console_evidence.py"));
 const exporter=F["export_console_evidence.py"],allowlist=[...exporter.matchAll(/^\s+\("([^"]+)", (\d+)\),$/gm)].map(m=>({path:m[1],max_bytes:Number(m[2])}));
 ck("Exact31 unique original evidence paths",allowlist.length===31&&new Set(allowlist.map(x=>x.path)).size===31);
 ck("All target evidence on original route",allowlist.every(x=>x.path.startsWith("r91-mirrored-four-nine-incoming-modes-")));
 ck("All three stage receipts/logs retained",["compile","replay","audit"].every(s=>[".json",".log"].every(ext=>allowlist.some(x=>x.path.endsWith("/evidence/"+s+ext)))));
 ck("Current source/object/full audit exported",allowlist.some(x=>x.path.endsWith("/"+short+".olean"))&&allowlist.some(x=>x.path.endsWith("/"+short+".lean"))&&allowlist.some(x=>x.path.endsWith("/ImportedAudit.lean")));
 ck("Fixed evidence size limits and explicit absence",exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&exporter.includes('"status": "ABSENT"')&&exporter.includes('"status": "OMITTED"'));

 const cachedCommit=priorReplay.inputs.independent_failure_commit_response;
 pin("Exact previously independently read failure commit response",cachedCommit.content,{bytes:202614,sha256:"e28b336fd174f80c100ce12b9a1c19b034ee22040035aaaa1b96e86afa90ea03",git_blob:"26a57cf1b0d0d1a2352514a0411cea604de07623"});
 const actualCommit=JSON.parse(cachedCommit.content),loc=R.failure_locator;
 ck("Genuine immutable failure parent",actualCommit.sha===E.primary&&actualCommit.commit.tree.sha===loc.tree&&same(actualCommit.parents.map(x=>x.sha),[E.failed_candidate])&&same(loc.parents,[E.failed_candidate]));
 ck("All32 original custody members present in input",actualCommit.files.length===32&&loc.files.length===32&&Object.keys(R.original_failure_files).length===32);
 const failurePrefix="reports/research/Direct196Nongrowth/MirroredIncomingModes/51934994232_1/",failurePins={};
 for(const expected of loc.files){
  const found=actualCommit.files.filter(x=>x.filename===expected.path);ck("Cached genuine commit membership "+expected.path,found.length===1&&found[0].sha===expected.git_blob&&found[0].status===expected.status,expected);
  ck("Original custody path prefix "+expected.path,expected.path.startsWith(failurePrefix));
  const entry=R.original_failure_files[expected.path],raw=body(entry),dest="original-failure/"+expected.path.slice(failurePrefix.length);
  failurePins[dest]=pin("Exact full original custody body "+dest,raw,entry);
  ck("Actual commit blob matches raw failure body "+dest,failurePins[dest].git_blob===expected.git_blob);
  ck("Complete original body retained in185 payload "+dest,F[dest]===raw);
 }
 ck("Complete carrier object retained",semantic(JSON.parse(F["original-failure/COMPLETE_CARRIER.json"]),loc));
 pin("Actual original failure report",F["original-failure/FAILURE.json"],E.failureReport);
 pin("Actual original custody manifest",F["original-failure/CUSTODY_MANIFEST.json"],E.failureManifest);
 const compilePath="original-failure/original/r91-mirrored-four-nine-incoming-modes-run/modules/00-"+short+"/evidence/compile.log";
 pin("Actual original six-diagnostic log",F[compilePath],E.compileLog);
 ck("Previously independent raw report and manifest reads match",semantic(priorReplay.inputs.direct_reads.failure_root_report,E.failureReport)&&semantic(priorReplay.inputs.direct_reads.failure_manifest,E.failureManifest)&&semantic(priorReplay.inputs.direct_reads.actual_prepared_control,E.actualControl));
 const fm=JSON.parse(F["original-failure/CUSTODY_MANIFEST.json"]),fr=JSON.parse(F["original-failure/FAILURE.json"]),absent=JSON.parse(F["original-failure/ORIGINAL_ABSENT_MEMBERS.json"]);
 ck("Original fail status and run binding",fr.status==="ORIGINAL_COMPILE_FAILED_NO_ACCEPTANCE"&&fr.source_candidate===E.failed_candidate&&fr.run===51934994232&&fr.job===160572408510&&fr.compile.exit_code===1&&fr.compile.status==="FAIL"&&fr.diagnostics.length===6);
 ck("Original source and audit receipt correct",fr.compile.source_sha256===oldSpec.modules[0].source_sha256&&fr.compile.audit_source_sha256===E.audit.sha256&&fr.compile.log_sha256===E.compileLog.sha256);
 ck("Original intake CLOSED log1/archive0",fr.original_intake.log===1&&fr.original_intake.archive===0&&fr.original_intake.status==="CLOSED"&&loc.original_log_acquisitions===1&&loc.original_archive_acquisitions===0&&loc.author_provider_acquisitions===0&&loc.original_files_reacquired_from_provider===false&&loc.accepted_increment===0);
 ck("Original31 paths exactly24present7absent",fm.original_member_count===31&&fm.exact_original_files===24&&fm.explicit_absent_members===7&&Object.keys(fm.files).length===31&&Object.keys(fm.files).filter(x=>x.startsWith("original/")).length===24&&Object.keys(fm.files).filter(x=>!x.startsWith("original/")).length===7&&Object.keys(absent).length===7);
 for(const[path,p]of Object.entries(fm.files))pin("Original present manifest entry "+path,F["original-failure/"+path],p);
 for(const[path,record]of Object.entries(absent))ck("Explicit original absent "+path,record.path===path&&record.status==="ABSENT"&&!Object.hasOwn(F,"original-failure/original/"+path));
 ck("Every original evidence path classified once",allowlist.every(x=>Object.hasOwn(fm.files,"original/"+x.path)!==Object.hasOwn(absent,x.path)));
 ck("Actual original prepare/copy retained exactly",F["history/modes-original/ACTUAL_PREPARED_CONTROL.json"]===R.baseline_actual_control.raw&&F["history/modes-original/ACTUAL_FOUNDATION_COPY_RECEIPT.json"]===R.baseline_actual_copy.raw);
 ck("Actual original prepare file corroborates model",F["original-failure/original/r91-mirrored-four-nine-incoming-modes-prepare/packet/control.json"]===oldModel.raw&&F["original-failure/original/r91-mirrored-four-nine-incoming-modes-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"]===oldModel.receiptRaw);
 ck("SourceR1 remains unexecuted in proposal",K.original_failure.current_target_native_executions===0&&K.original_failure.accepted_increment===0&&K.source_inventory[0].r1_native_executions===0);
 pin("Retained author report pin",F["AUTHOR_CHECKS.json"],K.author_checks);
 const author=JSON.parse(F["AUTHOR_CHECKS.json"]);
 ck("Author data-only checks separate from this review",author.check_count===302&&author.checks.length===302&&author.checks.every(x=>x.pass===true)&&K.final_freeze_checks.check_count===382&&K.final_freeze_checks.status==="PASS_COMPLETE_FROZEN_PAYLOAD_TREE_AND_WORKFLOW");
 ck("Author harness history preserved without payload correction",K.author_harness_history.length===1&&K.author_harness_history[0].payload_correction===false&&typeof F[K.author_harness_history[0].program]==="string");

 findings.push(
 {topic:"Current exact proposal",finding:"All185 payload bodies, every manifest member 和 nested binary Git tree match the frozen3aba9ca3 subtree. The five proposal parts 和 five reconstruction parts are exact without separator insertion."},
 {topic:"Review roles",finding:"Direct authored the source repair, Support independently reviewed232+9, Verification authored the controller, 和 Support now reviews this complete retry. Root retains candidate binding, activation 和 original collection."},
 {topic:"Baseline retention",finding:"All126 original Modes payload bodies survive byte-for-byte in the current payload or designated history paths. This review does not treat the failed original proof as accepted."},
 {topic:"Seven complete recipes",finding:"Four preparer substitutions, one driver authority-map substitution, one data-model provenance substitution 和 one template-title change reconstruct the complete current texts forward 和 reverse. No undeclared production code change was found."},
 {topic:"Two source-review authorities",finding:"The preparer validates the exact current232+9 delta report plus the original Root187+19 whole-source review. Their roles remain distinct: the original report is not relabeled as covering the repaired source."},
 {topic:"Unchanged public theorem",finding:"Only the already reviewed five definitional change commands alter Lean proof bytes. The complete13-argument public type, full imported type example, endpoint name 和2853-byte audit remain unchanged; no source reproof occurred in this controller review."},
 {topic:"Source provenance staging",finding:"The current R1 packet/review 和 original packet/full review are all retained as staged provenance. Independent metadata checks bind the same imports/public type and actual current source/audit pins."},
 {topic:"Independent preparation model",finding:"The data-only staging model reproduces the actual9272-byte original control 和 proposed10035-byte R1 control exactly. The R1 staging set has17 members, with only Foundation object/trace copied and no preexisting new target object."},
 {topic:"Accepted dependency reuse",finding:"The complete accepted Foundation source/object/trace descriptor and original893-byte copy receipt are unchanged. No old compiler or checker process is authorized by the current controls."},
 {topic:"Strict payload boundary",finding:"Preparation requires the exact185-file frozen membership, fresh output, safe ordinary paths, assigned repository/branch, precise source-review chain and expected prepared-control hash. Root review/binding metadata must remain outside this payload."},
 {topic:"Protected implementation",finding:"The complete native helper, runtime hydrator, source policy, exporter and outcome writer remain byte-identical. Every driver function including main is unchanged; the driver only receives its four-authority constant update."},
 {topic:"Native contract",finding:"The686-byte compile/replay/full-audit span and2118-byte run_stage are unchanged. Fixed runtime/compiler/checker identities, warning-as-error, one thread, resource caps, same-object checks and file snapshots remain required."},
 {topic:"Exact full1 closure",finding:"Only the repaired Modes source and accepted Foundation enter the reachable project import closure. Exactly one full endpoint and three new native stages remain; unrelated historical sources are not staged for proof execution."},
 {topic:"Rendered workflow",finding:"The template changes only its title. Rendering additionally changes the manifest hash once and prepared-control hash three times, precisely on lines1,36,37,50. The final5436-byte workflow is bound independently; it does not retain the failed-parent manifest."},
 {topic:"Workflow execution order",finding:"The same dedicated branch, pinned actions, explicit bash, read-only contents/actions permissions and noncanceling concurrency remain. Preparation and prepare-only preflight precede one actual native pass; unchanged runtime hydration remains the only runtime archive request."},
 {topic:"Full original failure custody",finding:"All32 original custody files are retained exactly and compared with the independently cached genuine9f8 commit response. The original31-path evidence allowance remains24present/7absent, including absent object/replay/audit outputs."},
 {topic:"Failure interpretation",finding:"The actual original compile failed at six local-alias diagnostics. That failure remains distinct from the unexecuted R1 repair; no native success, resource improvement, new diagnostic location or accepted object is inferred."},
 {topic:"Evidence retention",finding:"The unchanged exporter retains31 bounded original paths with explicit ABSENT/OMITTED states, and the workflow always records outcomes and uploads complete result directories. No original provider log/artifact was reacquired by this review."},
 {topic:"Review recovery",finding:"Root's earlier controller reviewer had no surviving verdict after the global reset. Its workflow-harness correction is retained as history only. This report is a fresh complete independent result; reused E17 mechanics and immutable custody evidence are explicitly bound."},
 {topic:"Publication and native limits",finding:"This proposal has no candidate binding or current proof result. Root must independently check the actual candidate/tree/parents/installed workflow and fresh branch state before activation. No generated Python, Lean, checker, host, provider acquisition or ref mutation occurred here."}
 );
 return {
  schema:"p196-support-independent-modes-r1-controller-review-v1",status:"PASS_INDEPENDENT_COMPLETE_INACTIVE_R1_CONTROLLER_REVIEW",
  reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",source_author:"/root/direct196_frontier",source_independent_reviewer:"/root/support_witness_lean",
  packet:E.proposal,reconstruction_inputs:E.reconstruction,transfer:E.transfer,module:E.module,endpoints:[E.endpoint],scope:E.scope,
  source:E.source,audit:E.audit,source_packet:E.sourcePacket,source_independent_review:E.sourceReview,original_source_packet:E.originalSourcePacket,original_full_source_review:E.originalSourceReview,
  full_type_examples:row.type_examples,full_audit:audit,baseline:E.baseline,baseline_controller_review:E.baselineReview,baseline_actual_prepared_control:E.actualControl,baseline_actual_foundation_copy:E.copy,
  payload_file_count:185,payload_pins:pins,payload_tree:tree.root,computed_trees:tree.trees,tree_count:Object.keys(tree.trees).length,retained_baseline_files:retention.entries,
  directory:E.directory,branch:E.branch,workflow_path:E.workflowPath,workflow:E.workflow,workflow_delta:workflowDelta,manifest:E.manifest,
  prepared_control:E.prepared,prepared_control_full:currentModel.control,staged_files:currentModel.files,staged_file_count:Object.keys(currentModel.files).length,
  foundation_origin:P(F["FOUNDATION_ORIGIN.json"]),foundation_copy_receipt:E.copy,
  recipes:recipeEvidence,forwarded_controls:forward,reversed_controls:reverse,protected_bodies:protectedBodies,preserved_functions:preservedFunctions,native_stage_block:P(native),run_stage:P(topFunctions(engine).run_stage),
  export_allowlist:allowlist,original_failure:{commit:E.primary,tree:loc.tree,parents:loc.parents,original_candidate:E.failed_candidate,run:51934994232,job:160572408510,files:failurePins,manifest:E.failureManifest,report:E.failureReport,compile_log:E.compileLog,allowlist:31,present:24,absent:7,accepted_increment:0,original_log:1,original_archive:0,custody_closed:true},
  reused_immutable_custody_evidence:{review:E.reused_e17_review,reproduction:E.reused_e17_reproduction,commit_response:P(cachedCommit.content),new_provider_acquisition:false},
  proposed_primary_parent:E.primary,proposed_additional_commit_parents:[],candidate:null,actual_candidate_binding_performed:false,
  check_count:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,correction_requests:[],
  source_reproof_performed:false,author_program_executed:false,generated_python_executed:false,python_ast_executed:false,host_executed:false,native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,assignment_searches:0,
  artifact_placement:"Archive report/program/reproduction outside the strict185-file payload.",
  reviewer_harness_history:input.reviewer_history,
  limitations:[
   "Static controller review is not Lean acceptance or a performance result.",
   "No current candidate commit/ref was supplied or bound; Root owns final candidate validation and activation.",
   "The unchanged Python preparer and preflight must actually run before the new three-stage native gate.",
   "The source's exact five-command repair is covered by the preserved232+9 review; no new source review or accepted-proof execution occurred here.",
   "Original failure custody was read from immutable Git-held bytes and a previously independently verified commit response, not reacquired from the provider.",
   "Root's interrupted pre-reset reviewer has no surviving verdict and is not counted as an independent PASS."
  ]
 };
}
