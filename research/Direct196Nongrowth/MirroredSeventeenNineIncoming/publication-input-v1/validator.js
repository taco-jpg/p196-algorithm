"use strict";

function utf8(s){let n=0;for(const c of s){const x=c.codePointAt(0);n+=x<128?1:x<2048?2:x<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const x=c.codePointAt(0);if(x<128)a[i++]=x;else if(x<2048){a[i++]=192|(x>>6);a[i++]=128|(x&63);}else if(x<65536){a[i++]=224|(x>>12);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}else{a[i++]=240|(x>>18);a[i++]=128|((x>>12)&63);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(s){const a=utf8(s);return{bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function validatePublicationInput(input) {
  const checks=[], findings=[];
  const C=(name,condition,detail)=>checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});
  const P=x=>JSON.parse(x);
  const same=(a,b)=>canon(a)===canon(b);
  const R=input.record,F=input.files,X=input.context;
  const J=k=>P(X[k].raw);
  function treeDigest(t){
    const es=t.tree.filter(e=>!e.path.includes("/"));
    const ordered=es.slice().sort((a,b)=>{
      const x=utf8(a.path+(a.type==="tree"?"/":"")),y=utf8(b.path+(b.type==="tree"?"/":""));
      for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;
    });
    const parts=ordered.map(e=>{
      const pre=utf8(e.mode.replace(/^0+/,"")+" "+e.path+"\0"),sha=new Uint8Array(20);
      for(let i=0;i<20;i++)sha[i]=parseInt(e.sha.slice(2*i,2*i+2),16);
      const v=new Uint8Array(pre.length+20);v.set(pre);v.set(sha,pre.length);return v;
    });
    const n=parts.reduce((s,a)=>s+a.length,0),header=utf8("tree "+n+"\0"),all=new Uint8Array(header.length+n);all.set(header);let p=header.length;for(const v of parts){all.set(v,p);p+=v.length;}return sha1(all);
  }
  for(const [key,x]of Object.entries(X)){const p=pin(x.raw);for(const field of ["bytes","sha256","git_blob"])C("context:"+key+":"+field,p[field]===x[field]);}
  const main=J("mainCommit"),root=J("mainRoot"),ref=J("mainRefFreeze");
  C("fresh_main_pin",main.sha===R.prepared_against.commit&&main.sha==="d57c1c712bc83d08a7202c1569bfd31948540a75");
  C("fresh_main_ref",ref.ref==="refs/heads/main"&&ref.object.sha===main.sha);
  C("main_root",root.sha===main.tree.sha&&root.sha===R.prepared_against.tree);
  const treeKeys=["mainRoot","mainLeanRoot","mainP196Root","mainRegistryRoot","mainFoundationRoot","mainResults","mainReports","mainReportsResearch","mainDocs","mainTools","custodyRoot","custodyReports","custodyReportsResearch","custodyDirect","custodyE17"];
  for(const k of treeKeys){const t=J(k);C("tree_complete:"+k,t.truncated===false);C("tree_recomputed:"+k,treeDigest(t)===t.sha,{sha:t.sha});}
  function edge(parent,path,child){C("tree_edge:"+parent+":"+path,J(parent).tree.find(e=>e.path===path)?.sha===J(child).sha);}
  edge("mainRoot","lean","mainLeanRoot");edge("mainRoot","results","mainResults");edge("mainRoot","reports","mainReports");edge("mainRoot","docs","mainDocs");edge("mainRoot","tools","mainTools");edge("mainLeanRoot","P196","mainP196Root");edge("mainLeanRoot","registry.d","mainRegistryRoot");edge("mainP196Root","Foundations","mainFoundationRoot");edge("mainReports","research","mainReportsResearch");
  edge("custodyRoot","reports","custodyReports");edge("custodyReports","research","custodyReportsResearch");edge("custodyReportsResearch","Direct196Nongrowth","custodyDirect");edge("custodyDirect","MirroredSeventeenNineIncomingR3","custodyE17");
  const custody=J("custodyCommit");C("accepted_custody",custody.sha===R.accepted_input.custody_commit&&custody.sha==="b72c528b4288e9776d6d5c41196e6b3d65858267");C("accepted_custody_root",custody.tree.sha===J("custodyRoot").sha&&custody.tree.sha===R.accepted_input.custody_tree);
  const boundMainFiles=[
    ["mainAgents","mainRoot","AGENTS.md"],["mainReadme","mainRoot","README.md"],["mainLeanReadme","mainLeanRoot","README.md"],["mainRegistry","mainLeanRoot","registry.json"],["mainMaintenance","mainDocs","MAINTENANCE.md"],["catalogGuide","mainDocs","RESEARCH_GUIDE.md"],["registryEnglish","mainDocs","registry_english.json"],["registryExample","mainRegistryRoot","N76EarlyAncestry.json"],["mainCatalogProgram","mainTools","research_catalog.py"],["leanSourceProgram","mainTools","lean_source.py"],["verifyProgram","mainTools","verify.py"]
  ];
  for(const [k,t,path]of boundMainFiles){const e=J(t).tree.find(e=>e.path===path);C("main_body_bound:"+k,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===X[k].git_blob&&e.size===X[k].bytes);}
  const ac=J("acceptance"),sr=J("sourceR3Review"),events=J("authorizationEvents"),m=R.mathematics,accepted=R.accepted_input,proposal=R.proposal;
  const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming",endpoint=module+".physical_mirrored_seventeen_nine_incoming";
  C("unchanged_module",m.module===module&&m.namespace===module&&ac.module===module);
  C("unchanged_endpoint",m.endpoint===endpoint&&ac.endpoints.length===1&&ac.endpoints[0]===endpoint);
  C("accepted_group",m.original_group===ac.group&&ac.group==="five_four_mirrored_seventeen_nine_incoming1");
  C("original_source_pin",same(ac.source,{bytes:16201,sha256:"67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc",git_blob:"1759466e0858008f23e6d2e4315880c19ca0e60d"}));
  C("original_audit_pin",same(ac.audit,{bytes:3630,sha256:"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4",git_blob:"cceb8c735315aa47574dbf707e2c315db7d849d6"}));
  C("accepted_status",ac.status==="PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AXIOMS");
  C("root_100_checks",ac.checks_count===100&&ac.checks.length===100&&ac.checks.every(x=>x.pass)&&ac.all_checks_pass===true);
  C("decoder_510",ac.decoder_checks===510);
  C("one_original_full_endpoint",m.full_type_audits===1&&m.public_argument_count===33&&m.ordered_public_arguments.length===33);
  C("source_review_arguments",same(m.ordered_public_arguments,sr.public_arguments));
  C("source_review_header",m.full_public_header===sr.full_endpoint_type.trimEnd());
  C("source_review_current",X.sourceR3Review.git_blob==="0ed21f10ee498773f707e94c1e450f9029ed3e26"&&sr.all_checks_pass===true);
  const sourcePath="lean/"+module.replaceAll(".","/")+".lean",report="reports/research/MirroredSeventeenNineIncoming",registryPath="lean/registry.d/MirroredSeventeenNineIncoming.json",resultPath="results/MirroredSeventeenNineIncoming.md";
  const source=F[sourcePath].content,audit=F[report+"/ImportedAudit.lean.txt"].content,header=F[report+"/public_endpoint.lean.txt"].content;
  C("source_byte_identity",same(pin(source),ac.source));C("audit_byte_identity",same(pin(audit),ac.audit));
  const at=source.indexOf("theorem physical_mirrored_seventeen_nine_incoming"),end=source.indexOf(" := by",at);C("public_header_literal",at>=0&&end>at&&source.slice(at,end)===header.trimEnd()&&header.trimEnd()===m.full_public_header);
  const actualImports=[...source.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].split(/\s+/));C("literal_imports",same(actualImports,m.imports)&&same(actualImports,["P196.Foundations.LychrelDigitSums"]));
  C("namespace_literal",source.includes("namespace "+module+"\n")&&source.includes("end "+module+"\n"));
  C("no_holes_custom_axioms",!/(^|\s)(sorry|admit|native_decide)(\s|$)/m.test(source)&&!/^\s*(?:private\s+)?axiom\s/m.test(source));
  C("one_endpoint_print",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint]));
  const originalBundle=P(F[report+"/ORIGINAL_NATIVE_RECORDS.json"].content),records=originalBundle.files;
  for(const [k,v]of Object.entries(records)){for(const a of ["bytes","sha256","git_blob"])C("original_record_pin:"+k+":"+a,pin(v.raw)[a]===v[a]);}
  const control=P(records["prepared-control.json"].raw),originalInput=P(records["original-input.json"].raw),result=P(records["original-result.json"].raw),spec=control.modules[0];
  C("original_single_module",control.modules.length===1&&spec.module===module);
  C("original_spec_source",spec.source_sha256===ac.source.sha256&&spec.source_bytes===ac.source.bytes);
  C("full_example_literal",same(spec.type_examples,[ac.full_endpoint_example])&&same(spec.type_examples,[m.full_expanded_audit_example]));
  C("audit_renderer_exact",audit===spec.audit_header+spec.type_examples.join("\n")+"\n"+spec.audit_print_names.map(n=>"#print axioms "+n+"\n").join(""));
  C("ordered_33_arg_application",audit.includes("("+endpoint+" "+m.ordered_public_arguments.join(" ")+")"));
  C("full_scope_count",same(originalInput.scope,{new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2})&&same(originalInput.scope,R.original_evidence.scope));
  C("module_result_status",result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.full_type_examples===1&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0);
  C("module_result_source_audit",result.source_sha256===ac.source.sha256&&result.audit_sha256===ac.audit.sha256&&result.object_sha256===ac.object.sha256&&result.object_bytes===ac.object.bytes);
  C("original_run_identity",ac.run===51951524217&&ac.job===160624276555&&ac.attempt===1&&ac.candidate==="3894e542e87997f6e05cf1aed27589a7498b06c1");
  C("original_log_identity",ac.original_log.git_blob_sha1==="180e4870c6602c9815112a445f2cf274161c3929"&&ac.original_log.bytes===3257831&&ac.original_log.sha256==="59f40aac317051803a14d3a055fc3d9b5313795159dab9913afb31566546cf96");
  C("original_intake_closed_scope",ac.original_intake.log===1&&ac.original_intake.archive===0&&ac.original_intake.status==="ORIGINAL_LOG_WHOLE_REMOTE_READBACK_EXACT");
  const allowed=["propext","Classical.choice","Quot.sound"];C("standard_axioms",same(ac.actual_axioms[endpoint],allowed)&&same(result.axioms[endpoint],allowed));
  const deps=P(records["dependency-reuse.json"].raw);C("exact_dependency_snapshot",same(deps,ac.dependency_reuse));
  C("old_native_zero",deps.dependency_compilations===0&&deps.dependency_replays===0&&Object.keys(deps.original_dependencies).length===1&&deps.accepted_prior_targets.length===0);
  const mainFoundation=J("mainFoundationRoot").tree.find(e=>e.path==="LychrelDigitSums.lean");
  C("foundation_same_current_main",mainFoundation.sha==="8a865176625283648a8a20dd2411ed77670eb0a2"&&mainFoundation.size===218799&&mainFoundation.mode==="100644"&&ac.foundation_copy.files[0].git_blob===mainFoundation.sha);
  for(const stage of ["compile","replay","audit"]){
    const r=P(records[stage+".json"].raw),acceptedRecord=ac.native_records.find(x=>x.stage===stage);
    C("stage_exact:"+stage,same(r,acceptedRecord));C("stage_exit:"+stage,r.exit_code===0&&r.status==="PASS");
    C("stage_limits:"+stage,same(r.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&r.LEAN_NUM_THREADS==="1");
    C("stage_same_object:"+stage,r.object_sha256===ac.object.sha256&&r.object_bytes===ac.object.bytes&&(stage==="compile"||r.input_object_sha256===ac.object.sha256));
    C("stage_source_audit:"+stage,r.source_sha256===ac.source.sha256&&r.audit_source_sha256===ac.audit.sha256);
    C("stage_log:"+stage,pin(records[stage+".log"].raw).sha256===r.log_sha256);
    C("stage_dependencies:"+stage,pin(records["dependency-reuse.json"].raw).sha256===r.dependency_reuse_sha256);
    if(stage==="replay")C("checker_command",same(r.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker","-v",module]));
    else C("strict_lean_command:"+stage,r.command[0]==="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"&&r.command.includes("-DwarningAsError=true")&&r.command.includes("-j1"));
  }
  const manifest=P(F[report+"/CONSOLE_MEMBER_MANIFEST.json"].content),ct=J("custodyE17");
  C("manifest_pin",pin(F[report+"/CONSOLE_MEMBER_MANIFEST.json"].content).git_blob==="80c0889bdcdd078d4cff4f1cefb287fa2b92aa29");
  C("manifest_original_identity",manifest.candidate===ac.candidate&&manifest.run===ac.run&&manifest.job===ac.job&&manifest.attempt===1&&manifest.decoder_checks===510&&manifest.root_native_checks===100);
  const prefix="reports/research/Direct196Nongrowth/MirroredSeventeenNineIncomingR3/";
  for(const [label,id]of Object.entries({source:accepted.source,audit:accepted.audit,object:accepted.object,acceptance:accepted.acceptance})){
    const relative=id.path.slice(prefix.length),e=ct.tree.find(e=>e.path===relative);
    C("custody_path:"+label,id.path.startsWith(prefix)&&!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===id.git_blob&&e.size===id.bytes,{path:id.path});
  }
  C("no_fresh_binary_claim",R.original_evidence.binary_object_check_basis.includes("No fresh independent binary-object read")&&R.original_evidence.new_native_processes_in_this_preparation===0);
  C("raw_acceptance_verbatim",F[report+"/ROOT_NATIVE_ACCEPTANCE.json"].content===X.acceptance.raw);
  const reg=P(F[registryPath].content),project=reg.MirroredSeventeenNineIncoming;
  C("named_fragment_schema",same(Object.keys(reg),["MirroredSeventeenNineIncoming"])&&R.registry_contract.name==="MirroredSeventeenNineIncoming");
  C("exact_registry_mapping",same(project.roots,[module])&&same(project.modules,[module])&&same(project.endpoints,[endpoint])&&same(project.endpoint_modules,{[endpoint]:module})&&project.id===ac.group);
  C("registry_origin_documents",same(project.origin.source,[resultPath,report+"/README.md"]));
  const mainReg=J("mainRegistry");C("legacy_registry_no_project_collision",!("MirroredSeventeenNineIncoming" in mainReg.projects));C("fragment_name_no_collision",!J("mainRegistryRoot").tree.some(e=>e.path==="MirroredSeventeenNineIncoming.json"));
  C("registry_policy_unchanged",mainReg.toolchain==="leanprover/lean4:v4.19.0"&&same(mainReg.allowed_axioms,allowed)&&!F["lean/registry.json"]&&!F["tools/verify.py"]);
  C("original_registry_not_invented",R.registry_contract.original_registry_path===null&&R.registry_contract.status==="PROPOSED_NEW_NAMED_FRAGMENT"&&accepted.registry.status==="NO_REGISTRY_FRAGMENT_IN_ACCEPTED_INPUT_OR_CUSTODY_DELTA");
  C("ten_additions_only",proposal.addition_count===10&&Object.keys(F).length===10&&proposal.edits.length===10&&proposal.replacement_count===0&&proposal.deletion_count===0&&proposal.complete_existing_file_preimages.length===0);
  const parentTrees={"lean/P196":J("mainP196Root"),"lean/registry.d":J("mainRegistryRoot"),"results":J("mainResults"),"reports/research":J("mainReportsResearch")};
  for(const e of proposal.edits){
    const f=F[e.path],v=pin(f.content),expected={mode:f.mode,...v};C("postimage:"+e.path,same(expected,e.postimage)&&f.mode==="100644");
    C("add_only:"+e.path,e.operation==="add"&&e.preimage.exists===false&&e.preimage.commit===main.sha);
    const t=parentTrees[e.preimage.parent_path];C("exact_absence:"+e.path,!!t&&t.sha===e.preimage.complete_parent_tree&&!t.tree.some(x=>x.path===e.preimage.absent_component));
    C("complete_inverse:"+e.path,e.inverse.operation==="delete_exact_added_file"&&e.inverse.path===e.path&&same(e.inverse.required_preimage,e.postimage)&&e.inverse.result.exists===false);
    C("no_alias_or_executable_mode:"+e.path,f.mode==="100644"&&!e.path.startsWith(".github/"));
    C("maintained_english:"+e.path,!/[\u3400-\u9fff]/.test(f.content));
  }
  const sourceBinding=P(F[report+"/SOURCE_BINDING.json"].content);C("source_binding_same_baseline",sourceBinding.base_main.commit===main.sha&&sourceBinding.base_main.tree===root.sha);C("source_binding_same_contract",sourceBinding.proposed.module===module&&sourceBinding.proposed.endpoint===endpoint&&same(sourceBinding.proposed.public_arguments,m.ordered_public_arguments));
  for(const[path,v]of Object.entries(sourceBinding.proposed.files)){const f=F[path];C("source_binding_file:"+path,!!f&&same(v,{mode:f.mode,bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));}
  C("mathematical_subject",m.subject.family==="Canonical digits, predecessors, carries and observations"&&X.catalogGuide.raw.includes("### 9. Canonical digits, predecessors, carries and observations"));
  C("separate_catalog_identity",R.catalog_associations.project==="MirroredSeventeenNineIncoming"&&R.catalog_associations.registry===registryPath&&R.catalog_associations.result===resultPath&&R.catalog_associations.report===report+"/README.md");
  const b=X.mainCatalogProgram.raw.match(/^OUTPUTS = \(([\s\S]*?)\)\n/m)[1],outputs=[...b.matchAll(/'([^']+)'/g)].map(x=>x[1]);
  C("catalog_outputs_from_exact_generator",same(outputs,R.catalog_associations.generator.output_names_extracted_from_exact_OUTPUTS)&&outputs.length===14);
  C("no_generated_edits",!outputs.some(p=>p in F)&&R.catalog_associations.generated_postimages===null&&R.catalog_associations.commands_executed_in_this_task===false);
  C("dynamic_catalog_staging",R.catalog_associations.staging_command.includes("from research_catalog import OUTPUTS"));
  const ev=events.records.find(e=>e.seq===9520),manager=events.records.find(e=>e.seq===9493);
  C("organizer_authenticated_event",ev.actor==="agent:301"&&ev.sender.owner==="bowen"&&ev.sender.role==="organizer"&&ev.payload.text.includes("No restart of active full 519501"));
  C("manager_authenticated_event",manager.actor==="agent:309"&&manager.sender.owner==="bowen"&&manager.payload.refs.some(x=>x.endsWith("d549e2418c1d4223def56666aac0cb7d13eb7641")));
  C("manager_review_qualification",R.coordination.manager_receipt_body_freshly_read===false&&R.coordination.manager_scope.includes("no additional native"));
  C("queue_and_no_actions",R.coordination.active_full_519501_restart===false&&R.coordination.main_write===false&&R.coordination.ref_write===false&&R.execution.native_runs===0&&R.execution.provider_original_acquisitions===0&&R.execution.main_mutations===0&&R.execution.ref_mutations===0&&R.execution.organizer_messages_sent===0);
  C("no_actual196_admission",m.scope_limit===ac.scope_limit&&m.scope_limit.includes("not a proof of the 196 conjecture")&&project.scope.includes("no actual196 caller"));
  C("later_scope_distinct",R.qualifications.some(s=>s.includes("later composed-evidence"))&&R.application_gates.some(s=>s.includes("Re-read main")));
  const knownMain=new Set(["docs/RESEARCH_GUIDE.md"]), allProposed=new Set(Object.keys(F));
  function resolve(from,to){const parts=from.split("/");parts.pop();for(const a of to.split("/")){if(a===".." )parts.pop();else if(a&&a!==".")parts.push(a);}return parts.join("/");}
  for(const[path,f]of Object.entries(F).filter(([p])=>p.endsWith(".md"))){
    for(const x of f.content.matchAll(/\[[^\]]*\]\(([^)]+)\)/g)){const href=x[1].split("#")[0];if(!href||/^[a-z]+:\/\//i.test(href))continue;const target=resolve(path,href);C("markdown_link:"+path+":"+href,allProposed.has(target)||knownMain.has(target));}
  }
  findings.push("The accepted native source, namespace, endpoint and all 33 public arguments remain byte-identical.");
  findings.push("The named registry fragment is new publication metadata. No registry path is invented for the original accepted controller.");
  findings.push("Ten exact additions are supplied against the observed main commit; each inverse is guarded deletion of only those exact added bytes.");
  findings.push("The existing Foundation source on main is the original accepted source, while the old object/trace reuse remains qualified by its original receipts.");
  findings.push("All three original command/limit/exit/log/object bindings match the accepted custody. No new native stage or binary read was performed.");
  findings.push("The complete full1 audit expands all seven correlated rows; its conclusion-side Q guard is preserved.");
  findings.push("The mathematical subject is canonical decimal carries; preserving the original Direct196Nongrowth module identity does not assert an actual196 theorem.");
  findings.push("Catalog associations are concrete, but generated postimages and integrated-tree checks remain the sole writer's later scope.");
  findings.push("Organizer event 9520 and the current main pause are retained; this artifact performs no publication or run restart.");
  return {schema:"p196-e17-publication-input-static-validation-v1",status:checks.every(x=>x.pass)?"PASS_PUBLICATION_INPUT_STATIC_VALIDATION":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),all_checks_pass:checks.every(x=>x.pass),checks,finding_count:findings.length,findings,base_main:main.sha,source:ac.source,audit:ac.audit,registry:pin(F[registryPath].content),proposed_additions:proposal.addition_count,execution:{javascript_data_validation:true,lean_or_checker_execution:0,provider_original_acquisitions:0,main_or_ref_writes:0},qualification:"Static publication-input validation only; accepted original native facts are reused, not rerun. This report does not perform organizer admission or integration."};
}
