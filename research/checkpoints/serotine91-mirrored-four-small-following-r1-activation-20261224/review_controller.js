
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function reviewFourSmallR1Controller(inputs) {
 const checks=[],findings=[],cache=new Map(),body=x=>typeof x==="string"?x:x.content;
 const P=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,p);return p;};
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>stable(a)===stable(b),json=JSON.parse,serial=x=>JSON.stringify(x,null,2)+"\n";
 const ck=(id,yes,evidence)=>{checks.push({id,passed:!!yes,...(evidence===undefined?{}:{evidence})});if(!yes)throw Error("Independent controller check: "+id+" "+JSON.stringify(evidence??null));};
 const same=(id,a,b)=>ck(id,eq(a,b),typeof a==="string"&&typeof b==="string"?{actual:P(a),expected:P(b)}:undefined);
 const pin=(id,s,p)=>{const q=P(s);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==undefined)ck(id+":"+k,q[k]===p[k],{actual:q[k],expected:p[k]});return q;};
 const has=(id,s,t)=>ck(id,s.includes(t),{literal:t.length<280?t:P(t)});
 const no=(id,s,re)=>ck(id,!re.test(s),{pattern:String(re)});
 const packet=json(inputs.proposalRaw),base=json(inputs.baselineRaw),files=p=>Object.fromEntries(Object.entries(p.files).map(([k,v])=>[k,body(v)])),F=files(packet),BF=files(base);
 const sourcePacket=json(inputs.sourcePacketRaw),SF=files(sourcePacket),rootReview=json(inputs.sourceReviewRaw),oldReview=json(inputs.originalSourceReviewRaw),priorReview=json(inputs.priorControllerReviewRaw);
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing",short="ElevenFiveFourMirroredFourSmallFollowing",foundation="P196.Foundations.LychrelDigitSums",target="targets/"+short+"/";
 const spec=json(F["input.json"]),row=spec.modules[0],meta=json(F[target+"ENDPOINTS.json"]),manifest=json(F["payload_manifest.json"]),derivation=json(F["CONTROLLER_DERIVATION.json"]),retention=json(F["BASELINE_RETENTION.json"]),facts=json(F["BUILD_FACTS.json"]),origin=json(F["FOUNDATION_ORIGIN.json"]),baseSpec=json(BF["input.json"]),oldMeta=json(BF[target+"ENDPOINTS.json"]);
 const source=F["sources/"+short+".lean.txt"],audit=F["audits/"+short+".lean.txt"],prep=F["prepare_four_small.py"],driver=F["mirrored_four_small_gate.py"],engine=F["successor_gate.py"];
 const scope={new_module_count:1,new_endpoint_count:3,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2};
 const proposalPin=pin("proposal",inputs.proposalRaw,{bytes:2375363,sha256:"64eddd93a5fd0c824b5c38a49cb5b9751bc99923a515215d7f32377ce52ab96b",git_blob:"8290e38cebe6e54a7140b825ba2176ddd35ad057"});
 pin("baseline",inputs.baselineRaw,{bytes:560955,sha256:"e1cb5bf2bcb72504f13adb3de5b43fed6cfa45701a02a9eef026e157ca8b8645",git_blob:"6eba886bd5fba832e3a9747f74e1133aca5adc94"});
 pin("prior-independent-controller-report",inputs.priorControllerReviewRaw,{bytes:149322,sha256:"e5307424c990924952cd90cb073e19f6cf2601b253318669b74761ebaae1ccca",git_blob:"9fe6852ce4206d594de1cb9703c3d766ceb51d44"});
 pin("Root-R1-source-report",inputs.sourceReviewRaw,{bytes:16850,sha256:"5aadb1f72bc6fab7e52a21a668a3ea7f09a1de1db6f8828635439fb2cf50c841",git_blob:"b26a7efd00de3aaac34c852ade35bc49313d03a9"});
 pin("R1-source-packet",inputs.sourcePacketRaw,{bytes:576235,sha256:"e7816d16f27764b01964367ea906ad6ca7c880d118e68f42ddfbc6a65b260586",git_blob:"32e72832f2428b3faef9a7eb6c128faf2f9e5e34"});
 pin("original-full3-source-report",inputs.originalSourceReviewRaw,{bytes:31379,sha256:"e224d01020ea139329a3e7aec99f8ddf08a1d16aae6aa5755a20d78c8aae4873",git_blob:"4b4399da32e84ac16b9fe3d6f30a6e940da9e23d"});
 for(const [name,s]of [["proposal",packet.scope],["input",spec.scope],["facts",facts.scope],["derivation",derivation.scope]])same("scope:"+name,s,scope);
 same("repository",packet.repository,"taco-jpg/p196-algorithm");
 same("directory",packet.directory,"research/checkpoints/serotine91-mirrored-four-small-following-r1-verification-20261224");
 same("branch",packet.branch,"research/serotine91-mirrored-four-small-following-r1-verify-20261224");
 same("workflow-path",packet.workflow_path,".github/workflows/serotine91-mirrored-four-small-following-r1.yml");
 same("primary-parent",packet.proposed_primary_parent,"362b41db38326f9011aa86871f7c6d77d09f7e6e");
 same("additional-parents",packet.proposed_additional_commit_parents,[]);
 same("candidate-inactive",packet.candidate,null);
 for(const k of ["branch_created","workflow_installed","activated","host_executed","python_ast_executed","generated_controller_executed"])same("inactive:"+k,packet[k],false);
 for(const k of ["native_executions","old_native_executions","provider_proof_archives_acquired","provider_log_acquisitions"])same("no-execution:"+k,packet[k],0);
 same("author-role",packet.controller_author,"/root/verification_route");same("source-author",packet.source_author,"/root/direct196_frontier");same("source-reviewer",packet.source_independent_reviewer,"/root");
 same("root-owns-final",packet.activation_and_original_custody_owner,"/root");
 same("independent-review-required",packet.independent_controller_review_required,true);same("no-self-review-claim",packet.independent_controller_review,null);
 for(const k of ["directory","branch","workflow_path","driver","preparer"])same("facts:"+k,facts[k],packet[k]);
 same("payload-count",Object.keys(F).length,98);same("declared-payload-count",packet.payload_file_count,98);
 const payloadPins={};
 for(const [n,s]of Object.entries(F)){
  ck("safe-path:"+n,/^[A-Za-z0-9._/-]+$/.test(n)&&!n.startsWith("/")&&!n.split("/").some(x=>!x||x==="."||x===".."));
  payloadPins[n]=pin("payload:"+n,s,packet.files[n]);
 }
 pin("manifest",F["payload_manifest.json"],packet.manifest);
 same("manifest-schema",manifest.schema,"p196-mirrored-four-small-r1-payload-v1");
 same("strict-manifest-members",Object.keys(manifest.files).sort(),Object.keys(F).filter(n=>n!=="payload_manifest.json").sort());
 for(const [n,p]of Object.entries(manifest.files))same("manifest-file:"+n,p,{bytes:payloadPins[n].bytes,sha256:payloadPins[n].sha256});
 const dirs=new Map([["",new Map()]]);
 for(const n of Object.keys(F)){
  const a=n.split("/");let dir="";
  for(let j=0;j<a.length-1;j++){const child=dir?dir+"/"+a[j]:a[j];if(!dirs.has(child))dirs.set(child,new Map());dirs.get(dir).set(a[j],{name:a[j],type:"tree",path:child});dir=child;}
  dirs.get(dir).set(a.at(-1),{name:a.at(-1),type:"blob",sha:payloadPins[n].git_blob});
 }
 const computedTrees={},hexBytes=s=>Array.from({length:s.length/2},(_,i)=>parseInt(s.slice(i*2,i*2+2),16));
 const treeAt=dir=>{const entries=[...dirs.get(dir).values()].map(e=>({name:e.name,type:e.type,sha:e.type==="tree"?treeAt(e.path):e.sha}));
 entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const bytes=[];for(const e of entries)bytes.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),...hexBytes(e.sha));
 const sha=sha1(Uint8Array.from([...utf8("tree "+bytes.length+"\0"),...bytes]));computedTrees[dir]={sha,entries};return sha;};
 const tree=treeAt("");same("reconstructed-payload-tree",tree,"9bb118bdac678569a8be6991b0da019f3cadd490");same("declared-tree",packet.computed_payload_tree,tree);
 same("whole-tree-directory-list",Object.keys(computedTrees).sort(),Object.keys(packet.computed_trees).sort());
 for(const [n,t]of Object.entries(computedTrees))same("complete-tree:"+n,t,packet.computed_trees[n]);
 same("retained-baseline-pin",retention.baseline,P(inputs.baselineRaw));same("proposal-baseline-pin",packet.baseline,P(inputs.baselineRaw));same("baseline-history-count",Object.keys(retention.files).length,30);
 same("baseline-file-list",Object.keys(retention.files).sort(),Object.keys(BF).sort());
 for(const [n,s]of Object.entries(BF)){
  const destination=retention.files[n].destination;same("history-destination:"+n,destination,"history/original-controller/"+n);
  same("baseline-whole-body:"+n,F[destination],s);pin("baseline-retention-pin:"+n,s,retention.files[n]);pin("baseline-declared-pin:"+n,s,base.files[n]);
 }
 same("prior-controller-report-raw",F["history/original-controller-review.json"],inputs.priorControllerReviewRaw);
 same("prior-controller-packet",priorReview.packet,P(inputs.baselineRaw));same("prior-controller-status",priorReview.status,"PASS_INDEPENDENT_CONTROLLER_READY_FOR_ROOT_BINDING_NO_NATIVE");
 same("prior-controller-900-checks",priorReview.checks_passed,900);same("prior-controller-check-array",priorReview.checks.length,900);ck("prior-controller-checks-pass",priorReview.checks.every(x=>x.passed===true));
 same("prior-controller-18-findings",priorReview.findings_count,18);same("prior-controller-no-correction",priorReview.correction_requests,[]);
 same("prior-controller-scope",priorReview.scope,scope);same("prior-controller-tree",priorReview.payload_tree,base.computed_payload_tree);
 same("source-packet-direct-authority",F[target+"SOURCE_PACKET.json"],inputs.sourcePacketRaw);same("source-review-direct-authority",F[target+"support_source_review.json"],inputs.sourceReviewRaw);
 same("original-review-direct-authority",F[target+"original_full_source_review.json"],inputs.originalSourceReviewRaw);
 same("source-current",source,SF[short+".lean.txt"]);same("audit-current",audit,SF["ImportedAudit.lean.txt"]);same("metadata-current",F[target+"ENDPOINTS.json"],SF["ENDPOINTS.json"]);
 pin("source-current-pin",source,rootReview.source);pin("audit-current-pin",audit,rootReview.audit);
 same("source-packet-review-bound",rootReview.packet,P(inputs.sourcePacketRaw));
 const originalPacketRaw=SF["history/ORIGINAL_SOURCE_PACKET.json"],originalPacket=json(originalPacketRaw),OF=files(originalPacket),originalSource=OF[short+".lean.txt"];
 same("original-packet-retained",originalPacketRaw,BF[target+"SOURCE_PACKET.json"]);
 same("original-review-retained-twice",SF["history/root_source_review.json"],inputs.originalSourceReviewRaw);
 same("original-source-history",originalSource,BF["sources/"+short+".lean.txt"]);same("original-audit-unchanged",audit,OF["ImportedAudit.lean.txt"]);same("baseline-audit-unchanged",audit,BF["audits/"+short+".lean.txt"]);
 same("current-review-status",rootReview.status,"PASS_SOURCE_DELTA_NATIVE_PENDING");same("current-review-author",rootReview.source_author,packet.source_author);same("current-review-reviewer",rootReview.reviewer,"/root");
 same("current-review-count",rootReview.check_count,152);same("current-review-array",rootReview.checks.length,152);ck("all-current-review-checks",rootReview.checks.every(x=>x.pass===true));
 same("current-review-findings",rootReview.mathematical_finding_count,9);same("current-review-finding-array",rootReview.mathematical_findings.length,9);
 same("current-review-corrections",rootReview.requested_source_corrections,[]);
 for(const k of ["native_executions","old_native_executions","original_provider_acquisitions"])same("current-review-no-execution:"+k,rootReview[k],0);
 same("current-review-failure-custody",rootReview.original_failure_custody,packet.proposed_primary_parent);
 same("current-review-old-source",rootReview.original_source,P(originalSource));same("current-review-old-authority",rootReview.original_independent_review,P(inputs.originalSourceReviewRaw));
 same("old-source-review-status",oldReview.status,"PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING");same("old-source-review-count",oldReview.checks_passed,206);same("old-source-review-checks",oldReview.checks.length,206);ck("old-source-review-passed",oldReview.checks.every(x=>x.passed===true));
 same("old-source-review-findings",oldReview.mathematical_findings,22);same("old-source-review-corrections",oldReview.source_corrections_requested,[]);
 same("old-source-review-native",oldReview.native_executions,0);same("old-source-review-old-native",oldReview.old_native_executions,0);
 same("old-review-source-pin",oldReview.source,P(originalSource));same("old-review-audit-pin",oldReview.audit,P(audit));
 same("single-target",spec.modules.map(r=>r.module),[module]);same("current-input-schema",spec.schema,"p196-r91-mirrored-four-small-r1-input-v1");same("input-branch",spec.expected_branch,packet.branch);
 same("input-status",spec.status,"READY_WITH_EXACT_ACCEPTED_FOUNDATION");same("only-Foundation",Object.keys(spec.dependencies),[foundation]);same("source-import-list",row.imports,[foundation]);same("no-invented-source-commit",row.original_source_commit,null);
 same("all-source-authorities",spec.source_origins,packet.source_authorities);same("row-authority",row.source_origin,packet.source_authorities[module]);
 for(const [key,want]of Object.entries({packet_blob:P(inputs.sourcePacketRaw).git_blob,review_blob:P(inputs.sourceReviewRaw).git_blob,original_packet_blob:P(originalPacketRaw).git_blob,original_review_blob:P(inputs.originalSourceReviewRaw).git_blob,source_blob:P(source).git_blob,audit_blob:P(audit).git_blob,source_owner_commit:null,original_failure_carrier:packet.proposed_primary_parent}))same("authority:"+key,row.source_origin[key],want);
 for(const kind of ["source","audit"]){const p=P(kind==="source"?source:audit);same("row-bytes:"+kind,row[kind+"_bytes"],p.bytes);same("row-sha:"+kind,row[kind+"_sha256"],p.sha256);}
 for(const k of ["module","endpoints","audit_header","type_examples","audit_layout"]){same("row-meta:"+k,row[k],meta[k]);same("old-types-unchanged:"+k,meta[k],oldMeta[k]);}
 same("Root-current-endpoints",rootReview.endpoints,row.endpoints);same("Root-old-endpoints",oldReview.endpoints,row.endpoints);same("Root-old-full-types",oldReview.complete_public_types,row.type_examples);
 same("full3-count",row.endpoints.length,3);same("full3-examples",row.type_examples.length,3);same("distinct-endpoints",new Set(row.endpoints).size,3);same("full-axiom-order",row.audit_print_names,row.endpoints);same("batched-audit-layout",row.audit_layout,"batched");
 same("complete-imported-audit-render",row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join(""),audit);
 same("example-count",(audit.match(/^example(?:\s|:|$)/gm)||[]).length,3);same("query-order",[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),row.endpoints);
 function stripLean(s){let out="",i=0,d=0;while(i<s.length){if(d){if(s.startsWith("/-",i)){d++;i+=2;}else if(s.startsWith("-/",i)){d--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.startsWith("/-",i)){d=1;i+=2;}else if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n")i++;}else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}}else out+=s[i++];}if(d)throw Error("Unclosed Lean comment");return out;}
 const imports=s=>[...stripLean(s).matchAll(/^\s*import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 same("source-literal-imports",imports(source),[foundation]);same("audit-literal-imports",imports(audit),[module]);
 for(const [kind,s]of [["source",source],["audit",audit]]){
  const clean=stripLean(s);no("source-policy:"+kind,clean,/(^|[^\w.'])(sorry|admit|native_decide|axiom|unsafe|run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab)(?![\w'])|#eval|@\[\s*extern|set_option\s+debug\./m);
  for(const setting of ["autoImplicit false","Elab.async false","maxHeartbeats 4000000","maxRecDepth 100000"])has("fixed-source-option:"+kind+":"+setting,clean,"set_option "+setting);
 }

 same("recipe-count",derivation.recipes.length,24);
 const groups=[
  {file:"prepare_four_small.py",start:0,end:9,prefix:"prepare "},
  {file:"mirrored_four_small_gate.py",start:9,end:12,prefix:"driver "},
  {file:"workflow.template.yml",start:12,end:19,prefix:"workflow "},
  {file:"export_console_evidence.py",start:19,end:21,prefix:"exporter "},
  {file:"save_job_outcomes.py",start:21,end:22,prefix:"recorder "},
  {file:"reproduce_preparation.js",start:22,end:24,prefix:"preparation model "}
 ];
 const recipeEvidence=[];
 for(const g of groups){
  let current=BF[g.file];ck("baseline-control-present:"+g.file,typeof current==="string");const stages=[];
  for(let j=g.start;j<g.end;j++){
   const r=derivation.recipes[j];ck("recipe-group:"+j,r.label.startsWith(g.prefix));
   ck("nonempty-recipe:"+j,typeof r.before==="string"&&r.before.length>0&&typeof r.after==="string"&&r.after.length>0);
   const offsets=[];let at=0;while(true){at=current.indexOf(r.before,at);if(at<0)break;offsets.push(at);at+=r.before.length;}
   same("recipe-exact-count:"+j,offsets.length,r.count);
   const before=current;current=current.split(r.before).join(r.after);stages.push({j,r,offsets,before,after:current});
   recipeEvidence.push({index:j,file:g.file,label:r.label,count:offsets.length,before:P(r.before),after:P(r.after)});
  }
  same("complete-forward:"+g.file,current,F[g.file]);
  for(const z of stages.slice().reverse()){
   const delta=z.r.after.length-z.r.before.length;
   for(let j=z.offsets.length-1;j>=0;j--){const at=z.offsets[j]+j*delta;same("inverse-selected-span:"+g.file+":"+z.j+":"+j,current.slice(at,at+z.r.after.length),z.r.after);current=current.slice(0,at)+z.r.before+current.slice(at+z.r.after.length);}
   same("inverse-intermediate:"+g.file+":"+z.j,current,z.before);
  }
  same("entire-inverse:"+g.file,current,BF[g.file]);
 }
 function pySpans(s){
  const matches=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};
  for(let j=0;j<matches.length;j++){let piece=s.slice(matches[j].index,j+1<matches.length?matches[j+1].index:s.length);const guard=piece.indexOf("\nif __name__");if(guard>=0)piece=piece.slice(0,guard);out[matches[j][1]]=piece.replace(/\s+$/,"")+"\n";}
  return out;
 }
 const preservedFunctions=[];
 for(const file of ["prepare_four_small.py","mirrored_four_small_gate.py","export_console_evidence.py"]){
  const a=pySpans(BF[file]),b=pySpans(F[file]);same("function-names:"+file,Object.keys(a),Object.keys(b));
  for(const name of Object.keys(a)){
   if(name==="main"&&(file==="prepare_four_small.py"||file==="mirrored_four_small_gate.py"))continue;
   same("whole-unchanged-function:"+file+":"+name,b[name],a[name]);preservedFunctions.push({file,function:name,pin:P(b[name])});
  }
 }
 same("driver-main-only-control-schema",pySpans(driver).main.replace('"p196-r91-mirrored-four-small-r1-control-v1"','"p196-r91-mirrored-four-small-control-v1"'),pySpans(BF["mirrored_four_small_gate.py"]).main);
 for(const n of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","history/BASELINE_IDENTITY.json","history/BASELINE_ROOT_ACCEPTANCE.json"]){
  same("whole-unchanged:"+n,F[n],BF[n]);
 }
 for(const n of Object.keys(BF).filter(n=>n.startsWith("history/baseline-controls/")))same("older-control-history:"+n,F[n],BF[n]);
 const loop=s=>{const a=s.indexOf("        for index, row in enumerate(rows):\n"),b=s.indexOf("        h.require(h.NATIVE_PROCESSES ==",a);if(a<0||b<a)throw Error("Missing native loop");return s.slice(a,b);};
 same("whole-native-module-loop",loop(driver),loop(BF["mirrored_four_small_gate.py"]));
 const calls=s=>{const a=s.indexOf('            records.append(h.run_stage("compile",'),b=s.indexOf('            axioms = ',a);if(a<0||b<a)throw Error("Missing native calls");return s.slice(a,b);};
 same("whole-three-native-calls",calls(driver),calls(BF["mirrored_four_small_gate.py"]));pin("686-byte-native-span",calls(driver),packet.preserved_native.driver_compile_replay_audit_span);
 same("only-three-new-stage-call-sites",(driver.match(/h\.run_stage\(/g)||[]).length,3);
 pin("whole-stage-helper",engine,packet.preserved_native.whole_successor);
 pin("whole-runtime-hydrator",F["consumer_runtime_hydrate.py"],packet.preserved_native.whole_runtime_hydrator);
 pin("whole-lexical-policy",F["lean_source.py"],packet.preserved_native.whole_source_policy);
 pin("exact-run-stage-function",pySpans(engine).run_stage,packet.preserved_native.run_stage_function);
 same("run-stage-known-identity",P(pySpans(engine).run_stage),{bytes:2118,sha256:"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2",git_blob:"3c2e6b3470bc02babcb41ac9e3ed7653fb22d9a7"});
 for(const [id,literal]of [
 ["memory","MEMORY = 8 * 1024**3"],["seconds","SECONDS = 1200"],
 ["axioms","ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}"],
 ["complete-axiom-output","require(not AXIOMS.sub('', text).strip(), 'Unexpected imported audit output')"],
 ["exact-endpoint-audits","len(found) == len(expected) == len(parsed) and set(parsed) == set(expected)"],
 ["receipt","save(args.output / 'evidence' / (stage + '.json'), record)"],
 ["replay-object","require(record.get('input_object_sha256') == record.get('object_sha256'), 'Object changed during ' + stage)"]
 ])has("unchanged-engine:"+id,engine,literal);
 for(const [id,literal]of [
 ["scope",'h.require(h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required")'],
 ["new-object",'h.require(not obj.exists(), "New target object must be absent")'],
 ["old-zero",'control["dependency_compilations"] == control["dependency_replays"] == 0'],
 ["closure",'and len(closure) == 2, "Exact one-new/one-old reachable closure differs")'],
 ["strict-members",'actual != set(control["files"]) | {"control.json"}'],
 ["one-thread",'LEAN_NUM_THREADS="1"'],
 ["compile",'[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]'],
 ["replay",'[checker, "-v", current]'],
 ["audit",'[compiler, "-DwarningAsError=true", "-j1", str(audit)]'],
 ["snapshot",'snapshots[str(obj)] = object_hash'],
 ["same-object",'h.require(digest(obj) == object_hash, "Target object changed between proof stages")'],
 ["zero-preflight",'"native_processes": 0, "accepted_modules": []'],
 ["branch",'and os.environ.get("GITHUB_REF_NAME") == BRANCH'],
 ["fresh-output",'h.require(not output.exists(), "Each attempt needs a fresh output directory")'],
 ["original-source-commit-null",'and row["original_source_commit"] is None'],
 ["new-no-object",'h.require(not (packet / rel).with_suffix(".olean").exists(), "New object present before execution")']
 ])has("driver-guard:"+id,driver,literal);
 no("no-other-engine-native-entry",driver,/\bh\.(?:execute|main|legacy_inputs|validate_basic|validate_original|target_inputs)\(/);
 for(const [id,literal]of [
 ["strict-payload","==set(manifest['files'])|{'payload_manifest.json'}"],
 ["branch-repository","os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY"],
 ["fixed-source-authority","==AUTHORITIES[row['module']][:2]"],
 ["fixed-old-authority","==AUTHORITIES[row['module']][2:]"],
 ["delta-status","review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING'"],
 ["delta-checks","review['check_count']==152 and len(review['checks'])==152 and all(item['pass'] is True for item in review['checks'])"],
 ["delta-packet","review['packet']==pin(raw_packet)"],
 ["delta-old-source","review['original_source']==pin(original_source)"],
 ["delta-old-review","review['original_independent_review']==pin(original_review_raw)"],
 ["old-full-types","original_review['complete_public_types']==row['type_examples']"],
 ["old-audit","require(original_audit==audit,"],
 ["current-full-types","require(row[key]==metadata[key]"],
 ["all-audit-examples","len(row['endpoints'])==len(row['type_examples'])==3"],
 ["copy-hash","require(pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}"],
 ["exclusive-output","with path.open('xb') as f: f.write(raw)"],
 ["no-redirect","class NoRedirect(urllib.request.HTTPRedirectHandler):"],
 ["source-policy","engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])"],
 ["zero-native-before","require(engine.NATIVE_PROCESSES==0,"]
 ])has("preparer-guard:"+id,prep,literal);
 no("no-preparer-native",prep,/\b(?:subprocess|Popen|os\.system|run_stage|execve|execv)\b/);
 same("Foundation-descriptor-whole",F["FOUNDATION_ORIGIN.json"],BF["FOUNDATION_ORIGIN.json"]);
 same("dependency-descriptors",spec.dependencies,baseSpec.dependencies);same("accepted-Foundation-identity",origin.accepted_identity,spec.dependencies[foundation]);
 same("original-carrier",origin.carrier,"17b2cf7b36f12dc5536cda75ca7510ac842755c3");
 for(const [suffix,key]of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
  const d=origin.material[suffix];same("original-object-carrier:"+suffix,d.commit,origin.carrier);same("original-object-path:"+suffix,d.path,origin.original_report_root+"/actual-files/P196/Foundations/LychrelDigitSums"+suffix);same("original-object-sha:"+suffix,d.sha256,origin.accepted_identity[key]);same("original-encoding:"+suffix,d.encoding,"raw");
 }
 pin("held-Foundation-source",inputs.foundationRaw,origin.material[".lean"]);same("Foundation-no-project-imports",imports(inputs.foundationRaw).filter(x=>x.startsWith("P196.")),[]);
 for(const k of ["toolchain","checker_commit","runtime"])same("entire-runtime-binding:"+k,spec[k],baseSpec[k]);
 same("toolchain-fixed",spec.toolchain,"leanprover/lean4:v4.19.0");
 same("compiler-fixed",spec.runtime.lean_sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 same("checker-fixed",spec.runtime.checker_sha256,"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 function prepareModel(files,input,schema,r1){
  const staged={},rawStaged={},stage=(n,v)=>{if(Object.hasOwn(staged,n))throw Error("Repeated staged path");const p=typeof v==="string"?P(v):v;staged[n]={bytes:p.bytes,sha256:p.sha256};if(typeof v==="string")rawStaged[n]=v;};
  for(const n of ["mirrored_four_small_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])stage(n,files[n]);
  for(const row of input.modules){const short=row.module.split(".").at(-1);stage("work/"+row.module.replaceAll(".","/")+".lean",files["sources/"+short+".lean.txt"]);stage(row.audit_path,files[row.audit_path]);for(const n of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json",...(r1?["original_full_source_review.json"]:[])])stage("provenance/targets/"+short+"/"+n,files["targets/"+short+"/"+n]);}
  const o=json(files["FOUNDATION_ORIGIN.json"]),copied=[];
  for(const suffix of [".lean",".olean",".trace"]){const p=o.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,p);copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
  for(const n of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+n,files[n]);
  const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:o.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0},receiptRaw=serial(receipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
  const sorted=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]])),control={schema,status:input.status,modules:input.modules,dependencies:input.dependencies,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files:sorted},raw=serial(control);
  return{control,raw,pin:P(raw),staged:sorted,rawStaged,receipt,receiptRaw,receiptPin:P(receiptRaw)};
 }
 const prepared=prepareModel(F,spec,"p196-r91-mirrored-four-small-r1-control-v1",true),basePrepared=prepareModel(BF,baseSpec,"p196-r91-mirrored-four-small-control-v1",false);
 same("whole-prepared-control",prepared.raw,packet.expected_prepared_control.content);pin("prepared-control-pin",prepared.raw,packet.expected_prepared_control);
 same("staged-count",Object.keys(prepared.staged).length,16);same("old-staged-count",Object.keys(basePrepared.staged).length,15);
 same("baseline-prepared-control",basePrepared.raw,base.expected_prepared_control.content);pin("baseline-control-pin",basePrepared.raw,packet.baseline_original_prepared_control);
 for(const [n,p]of Object.entries(prepared.staged))same("staged-file:"+n,p,json(packet.expected_prepared_control.content).files[n]);
 same("same-Foundation-receipt",prepared.receiptRaw,basePrepared.receiptRaw);
 same("only-old-object",Object.keys(prepared.staged).filter(n=>n.endsWith(".olean")),["work/P196/Foundations/LychrelDigitSums.olean"]);same("only-old-trace",Object.keys(prepared.staged).filter(n=>n.endsWith(".trace")),["work/P196/Foundations/LychrelDigitSums.trace"]);
 no("no-other-target-staged",JSON.stringify(Object.keys(prepared.staged)),/ElevenFiveFourFiveNextScalar|ElevenFiveFourFiveNextPhysical|MirroredExitCenter|MirroredNineTail/);
 const wf=F["workflow.template.yml"].split("__PAYLOAD_MANIFEST_SHA256__").join(P(F["payload_manifest.json"]).sha256).split("__PREPARED_CONTROL_SHA256__").join(prepared.pin.sha256);
 same("rendered-workflow",wf,packet.workflow.content);pin("workflow-pin",wf,packet.workflow);same("workflow-path-bound",packet.workflow.path,packet.workflow_path);
 for(const [id,literal]of [
 ["branch","branches: ["+packet.branch+"]"],["payload-filter","- '"+packet.directory+"/**'"],["workflow-filter","- '"+packet.workflow_path+"'"],
 ["read-only","permissions:\n  contents: read\n  actions: read"],["bash","defaults:\n  run:\n    shell: bash"],["concurrency","cancel-in-progress: false"],
 ["checkout","actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683"],["no-credentials","persist-credentials: false"],
 ["sparse","sparse-checkout: |\n            "+packet.directory+"\n"],["upload","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"],
 ["prepare","python3 "+packet.directory+"/prepare_four_small.py"],["preflight",'--output "$RUNNER_TEMP/r91-mirrored-four-small-following-r1-preflight" --prepare-only'],
 ["manifest","--expected-manifest "+P(F["payload_manifest.json"]).sha256],
 ["outcomes","- name: Record actual workflow outcomes without publishing acceptance\n        if: always()"],
 ["custody","- name: Export exact allowlisted original bytes for remote custody\n        if: always()"],
 ["archive","- name: Preserve every original source object receipt and failure log\n        if: always()"]
 ])has("workflow:"+id,wf,literal);
 no("workflow-no-write-permission",wf,/contents:\s*write|actions:\s*write/);no("workflow-no-placeholder",wf,/__(?:PAYLOAD_MANIFEST|PREPARED_CONTROL)_SHA256__/);
 same("runtime-download-only",(wf.match(/actions\/artifacts\/\d+\/zip/g)||[]),["actions/artifacts/17786433755/zip"]);
 same("native-step-count",(wf.match(/id: native/g)||[]).length,1);same("expected-control-three-uses",wf.split(prepared.pin.sha256).length-1,3);
 ck("prepare-preflight-runtime-native-order",wf.indexOf("--prepare-only")<wf.indexOf("id: runtime")&&wf.indexOf("id: runtime")<wf.indexOf("id: native"));

 const expectedInput=JSON.parse(JSON.stringify(baseSpec));expectedInput.schema=spec.schema;expectedInput.expected_branch=packet.branch;expectedInput.source_origins=spec.source_origins;
 expectedInput.modules[0].source_sha256=P(source).sha256;expectedInput.modules[0].source_bytes=P(source).bytes;expectedInput.modules[0].source_origin=spec.source_origins[module];
 same("entire-input-narrow-delta",spec,expectedInput);
 same("single-source-inventory",packet.source_inventory.length,1);same("source-inventory-module",packet.source_inventory[0].module,module);
 same("source-inventory-source",packet.source_inventory[0].source,P(source));same("source-inventory-audit",packet.source_inventory[0].audit,P(audit));same("source-inventory-endpoints",packet.source_inventory[0].endpoints,row.endpoints);same("source-inventory-full3",packet.source_inventory[0].full_type_count,3);same("source-inventory-imports",packet.source_inventory[0].imports,[foundation]);
 for(const [n,s]of Object.entries(SF))pin("source-packet-member:"+n,s,sourcePacket.files[n]);
 const fp="history/original-failure/",failureManifest=json(F[fp+"MANIFEST.json"]),failureRoot=json(F[fp+"ROOT_FAILURE.json"]),inventory=json(F[fp+"ORIGINAL_INVENTORY.json"]),artifact=json(F[fp+"ORIGINAL_ARTIFACT_METADATA.json"]);
 same("failure-primary",packet.original_failure.carrier,packet.proposed_primary_parent);
 same("failure-candidate",packet.original_failure.original_candidate,"29e1213414a23004514ac7de3b34cdc15739622e");
 same("failure-run",packet.original_failure.run,51922233976);same("failure-job",packet.original_failure.job,160531994817);same("failure-attempt",packet.original_failure.attempt,1);
 same("failure-native-acceptance-zero",packet.original_failure.accepted_increment,0);
 same("failure-original-acquisitions",packet.original_failure.original_log_acquisitions,1);same("failure-original-archive-zero",packet.original_failure.original_archive_acquisitions,0);
 same("failure-no-location",packet.original_failure.source_location,"NOT_REPORTED");
 same("failure-root-raw",F[fp+"ROOT_FAILURE.json"],body(packet.original_failure.root_report));pin("failure-root-pin",F[fp+"ROOT_FAILURE.json"],packet.original_failure.root_report);
 same("failure-root-status",failureRoot.status,"EXACT_ORIGINAL_COMPILE_OOM_NO_ACCEPTANCE");
 same("failure-root-original-candidate",failureRoot.candidate,packet.original_failure.original_candidate);same("failure-root-original-run",failureRoot.run,51922233976);same("failure-root-original-job",failureRoot.job,160531994817);same("failure-root-original-attempt",failureRoot.attempt,1);
 same("failure-root-checkcount",failureRoot.check_count,71);same("failure-root-checkarray",failureRoot.checks.length,71);same("failure-root-decoder-count",failureRoot.decoder_checks,259);same("failure-root-zero-acceptance",failureRoot.accepted_increment,0);
 const failureReportRoot="reports/research/Direct196Nongrowth/MirroredFourSmallFollowing/51922233976_1/";
 same("failure-retained-file-count",Object.keys(F).filter(n=>n.startsWith(fp)).length,32);same("failure-manifest-other-files",failureManifest.files.length,31);
 const failurePins={};
 for(const d of failureManifest.files){
  ck("failure-archived-prefix:"+d.path,d.path.startsWith(failureReportRoot));const relative=d.path.slice(failureReportRoot.length),key=fp+relative;
  ck("failure-member-present:"+relative,typeof F[key]==="string");failurePins[relative]=pin("complete-failure-member:"+relative,F[key],d);
 }
 same("complete-failure-inventory",Object.keys(failurePins).sort(),Object.keys(F).filter(n=>n.startsWith(fp)&&n!==fp+"MANIFEST.json").map(n=>n.slice(fp.length)).sort());
 same("failure-manifest-root-record",Object.fromEntries(Object.entries(failureManifest).filter(([k])=>k!=="files")),failureRoot);
 const oldPrefix="r91-mirrored-four-small-following",oldFile=relative=>F[fp+"original/"+oldPrefix+"-"+relative];
 same("actual-old-prepared-control",oldFile("prepare/packet/control.json"),basePrepared.raw);
 same("actual-old-preflight-control-object",json(oldFile("preflight/control.json")),basePrepared.control);
 same("actual-old-native-control-object",json(oldFile("run/control.json")),basePrepared.control);
 same("actual-old-module-control",json(oldFile("run/modules/00-"+short+"/evidence/control.json")),baseSpec.modules[0]);
 same("actual-old-input",oldFile("prepare/packet/provenance/input.json"),BF["input.json"]);
 same("actual-old-Foundation-receipt",oldFile("prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"),basePrepared.receiptRaw);
 same("actual-old-Foundation-origin",oldFile("prepare/packet/provenance/FOUNDATION_ORIGIN.json"),BF["FOUNDATION_ORIGIN.json"]);
 for(const n of ["prepare/packet/work/P196/Direct196Nongrowth/"+short+".lean","run/work/P196/Direct196Nongrowth/"+short+".lean"])same("actual-failed-source:"+n,oldFile(n),originalSource);
 for(const n of ["prepare/packet/audits/"+short+".lean.txt","run/modules/00-"+short+"/ImportedAudit.lean"])same("actual-full3-audit:"+n,oldFile(n),audit);
 const compileRaw=oldFile("run/modules/00-"+short+"/evidence/compile.json"),compile=json(compileRaw),compileLog=oldFile("run/modules/00-"+short+"/evidence/compile.log");
 same("root-original-compile-record",compile,failureRoot.compile);same("source-packet-original-compile",SF["failure/compile.json"],compileRaw);same("source-packet-original-compile-log",SF["failure/compile.log"],compileLog);
 same("actual-original-compile-stage",compile.stage,"compile");same("actual-original-failure",compile.status,"FAIL");same("actual-original-exit",compile.exit_code,1);
 same("actual-original-log-sha",P(compileLog).sha256,compile.log_sha256);ck("exact-original-OOM-text",compileLog.includes("out of memory")||compileLog.includes("out_of_memory"));
 same("actual-original-source-sha",compile.source_sha256,P(originalSource).sha256);same("actual-original-audit-sha",compile.audit_source_sha256,P(audit).sha256);
 same("actual-original-caps",compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200});
 same("actual-original-threads",compile.LEAN_NUM_THREADS,"1");
 same("actual-original-command",compile.command,["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-DwarningAsError=true","-j1","-o","/home/runner/work/_temp/"+oldPrefix+"-run/work/P196/Direct196Nongrowth/"+short+".olean","/home/runner/work/_temp/"+oldPrefix+"-run/work/P196/Direct196Nongrowth/"+short+".lean"]);
 same("whole-original-job-retained-in-source-packet",SF["failure/whole-original.log"],F[fp+"whole-original-job.log"]);
 pin("whole-original-job-pin",F[fp+"whole-original-job.log"],failureRoot.original_log);
 const oldResult=json(oldFile("run/result.json")),oldModule=json(oldFile("run/modules/00-"+short+"/result.json")),oldReuse=json(oldFile("run/modules/00-"+short+"/evidence/dependency-reuse.json")),oldOutcomes=json(oldFile("job-outcomes.json"));
 same("old-result-failed",oldResult.status,"FAILED");same("old-result-accepted-none",oldResult.accepted_modules,[]);same("old-result-native-one",oldResult.native_processes,1);
 same("old-module-failed",oldModule.status,"FAILED");same("old-module-current",oldModule.module,module);
 for(const [id,v]of [["aggregate",oldResult],["module",oldModule],["outcomes",oldOutcomes]]){same("old-source-candidate:"+id,v.source_commit,packet.original_failure.original_candidate);same("old-workflow-run:"+id,String(v.workflow_run),"51922233976");}
 same("old-reuse-dependencies",oldReuse.original_dependencies,baseSpec.dependencies);same("old-reuse-prior-targets",oldReuse.accepted_prior_targets,[]);same("old-reuse-compile-zero",oldReuse.dependency_compilations,0);same("old-reuse-replay-zero",oldReuse.dependency_replays,0);
 same("old-reuse-receipt-binding",P(oldFile("run/modules/00-"+short+"/evidence/dependency-reuse.json")).sha256,compile.dependency_reuse_sha256);
 same("console-inventory-count",inventory.members.length,31);same("inventory-native-zero",inventory.native_processes,0);same("inventory-network-zero",inventory.network_calls,0);same("inventory-writes-zero",inventory.file_writes,0);
 const present=inventory.members.filter(x=>x.status==="EXACT"),absent=inventory.members.filter(x=>x.status==="ABSENT");
 same("recorded-original-present-count",present.length,24);same("recorded-original-absent-count",absent.length,7);
 for(const r of present)pin("exported-original:"+r.path,F[fp+"original/"+r.path],r);
 for(const r of absent)ck("preserved-original-absence:"+r.path,!Object.hasOwn(F,fp+"original/"+r.path),{status:r.status});
 same("inventory-canonical-digest",sha256(utf8(stable(inventory.members))),inventory.members_sha256);
 same("inventory-raw-byte-total",present.reduce((n,r)=>n+r.bytes,0),inventory.exported_raw_bytes);
 same("original-artifact-count",artifact.artifacts.length,1);same("original-artifact-run",artifact.artifacts[0].workflow_run.id,51922233976);same("original-artifact-head",artifact.artifacts[0].workflow_run.head_sha,packet.original_failure.original_candidate);
 same("original-artifact-name",artifact.artifacts[0].name,"serotine91-mirrored-four-small-following-51922233976-1");
 const exporter=F["export_console_evidence.py"],allowlist=[...exporter.matchAll(/^\s*\("([^"]+)",\s*(\d+)\),?$/gm)].map(m=>({path:m[1],limit:Number(m[2])}));
 same("new-export-allowlist-count",allowlist.length,31);
 const oldAllowlist=[...BF["export_console_evidence.py"].matchAll(/^\s*\("([^"]+)",\s*(\d+)\),?$/gm)].map(m=>({path:m[1],limit:Number(m[2])}));
 same("all-export-paths-retarget-only",allowlist,oldAllowlist.map(x=>({...x,path:x.path.replaceAll(oldPrefix,oldPrefix+"-r1")})));
 same("original-inventory-allowlist-order",inventory.members.map(x=>x.path),oldAllowlist.map(x=>x.path));
 for(const x of allowlist)ck("export-safe-path:"+x.path,x.path.startsWith(oldPrefix+"-r1-")&&!x.path.includes("..")&&!x.path.includes("Foundations/")&&x.limit>0);
 for(const literal of ['CHUNK_BYTES = 32768','MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024','MAX_CONSOLE_BYTES = 36 * 1024 * 1024','"native_processes": 0, "network_calls": 0, "file_writes": 0','"omitted_or_absent_files_are_not_claimed_as_exported": True'])has("exporter-contract:"+literal,exporter,literal);
 no("exporter-no-native-network-ref",exporter,/\bsubprocess\b|\brequests\b|urllib|git push|update_ref|create_ref/);
 has("outcome-exclusive-write",F["save_job_outcomes.py"],'with output.open("x", encoding="utf-8")');
 has("outcome-no-acceptance",F["save_job_outcomes.py"],'"canonical_acceptance_claimed": False');
 has("review-metadata-outside",packet.strict_payload_note,"outside this payload directory");
 same("baseline-review-declared-pin",packet.baseline_controller_independent_review,P(inputs.priorControllerReviewRaw));
 pin("author-program-stored-not-executed",F["AUTHOR_CHECKS.js"],packet.author_program);
 pin("author-report-stored-not-trusted-as-independent",F["AUTHOR_CHECKS.json"],packet.author_checks);
 const sourceTypePins=row.type_examples.map((s,i)=>({endpoint:row.endpoints[i],pin:P(s)}));
 findings.push(
 {id:"F01",finding:"The frozen proposal is an inactive one-target, full3 retry with exactly three new native stages, one copied Foundation dependency and project closure two."},
 {id:"F02",finding:"All98 payload bodies and97 manifest entries were independently hashed. Every nested Git tree and the payload root reconstruct9bb118bdac678569a8be6991b0da019f3cadd490."},
 {id:"F03",finding:"All30 exact baseline payload bodies remain under history/original-controller; the prior independent900-check/18-finding controller report is retained verbatim."},
 {id:"F04",finding:"Twenty-four recorded literal transformations exactly reproduce preparation, driver, workflow, exporter, recorder and preparation-model changes; offset-aware inversion restores every original byte."},
 {id:"F05",finding:"The current32e source packet and actual Root152+9 delta report were read independently. The original d38 packet and Root206+22 full3 report are separately bound; the current review is not relabeled as covering old or different bytes."},
 {id:"F06",finding:"The source repair is already independently reviewed by Root. This controller review preserves its exact28657-byte source, unchanged7137-byte full3 audit, all three public endpoint types and their original order without duplicating the mathematical source review."},
 {id:"F07",finding:"The preparer verifies both current and original source/review authorities, all152 delta checks, all206 original checks, full type examples, source/audit identities and the original failed custody before staging."},
 {id:"F08",finding:"All complete inherited functions outside the preparer main delta and one driver schema literal remain exact. The driver main reverses with that single literal; its native loop,686-byte compile/replay/audit call span,2118-byte run_stage function, runtime hydrator and lexical policy are unchanged."},
 {id:"F09",finding:"An independently written preparation model reproduces the complete14507-byte current control and all16 staged descriptors. Only the original Foundation object and trace are staged; the new target has source only."},
 {id:"F10",finding:"The same model reconstructs the baseline13788-byte prepared control and its actual original receipt. Original preflight/native controls are compared as full parsed objects because the existing saver uses a different JSON key layout."},
 {id:"F11",finding:"The exact accepted Foundation carrier, source/object/trace descriptors, accepted key and copy receipt remain unchanged. Binary objects were not reacquired by this review; hosted preparation must verify the actual copied bytes."},
 {id:"F12",finding:"All32 original failure-custody files, including31 pinned members plus the manifest, are preserved. The31-path original console inventory retains24 exact members and7 explicit absences."},
 {id:"F13",finding:"The original compile receipt reports exit1 and an out-of-memory message after170.82801391499999seconds, with no target object, replay or audit. It identifies no source line or declaration; neither a resource cause nor improvement is inferred."},
 {id:"F14",finding:"The original Root custody acquired one job log and zero proof archives. This review reads only existing immutable repository custody and performs no provider-original acquisition or reintake."},
 {id:"F15",finding:"The source/compiler/checker/runtime identities,8GiB memory cap,1200-second CPU and wall caps, single-thread setting, strict warning policy and standard-axiom checks are unchanged."},
 {id:"F16",finding:"The rendered5384-byte workflow binds the current manifest and prepared control, dedicated R1 branch and path filter, explicit bash, readonly permissions, mandatory preparation/preflight and unchanged runtime hydration before native execution."},
 {id:"F17",finding:"The read-only exporter preserves all31 allowlisted paths with bounded byte totals and explicit omission/absence records; workflow outcomes and full original evidence are retained on failure without publishing acceptance."},
 {id:"F18",finding:"The historical outer descriptor's2118-versus2120 run_stage span distinction is documentary only. The actual2118-byte function and686-byte native calls were independently bound; no payload alteration is requested."},
 {id:"F19",finding:"Independent review and Root publication metadata must remain outside the exact98-file payload. The proposed sole parent is the genuine362b failure-custody commit; actual candidate/ref binding and original acceptance remain Root-owned."},
 {id:"F20",finding:"No generated Python, AST compiler, Lean/checker, provider acquisition, host probe, candidate creation or ref update was executed. The standalone review is limited to exact text/JSON/hash/tree/recipe/API and preparation-model checks."}
 );
 return{
 schema:"p196-support-independent-four-small-r1-controller-review-v1",status:"PASS_INDEPENDENT_CONTROLLER_READY_FOR_ROOT_BINDING_NO_NATIVE",reviewer:"/root/support_witness_lean",controller_author:packet.controller_author,source_author:packet.source_author,source_independent_reviewer:"/root",
 packet:proposalPin,scope,module,endpoints:row.endpoints,source:P(source),audit:P(audit),full_type_examples:sourceTypePins,
 source_packet:P(inputs.sourcePacketRaw),source_delta_review:P(inputs.sourceReviewRaw),original_source_packet:P(originalPacketRaw),original_full_source_review:P(inputs.originalSourceReviewRaw),
 baseline:P(inputs.baselineRaw),baseline_independent_controller_review:P(inputs.priorControllerReviewRaw),payload_file_count:98,payload_pins:payloadPins,payload_tree:tree,computed_trees:computedTrees,tree_count:Object.keys(computedTrees).length,
 directory:packet.directory,branch:packet.branch,workflow_path:packet.workflow_path,rendered_workflow:P(wf),manifest:P(F["payload_manifest.json"]),prepared_control:prepared.pin,staged_file_count:Object.keys(prepared.staged).length,staged_files:prepared.staged,foundation_origin:origin,foundation_copy_receipt:prepared.receiptPin,
 source_authorities:packet.source_authorities,baseline_prepared_control:basePrepared.pin,recipes:recipeEvidence,preserved_functions:preservedFunctions,native_loop:P(loop(driver)),native_calls:P(calls(driver)),run_stage:P(pySpans(engine).run_stage),
 original_failure:{carrier:packet.original_failure.carrier,candidate:packet.original_failure.original_candidate,run:51922233976,job:160531994817,attempt:1,root_report:P(F[fp+"ROOT_FAILURE.json"]),manifest:P(F[fp+"MANIFEST.json"]),all_file_pins:failurePins,whole_log:P(F[fp+"whole-original-job.log"]),compile:P(compileRaw),compile_log:P(compileLog),present_count:24,absent_count:7,absences:absent.map(x=>x.path),original_log_acquisitions:1,original_archive_acquisitions:0,acceptance_increment:0,source_location:"NOT_REPORTED"},
 proposed_primary_parent:packet.proposed_primary_parent,proposed_additional_commit_parents:[],candidate:null,actual_candidate_binding_performed:false,
 checks_passed:checks.length,checks,findings_count:findings.length,findings,correction_requests:[],source_reproof_performed:false,author_program_executed:false,generated_python_executed:false,python_ast_executed:false,host_executed:false,native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,binary_Foundation_reacquired:false,
 artifact_placement:"Archive this independent report and its program outside the strict98-file payload.",limitations:["Exact static controller and preparation-model review only.","Root owns actual candidate installation, fresh guards, activation, native original receipts and final acceptance.","No performance improvement or canonical native pass is claimed."]
 };
}
