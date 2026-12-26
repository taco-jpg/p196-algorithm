
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewFourSmallController(inputs) {
 const checks=[],findings=[],pinCache=new Map();
 const P=s=>{if(pinCache.has(s))return pinCache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};pinCache.set(s,p);return p;};
 const body=x=>typeof x==="string"?x:x.content;
 const json=s=>JSON.parse(s),serial=x=>JSON.stringify(x,null,2)+"\n";
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
 const ok=(id,yes,evidence)=>{if(!yes)throw Error(id+" "+JSON.stringify(evidence??null));checks.push({id,passed:true,...(evidence===undefined?{}:{evidence})});};
 const equal=(id,a,b)=>ok(id,stable(a)===stable(b));
 const pins=(id,s,p)=>{const q=P(s);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==undefined)ok(id+":"+k,q[k]===p[k],{expected:p[k],actual:q[k]});return q;};
 const has=(id,s,literal)=>ok(id,s.includes(literal),literal);
 const no=(id,s,re)=>ok(id,!re.test(s),String(re));
 const packet=json(inputs.proposalRaw),F=packet.files,B=json(inputs.baselineRaw),BF=B.files,sourcePacket=json(inputs.sourceRaw),SF=sourcePacket.files,review=json(inputs.sourceReviewRaw),approval=json(inputs.baselineApprovalRaw);
 const get=n=>body(F[n]),getB=n=>body(BF[n]);
 const spec=json(get("input.json")),row=spec.modules[0],meta=json(get("targets/ElevenFiveFourMirroredFourSmallFollowing/ENDPOINTS.json")),manifest=json(get("payload_manifest.json"));
 const derivation=json(get("CONTROLLER_DERIVATION.json")),origin=json(get("FOUNDATION_ORIGIN.json")),facts=json(get("BUILD_FACTS.json")),history=json(get("history/BASELINE_IDENTITY.json"));
 const moduleName="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing",short="ElevenFiveFourMirroredFourSmallFollowing",foundation="P196.Foundations.LychrelDigitSums";
 const source=get("sources/"+short+".lean.txt"),audit=get("audits/"+short+".lean.txt");
 const scope={new_module_count:1,new_endpoint_count:3,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2};
 const proposalPin=pins("proposal",inputs.proposalRaw,{bytes:560955,sha256:"e1cb5bf2bcb72504f13adb3de5b43fed6cfa45701a02a9eef026e157ca8b8645",git_blob:"6eba886bd5fba832e3a9747f74e1133aca5adc94"});
 pins("baseline",inputs.baselineRaw,{bytes:6546486,sha256:"4a59d2a910e4e388dfe95e6cb20a409c83b8d531ba70250372198d8fc6573fc5",git_blob:"8c2f99ef47ba598e9e3225c81f91f7c4e9189415"});
 pins("source-packet",inputs.sourceRaw,{bytes:130190,sha256:"14d705c89908e6e53cf411353a0aa7a7acaba6a731613d9df2572a43c0191b00",git_blob:"d38f38c1c0998b6d016da49a8a56fef85d5e2f76"});
 pins("Root-source-review",inputs.sourceReviewRaw,{bytes:31379,sha256:"e224d01020ea139329a3e7aec99f8ddf08a1d16aae6aa5755a20d78c8aae4873",git_blob:"4b4399da32e84ac16b9fe3d6f30a6e940da9e23d"});
 pins("Root-baseline-approval",inputs.baselineApprovalRaw,{bytes:37645,sha256:"fc0eb07c8c2ce26c19b6ccac2c92d62c9855725eb97a9536abeb6e1c1000e7c2",git_blob:"fee82d6feba93926f5f79ca19b74cc99caed2085"});
 equal("scope-proposal",packet.scope,scope);equal("scope-input",spec.scope,scope);equal("scope-build",facts.scope,scope);
 equal("repository",packet.repository,"taco-jpg/p196-algorithm");
 equal("directory",packet.directory,"research/checkpoints/serotine91-mirrored-four-small-following-verification-20261224");
 equal("branch",packet.branch,"research/serotine91-mirrored-four-small-following-verify-20261224");
 equal("workflow-path",packet.workflow_path,".github/workflows/serotine91-mirrored-four-small-following.yml");
 equal("driver",packet.driver,"mirrored_four_small_gate.py");equal("preparer",packet.preparer,"prepare_four_small.py");
 for(const k of ["directory","branch","workflow_path","driver","preparer"])equal("build-binding:"+k,facts[k],packet[k]);
 equal("primary-parent",packet.proposed_primary_parent,"9f3a96dbb3dde2ba8ddb853e1dbeaa1de8c209db");
 equal("no-additional-parents",packet.proposed_additional_commit_parents,[]);
 equal("inactive-candidate",packet.candidate,null);
 for(const k of ["branch_created","workflow_installed","activated","host_executed"])equal("inactive:"+k,packet[k],false);
 for(const k of ["native_executions","old_native_executions","provider_proof_archives_acquired","provider_log_acquisitions"])equal("no-author-execution:"+k,packet[k],0);
 equal("separate-review-required",packet.independent_controller_review_required,true);equal("no-self-certification",packet.independent_controller_review,null);
 equal("source-author",packet.source_author,"/root/direct196_frontier");equal("source-reviewer",packet.source_independent_reviewer,"/root");
 equal("controller-author",packet.controller_author,"/root/verification_route");equal("activation-owner",packet.activation_and_original_custody_owner,"/root");
 equal("payload-count",Object.keys(F).length,30);equal("payload-count-declared",packet.payload_file_count,30);
 const computedPins={};
 for(const [name,record] of Object.entries(F)){
  ok("safe-payload-path:"+name,/^[A-Za-z0-9._/-]+$/.test(name)&&!name.startsWith("/")&&!name.split("/").some(x=>x===".."||x==="."||!x));
  ok("raw-payload-body:"+name,typeof body(record)==="string");
  computedPins[name]=pins("payload:"+name,body(record),record);
 }
 pins("manifest",get("payload_manifest.json"),packet.manifest);
 equal("manifest-schema",manifest.schema,"p196-mirrored-four-small-payload-v1");
 equal("exact-manifest-members",Object.keys(manifest.files).sort(),Object.keys(F).filter(n=>n!=="payload_manifest.json").sort());
 for(const [name,pin] of Object.entries(manifest.files))equal("manifest-entry:"+name,pin,{bytes:computedPins[name].bytes,sha256:computedPins[name].sha256});
 const dirs=new Map([["",new Map()]]);
 for(const name of Object.keys(F)){
  const parts=name.split("/");let dir="";
  for(let i=0;i<parts.length-1;i++){const sub=dir?dir+"/"+parts[i]:parts[i];if(!dirs.has(sub))dirs.set(sub,new Map());dirs.get(dir).set(parts[i],{name:parts[i],type:"tree",path:sub});dir=sub;}
  dirs.get(dir).set(parts.at(-1),{name:parts.at(-1),type:"blob",sha:computedPins[name].git_blob});
 }
 const computedTrees={};
 const hexBytes=s=>Array.from({length:s.length/2},(_,i)=>parseInt(s.slice(2*i,2*i+2),16));
 const calcTree=dir=>{
  const entries=[...dirs.get(dir).values()].map(e=>({name:e.name,type:e.type,sha:e.type==="tree"?calcTree(e.path):e.sha}));
  entries.sort((a,b)=>{const aa=a.name+(a.type==="tree"?"/":""),bb=b.name+(b.type==="tree"?"/":"");return aa<bb?-1:aa>bb?1:0;});
  const bytes=[];for(const e of entries)bytes.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),...hexBytes(e.sha));
  const sha=sha1([...utf8("tree "+bytes.length+"\0"),...bytes]);computedTrees[dir]={sha,entries};return sha;
 };
 const tree=calcTree("");
 equal("independent-tree-root",tree,"821e36b96335f3572b984a976b10a55fb106ce6f");
 equal("declared-tree-root",packet.computed_payload_tree,tree);
 equal("all-tree-directories",Object.keys(computedTrees).sort(),Object.keys(packet.computed_trees).sort());
 for(const [dir,t] of Object.entries(computedTrees))equal("whole-tree:"+dir,t,packet.computed_trees[dir]);
 equal("input-one-module",spec.modules.map(x=>x.module),[moduleName]);
 equal("input-only-Foundation",Object.keys(spec.dependencies),[foundation]);
 equal("input-branch",spec.expected_branch,packet.branch);
 equal("input-schema",spec.schema,"p196-r91-mirrored-four-small-input-v1");
 equal("input-status",spec.status,"READY_WITH_EXACT_ACCEPTED_FOUNDATION");
 equal("source-imports",row.imports,[foundation]);
 equal("source-owner-not-invented",row.original_source_commit,null);
 equal("authority-map",Object.keys(packet.source_authorities),[moduleName]);
 equal("row-authority",row.source_origin,packet.source_authorities[moduleName]);
 equal("input-authority",spec.source_origins,packet.source_authorities);
 equal("source-packet-raw",get("targets/"+short+"/SOURCE_PACKET.json"),inputs.sourceRaw);
 equal("source-review-raw",get("targets/"+short+"/support_source_review.json"),inputs.sourceReviewRaw);
 equal("source-original-body",source,body(SF[short+".lean.txt"]));
 equal("audit-original-body",audit,body(SF["ImportedAudit.lean.txt"]));
 equal("metadata-original-body",get("targets/"+short+"/ENDPOINTS.json"),body(SF["ENDPOINTS.json"]));
 pins("source",source,{bytes:22964,sha256:"82da5130269531fee3e5f5c42583c116a49788fa810ca3a67e51ae3a9ba12668",git_blob:"1dd483dd5547579f2ecb4f2ba27caa277c6b9e70"});
 pins("audit",audit,{bytes:7137,sha256:"a97c77b7ca5c4d300f4389d116205ff05e23812ebb98503384976874735a3ac4",git_blob:"2eece7c3c1f62dcf7b42786738f978c6cecaacfa"});
 for(const kind of ["source","audit"]){const raw=kind==="source"?source:audit;equal("source-review-pin:"+kind,review[kind],P(raw));equal("row-bytes:"+kind,row[kind+"_bytes"],P(raw).bytes);equal("row-sha:"+kind,row[kind+"_sha256"],P(raw).sha256);}
 equal("review-status",review.status,"PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING");
 equal("review-check-count",review.checks_passed,206);equal("review-check-array",review.checks.length,206);ok("all-source-review-checks",review.checks.every(x=>x.passed===true));
 equal("source-findings",review.mathematical_findings,22);equal("source-corrections",review.source_corrections_requested,[]);
 equal("actual-source-reviewer",review.reviewer,"/root");equal("actual-source-author",review.source_author,"/root/direct196_frontier");
 equal("source-native-zero",review.native_executions,0);equal("source-old-native-zero",review.old_native_executions,0);
 equal("all-source-review-types",review.complete_public_types,row.type_examples);equal("all-source-review-endpoints",review.endpoints,row.endpoints);
 for(const k of ["module","endpoints","audit_header","type_examples","audit_layout"])equal("metadata:"+k,meta[k],row[k]);
 equal("full3-example-count",row.type_examples.length,3);equal("full3-endpoint-count",row.endpoints.length,3);
 equal("full3-unique-endpoints",new Set(row.endpoints).size,3);
 equal("full3-print-names",row.audit_print_names,row.endpoints);
 equal("full3-batched-layout",row.audit_layout,"batched");
 const renderedAudit=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
 equal("complete-batched-audit-render",renderedAudit,audit);
 equal("example-count-in-audit",(audit.match(/^example(?:\s|:|$)/gm)||[]).length,3);
 equal("axiom-print-order",[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),row.endpoints);
 const stripLean=s=>{let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}}else out+=s[i++];}return out;};
 const imports=s=>[...stripLean(s).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 equal("literal-source-imports",imports(source),[foundation]);equal("literal-audit-imports",imports(audit),[moduleName]);
 for(const [label,s] of [["source",source],["audit",audit]]){
  const clean=stripLean(s);
  no("guard-banned:"+label,clean,/(^|[^\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:private\s+|protected\s+)?axiom\s/m);
  no("guard-meta:"+label,clean,/set_option\s+debug\.|(^|[^\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern/m);
  has("guard-implicit:"+label,clean,"set_option autoImplicit false");has("guard-async:"+label,clean,"set_option Elab.async false");has("guard-heartbeats:"+label,clean,"set_option maxHeartbeats 4000000");
 }


 const baselineSpec=json(getB("input.json"));
 equal("baseline-identity-packet",history.packet,P(inputs.baselineRaw));equal("baseline-identity-proposal",packet.baseline,P(inputs.baselineRaw));equal("derivation-baseline-pins",{bytes:derivation.baseline.bytes,sha256:derivation.baseline.sha256,git_blob:derivation.baseline.git_blob},P(inputs.baselineRaw));
 equal("baseline-Root-approval-raw",get("history/BASELINE_ROOT_ACCEPTANCE.json"),inputs.baselineApprovalRaw);
 equal("baseline-Root-approval-pin",history.root_approval,P(inputs.baselineApprovalRaw));equal("baseline-Root-original-status",approval.status,"PASS_ROOT_ORIGINAL_SIX_STAGES_FULL2_SOURCE_TYPES_OBJECTS_AND_RUNTIME");
 equal("baseline-controller-identity",approval.controller,P(inputs.baselineRaw).git_blob);
 equal("baseline-independent-review",approval.controller_review,"d4ad9ff79ae80f2bb6650107ec201da79c9e3fd5");
 equal("baseline-original-candidate",approval.candidate,"8d81041337748bc24dc8e93356ebd3fa27fed6b0");
 equal("baseline-original-run",approval.run,51915265147);equal("baseline-original-job",approval.job,160509568286);equal("baseline-original-attempt",approval.attempt,1);
 equal("baseline-original-Root-check-count",approval.root_check_count,103);equal("baseline-original-Root-check-array",approval.checks.length,103);ok("all-baseline-Root-checks",approval.checks.every(x=>x.passed));
 equal("baseline-original-native-six",approval.new_native_processes,6);equal("baseline-original-old-native-zero",approval.old_native_processes,0);
 equal("baseline-log-acquisitions",approval.original_log_acquisitions,1);equal("baseline-archive-acquisitions",approval.original_archive_acquisitions,0);
 equal("baseline-original-record-count",approval.records.length,6);
 equal("baseline-original-modules",approval.modules.map(x=>x.module),baselineSpec.modules.map(x=>x.module));
 for(const [i,m] of approval.modules.entries()){
  const br=baselineSpec.modules[i],stem=m.module.split(".").at(-1);
  pins("baseline-original-source:"+stem,getB("sources/"+stem+".lean.txt"),m.source);
  pins("baseline-original-audit:"+stem,getB("audits/"+stem+".lean.txt"),m.audit);
  equal("baseline-original-full-types:"+stem,m.full_types,br.type_examples);
  equal("baseline-original-endpoints:"+stem,m.endpoints,br.endpoints);
  const records=approval.records.filter(x=>x.module===m.module);
  equal("baseline-original-stage-order:"+stem,records.map(x=>x.stage),["compile","replay","audit"]);
  for(const r of records){equal("baseline-original-source-per-stage:"+stem+":"+r.stage,r.source_sha256,m.source.sha256);equal("baseline-original-object-per-stage:"+stem+":"+r.stage,r.object,m.object);}
 }
 const originalControlPin=approval.text_inventory.find(x=>x.path==="r91-q5-nine-rows-r3-prepare/packet/control.json");
 ok("baseline-original-control-record-present",!!originalControlPin);
 equal("baseline-original-control-pin",{bytes:originalControlPin.bytes,sha256:originalControlPin.sha256,git_blob:originalControlPin.git_blob},B.expected_prepared_control);
 equal("baseline-reproduction-pin",packet.baseline_original_reproduction.prepared_control,B.expected_prepared_control);
 equal("baseline-recorded-control-pin",history.original_prepared_control,B.expected_prepared_control);
 equal("baseline-parent-custody",history.original_custody_commit,packet.proposed_primary_parent);
 equal("Foundation-origin-unchanged",get("FOUNDATION_ORIGIN.json"),getB("FOUNDATION_ORIGIN.json"));
 equal("Foundation-accepted-identity",origin.accepted_identity,spec.dependencies[foundation]);
 equal("Foundation-identity-baseline",spec.dependencies,baselineSpec.dependencies);
 equal("Foundation-carrier",origin.carrier,"17b2cf7b36f12dc5536cda75ca7510ac842755c3");
 equal("Foundation-root-acceptance",origin.root_acceptance_checkpoint,"1db26a67b36cd7574f89e80ca87987c8748c6426");
 for(const [suffix,key] of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
  const d=origin.material[suffix];
  equal("Foundation-original-carrier:"+suffix,d.commit,origin.carrier);
  equal("Foundation-original-path:"+suffix,d.path,origin.original_report_root+"/actual-files/P196/Foundations/LychrelDigitSums"+suffix);
  equal("Foundation-original-hash:"+suffix,d.sha256,origin.accepted_identity[key]);
  equal("Foundation-original-encoding:"+suffix,d.encoding,"raw");
  ok("Foundation-complete-descriptor:"+suffix,Number.isSafeInteger(d.bytes)&&d.bytes>0&&/^[a-f0-9]{40}$/.test(d.git_blob));
 }
 pins("Foundation-held-source",inputs.foundationRaw,origin.material[".lean"]);
 equal("Foundation-project-closure",imports(inputs.foundationRaw).filter(x=>x.startsWith("P196.")),[]);
 equal("toolchain-unchanged",spec.toolchain,baselineSpec.toolchain);equal("checker-commit-unchanged",spec.checker_commit,baselineSpec.checker_commit);equal("runtime-entirely-unchanged",spec.runtime,baselineSpec.runtime);
 equal("toolchain-fixed",spec.toolchain,"leanprover/lean4:v4.19.0");
 equal("compiler-fixed",spec.runtime.lean_sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 equal("checker-fixed",spec.runtime.checker_sha256,"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])equal("unchanged-whole:"+name,get(name),getB(name));
 const mapping={
 "prepare_four_small.py":"prepare_rows.py",
 "mirrored_four_small_gate.py":"q5_nine_rows_gate.py",
 "workflow.template.yml":"workflow.template.yml",
 "export_console_evidence.py":"export_console_evidence.py",
 "save_job_outcomes.py":"save_job_outcomes.py"};
 const recipeEvidence=[];
 equal("all-recipe-count",derivation.changes.length,50);
 equal("recipe-file-set",[...new Set(derivation.changes.map(r=>r.path))].sort(),Object.keys(mapping).sort());
 for(const [target,oldName] of Object.entries(mapping)){
  const original=getB(oldName),historical=get("history/baseline-controls/"+oldName);
  equal("complete-baseline-control-history:"+oldName,historical,original);
  let current=original;const stages=[];
  for(const [i,r] of derivation.changes.entries()){
   if(r.path!==target)continue;
   const offsets=[];let cursor=0;while(true){const at=current.indexOf(r.from,cursor);if(at<0)break;offsets.push(at);cursor=at+r.from.length;}
   equal("recipe-count:"+target+":"+i,offsets.length,r.count);
   ok("recipe-not-empty:"+target+":"+i,r.from.length>0&&r.to.length>0);
   const before=current,after=current.split(r.from).join(r.to);
   stages.push({i,r,offsets,before,after});
   current=after;
  }
  equal("recipe-complete-forward:"+target,current,get(target));
  for(let i=stages.length-1;i>=0;i--){
   const z=stages[i];equal("recipe-reverse-input:"+target+":"+z.i,current,z.after);
   for(let j=z.offsets.length-1;j>=0;j--){
    const pos=z.offsets[j]+j*(z.r.to.length-z.r.from.length);
    equal("recipe-reverse-span:"+target+":"+z.i+":"+j,current.slice(pos,pos+z.r.to.length),z.r.to);
    current=current.slice(0,pos)+z.r.from+current.slice(pos+z.r.to.length);
   }
   equal("recipe-complete-reverse:"+target+":"+z.i,current,z.before);
  }
  equal("recipe-original-restored:"+target,current,original);
  recipeEvidence.push({target,baseline:oldName,recipe_count:stages.length,baseline_pin:P(original),current_pin:P(get(target)),forward_exact:true,inverse_exact:true});
 }
 const prep=get(packet.preparer),driver=get(packet.driver),engine=get("successor_gate.py"),policy=get("lean_source.py"),baseDriver=getB("q5_nine_rows_gate.py");
 const pySpans=s=>{
  const matches=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)],out={};
  for(let i=0;i<matches.length;i++){
   const start=matches[i].index,next=i+1<matches.length?matches[i+1].index:s.length;
   let piece=s.slice(start,next),guard=piece.indexOf("\nif __name__");
   if(guard>=0)piece=piece.slice(0,guard);
   out[matches[i][1]]=piece.replace(/\s+$/,"")+"\n";
  }return out;
 };
 const spanEvidence=[];
 for(const record of derivation.preserved_functions){
  const oldName=mapping[record.file],old=pySpans(getB(oldName))[record.function],now=pySpans(get(record.file))[record.function];
  ok("preserved-function-present:"+record.file+":"+record.function,typeof old==="string"&&typeof now==="string");
  equal("preserved-function-body:"+record.file+":"+record.function,now,old);
  spanEvidence.push({file:record.file,function:record.function,pin:P(now)});
 }
 equal("twelve-preserved-functions",spanEvidence.length,12);
 const sliceLoop=s=>{const a=s.indexOf("        for index, row in enumerate(rows):\n"),b=s.indexOf("        h.require(h.NATIVE_PROCESSES ==",a);if(a<0||b<a)throw Error("Missing native loop");return s.slice(a,b);};
 equal("entire-native-module-loop-unchanged",sliceLoop(driver),sliceLoop(baseDriver));
 equal("only-three-new-stage-call-sites",(driver.match(/h\.run_stage\(/g)||[]).length,3);
 no("no-other-native-helper-entry",driver,/\bh\.(?:execute|main|legacy_inputs|validate_basic|validate_original|target_inputs)\(/);
 has("same-object-before-replay",driver,'snapshots[str(obj)] = object_hash');
 has("same-object-after-audit",driver,'h.require(digest(obj) == object_hash, "Target object changed between proof stages")');
 has("full3-native-scope",driver,'h.require(h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required")');
 has("strict-new-compile",driver,'[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]');
 has("same-object-kernel-replay",driver,'[checker, "-v", current]');
 has("strict-full-audit",driver,'[compiler, "-DwarningAsError=true", "-j1", str(audit)]');
 has("one-thread",driver,'LEAN_NUM_THREADS="1"');
 has("zero-old-compilation-and-replay",driver,'control["dependency_compilations"] == control["dependency_replays"] == 0');
 has("new-object-must-be-absent",driver,'h.require(not obj.exists(), "New target object must be absent")');
 has("complete-import-closure",driver,'and len(closure) == 2, "Exact one-new/one-old reachable closure differs")');
 has("native-host-branch-guard",driver,'and os.environ.get("GITHUB_REF_NAME") == BRANCH');
 has("prepare-only-zero-native",driver,'"native_processes": 0, "accepted_modules": []');
 has("memory-limit-unchanged",engine,"MEMORY = 8 * 1024**3");
 has("time-limits-unchanged",engine,"SECONDS = 1200");
 has("native-receipt-always-saved",engine,"save(args.output / 'evidence' / (stage + '.json'), record)");
 has("replay-object-binding",engine,"require(record.get('input_object_sha256') == record.get('object_sha256'), 'Object changed during ' + stage)");
 has("standard-axiom-set",engine,"ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}");
 has("exact-endpoint-audit-count",engine,"len(found) == len(expected) == len(parsed) and set(parsed) == set(expected)");
 has("complete-stdout-axiom-guard",engine,"require(not AXIOMS.sub('', text).strip(), 'Unexpected imported audit output')");
 has("strict-payload-membership",prep,"==set(manifest['files'])|{'payload_manifest.json'}");
 has("strict-staged-membership",driver,'actual != set(control["files"]) | {"control.json"}');
 has("bytebound-Foundation-copy",prep,"require(pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}");
 has("copy-no-redirect",prep,"class NoRedirect(urllib.request.HTTPRedirectHandler):");
 has("exclusive-preparer-writes",prep,"with path.open('xb') as f: f.write(raw)");
 no("preparer-no-native-launch",prep,/\b(?:subprocess|Popen|os\.system|run_stage|execve|execv)\b/);
 has("no-author-review-in-payload",packet.strict_payload_note,"outside this exact payload directory");


 const makePrepared=(files,input,driverName,schema)=>{
  const staged={},rawStaged={};
  const stage=(path,rawOrPin)=>{if(Object.hasOwn(staged,path))throw Error("Duplicate staged path: "+path);const p=typeof rawOrPin==="string"?P(rawOrPin):rawOrPin;staged[path]={bytes:p.bytes,sha256:p.sha256};if(typeof rawOrPin==="string")rawStaged[path]=rawOrPin;};
  for(const n of [driverName,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])stage(n,body(files[n]));
  for(const r of input.modules){
   const short=r.module.split(".").at(-1);
   stage("work/"+r.module.replaceAll(".","/")+".lean",body(files["sources/"+short+".lean.txt"]));
   stage(r.audit_path,body(files[r.audit_path]));
   for(const n of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"])stage("provenance/targets/"+short+"/"+n,body(files["targets/"+short+"/"+n]));
  }
  const o=json(body(files["FOUNDATION_ORIGIN.json"])),copied=[];
  for(const suffix of [".lean",".olean",".trace"]){
   const p=o.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,p);
   copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  }
  for(const n of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+n,body(files[n]));
  const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:o.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  const receiptRaw=serial(receipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
  const sorted=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
  const control={schema,status:input.status,modules:input.modules,dependencies:input.dependencies,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files:sorted};
  const raw=serial(control);return{control,raw,pin:P(raw),staged:sorted,rawStaged,receiptRaw,receiptPin:P(receiptRaw)};
 };
 const prepared=makePrepared(F,spec,packet.driver,"p196-r91-mirrored-four-small-control-v1");
 equal("independent-prepared-control-byte-exact",prepared.raw,packet.expected_prepared_control.content);
 pins("independent-prepared-control",prepared.raw,packet.expected_prepared_control);
 equal("prepared-file-count",Object.keys(prepared.staged).length,15);
 equal("prepared-only-old-object",Object.keys(prepared.staged).filter(n=>n.endsWith(".olean")),["work/P196/Foundations/LychrelDigitSums.olean"]);
 equal("prepared-only-old-trace",Object.keys(prepared.staged).filter(n=>n.endsWith(".trace")),["work/P196/Foundations/LychrelDigitSums.trace"]);
 for(const [n,p] of Object.entries(prepared.staged))equal("each-staged-binding:"+n,p,json(packet.expected_prepared_control.content).files[n]);
 no("no-prior-scalar-source-or-object-staged",JSON.stringify(Object.keys(prepared.staged)),/ElevenFiveFourFiveNextScalar/);
 no("no-prior-physical-source-or-object-staged",JSON.stringify(Object.keys(prepared.staged)),/ElevenFiveFourFiveNextPhysical/);
 const baselinePrepared=makePrepared(BF,baselineSpec,"q5_nine_rows_gate.py","p196-r91-q5-nine-rows-control-v1");
 equal("independent-baseline-preparation-pin",baselinePrepared.pin,B.expected_prepared_control);
 equal("actual-original-preparation-reproduced",baselinePrepared.pin,{bytes:originalControlPin.bytes,sha256:originalControlPin.sha256,git_blob:originalControlPin.git_blob});
 equal("Foundation-copy-receipt-unchanged",prepared.receiptRaw,baselinePrepared.receiptRaw);
 const wf=get("workflow.template.yml").split("__PAYLOAD_MANIFEST_SHA256__").join(P(get("payload_manifest.json")).sha256).split("__PREPARED_CONTROL_SHA256__").join(prepared.pin.sha256);
 equal("rendered-workflow-exact",wf,packet.workflow.content);pins("rendered-workflow",wf,packet.workflow);
 equal("rendered-workflow-path",packet.workflow.path,packet.workflow_path);
 no("no-unresolved-workflow-placeholder",wf,/__PAYLOAD_MANIFEST_SHA256__|__PREPARED_CONTROL_SHA256__/);
 has("dedicated-push-branch",wf,"branches: ["+packet.branch+"]");
 has("payload-path-filter",wf,"- '"+packet.directory+"/**'");
 has("workflow-path-filter",wf,"- '"+packet.workflow_path+"'");
 has("read-only-permissions",wf,"permissions:\n  contents: read\n  actions: read");
 no("no-write-token-scope",wf,/contents:\s*write|actions:\s*write/);
 has("explicit-bash",wf,"defaults:\n  run:\n    shell: bash");
 has("noncancelling-concurrency",wf,"cancel-in-progress: false");
 has("frozen-checkout-action",wf,"actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683");
 has("checkout-no-credentials",wf,"persist-credentials: false");
 has("sparse-checkout-only-payload",wf,"sparse-checkout: |\n            "+packet.directory+"\n");
 has("frozen-upload-action",wf,"actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02");
 equal("one-runtime-artifact-download",(wf.match(/actions\/artifacts\/\d+\/zip/g)||[]),["actions/artifacts/17786433755/zip"]);
 has("mandatory-Python-prepare",wf,"python3 "+packet.directory+"/"+packet.preparer);
 has("mandatory-preflight",wf,'--output "$RUNNER_TEMP/r91-mirrored-four-small-following-preflight" --prepare-only');
 ok("preflight-before-runtime-before-native",wf.indexOf("--prepare-only")<wf.indexOf("id: runtime")&&wf.indexOf("id: runtime")<wf.indexOf("id: native"));
 equal("one-native-workflow-step",(wf.match(/id: native/g)||[]).length,1);
 equal("exact-prepared-control-three-uses",(wf.match(new RegExp(prepared.pin.sha256,"g"))||[]).length,3);
 has("workflow-manifest-bound",wf,"--expected-manifest "+P(get("payload_manifest.json")).sha256);
 has("all-outcomes-always-recorded",wf,"- name: Record actual workflow outcomes without publishing acceptance\n        if: always()");
 has("console-custody-always",wf,"- name: Export exact allowlisted original bytes for remote custody\n        if: always()");
 has("archive-all-outcomes",wf,"- name: Preserve every original source object receipt and failure log\n        if: always()");
 no("no-ref-or-dispatch-command",wf,/\bgit push\b|\/git\/refs|workflow_dispatch|actions\/workflows\/.*dispatches/);
 const exporter=get("export_console_evidence.py"),block=exporter.slice(exporter.indexOf("ALLOWLIST = ("),exporter.indexOf("\n)\n",exporter.indexOf("ALLOWLIST = ("))+3);
 const allowlist=[...block.matchAll(/\("([^"]+)", (\d+)\)/g)].map(m=>({path:m[1],limit:Number(m[2])}));
 equal("bounded-export-count",allowlist.length,31);equal("bounded-export-unique",new Set(allowlist.map(x=>x.path)).size,31);
 for(const r of allowlist){
  ok("safe-export-path:"+r.path,r.path.startsWith("r91-mirrored-four-small-following-")&&!r.path.includes("..")&&!r.path.startsWith("/"));
  ok("bounded-export-file:"+r.path,r.limit>0&&r.limit<=16777216);
 }
 equal("export-only-new-object",allowlist.filter(x=>x.path.endsWith(".olean")).map(x=>x.path),["r91-mirrored-four-small-following-run/work/P196/Direct196Nongrowth/"+short+".olean"]);
 no("no-Foundation-bodies-exported",JSON.stringify(allowlist),/\/Foundations\/LychrelDigitSums/);
 const exported=new Set(allowlist.map(x=>x.path));
 for(const stage of ["compile","replay","audit"])for(const ext of ["json","log"])ok("export-complete-new-stage:"+stage+":"+ext,exported.has("r91-mirrored-four-small-following-run/modules/00-"+short+"/evidence/"+stage+"."+ext));
 for(const rel of [
 "r91-mirrored-four-small-following-prepare/packet/control.json",
 "r91-mirrored-four-small-following-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json",
 "r91-mirrored-four-small-following-run/work/P196/Direct196Nongrowth/"+short+".lean",
 "r91-mirrored-four-small-following-run/modules/00-"+short+"/ImportedAudit.lean",
 "r91-mirrored-four-small-following-run/modules/00-"+short+"/result.json",
 "r91-mirrored-four-small-following-runtime-receipt.json",
 "r91-mirrored-four-small-following-job-outcomes.json"])ok("export-required-original:"+rel,exported.has(rel));
 for(const name of ["sha256","line","regular_bytes","frames","main"])equal("export-function-unchanged:"+name,pySpans(exporter)[name],pySpans(getB("export_console_evidence.py"))[name]);
 has("export-byte-budget",exporter,"MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024");
 has("export-console-budget",exporter,"MAX_CONSOLE_BYTES = 36 * 1024 * 1024");
 has("export-truthful-omissions",exporter,'"omitted_or_absent_files_are_not_claimed_as_exported": True');
 has("export-no-acceptance",exporter,'"acceptance_claimed": False');
 no("export-no-native-network-write-imports",exporter,/^import (?:subprocess|urllib|requests|socket)\b/m);
 has("outcomes-exclusive-write",get("save_job_outcomes.py"),'with output.open("x", encoding="utf-8")');
 has("outcomes-no-acceptance",get("save_job_outcomes.py"),'"canonical_acceptance_claimed": False');
 const author=json(get("AUTHOR_CHECKS.json"));
 ok("author-checks-readable",typeof author==="object"&&author!==null);
 pins("author-report-identity",get("AUTHOR_CHECKS.json"),packet.author_checks);
 pins("author-program-identity",get("AUTHOR_CHECKS.js"),packet.author_program);
 findings.push(
 {id:"F01",finding:"The proposal is an inactive one-module, full3 gate with exactly three new compile/replay/audit stages and one copied Foundation dependency; the project closure is two."},
 {id:"F02",finding:"All 30 payload bodies and the strict manifest were independently hashed. Seven Git trees, including the payload root, reconstruct the declared 821e36b9 identity."},
 {id:"F03",finding:"The exact d38 source packet and Root 206-check/22-finding source report were read independently. Source, full3 audit, metadata, endpoint order and every full type example match those authorities."},
 {id:"F04",finding:"The stable support_source_review.json filename contains Root's actual source review. This report preserves Root's authorship and does not relabel it as Support source review."},
 {id:"F05",finding:"Fifty recorded retargeting edits reproduce all five changed control files. Offset-aware reversal reconstructs each accepted scalar-R3 baseline file exactly."},
 {id:"F06",finding:"Twelve declared unchanged function spans and the entire native module loop match the baseline. The complete stage helper, runtime hydrator and lexical source policy are unchanged."},
 {id:"F07",finding:"The independent preparation model reconstructs all 15 staged file descriptors and the full expected control bytes. Only Foundation has a staged object and trace; the new target has source only."},
 {id:"F08",finding:"The same preparation model reproduces the original accepted scalar-R3 control pin, separately bound by Root's immutable genuine acceptance record. That prior scalar/physical pair is machinery provenance only and is not imported or rerun."},
 {id:"F09",finding:"Foundation source/object/trace descriptors, accepted key and original carrier are unchanged. The held Foundation source was hashed; binary object bytes were not reacquired. Hosted preparation must fetch and verify every exact descriptor before native execution."},
 {id:"F10",finding:"The preparer binds the immutable source/review pair, requires all three complete reviewed examples, checks source policy, and enforces exact payload membership before copying the accepted Foundation material."},
 {id:"F11",finding:"The driver independently checks the prepared control, full member set, source/audit identities, literal project closure, absent new object and zero old compilation/replay counters."},
 {id:"F12",finding:"Strict compile, official same-object replay and one batched full3 type/axiom audit are the only new proof calls. The unchanged engine preserves snapshots, stage receipts, failure logs and standard-axiom restrictions."},
 {id:"F13",finding:"The compiler/checker/runtime pins, 8 GiB memory limit, 1200-second CPU/wall limits and single-thread setting are unchanged. No new performance or native success is claimed."},
 {id:"F14",finding:"The rendered workflow matches the pinned manifest/control, uses the dedicated branch, explicit bash, readonly token permissions and mandatory preparation/preflight before the unchanged runtime and native step."},
 {id:"F15",finding:"The exporter retains its unchanged read-only framing logic with a 31-path allowlist for this one module, bounded byte budgets and explicit omission records. Partial evidence is preserved without claiming acceptance."},
 {id:"F16",finding:"Future independent-review and Root binding files must remain outside the strict 30-file payload directory. Candidate installation, fresh branch binding, native execution and original acceptance remain Root-owned."},
 {id:"F17",finding:"No generated Python, Python AST compilation, Lean/checker process, provider-original acquisition, ref mutation or candidate creation was executed by this review. The standalone program performs only text, JSON, hash, tree and preparation-model checks."},
 {id:"F18",finding:"This controller review relies on the independently bound Root source/API report and does not repeat or upgrade the mathematical proof review. Source and controller acceptance remain distinct from a future genuine native result."}
 );
 return {
 schema:"p196-support-independent-mirrored-four-small-controller-review-v1",
 status:"PASS_INDEPENDENT_CONTROLLER_READY_FOR_ROOT_BINDING_NO_NATIVE",
 reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",source_author:"/root/direct196_frontier",source_independent_reviewer:"/root",
 packet:proposalPin,module:moduleName,scope,payload_file_count:30,payload_tree:tree,tree_count:Object.keys(computedTrees).length,
 source_packet:P(inputs.sourceRaw),source_review:P(inputs.sourceReviewRaw),source:P(source),audit:P(audit),endpoints:row.endpoints,
 baseline:P(inputs.baselineRaw),baseline_root_approval:P(inputs.baselineApprovalRaw),foundation_origin:origin,
 source_authorities:packet.source_authorities,proposed_primary_parent:packet.proposed_primary_parent,proposed_additional_commit_parents:[],candidate:null,
 directory:packet.directory,branch:packet.branch,workflow_path:packet.workflow_path,
 prepared_control:prepared.pin,staged_file_count:Object.keys(prepared.staged).length,prepared_files:prepared.staged,
 foundation_copy_receipt:prepared.receiptPin,baseline_preparation:baselinePrepared.pin,rendered_workflow:P(wf),
 recipe_evidence:recipeEvidence,preserved_function_spans:spanEvidence,native_loop:P(sliceLoop(driver)),
 payload_pins:computedPins,computed_trees:computedTrees,console_allowlist:allowlist,
 checks_passed:checks.length,checks,findings_count:findings.length,findings,
 correction_requests:[],host_executed:false,generated_python_executed:false,python_ast_executed:false,
 native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,
 actual_candidate_binding_performed:false,source_reproof_performed:false,binary_Foundation_reacquired:false,
 artifact_placement:"Archive this report and its program outside the strict 30-file payload.",
 limits:"Static source/control review and exact preparation model only. Root owns candidate binding, activation, genuine native receipts and acceptance."
 };
}
