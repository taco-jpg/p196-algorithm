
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


function reviewCombinedFollowingController(input) {
  const checks=[],findings=[],cache=new Map();
  const P=s=>{if(cache.has(s))return cache.get(s);const b=utf8(s),v={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,v);return v;};
  const pin=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
  const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const check=(id,pass,evidence)=>{checks.push({id,pass:!!pass,evidence});if(!pass)throw Error("Independent review failure: "+id);};
  const equal=(id,a,b)=>check(id,a===b,{actual:typeof a==="string"?P(a):a,expected:typeof b==="string"?P(b):b});
  const B=x=>typeof x==="string"?x:x.content;
  const save=v=>JSON.stringify(v,null,2)+"\n";
  const packet=JSON.parse(input.proposalRaw),baseline=JSON.parse(input.baselineRaw),priorReview=JSON.parse(input.baselineReviewRaw);
  const F=Object.fromEntries(Object.entries(packet.files).map(([n,v])=>[n,B(v)]));
  const BF=Object.fromEntries(Object.entries(baseline.files).map(([n,v])=>[n,B(v)]));
  const spec=JSON.parse(F["input.json"]),oldSpec=JSON.parse(BF["input.json"]),manifest=JSON.parse(F["payload_manifest.json"]);
  const control=JSON.parse(packet.expected_prepared_control.content),facts=JSON.parse(F["BUILD_FACTS.json"]);
  const derivation=JSON.parse(F["CONTROLLER_DERIVATION.json"]),retention=JSON.parse(F["BASELINE_RETENTION.json"]);
  const foundation="P196.Foundations.LychrelDigitSums",repeat="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",incoming="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
  const modules=["P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming","P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing"];
  const successfulOld="P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming";
  const branch="research/serotine91-seventeen-nine-following-two-verify-20261224",dir="research/checkpoints/serotine91-seventeen-nine-following-two-verification-20261224",workflowPath=".github/workflows/serotine91-seventeen-nine-following-two.yml";
  const scope={new_module_count:2,new_endpoint_count:4,new_native_processes:6,old_module_count:3,old_native_processes:0,project_import_closure_count:5};
  for(const [label,raw,expected]of [
    ["proposal",input.proposalRaw,{bytes:3074330,sha256:"4c4aa8d7d863a64709463d953dc83308a7b01d7e5894960ad54750f6a92f8cb9",git_blob:"f288ff3ac3ea853b43bd3b0b9126bb5c9fd29e5e"}],
    ["baseline",input.baselineRaw,{bytes:1692535,sha256:"5b6535f14a47487ba64e52192e6ad27a1c38521d9bbfcaf8982a74ec22c7b253",git_blob:"501abba62c2485e5cecb9cb17640f853386055ea"}],
    ["prior_independent_controller_review",input.baselineReviewRaw,{bytes:378250,sha256:"2f3f1f3d4088c79a5fae46ad87e2d03937fcdabb28bc0ad95bb742c30a3877da",git_blob:"7dbbd83c4fb92bf28ed9f3b21a1ae6388d85181a"}],
    ["root_original_mixed_approval",input.rootApprovalRaw,{bytes:24289,sha256:"230af15cdd3f43f8e4ebd9bd4facdd96be6e52c7c1792e04397cf9584e0e91ab",git_blob:"07156ac8878d2370cc1eec8c1e7d61100b628501"}]
  ])check("immutable:"+label,eq(P(raw),expected),P(raw));
  check("prior_independent_review_binding",priorReview.reviewer==="/root/support_witness_lean"&&priorReview.checks_passed===944&&priorReview.findings_count===22&&priorReview.correction_requested===false&&eq(priorReview.proposal,P(input.baselineRaw)),{checks:priorReview.checks_passed,findings:priorReview.findings_count});
  check("exact_scope",eq(packet.scope,scope)&&eq(spec.scope,scope)&&eq(facts.scope,scope),scope);
  check("dedicated_paths",packet.branch===branch&&packet.directory===dir&&packet.workflow_path===workflowPath&&spec.expected_branch===branch&&facts.branch===branch&&facts.directory===dir&&packet.driver==="seventeen_nine_following_two_gate.py"&&packet.preparer==="prepare_seventeen_nine_pair.py",{branch,directory:dir,workflow:workflowPath});
  check("inactive_root_only_actions",packet.candidate===null&&packet.branch_created===false&&packet.workflow_installed===false&&packet.activated===false&&packet.controller_author==="/root/verification_route"&&packet.independent_controller_reviewer==="/root/support_witness_lean"&&packet.independent_controller_review===null&&packet.independent_controller_review_required===true&&packet.activation_and_original_custody_owner==="/root",{candidate:null,activation_owner:"/root"});
  check("no_author_native_or_provider",packet.native_executions===0&&packet.old_native_executions===0&&packet.python_executed===false&&packet.ast_executed===false&&packet.provider_proof_archives_acquired===0&&packet.provider_log_acquisitions===0,{native:0,old_native:0,provider:0});
  check("actual_failure_custody_primary",packet.proposed_primary_parent==="f7a5f5a813aef0ec967715ca2c294bfd8c6af247"&&eq(packet.proposed_additional_commit_parents,[]),{primary:packet.proposed_primary_parent});
  check("frozen_payload_members",Object.keys(F).length===137&&packet.payload_file_count===137,{members:137});
  for(const [n,s]of Object.entries(F)){
    check("payload_identity:"+n,typeof s==="string"&&eq(P(s),pin(packet.files[n])),P(s));
    check("safe_path:"+n,n.length>0&&!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(v=>v===""||v==="."||v===".."),{path:n});
  }
  check("manifest_exact_members",manifest.schema==="p196-seventeen-nine-following-two-payload-v1"&&Object.keys(manifest.files).length===136&&eq(Object.keys(manifest.files).sort(),Object.keys(F).filter(n=>n!=="payload_manifest.json").sort()),{members:136});
  for(const [n,d]of Object.entries(manifest.files)){const p=P(F[n]);check("manifest_identity:"+n,eq(d,{bytes:p.bytes,sha256:p.sha256}),d);}
  check("manifest_pin",eq(packet.manifest,P(F["payload_manifest.json"]))&&packet.manifest.sha256==="540c01fb01eb1d0a9eeca3e93e988ca118689ee7398ae63c0329e33b2abe4a5c",packet.manifest);
  function buildTrees(files){
    const all={};
    function visit(prefix,names){
      const nodes=new Map();
      for(const path of names){const rest=path.slice(prefix.length),slash=rest.indexOf("/"),name=slash<0?rest:rest.slice(0,slash);if(!nodes.has(name))nodes.set(name,{tree:slash>=0,paths:[]});nodes.get(name).paths.push(path);}
      const entries=[...nodes].map(([name,d])=>d.tree?{name,type:"tree",sha:visit(prefix+name+"/",d.paths),mode:"040000"}:{name,type:"blob",sha:P(files[d.paths[0]]).git_blob,mode:"100644",size:P(files[d.paths[0]]).bytes});
      entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
      const raw=[];
      for(const e of entries){raw.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"));for(let j=0;j<40;j+=2)raw.push(parseInt(e.sha.slice(j,j+2),16));}
      const sha=sha1([...utf8("tree "+raw.length+"\0"),...raw]);all[prefix.replace(/\/$/,"")]={sha,entries};return sha;
    }
    return{root:visit("",Object.keys(files)),trees:all};
  }
  const trees=buildTrees(F),oldTrees=buildTrees(BF);
  check("independent_payload_tree",trees.root==="7d5aa641cc83c5498bd82799a8e1cd0443e5ad76"&&trees.root===packet.computed_payload_tree&&Object.keys(trees.trees).length===19,{root:trees.root,trees:19});
  for(const [n,v]of Object.entries(trees.trees))check("git_tree:"+n,eq(v,packet.computed_trees[n]),{sha:v.sha,entries:v.entries.length});
  check("all_tree_paths",eq(Object.keys(trees.trees).sort(),Object.keys(packet.computed_trees).sort()),{count:19});
  check("baseline_tree_rebuilt",oldTrees.root==="575d02a2d68e00c11e87ff9451f19d193bdc1b16"&&oldTrees.root===baseline.computed_payload_tree&&oldTrees.root===retention.baseline_payload_tree,{root:oldTrees.root});
  check("all_baseline_members_retained",Object.keys(BF).length===95&&Object.keys(retention.files).length===95&&eq(Object.keys(BF).sort(),Object.keys(retention.files).sort())&&eq(retention.baseline,P(input.baselineRaw)),{members:95});
  for(const [n,d]of Object.entries(retention.files)){
    equal("retained_baseline_body:"+n,F[d.retained_path],BF[n]);
    check("retained_baseline_pin:"+n,eq(pin(d),P(BF[n]))&&eq(pin(baseline.files[n]),P(BF[n])),{path:d.retained_path,pin:P(BF[n])});
  }
  equal("historical_rendered_workflow",F["history/BASELINE_RENDERED_WORKFLOW.yml"],baseline.workflow.content);
  const rename={"prepare_seventeen_nine_pair.py":"prepare_offset_pair.py","seventeen_nine_following_two_gate.py":"offset_seven_wrap_two_gate.py","workflow.template.yml":"workflow.template.yml","export_console_evidence.py":"export_console_evidence.py","save_job_outcomes.py":"save_job_outcomes.py"};
  const grouped={};for(const r of derivation.changes)(grouped[r.path]??=[]).push(r);
  const expectedCounts={"prepare_seventeen_nine_pair.py":16,"seventeen_nine_following_two_gate.py":14,"workflow.template.yml":6,"export_console_evidence.py":4,"save_job_outcomes.py":1};
  check("exact_forward_recipe_inventory",derivation.changes.length===41&&eq(Object.fromEntries(Object.entries(grouped).map(([n,rs])=>[n,rs.length])),expectedCounts)&&eq(derivation.baseline,P(input.baselineRaw)),expectedCounts);
  for(const [path,rs]of Object.entries(grouped)){
    let current=BF[rename[path]];const inverse=[];
    for(let i=0;i<rs.length;i++){
      const r=rs[i],positions=[];for(let at=current.indexOf(r.from);at>=0;at=current.indexOf(r.from,at+r.from.length))positions.push(at);
      check("forward_recipe:"+path+":"+i,r.from.length>0&&r.to!==r.from&&positions.length===r.count&&eq(positions,r.positions),{count:positions.length,positions,from:P(r.from),to:P(r.to)});
      inverse.push({r,positions:positions.map((at,j)=>at+j*(r.to.length-r.from.length))});
      current=current.split(r.from).join(r.to);
    }
    equal("whole_forward_control:"+path,current,F[path]);
    for(let i=inverse.length-1;i>=0;i--){
      const {r,positions}=inverse[i];check("inverse_recipe:"+path+":"+i,positions.every(at=>current.slice(at,at+r.to.length)===r.to),{positions});
      for(let j=positions.length-1;j>=0;j--){const at=positions[j];current=current.slice(0,at)+r.from+current.slice(at+r.to.length);}
    }
    equal("whole_inverse_control:"+path,current,BF[rename[path]]);
  }


  const unchanged=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","incoming/EXPECTED_ROW.json","validate_original_texts.js" ,"validate_original_incoming_texts.js"];
  for(const n of unchanged)equal("unchanged_live_control:"+n,F[n],BF[n]);
  for(const n of Object.keys(BF).filter(n=>n.startsWith("original-incoming/")||n.startsWith("original-repeat-zero/")))equal("unchanged_original_custody:"+n,F[n],BF[n]);
  function functions(s){
    const starts=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};
    for(const m of starts){const begin=m.index,tail=s.slice(begin),next=tail.slice(1).search(/\n(?:def |class |if __name__)/);out[m[1]]=s.slice(begin,next<0?s.length:begin+1+next);}
    return out;
  }
  const prep=F[packet.preparer],driver=F[packet.driver],helper=F["successor_gate.py"],oldDriver=BF["offset_seven_wrap_two_gate.py"];
  const inherited=[];
  for(const [newFile,oldFile]of [[packet.preparer,"prepare_offset_pair.py"],[packet.driver,"offset_seven_wrap_two_gate.py"],["export_console_evidence.py","export_console_evidence.py"],["save_job_outcomes.py","save_job_outcomes.py"]]){
    const now=functions(F[newFile]),old=functions(BF[oldFile]);
    check("same_top_level_function_names:"+newFile,eq(Object.keys(now),Object.keys(old)),{names:Object.keys(now)});
    for(const n of Object.keys(now))if(!((newFile===packet.preparer&&n==="main")||(newFile===packet.driver&&["main","expected_audit"].includes(n))||(newFile==="save_job_outcomes.py"&&n==="main"))){
      equal("complete_inherited_function:"+newFile+":"+n,now[n],old[n]);inherited.push({file:newFile,name:n,pin:P(now[n])});
    }
  }
  const nativeLoop=s=>{const a=s.indexOf("        for index, row in enumerate(rows):"),b=s.indexOf("        h.require(h.NATIVE_PROCESSES == 6",a);if(a<0||b<=a)throw Error("Native loop not found");return s.slice(a,b);};
  const loop=nativeLoop(driver);
  equal("complete_native_loop_unchanged",loop,nativeLoop(oldDriver));
  const callBegin=driver.indexOf('            records.append(h.run_stage("compile",'),callEnd=driver.indexOf("            axioms = h.parse_axioms",callBegin);
  const callSpan=driver.slice(callBegin,callEnd);
  check("native_call_span_exact",P(callSpan).bytes===686&&P(callSpan).sha256==="dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5",{...P(callSpan),calls:(callSpan.match(/h\.run_stage\(/g)||[]).length});
  check("native_calls_compile_replay_audit_only",(loop.match(/h\.run_stage\(/g)||[]).length===3&&loop.includes('[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]')&&loop.includes('[checker, "-v", current]')&&loop.includes('[compiler, "-DwarningAsError=true", "-j1", str(audit)]'),{modules:2,new_stages:6,old_stages:0});
  const runStage=functions(helper).run_stage.replace(/\n+$/,"")+"\n";
  check("accepted_native_helper_pin",eq(P(helper),packet.native_invariants.accepted_successor_helper)&&P(helper).git_blob==="1168180f307e7f4dd05e81a8a07198923e75fbac",P(helper));
  check("accepted_run_stage_pin",eq(P(runStage),packet.native_invariants.run_stage_function_including_terminal_lf)&&P(runStage).sha256==="a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2",P(runStage));
  check("runtime_hydrator_pin",eq(P(F["consumer_runtime_hydrate.py"]),packet.native_invariants.runtime_hydrator)&&P(F["consumer_runtime_hydrate.py"]).sha256==="801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867",P(F["consumer_runtime_hydrate.py"]));
  const oldKeys=["dependencies","accepted_repeat_zero","accepted_incoming","toolchain","checker_commit","runtime"];
  for(const k of oldKeys)check("unchanged_input_context:"+k,eq(spec[k],oldSpec[k]),{field:k,pin:P(save(spec[k]))});
  check("old_dependency_union",eq(Object.keys(spec.dependencies).sort(),[foundation,repeat,incoming].sort())&&eq(spec.accepted_repeat_zero,packet.original_repeat_zero)&&eq(spec.accepted_incoming,packet.original_incoming),{modules:[foundation,repeat,incoming]});
  check("successful_prior_target_excluded",!spec.modules.some(r=>r.module===successfulOld)&&!Object.hasOwn(spec.dependencies,successfulOld)&&!Object.hasOwn(spec.source_origins,successfulOld),{excluded:successfulOld});
  const rBound=spec.accepted_repeat_zero,iBound=spec.accepted_incoming,origin=JSON.parse(F["FOUNDATION_ORIGIN.json"]);
  check("repeat_original_batch_context",rBound.original_batch_index===3&&rBound.original_endpoint_count===2&&rBound.native_reruns===0&&rBound.original_accepted_prefix.length===3,{index:rBound.original_batch_index,module:rBound.module,counts:rBound.original_endpoint_counts});
  check("incoming_original_batch_context",iBound.original_batch_index===1&&iBound.original_endpoint_count===2&&iBound.native_reruns===0&&iBound.original_accepted_prefix.length===1,{index:iBound.original_batch_index,module:iBound.module,counts:iBound.original_endpoint_counts});
  for(const [bound,folder,file]of [[rBound,"original-repeat-zero","repeat_zero_binding.py"],[iBound,"original-incoming","incoming_binding.py"]]){
    check("complete_accepted_descriptor:"+folder,eq(bound,JSON.parse(F[folder+"/COPY_DESCRIPTOR.json"]))&&eq(bound.identity,spec.dependencies[bound.module]),{roles:Object.keys(bound.files).length,identity:bound.identity});
    const literal=F[file].match(/ORIGINAL_FILES = json\.loads\(r'''([\s\S]*?)'''\)/);
    check("unchanged_adapter_descriptor:"+folder,folder==="original-incoming"?(!!literal&&eq(JSON.parse(literal[1]),bound.files)):(F[file].includes("descriptor=bound['files'][role]")&&F[file].includes("Exact original RepeatZero module and zero reruns required")),{adapter:file});
    for(const [role,d]of Object.entries(bound.files)){
      const leaf=role==="source"?"source.lean.txt":role==="audit"?"audit.lean.txt":role==="compile_log"?"compile_log.log":role==="replay_log"?"replay_log.log":role==="audit_log"?"audit_log.log":role==="prefix_source"?"prefix_source.lean.txt":role==="prefix_audit"?"prefix_audit.lean.txt":role==="prefix_compile_log"?"prefix_compile_log.log":role==="prefix_replay_log"?"prefix_replay_log.log":role==="prefix_audit_log"?"prefix_audit_log.log":role+".json";
      if(role==="object"){check("accepted_object_descriptor:"+folder,d.bytes===bound.object_bytes&&d.sha256===bound.identity.object_sha256&&/^[0-9a-f]{40}$/.test(d.git_blob),pin(d));continue;}
      check("original_text_descriptor:"+folder+":"+role,typeof F[folder+"/"+leaf]==="string"&&eq(P(F[folder+"/"+leaf]),pin(d)),{path:folder+"/"+leaf,pin:pin(d)});
    }
  }
  check("foundation_identity_reused",eq(origin.accepted_identity,spec.dependencies[foundation])&&origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3",origin.accepted_identity);
  check("existing_foundation_source_body",P(input.foundationRaw).bytes===218799&&P(input.foundationRaw).sha256===spec.dependencies[foundation].source_sha256&&P(input.foundationRaw).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2",P(input.foundationRaw));
  const authorIds=[
    ["c8973717f350d03e2832c142c6cfd3ee42ddfa49","45a2ffca8f182e489c5de5362622f3fe01a55ede","f41b957a980bb73f0c5fe7d83cc6920f712d55f0","c89c299b5b541b95da99ea2835ac91344eb7d7df"],
    ["f6d315763d3733661602f1663a1805250c1cd525","953c9c005ce9b0b9214b660941b39c3ca5621bd7","8af7a2ca7060b690d8b38b329189d95c7b0526eb","4c37a21113ef04dd5eb74117ed143561df9da024"]
  ];
  const targetBindings=[],counts=[1,3],orders=["examples_then_queries","queries_then_examples"];
  const sourceMap={[foundation]:input.foundationRaw,[repeat]:F["original-repeat-zero/source.lean.txt"],[incoming]:F["original-incoming/source.lean.txt"]};
  function stripLean(s){
    let out="",i=0,depth=0;
    while(i<s.length){
      if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}
      else if(s.startsWith("/-",i)){depth=1;i+=2;}
      else if(s.startsWith("--",i)){const n=s.indexOf("\n",i);i=n<0?s.length:n;}
      else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}}
      else out+=s[i++];
    }
    if(depth)throw Error("Unclosed Lean comment");return out;
  }
  const imports=s=>[...stripLean(s).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check("target_order_and_counts",eq(spec.modules.map(r=>r.module),modules)&&eq(spec.modules.map(r=>r.endpoints.length),counts)&&eq(spec.modules.map(r=>r.audit_query_order),orders),{modules,counts,orders});
  for(let index=0;index<2;index++){
    const row=spec.modules[index],short=row.module.split(".").pop(),prefix="targets/"+short+"/";
    const rawPacket=F[prefix+"SOURCE_PACKET.json"],rawDelta=F[prefix+"independent_source_delta_review.json"],rawOriginal=F[prefix+"original_full_source_packet.json"],rawFull=F[prefix+"original_full_source_review.json"];
    const sourcePacket=JSON.parse(rawPacket),delta=JSON.parse(rawDelta),original=JSON.parse(rawOriginal),full=JSON.parse(rawFull),meta=JSON.parse(F[prefix+"ENDPOINTS.json"]),oldMeta=JSON.parse(B(original.files["ENDPOINTS.json"]));
    const source=F["sources/"+short+".lean.txt"],audit=F[row.audit_path],oldSource=B(original.files[short+".lean.txt"]);
    sourceMap[row.module]=source;
    check("four_source_authorities:"+short,eq([rawPacket,rawDelta,rawOriginal,rawFull].map(s=>P(s).git_blob),authorIds[index])&&eq(packet.source_authorities[row.module],authorIds[index])&&eq(derivation.source_authorities[row.module],authorIds[index]),{ids:authorIds[index]});
    equal("independent_current_packet_read:"+short,rawPacket,input.currentPackets[index]);
    equal("independent_delta_review_read:"+short,rawDelta,input.deltaReviews[index]);
    equal("independent_original_full_review_read:"+short,rawFull,input.fullReviews[index]);
    equal("source_packet_complete_source:"+short,source,B(sourcePacket.files[short+".lean.txt"]));
    equal("source_packet_complete_audit:"+short,audit,B(sourcePacket.files["ImportedAudit.lean.txt"]));
    equal("source_packet_complete_metadata:"+short,F[prefix+"ENDPOINTS.json"],B(sourcePacket.files["ENDPOINTS.json"]));
    equal("original_full_audit_unchanged:"+short,audit,B(original.files["ImportedAudit.lean.txt"]));
    check("direct_delta_report_authority:"+short,delta.status==="PASS_NARROW_INDEPENDENT_TYPED_ALIAS_REPAIR"&&delta.reviewer==="/root/direct196_frontier"&&delta.source_author==="/root"&&delta.module===row.module&&eq(delta.packet,P(rawPacket)),{checks:delta.static_check_count,reviewer:delta.reviewer});
    check("direct_delta_checks:"+short,delta.static_check_count===[108,130][index]&&delta.static_checks.length===delta.static_check_count&&delta.static_checks.every(c=>c.pass===true)&&delta.source_correction_requested===false&&delta.native_execution===false&&delta.original_run_reacquisition===false,{checks:delta.static_check_count});
    check("current_source_audit_pins:"+short,eq(delta.source,P(source))&&eq(delta.audit,P(audit))&&row.source_bytes===P(source).bytes&&row.source_sha256===P(source).sha256&&row.audit_bytes===P(audit).bytes&&row.audit_sha256===P(audit).sha256,{source:P(source),audit:P(audit)});
    check("old_review_pins:"+short,eq(full.packet,P(rawOriginal))&&eq(full.source,P(oldSource))&&eq(full.audit,P(audit))&&eq(delta.original_source,P(oldSource))&&full.module===row.module,{packet:P(rawOriginal),source:P(oldSource)});
    check("original_full_review_checks:"+short,index===0?(full.status==="PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING"&&full.check_count===215&&full.checks.length===215&&full.checks.every(s=>typeof s==="string"&&s.length>0)&&full.correction_requested===false):(full.status==="PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING"&&full.static_check_count===272&&full.static_checks.length===272&&full.static_checks.every(c=>c.passed===true)&&eq(full.source_corrections_requested,[])),{checks:[215,272][index]});
    const oldHeaders=index===0?[full.reviewed_public_type]:full.full_public_declarations;
    check("public_headers_retained:"+short,eq(oldHeaders.map(s=>s.trim()),delta.public_headers.map(s=>s.trim())),{headers:oldHeaders.length,pins:oldHeaders.map(P)});
    check("complete_delta_type_and_audit:"+short,eq(delta.full_type_examples,row.type_examples)&&delta.full_audit===audit&&(index===0?full.full_imported_audit:full.full_audit)===audit,{types:row.type_examples.length});
    for(const k of ["module","endpoints","audit_header","type_examples","audit_layout"])check("unchanged_public_metadata:"+short+":"+k,eq(meta[k],oldMeta[k])&&eq(meta[k],row[k]),{field:k});
    check("exact_two_source_edits:"+short,eq(sourcePacket.repair.replacements,delta.replacements)&&delta.replacements.length===2,{edits:delta.replacements.map(r=>({before:P(r.before),after:P(r.after)}))});
    let repaired=oldSource;const steps=[];
    for(let k=0;k<delta.replacements.length;k++){
      const x=delta.replacements[k],at=repaired.indexOf(x.before);
      check("source_repair_unique:"+short+":"+k,eq(Object.keys(x).sort(),["after","before"])&&at>=0&&repaired.indexOf(x.before,at+1)<0&&source.split(x.after).length===2,{before:P(x.before),after:P(x.after),offset:at});
      steps.push({at,before:x.before,after:x.after});repaired=repaired.slice(0,at)+x.after+repaired.slice(at+x.before.length);
    }
    equal("source_repair_forward:"+short,repaired,source);
    for(let k=steps.length-1;k>=0;k--){const x=steps[k];check("source_repair_inverse_site:"+short+":"+k,repaired.slice(x.at,x.at+x.after.length)===x.after,{offset:x.at});repaired=repaired.slice(0,x.at)+x.before+repaired.slice(x.at+x.after.length);}
    equal("source_repair_inverse:"+short,repaired,oldSource);
    const queries=row.endpoints.map(n=>"#print axioms "+n+"\n").join("");
    const rendered=index===0?row.audit_header+row.type_examples.join("\n")+"\n"+queries:row.audit_header+queries+"\n"+row.type_examples.join("\n");
    equal("full_imported_audit_literal_order:"+short,rendered,audit);
    check("exact_full_type_count:"+short,row.audit_layout==="batched"&&row.type_examples.length===counts[index]&&row.endpoints.length===counts[index]&&(stripLean(audit).match(/^example\b/gm)||[]).length===counts[index],{count:counts[index],order:orders[index]});
    check("exact_source_imports:"+short,eq(imports(source),[incoming])&&eq(row.imports,[incoming])&&eq(imports(audit),[row.module]),{imports:imports(source)});
    for(const [label,raw]of [["source",source],["audit",audit]]){
      const clean=stripLean(raw);
      check("lexical_source_guard:"+short+":"+label,!/(^|\W)(sorry|admit|native_decide|axiom|unsafe|run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab)(?=\W|$)|#eval|@\[\s*extern|set_option\s+debug\./m.test(clean),{pin:P(raw)});
    }
    check("heartbeat_limit_unchanged:"+short,/set_option maxHeartbeats 4000000/.test(source)&&(/set_option maxHeartbeats 4000000/.test(oldSource)),{maxHeartbeats:4000000});
    check("row_origin_exact:"+short,eq(row.source_origin,spec.source_origins[row.module])&&row.original_source_commit===null&&eq([row.source_origin.packet_blob,row.source_origin.review_blob,row.source_origin.original_packet_blob,row.source_origin.original_full_review_blob],authorIds[index]),{origin:row.source_origin});
    check("source_inventory_exact:"+short,eq(packet.source_inventory[index],{module:row.module,source:P(source),audit:P(audit),endpoints:row.endpoints,full_type_count:counts[index],imports:[incoming],audit_query_order:orders[index]}),{module:row.module});
    targetBindings.push({module:row.module,packet:P(rawPacket),delta_review:P(rawDelta),original_packet:P(rawOriginal),original_full_review:P(rawFull),source:P(source),audit:P(audit),endpoints:row.endpoints,type_examples:row.type_examples,audit_query_order:orders[index]});
  }
  const closure=new Set(),todo=[...modules];while(todo.length){const n=todo.pop();if(closure.has(n))continue;check("import_closure_source:"+n,typeof sourceMap[n]==="string",{module:n});closure.add(n);for(const q of imports(sourceMap[n]).filter(n=>n.startsWith("P196.")))todo.push(q);}
  check("exact_import_closure_five",eq([...closure].sort(),[foundation,repeat,incoming,...modules].sort()),{modules:[...closure]});


  function preparationModel(files,s,driverName,schema,provenanceNames,label){
    const staged={},receipts={};
    const stage=(path,body)=>{
      check(label+":unique_staged_path:"+path,!Object.hasOwn(staged,path),{path});
      const p=typeof body==="string"?P(body):body;staged[path]={bytes:p.bytes,sha256:p.sha256};
    };
    for(const n of [driverName,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py"])stage(n,files[n]);
    for(const row of s.modules){
      const short=row.module.split(".").pop();stage("work/"+row.module.replaceAll(".","/")+".lean",files["sources/"+short+".lean.txt"]);stage(row.audit_path,files[row.audit_path]);
      for(const n of provenanceNames){const rel="targets/"+short+"/"+n;stage("provenance/"+rel,files[rel]);}
    }
    const o=JSON.parse(files["FOUNDATION_ORIGIN.json"]),copied=[];
    for(const [suffix,key]of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
      const d=o.material[suffix];
      check(label+":foundation_copy_origin:"+suffix,d.commit==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&d.path.endsWith("P196/Foundations/LychrelDigitSums"+suffix)&&d.sha256===s.dependencies[foundation][key],pin(d));
      stage("work/"+foundation.replaceAll(".","/")+suffix,d);copied.push({suffix,...pin(d)});
    }
    for(const [key,folder]of [["accepted_repeat_zero","repeat-zero"],["accepted_incoming","incoming"]]){
      const b=s[key];for(const [role,suffix]of [["source",".lean"],["object",".olean"]])stage("work/"+b.module.replaceAll(".","/")+suffix,b.files[role]);
      for(const [role,d]of Object.entries(b.files))if(!["source","object"].includes(role))stage("provenance/"+folder+"/"+role,d);
    }
    for(const n of ["input.json","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","incoming/EXPECTED_ROW.json"])stage("provenance/"+n,files[n]);
    const pins=b=>Object.fromEntries(Object.entries(b.files).map(([role,d])=>[role,pin(d)])),r=s.accepted_repeat_zero,i=s.accepted_incoming;
    const rReceipt={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module:repeat,identity:r.identity,source_candidate:r.source_candidate,workflow_run:String(r.workflow_run),original_batch_index:3,original_batch_modules:r.original_batch_modules,original_endpoint_counts:r.original_endpoint_counts,original_accepted_prefix:r.original_accepted_prefix,restored_modules:[foundation,repeat],original_files:pins(r),native_processes:0,dependency_compilations:0,dependency_replays:0};
    const iReceipt={status:"EXACT_ORIGINAL_INCOMING_FULL2_BATCH_PREFIX_VALIDATED_COPY_ONLY",module:incoming,identity:i.identity,source_candidate:i.source_candidate,workflow_run:String(i.workflow_run),original_batch_index:1,original_batch_modules:i.original_batch_modules,original_endpoint_counts:i.original_endpoint_counts,original_dependencies:i.original_dependencies,original_accepted_prefix:i.original_accepted_prefix,restored_modules:[foundation,repeat,incoming],prefix_objects_restored:false,original_files:pins(i),native_processes:0,dependency_compilations:0,dependency_replays:0};
    const fReceipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:o.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
    for(const [n,v]of [["REPEAT_ZERO_COPY_RECEIPT.json",rReceipt],["INCOMING_COPY_RECEIPT.json",iReceipt],["FOUNDATION_COPY_RECEIPT.json",fReceipt]]){const raw=save(v);stage("provenance/"+n,raw);receipts[n]={value:v,pin:P(raw),raw};}
    const map=Object.fromEntries(Object.keys(staged).sort().map(n=>[n,staged[n]]));
    const c={schema,status:s.status,modules:s.modules,dependencies:s.dependencies,accepted_repeat_zero:r,accepted_incoming:i,toolchain:s.toolchain,checker_commit:s.checker_commit,runtime:s.runtime,source_origins:s.source_origins,dependency_compilations:0,dependency_replays:0,files:map};
    return{control:c,raw:save(c),files:map,receipts};
  }
  const prepared=preparationModel(F,spec,packet.driver,"p196-r91-seventeen-nine-following-two-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","independent_source_delta_review.json","original_full_source_packet.json","original_full_source_review.json"],"current");
  const previous=preparationModel(BF,oldSpec,"offset_seven_wrap_two_gate.py","p196-r91-offset-seven-wrap-two-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"],"baseline");
  equal("baseline_whole_control_rebuilt",previous.raw,baseline.expected_prepared_control.content);
  check("baseline_73_files_and_pin",Object.keys(previous.files).length===73&&P(previous.raw).bytes===73359&&P(previous.raw).sha256==="468c9d4848c2978a6edac7088a7850cdc43da55cb0d697c49dee5dc63b64f4ac",P(previous.raw));
  equal("current_whole_control_rebuilt",prepared.raw,packet.expected_prepared_control.content);
  equal("current_payload_control_copy",prepared.raw,F["EXPECTED_PREPARED_CONTROL.json"]);
  check("current_77_files_and_pin",Object.keys(prepared.files).length===77&&eq(P(prepared.raw),pin(packet.expected_prepared_control))&&P(prepared.raw).sha256==="a19abd0f03400722fc493a242d324f04714026cb04d324bc45982a79c0e20845",P(prepared.raw));
  for(const [n,d]of Object.entries(prepared.files))check("exact_prepared_file:"+n,eq(control.files[n],d),d);
  for(const n of Object.keys(prepared.receipts)){
    equal("copy_receipt_unchanged:"+n,prepared.receipts[n].raw,previous.receipts[n].raw);
    check("zero_old_native_receipt:"+n,prepared.receipts[n].value.native_processes===0&&prepared.receipts[n].value.dependency_compilations===0&&prepared.receipts[n].value.dependency_replays===0,prepared.receipts[n].pin);
  }
  equal("actual_original_foundation_copy_receipt",prepared.receipts["FOUNDATION_COPY_RECEIPT.json"].raw,F["original-incoming/foundation_copy.json"]);
  equal("actual_original_repeat_copy_receipt",prepared.receipts["REPEAT_ZERO_COPY_RECEIPT.json"].raw,F["original-incoming/repeat_zero_copy.json"]);
  const oldObjects=Object.keys(prepared.files).filter(n=>n.startsWith("work/")&&n.endsWith(".olean"));
  check("only_three_original_objects_staged",eq(oldObjects.sort(),[foundation,repeat,incoming].map(n=>"work/"+n.replaceAll(".","/")+".olean").sort()),{objects:oldObjects});
  check("center_prefix_validation_only",!Object.keys(prepared.files).some(n=>n.startsWith("work/")&&n.includes("CenterGap"))&&prepared.receipts["INCOMING_COPY_RECEIPT.json"].value.prefix_objects_restored===false&&Object.keys(prepared.files).some(n=>n==="provenance/incoming/prefix_source"),{prefix_only:"provenance/incoming"});
  check("no_tenseven_staged_or_executed",!Object.keys(prepared.files).some(n=>n.startsWith("work/")&&n.includes("TenSeven"))&&!driver.includes('"'+successfulOld+'"'),{excluded:successfulOld});
  check("all_current_inputs_complete",!prepared.raw.includes("PENDING"),{control:P(prepared.raw)});
  const prepGuards=[
    "require({p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()}==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs')",
    "require(pin(manifest_raw)['sha256']==args.expected_manifest,'Exact manifest differs')",
    "require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs')",
    "require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')",
    "incoming_binding=incoming_adapter.require_ready(spec)",
    "repeat_spec=incoming_adapter.repeat_zero_view(spec)",
    "incoming_receipt=incoming_adapter.validate_incoming(spec,incoming_originals,expected_incoming,engine.parse_axioms)",
    "require(row['audit_query_order']==AUDIT_QUERY_ORDERS[index],'Exact audit query order differs')",
    "require(audit.decode()==intended_audit,'Expanded audit differs')",
    "engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])",
    "require(rebuilt.encode()==source,'Typed-alias repair has an unreviewed source delta')",
    "require(file_body(original['files']['ImportedAudit.lean.txt']).encode()==audit,'Original full imported audit must remain unchanged')",
    "require([v.strip() for v in original_headers]==[v.strip() for v in review['public_headers']],'Public declarations changed across typed-alias repair')",
    "for role,suffix in [('source','.lean'),('object','.olean')]: install(packet/('work/'+INCOMING.replace('.','/')+suffix),incoming_originals[role])",
    "if role not in ('source','object'): install(packet/'provenance/incoming'/role,raw)"
  ];
  for(let i=0;i<prepGuards.length;i++)check("preparer_required_guard:"+i,prep.includes(prepGuards[i]),{literal:prepGuards[i]});
  check("exact_validation_block_in_preparer",prep.includes(F["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"])&&eq(P(F["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"]),derivation.preparer_validation_block),P(F["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"]));
  check("preparer_host_and_repository_guards",prep.includes("os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY"),{branch,repository:"taco-jpg/p196-algorithm"});
  check("preparer_no_native_launch",!/\b(?:subprocess|Popen|os\.system|exec\(|eval\()/.test(prep),{native_launcher:false});
  check("immutable_git_copy_no_provider_intake",prep.includes("'https://api.github.com/repos/'+REPOSITORY+'/git/blobs/'+git")&&prep.includes("descriptor['bytes']<=32*1024*1024")&&prep.includes("Unexpected Git-blob redirect")&&prep.includes("base64.b64decode(''.join(blob['content'].split()),validate=True)")&&prep.includes("pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}")&&!/actions\/(?:runs|jobs)|\/logs\b|\/artifacts\//.test(prep),{proof_provider_acquisition:false});
  check("fresh_paths_and_no_symlinks",prep.includes("require(not output.exists(),'Fresh output required')")&&prep.includes("with path.open('xb')")&&prep.includes("Symlink rejected")&&driver.includes('h.require(not output.exists(), "Each attempt needs a fresh output directory")'),{overwrite:false});
  const driverGuards=[
    'if actual != set(control["files"]) | {"control.json"}:',
    'if f.is_symlink() or not f.resolve().is_relative_to(packet):',
    'if digest(__file__) != control["files"]["seventeen_nine_following_two_gate.py"]["sha256"]:',
    'h.require([row["audit_query_order"] for row in rows] == AUDIT_QUERY_ORDERS, "Exact audit query orders required")',
    'h.require(h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs")',
    'h.require(control["dependency_compilations"] == control["dependency_replays"] == 0,',
    'h.require(not (packet / rel).with_suffix(".olean").exists(), "New object present before execution")',
    'h.require(digest(obj) == object_hash, "Target object changed between proof stages")',
    'h.require(result["native_processes"] == 3, "Exactly three stages for this target required")',
    'h.require(h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required")',
    'incoming_adapter.validate_incoming(control, incoming_material, expected_incoming, h.parse_axioms)',
    'h.require(len(endpoints) == len(set(endpoints)) == 4, "Exactly four distinct endpoints required")'
  ];
  for(let i=0;i<driverGuards.length;i++)check("driver_required_guard:"+i,driver.includes(driverGuards[i]),{literal:driverGuards[i]});
  const preflightBegin=driver.indexOf("        if args.prepare_only:"),runtimeBegin=driver.indexOf('        h.require(os.environ.get("GITHUB_ACTIONS")');
  check("preflight_returns_before_runtime_and_native",preflightBegin>=0&&runtimeBegin>preflightBegin&&driver.slice(preflightBegin,runtimeBegin).includes("return 0")&&runtimeBegin<driver.indexOf('            records.append(h.run_stage("compile",'),{native_before_preflight_return:false});
  check("runtime_thread_affinity_and_snapshot_checks",driver.includes('LEAN_NUM_THREADS="1"')&&driver.includes('os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})')&&loop.includes('h.check_snapshots(snapshots)')&&loop.includes('h.validate_runtime(args, control)'),{threads:1});
  check("honest_partial_failure_result",driver.includes('"accepted_modules": accepted')&&driver.includes('"scope": "Only separately completed module results retain acceptance"')&&driver.includes('"status": "FAILED"')&&driver.indexOf('accepted.append(item)')>driver.indexOf('records.append(h.run_stage("audit"'),{prior_completed_modules_only:true});
  check("fixed_audit_order_literals",prep.includes('AUDIT_QUERY_ORDERS=["examples_then_queries","queries_then_examples"]')&&driver.includes('AUDIT_QUERY_ORDERS = ["examples_then_queries", "queries_then_examples"]')&&driver.includes('COUNTS = [1, 3]'),{orders});
  const workflow=F["workflow.template.yml"].replaceAll("__PAYLOAD_MANIFEST_SHA256__",P(F["payload_manifest.json"]).sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P(prepared.raw).sha256);
  equal("rendered_workflow_entire",workflow,packet.workflow.content);
  check("rendered_workflow_pin",eq(P(workflow),pin(packet.workflow))&&P(workflow).bytes===5313&&P(workflow).git_blob==="6bddec6599b8fbc5f8e4a7fe39963ed11eca1649",P(workflow));
  const wfChecks=[
    "    branches: ["+branch+"]",
    "permissions:\n  contents: read\n  actions: read",
    "defaults:\n  run:\n    shell: bash",
    "  cancel-in-progress: false",
    "    timeout-minutes: 210",
    "actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683",
    "          fetch-depth: 1\n          filter: blob:none\n          persist-credentials: false",
    "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02",
    "actions/artifacts/17786433755/zip",
    "--prepare-only",
    "          retention-days: 30"
  ];
  wfChecks.forEach((s,i)=>check("workflow_guard:"+i,workflow.includes(s),{literal:s}));
  check("workflow_prepare_preflight_runtime_native_order",workflow.indexOf("id: prepare")<workflow.indexOf("--prepare-only")&&workflow.indexOf("--prepare-only")<workflow.indexOf("id: runtime")&&workflow.indexOf("id: runtime")<workflow.indexOf("id: native")&&workflow.indexOf("id: native")<workflow.indexOf("Export exact allowlisted original bytes"),{prepare_before_native:true});
  check("workflow_always_custody_and_no_ref_writes",(workflow.match(/if: always\(\)/g)||[]).length===3&&!/contents: write|git push|gh workflow|workflow_dispatch|create_ref/.test(workflow)&&!/__PAYLOAD|__PREPARED/.test(workflow),{always_steps:3,ref_writes:false});
  check("metadata_outside_payload_rule",facts.publication_rule.includes("outside the exact payload directory")&&facts.publication_rule.includes("no extra file")&&!Object.keys(F).some(n=>/local.support.review|ROOT_BINDING|FINAL_BINDING/.test(n)),{payload_members:137});
  const exportText=F["export_console_evidence.py"],allow=[...exportText.matchAll(/^\s*\("([^"]+)", (\d+)\),$/gm)].map(m=>({path:m[1],limit:Number(m[2])}));
  check("bounded_exact_export_allowlist",allow.length===48&&new Set(allow.map(a=>a.path)).size===48&&allow.every(a=>a.path.startsWith("r91-seventeen-nine-following-two-")&&a.limit>0),{members:allow.length});
  for(const [index,name]of modules.entries()){
    const short=name.split(".").pop(),prefix="r91-seventeen-nine-following-two-run/modules/"+String(index).padStart(2,"0")+"-"+short+"/";
    check("export_complete_new_module:"+short,["result.json","ImportedAudit.lean","evidence/control.json","evidence/dependency-reuse.json","evidence/compile.json","evidence/compile.log","evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log"].every(n=>allow.some(a=>a.path===prefix+n))&&allow.some(a=>a.path==="r91-seventeen-nine-following-two-run/work/"+name.replaceAll(".","/")+".olean"),{module:name});
  }
  check("export_recorder_data_only",!/\b(?:subprocess|Popen|os\.system|urlopen|requests)\b/.test(exportText+F["save_job_outcomes.py"])&&F["save_job_outcomes.py"].includes('"canonical_acceptance_claimed": False')&&F["save_job_outcomes.py"].includes('"publisher_executed": False')&&F["save_job_outcomes.py"].includes('"native_processes_launched_by_this_recorder": 0'),{native:false,publication:false});


  const approval=JSON.parse(input.rootApprovalRaw),failed=JSON.parse(F["history/ORIGINAL_PAIR_FAILURE.json"]),custody=JSON.parse(F["history/ORIGINAL_PAIR_CUSTODY_LOCATOR.json"]),compile=JSON.parse(F["history/failed-f41b/ORIGINAL_COMPILE.json"]);
  equal("actual_mixed_root_approval_raw",F["history/OFFSET_SEVEN_ROOT_ACCEPTANCE.json"],input.rootApprovalRaw);
  check("actual_original_mixed_identity",approval.candidate==="a37fd1e4564716dee821b954125b60f5bb62cbbd"&&String(approval.run)==="51920695909"&&String(approval.job)==="160526983325"&&approval.attempt===1&&approval.status==="ACCEPTED_ORIGINAL_FIRST_FULL1_AGGREGATE_FAILED",{candidate:approval.candidate,run:approval.run,job:approval.job});
  check("actual_root_original_review_complete",approval.checks_passed===143&&approval.checks.length===145&&approval.checks.every(c=>c.pass===true)&&approval.decoder_checks===566&&approval.dependency_compilations===0&&approval.dependency_replays===0,{declared_root_checks:143,actual_passing_entries:145,unique_check_names:142,decoder_checks:566});
  check("mixed_prefix_not_full_batch_acceptance",approval.module===successfulOld&&approval.aggregate.status==="FAILED"&&approval.aggregate.failed_module===modules[0]&&approval.aggregate.native_processes===4&&approval.aggregate.accepted_modules===1&&approval.unaccepted_failure.object_absent===true&&approval.unaccepted_failure.replay_audit_not_reached===true,{aggregate:approval.aggregate});
  check("previous_provider_acquisition_not_repeated",eq(approval.original_provider_intake,{logs:1,archives:0})&&custody.original_log_acquisitions===1&&custody.original_archive_acquisitions===0&&custody.full_custody_files_reacquired_by_controller_author===0,{original_logs:1,original_archives:0,current_acquisitions:0});
  equal("actual_original_failed_source",F["history/failed-f41b/ORIGINAL_FAILED_SOURCE.lean.txt"],BF["sources/ElevenFiveFourSeventeenNineIncoming.lean.txt"]);
  check("original_failed_source_binding",P(F["history/failed-f41b/ORIGINAL_FAILED_SOURCE.lean.txt"]).sha256===compile.source_sha256&&compile.source_sha256==="30c362d891da670438fc708c7fea8e72ae7665ecd14d97c9b13e4647e4e106dd"&&compile.audit_source_sha256===targetBindings[0].audit.sha256,{source:P(F["history/failed-f41b/ORIGINAL_FAILED_SOURCE.lean.txt"])});
  check("original_failure_receipt_and_log",eq(compile,approval.unaccepted_failure.compile)&&compile.exit_code===1&&compile.status==="FAIL"&&compile.stage==="compile"&&compile.seconds===3.074804266000001&&compile.log_sha256===P(F["history/failed-f41b/ORIGINAL_COMPILE.log"]).sha256&&eq(P(F["history/failed-f41b/ORIGINAL_COMPILE.log"]),approval.unaccepted_failure.compile_log),{compile_pin:P(F["history/failed-f41b/ORIGINAL_COMPILE.json"]),log:P(F["history/failed-f41b/ORIGINAL_COMPILE.log"])});
  check("precise_observed_failure_sites",F["history/failed-f41b/ORIGINAL_COMPILE.log"].includes(":180:56: error: omega")&&F["history/failed-f41b/ORIGINAL_COMPILE.log"].includes(":184:56: error: omega"),{sites:["180:56","184:56"]});
  check("source_repair_failure_record_exact",eq(failed,JSON.parse(F["targets/ElevenFiveFourSeventeenNineIncoming/SOURCE_PACKET.json"]).repair)&&failed.failed_object_accepted===false&&failed.original_run===approval.run&&failed.original_job===approval.job&&failed.original_candidate===approval.candidate,{packet:failed.original_packet});
  check("original_log_custody_pin_consistent",eq(custody.whole_log,approval.original_log)&&eq(custody.whole_log,failed.original_whole_log)&&eq(custody.root_acceptance,P(input.rootApprovalRaw))&&custody.carrier===packet.proposed_primary_parent&&custody.prefix==="reports/research/Direct196Nongrowth/OffsetSevenWrapTwo/51920695909_1",{carrier:custody.carrier,log:custody.whole_log});
  check("mixed_outcome_frozen_without_false_acceptance",packet.original_mixed_pair_outcome.candidate===approval.candidate&&String(packet.original_mixed_pair_outcome.run)===String(approval.run)&&packet.original_mixed_pair_outcome.carrier===custody.carrier&&packet.original_mixed_pair_outcome.successful_module_excluded===successfulOld&&packet.original_mixed_pair_outcome.failed_module_repaired===modules[0]&&packet.original_mixed_pair_outcome.following_original_native_runs===0,{outcome:packet.original_mixed_pair_outcome});
  const observedLimits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200};
  check("unchanged_actual_original_limits",eq(compile.limits,observedLimits)&&approval.records.every(r=>eq(r.limits,observedLimits))&&helper.includes("MEMORY = 8 * 1024**3")&&helper.includes("SECONDS = 1200"),observedLimits);
  findings.push(
    {id:"complete_frozen_payload",finding:"The entire 137-file proposal and 136-member manifest reconstruct independently to the expected 19-tree Git payload. No installed candidate or ref is claimed by this review."},
    {id:"baseline_retention",finding:"All 95 raw bodies from the independently reviewed 501abba baseline remain exact, including original dependency receipts, sources, earlier controls, and historical workflow."},
    {id:"bounded_controller_delta",finding:"Every change to the five executable or workflow texts reverses through 41 literal recipes: 16 preparer, 14 driver, six workflow, four exporter, one outcome recorder. Whole-file reconstruction excludes unrecorded control edits."},
    {id:"historical_approval_count_discrepancy",finding:"The immutable Root approval declares 143 checks but contains 145 passing entries with 142 distinct names. Its exact bytes, declared value and actual inventory are retained separately; no count is silently corrected and no native acceptance is inferred from that count."},
    {id:"original_and_delta_source_authorities",finding:"Each target binds the original whole-source review separately from Direct's two-site typed-alias repair review. The older review is not relabeled as covering repaired bytes."},
    {id:"incoming_full1",finding:"The repaired Incoming target is exact c897 source 7999 bytes with unchanged full1 imported audit; its two typed local equalities reverse to the actual previously failed source."},
    {id:"following_full3",finding:"The Following target is exact f6d source 17633 bytes with unchanged full3 imported audit. The preventative typed-alias repair has no claimed original native failure or performance result."},
    {id:"audit_order",finding:"Incoming retains examples before axiom queries. Following retains axiom queries before examples. Fixed order constants, complete type examples and exact byte renderings are checked by both preparation and native driver."},
    {id:"only_new_two_modules",finding:"Only Incoming and Following are scheduled, with endpoint counts one and three and exactly six new compile/replay/audit processes on full success."},
    {id:"successful_tenseven_excluded",finding:"The previously accepted TenSeven module is absent from active targets, work objects and dependency closure; its original acceptance remains historical custody only."},
    {id:"old_three_copy_only",finding:"The dependency identities remain exactly Foundation, accepted RepeatZero and accepted RepeatZeroIncoming. Their source/object data are copied, with no old compilation or replay."},
    {id:"incoming_context_not_erased",finding:"Incoming's original index-one full2 result retains its original batch, accepted CenterGap prefix and complete receipts. That prefix is validated in provenance and is not staged as an executable dependency."},
    {id:"repeat_original_context",finding:"RepeatZero retains its original batch index, full2 result and accepted-prefix context through its unchanged adapter and descriptors."},
    {id:"independent_preparation_model",finding:"An independent data-only model reconstructs all 77 staged file descriptors and the full 80289-byte prepared control, plus the prior 73359-byte baseline control."},
    {id:"actual_copy_receipts",finding:"All three new copy receipts equal the prior reviewed copy receipts. Foundation and RepeatZero receipts also equal the preserved actual original Incoming receipt texts."},
    {id:"runtime_and_limits",finding:"The stage helper, 2118-byte run_stage, runtime hydrator, source guard and both dependency adapters are unchanged. The actual stage call span, resource limits, warningAsError, single thread and same-object checks are retained."},
    {id:"strict_preflight",finding:"Hosted preparation requires exact payload membership and hashes; preflight returns before runtime/native work. New source objects must be absent before compilation. Extra review metadata must remain outside the strict payload."},
    {id:"failure_custody",finding:"Root's original mixed outcome binds accepted TenSeven and failed Incoming separately. Incoming's exact failed source, compile receipt and two diagnostic sites remain preserved; no object, replay or imported audit is fabricated."},
    {id:"workflow_behavior",finding:"The complete rendered workflow uses the dedicated fresh branch, explicit bash with pipeline failure behavior, pinned action revisions, read-only permissions, unchanged runtime hydration and always-run original evidence preservation."},
    {id:"no_new_original_intake",finding:"This review reads only existing immutable packets and held source/context bytes. It performs no provider-original acquisition, native action, generated Python execution or ref mutation."},
    {id:"source_not_native_acceptance",finding:"Source approvals and this controller result do not establish successful execution, performance, global orbit claims or new canonical acceptance."},
    {id:"root_final_authority",finding:"Root must bind the actual candidate, ordered parent, installed workflow, payload and prepared-control hashes before its exclusive activation; a later original intake remains required."},
    {id:"private_identity",finding:"The expired private Serotine lease is not used or represented as live. This immutable review work stays within the previously authorized GitHub scope."}
  );
  return{
    schema:"p196-support-independent-seventeen-nine-following-controller-review-v1",
    status:"PASS_INDEPENDENT_INACTIVE_CONTROLLER_ONLY_NO_NATIVE",
    reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",
    activation_and_original_custody_owner:"/root",
    proposal:P(input.proposalRaw),baseline:P(input.baselineRaw),prior_independent_controller_review:P(input.baselineReviewRaw),
    scope,branch,directory:dir,workflow_path:workflowPath,
    proposed_primary_parent:packet.proposed_primary_parent,proposed_additional_commit_parents:[],
    payload:{files:137,trees:Object.keys(trees.trees).length,tree:trees.root},
    manifest:P(F["payload_manifest.json"]),workflow:P(workflow),prepared_control:P(prepared.raw),
    prepared_file_count:Object.keys(prepared.files).length,prepared_files:prepared.files,
    copy_receipts:Object.fromEntries(Object.entries(prepared.receipts).map(([n,d])=>[n,{pin:d.pin,value:d.value}])),
    inherited_function_spans:inherited,native_call_span:P(callSpan),native_helper:P(helper),run_stage:P(runStage),
    target_bindings:targetBindings,root_mixed_original_approval:P(input.rootApprovalRaw),
    original_mixed_outcome:packet.original_mixed_pair_outcome,
    historical_root_check_inventory:{declared:143,passing_entries:145,unique_names:142,immutable_bytes_preserved:true},
    dependency_context:{repeat_zero:pin(P(save(rBound))),incoming:pin(P(save(iBound))),original_object_bodies_read_in_this_review:false,three_old_objects_copied_only:true,center_prefix_staged:false},
    checks_passed:checks.length,checks,findings_count:findings.length,findings,
    correction_requested:false,final_candidate_binding:"PENDING_ROOT_ACTUAL_CANDIDATE_AND_FRESH_GUARDS",
    execution:{independent_data_only_javascript:true,author_programs_executed:false,python_executed:false,lean_executed:false,checker_executed:false,native_processes:0,old_native_processes:0,provider_log_acquisitions:0,provider_proof_archives_acquired:0,host_probes:0,ref_mutations:0},
    private_claim:"Expired; no live lease asserted.",
    reproduction_inputs:{proposal:P(input.proposalRaw),baseline:P(input.baselineRaw),baseline_review:P(input.baselineReviewRaw),root_mixed_approval:P(input.rootApprovalRaw),foundation_source:P(input.foundationRaw),current_packets:input.currentPackets.map(P),delta_reviews:input.deltaReviews.map(P),original_full_reviews:input.fullReviews.map(P)}
  };
}
