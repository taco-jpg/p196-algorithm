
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

function decodeBase64Binary(encoded) {
 if(encoded.length%4!==0||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(encoded))throw new Error("Invalid base64");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<encoded.length;i+=4){const a=alphabet.indexOf(encoded[i]),b=alphabet.indexOf(encoded[i+1]),c=encoded[i+2]==="="?0:alphabet.indexOf(encoded[i+2]),d=encoded[i+3]==="="?0:alphabet.indexOf(encoded[i+3]);out.push((a<<2)|(b>>4));if(encoded[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(encoded[i+3]!=="=")out.push(((c&3)<<6)|d);}
 return out.map(x=>String.fromCharCode(x)).join("");
}
function decodeConsole(raw,decodeBase64,binarySHA256,textSHA256){
  const frames=[];
  for(const line of raw.split("\n")){
    const m=line.match(/P196_R91_ZERO_FOLLOWING_THREE_R1_BYTES_V1 ([A-Z_]+) (\{.*\})$/);
    if(m)frames.push({event:m[1],value:JSON.parse(m[2])});
  }
  const require=(ok,msg)=>{if(!ok)throw Error(msg)};
  require(frames.filter(x=>x.event==="BEGIN").length===1,"unique BEGIN");
  require(frames.filter(x=>x.event==="END").length===1,"unique END");
  const files={},statuses={};let active=null,checks=2;
  for(const f of frames){
    const v=f.value;
    if(f.event==="FILE_BEGIN"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique file begin");
      require(v.status==="EXACT"&&v.encoding==="base64"&&v.chunk_bytes===32768,"exact file header");
      active={begin:v,chunks:[]};checks+=2;
    }else if(f.event==="CHUNK"){
      require(active&&v.path===active.begin.path,"chunk belongs to open file");
      require(v.index===active.chunks.length&&v.chunks===active.begin.chunks,"chunk index/count");
      const data=decodeBase64(v.data_base64);
      require(data.length===v.bytes&&binarySHA256(data)===v.sha256,"chunk bytes/hash");
      active.chunks.push(v);checks+=3;
    }else if(f.event==="FILE_END"){
      require(active&&v.path===active.begin.path,"file end belongs to open file");
      const h=active.begin;require(v.status==="EXACT"&&v.bytes===h.bytes&&v.sha256===h.sha256&&v.chunks===h.chunks,"end header identity");
      require(active.chunks.length===h.chunks,"complete file chunks");
      const bytes=active.chunks.map(x=>decodeBase64(x.data_base64)).join("");
      require(bytes.length===h.bytes&&binarySHA256(bytes)===h.sha256,"whole file bytes/hash");
      let text=null;if(!v.path.endsWith(".olean"))text=decodeURIComponent(escape(bytes));
      files[v.path]={bytes:h.bytes,sha256:h.sha256,text,base64_chunks:active.chunks.map(x=>x.data_base64),begin:h,end:v};
      active=null;checks+=4;
    }else if(f.event==="FILE_STATUS"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique absent member");
      statuses[v.path]=v;checks++;
    }else require(f.event==="BEGIN"||f.event==="END","recognized frame kind");
  }
  require(active===null,"no unfinished file");checks++;
  const footer=frames.find(x=>x.event==="END").value;
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  require(textSHA256(JSON.stringify(canon(footer.members)))===footer.members_sha256,"inventory hash");checks++;
  require(footer.members.length===62&&Object.keys(files).length+Object.keys(statuses).length===62,"complete allowlist");checks++;
  require(new Set(footer.members.map(x=>x.path)).size===62,"unique inventory");checks++;
  for(const m of footer.members){
    if(m.status==="EXACT")require(files[m.path]&&files[m.path].bytes===m.bytes&&files[m.path].sha256===m.sha256,"inventory exact member");
    else require(statuses[m.path]&&statuses[m.path].status===m.status,"inventory absent member");
    checks++;
  }
  require(Object.values(files).reduce((a,f)=>a+f.bytes,0)===footer.exported_raw_bytes,"total exact bytes");checks++;
  return {schema:"p196-console-custody-decoded-v1",checks,frames,files,statuses,footer};
}
function decodeOriginalZeroFollowingThreeR1(raw){return decodeConsole(raw,decodeBase64Binary,s=>sha256(Array.from(s,c=>c.charCodeAt(0))),s=>sha256(utf8(s)));}

function validateThreeR1Original(rawLog,rawProposal){
  const checks=[],ok=(name,p)=>{if(!p)throw Error(name);checks.push({name,passed:true});};
  const hash=s=>sha256(utf8(s)),pin=s=>({bytes:utf8(s).length,sha256:hash(s),git_blob:gitBlob(utf8(s))});
  const d=decodeOriginalZeroFollowingThreeR1(rawLog),p=JSON.parse(rawProposal),get=path=>{if(!d.files[path]||d.files[path].text===null)throw Error("Missing original text "+path);return d.files[path].text;},j=path=>JSON.parse(get(path));
  const stem="r91-zero-following-three-r1",run=stem+"-run",prepare=stem+"-prepare",preflight=stem+"-preflight";
  const commit="4dae1f189b95a90eada5f9ec0b7fde9a31fca584",runId="51917488653";
  ok("Exact original whole log",hash(rawLog)==="0705b4eb847078969e8b612673f14f66ff132ca3e13477af3e8b4e5531e9118f");
  ok("Exact independently reviewed controller",hash(rawProposal)==="e067e4c19f7d4ff297b5bcad1583fab950eb998dc8c07f6f5aa71bdf9d73d08b");
  ok("All59 originals and3 explicit trace absences",Object.keys(d.files).length===59&&Object.keys(d.statuses).length===3&&Object.keys(d.statuses).every(x=>x.endsWith(".trace")));
  const expectedControl=p.files["PREPARED_CONTROL_REPRODUCED.json"].content;
  ok("Exact UTF8 original prepared control",get(prepare+"/packet/control.json")===expectedControl);
  const escapedControl=expectedControl.replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  for(const path of [preflight+"/control.json",run+"/control.json"])ok("Exact unchanged producer ensure_ascii control witness "+path,get(path)===escapedControl);
  const control=JSON.parse(expectedControl),prep=j(prepare+"/preparation.json"),pf=j(preflight+"/result.json"),root=j(run+"/result.json"),outcomes=j(stem+"-job-outcomes.json"),runtime=j(stem+"-runtime-receipt.json"),copy=j(prepare+"/packet/provenance/FOUNDATION_COPY_RECEIPT.json");
  ok("Actual preparation target",prep.source_commit===commit&&prep.workflow_run===runId&&prep.control_sha256===p.expected_prepared_control.sha256&&prep.payload_manifest_sha256===p.manifest.sha256);
  ok("Preparation did no native work",prep.native_processes===0&&prep.dependency_compilations===0&&prep.dependency_replays===0&&prep.provider_proof_archives_downloaded===0);
  ok("Actual preflight prepared only",pf.status==="PREPARED_ONLY"&&pf.native_processes===0);
  ok("Actual job outcomes exact commit/run/attempt",outcomes.source_commit===commit&&outcomes.workflow_run===runId&&outcomes.workflow_attempt==="1"&&outcomes.repository==="taco-jpg/p196-algorithm");
  ok("All actual job stages passed",["PREPARE_OUTCOME","RUNTIME_OUTCOME","NATIVE_OUTCOME"].every(k=>outcomes.outcomes[k]==="success"));
  ok("Recorder made no acceptance or native claim",outcomes.canonical_acceptance_claimed===false&&outcomes.publisher_executed===false&&outcomes.native_processes_launched_by_this_recorder===0);
  ok("Original runtime exact accepted artifact",runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&runtime.artifact_id===17786433755&&runtime.artifact_sha256==="5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8");
  ok("Original runtime exact unchanged bundle and manifest",runtime.bundle_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"&&runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
  ok("Runtime did no build or proof work",runtime.native_processes_launched===0&&runtime.runtime_builds===0&&runtime.p196_compilations===0&&runtime.p196_replays===0);
  ok("Original runtime catalogue failure honestly retained",runtime.source_workflow_catalogue_failure_preserved===true&&runtime.source_workflow_outcomes.outcomes.CATALOG_OUTCOME==="failure");
  ok("Accepted Foundation exact original copy",copy.status==="EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE"&&copy.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&copy.files.length===3);
  const expectedFoundation=[
    [".lean",218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","8a865176625283648a8a20dd2411ed77670eb0a2"],
    [".olean",13922984,"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","63f80c5d3211e3835241337b7622593246519fb3"],
    [".trace",24198,"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea","13b62a10abdbdb59c2e643241577588be9d7c70a"]
  ];
  for(const [suffix,bytes,sha,git]of expectedFoundation)ok("Original Foundation"+suffix,copy.files.some(v=>v.suffix===suffix&&v.bytes===bytes&&v.sha256===sha&&v.git_blob===git));
  ok("No old native or proof archive in Foundation copy",copy.native_processes===0&&copy.dependency_compilations===0&&copy.dependency_replays===0&&copy.provider_proof_archives_downloaded===0);

  const repeatCopy=j(prepare+"/packet/provenance/REPEAT_ZERO_COPY_RECEIPT.json"),oldRepeat=p.original_repeat_zero;
  ok("Actual RepeatZero original full2 copy status",repeatCopy.status==="EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY"&&repeatCopy.module==="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero");
  ok("Actual RepeatZero exact accepted source identity",repeatCopy.source_candidate===oldRepeat.source_candidate&&repeatCopy.workflow_run===oldRepeat.workflow_run&&canon(repeatCopy.identity)===canon(oldRepeat.identity));
  ok("Actual RepeatZero original batch index and full prior context",repeatCopy.original_batch_index===3&&canon(repeatCopy.original_batch_modules)===canon(oldRepeat.original_batch_modules)&&canon(repeatCopy.original_endpoint_counts)===canon(oldRepeat.original_endpoint_counts)&&canon(repeatCopy.original_accepted_prefix)===canon(oldRepeat.original_accepted_prefix));
  ok("RepeatZero original context not restored as extra imports",canon(repeatCopy.restored_modules)===canon(["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"]));
  for(const [key,expected]of Object.entries(oldRepeat.files)){const actual=repeatCopy.original_files[key];ok("Exact accepted original RepeatZero file "+key,!!actual&&actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob===expected.git_blob);}
  ok("No old native in actual RepeatZero copy",repeatCopy.native_processes===0&&repeatCopy.dependency_compilations===0&&repeatCopy.dependency_replays===0);
  ok("Prepared provenance input exact reviewed input",get(prepare+"/packet/provenance/input.json")===p.files["input.json"].content);
  ok("Prepared Foundation origin exact reviewed origin",get(prepare+"/packet/provenance/FOUNDATION_ORIGIN.json")===p.files["FOUNDATION_ORIGIN.json"].content);
  ok("Control exact Lean version and permitted independent dependencies",control.toolchain==="leanprover/lean4:v4.19.0"&&control.modules.length===3&&control.dependency_compilations===0&&control.dependency_replays===0);
  ok("Actual root full4 success",root.status==="THREE_MODULES_FOUR_ENDPOINTS_PASS"&&root.source_commit===commit&&root.workflow_run===runId&&root.accepted_modules.length===3&&root.endpoints.length===4&&root.native_processes===9);
  ok("No dependency compilation or replay",root.dependency_compilations===0&&root.dependency_replays===0);
  const names=["ElevenFiveFourFiveRepeatZeroCenterGap","ElevenFiveFourFiveRepeatZeroIncoming","ElevenFiveFourZeroPreviousQColumnFilter"],records=[],modules=[];
  const base="/home/runner/work/_temp/"+run,work=base+"/work",lean="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
  for(let i=0;i<names.length;i++){
    const name=names[i],moduleName="P196.Direct196Nongrowth."+name,rel="modules/"+String(i).padStart(2,"0")+"-"+name,dir=run+"/"+rel;
    const resultRaw=get(dir+"/result.json"),m=JSON.parse(resultRaw),meta=JSON.parse(p.files["targets/"+name+"/ENDPOINTS.json"].content),source=p.files["sources/"+name+".lean.txt"],audit=p.files["audits/"+name+".lean.txt"];
    const sourcePath=run+"/work/P196/Direct196Nongrowth/"+name+".lean",objectPath=sourcePath.slice(0,-5)+".olean",obj=d.files[objectPath],bytes=obj.base64_chunks.flatMap(s=>b64decode(s)),objectPin={bytes:bytes.length,sha256:sha256(bytes),git_blob:gitBlob(bytes)};
    const origRoot=root.accepted_modules[i],{result_path,result_sha256,...same}=origRoot;
    ok(name+" actual root member equals standalone result",canon(same)===canon(m)&&result_path===rel+"/result.json"&&result_sha256===hash(resultRaw));
    ok(name+" current original full success",m.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&m.module===moduleName&&m.source_commit===commit&&m.workflow_run===runId);
    ok(name+" actual source exact reviewed bytes",get(sourcePath)===source.content&&get(prepare+"/packet/work/P196/Direct196Nongrowth/"+name+".lean")===source.content&&m.source_sha256===source.sha256);
    ok(name+" literal actual full audit exact",get(dir+"/ImportedAudit.lean")===audit.content&&get(prepare+"/packet/audits/"+name+".lean.txt")===audit.content&&m.audit_sha256===audit.sha256);
    ok(name+" whole binary original exact",objectPin.bytes===obj.bytes&&objectPin.sha256===obj.sha256&&m.object_bytes===obj.bytes&&m.object_sha256===obj.sha256);
    ok(name+" exact source origin/review",m.original_source_packet_blob===p.files["targets/"+name+"/SOURCE_PACKET.json"].git_blob&&m.independent_source_review_blob===p.files["targets/"+name+"/support_source_review.json"].git_blob);
    ok(name+" all exact full public types",m.full_type_examples===[1,2,1][i]&&m.full_type_examples===meta.type_examples.length&&canon(m.explicit_type_examples)===canon(meta.type_examples)&&canon(m.endpoints)===canon(meta.endpoints));
    ok(name+" actual per-module control equals reviewed control",canon(j(dir+"/evidence/control.json"))===canon(control.modules[i]));
    ok(name+" exact controller and driver",m.control_sha256===p.expected_prepared_control.sha256&&m.driver_sha256===p.files["zero_following_three_gate.py"].sha256);
    ok(name+" actual exactly three new stages",m.native_processes===3&&m.records.length===3&&m.dependency_compilations===0&&m.dependency_replays===0);
    const depRaw=get(dir+"/evidence/dependency-reuse.json"),dep=JSON.parse(depRaw),fd=dep.original_dependencies["P196.Foundations.LychrelDigitSums"];
    ok(name+" original dependency Foundation exact",Object.keys(dep.original_dependencies).length===2&&fd.source_sha256===expectedFoundation[0][2]&&fd.object_sha256===expectedFoundation[1][2]&&fd.trace_sha256===expectedFoundation[2][2]&&fd.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
    ok(name+" dependency reuse zero old native",dep.dependency_compilations===0&&dep.dependency_replays===0&&dep.accepted_prior_targets.length===i);
    for(let a=0;a<i;a++){const prev=modules[a],actual=dep.accepted_prior_targets[a];ok(name+" exact actual preceding accepted target "+a,actual.module===prev.module&&actual.source_sha256===prev.source.sha256&&actual.object_sha256===prev.object.sha256&&actual.result_sha256===prev.result.sha256);}
    ok(name+" accepted original RepeatZero identity unchanged",canon(dep.original_dependencies["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"])===canon(repeatCopy.identity));
    for(const [jstage,stage]of ["compile","replay","audit"].entries()){
      const rec=j(dir+"/evidence/"+stage+".json"),log=get(dir+"/evidence/"+stage+".log");
      ok(name+" "+stage+" standalone actual record",canon(rec)===canon(m.records[jstage])&&rec.stage===stage&&rec.status==="PASS"&&rec.exit_code===0);
      ok(name+" "+stage+" original log identity",hash(log)===rec.log_sha256);
      ok(name+" "+stage+" exact actual inputs",rec.source_sha256===source.sha256&&rec.audit_source_sha256===audit.sha256&&rec.dependency_reuse_sha256===hash(depRaw));
      ok(name+" "+stage+" fixed resources",rec.limits.memory_bytes===8589934592&&rec.limits.cpu_seconds===1200&&rec.limits.wall_seconds===1200&&rec.seconds>=0&&rec.seconds<1200&&rec.LEAN_NUM_THREADS==="1");
      ok(name+" "+stage+" original current work directory",rec.cwd===work&&rec.LEAN_PATH===work);
      const command=stage==="compile"?[lean,"-DwarningAsError=true","-j1","-o",work+"/P196/Direct196Nongrowth/"+name+".olean",work+"/P196/Direct196Nongrowth/"+name+".lean"]:stage==="replay"?[checker,"-v",moduleName]:[lean,"-DwarningAsError=true","-j1",base+"/"+rel+"/ImportedAudit.lean"];
      ok(name+" "+stage+" exact canonical command",canon(rec.command)===canon(command));
      ok(name+" "+stage+" same original output object",rec.object_sha256===obj.sha256&&rec.object_bytes===obj.bytes);
      if(stage!=="compile")ok(name+" "+stage+" input is same compiled object",rec.input_object_sha256===obj.sha256);
      if(stage==="replay")ok(name+" checker log targets exact module",log.trim()==="replaying "+moduleName);
      else {
        const parsed={};for(const hit of log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g))parsed[hit[1]]=hit[2].split(",").map(s=>s.trim()).filter(Boolean);
        ok(name+" "+stage+" actual complete axiom output",canon(Object.keys(parsed))===canon(meta.endpoints)&&canon(parsed)===canon(m.axioms));
        ok(name+" "+stage+" only permitted axioms",Object.values(parsed).flat().every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
      }
      records.push({module:moduleName,stage,seconds:rec.seconds,command:rec.command,log:pin(log),source_sha256:source.sha256,object:objectPin});
    }
    modules.push({module:moduleName,mathematical_group:m.mathematical_group,endpoints:meta.endpoints,source:{bytes:source.bytes,sha256:source.sha256,git_blob:source.git_blob},audit:{bytes:audit.bytes,sha256:audit.sha256,git_blob:audit.git_blob},object:objectPin,result:pin(resultRaw),full_types:meta.type_examples,axioms:m.axioms,original_source_packet:m.original_source_packet_blob,independent_source_review:m.independent_source_review_blob,source_path:sourcePath,object_path:objectPath,audit_path:dir+"/ImportedAudit.lean",result_path:dir+"/result.json"});
  }
  ok("All nine original records captured",records.length===9);
  ok("All four public endpoints in original root result",canon(root.endpoints)===canon(modules.flatMap(m=>m.endpoints)));
  ok("All three mathematical groups exactly present",canon(root.endpoint_groups)===canon(Object.fromEntries(modules.map(m=>[m.mathematical_group,m.endpoints]))));
  const textInventory=Object.entries(d.files).filter(([path,v])=>v.text!==null).map(([path,v])=>({path,...pin(v.text)}));
  return {schema:"p196-root-corrected-three-r1-original-acceptance-v1",status:"PASS_ROOT_ORIGINAL_NINE_STAGES_FULL4_SOURCE_TYPES_OBJECTS_AND_RUNTIME",candidate:commit,run:Number(runId),job:160516686019,attempt:1,controller:"6d542bfa9d222725fd1b067e7be208839810b94a",controller_review:"4bd00fafb0d40c26b6e3671d4883fc457908ee57",original_log:pin(rawLog),original_log_acquisitions:1,original_archive_acquisitions:0,original_artifact:{id:17899523399,bytes:18350365,sha256:"4e54d1824a4cb84ee927f61b5babb83c69993e4bcf645524cae068894ffa7b44",acquired:false},decoder_checks:d.checks,root_check_count:checks.length,checks,modules,records,text_inventory:textInventory,absent:Object.values(d.statuses),new_native_processes:9,old_native_processes:0,owned_groups_before:164,owned_groups_after:167,P196:"UNRESOLVED",scope:"Exactly the physical repeat-zero center gap, two complete incoming/following endpoints, and the actual zero-previous-Q column filter under the stated hypotheses. Original Foundation and RepeatZero are reused without native work. No original196 entry, unbounded recurrence or global theorem is added."};
}

if(typeof module!=="undefined")module.exports={validateThreeR1Original};
