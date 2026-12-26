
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


function reviewOriginalCustody(proposalRawInput, programRawInput, baselineRawInput, refs) {
 const P=JSON.parse(proposalRawInput),B=JSON.parse(baselineRawInput),checks=[],findings=[],memo=new Map();
 const body=v=>typeof v==="string"?v:v.content;
 const id=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,p);return p;};
 const ck=(ok,label,evidence)=>{if(!ok)throw Error(label);checks.push({status:"PASS",label,...(evidence===undefined?{}:{evidence})});};
 const f=n=>body(P.files[n]),bf=n=>body(B.files[n]),S=f("collect_original.py"),W=body(P.workflow);
 const cfg=JSON.parse(f("EXPECTATIONS.json")),C=JSON.parse(f("EXPECTED_CONTROL.json")),M=JSON.parse(f("EXPECTED_PAYLOAD_MANIFEST.json")),R=JSON.parse(f("READY.json")),N=JSON.parse(f("NETWORK_CONTRACT.json"));
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 ck(id(proposalRawInput).git_blob==="2bf13abab6571d9ee569d612b603fc6cd5ea8faf"&&id(proposalRawInput).bytes===249206&&id(proposalRawInput).sha256==="37d77f7aa891be9e5994ba18cc9ea90354195dc1df85fdf51c106a0a8bc30152","Exact complete inactive custody proposal");
 ck(S===programRawInput&&id(S).git_blob==="5a4fe9049fdc7b4c19bbe8659274155654a605f0"&&id(S).bytes===65641&&id(S).sha256==="188f9554427c23bda7f2a33991675a04e950dcf38e6cf4d736fc06800129ca35","Exact whole standalone collector");
 ck(id(baselineRawInput).git_blob===cfg.frozen_packet.git_blob&&id(baselineRawInput).bytes===cfg.frozen_packet.bytes&&id(baselineRawInput).sha256===cfg.frozen_packet.sha256,"Independent immutable original five-module controller packet");
 ck(Object.keys(P.files).length===8&&P.candidate===null&&P.branch_created===false&&P.activated===false,"Eight proposed inputs; no candidate or activation claimed");
 for(const [n,v]of Object.entries(P.files)){
   ck(!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(p=>!p||p==="."||p===".."),"Safe custody input path "+n);
   ck(same(id(body(v)),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}),"Exact custody input "+n);
 }
 ck(same(id(W),{bytes:P.workflow.bytes,sha256:P.workflow.sha256,git_blob:P.workflow.git_blob})&&id(W).bytes===1857,"Exact complete 1857-byte workflow");
 ck(same(id(S),P.program)&&same(id(f("READY.json")),P.ready),"Proposal program and READY identities");
 ck(Object.keys(R.files).sort().join("|")===["collect_original.py","EXPECTED_CONTROL.json","EXPECTED_PAYLOAD_MANIFEST.json","EXPECTATIONS.json"].sort().join("|"),"READY binds only the exact executable and three data inputs");
 for(const [n,v]of Object.entries(R.files))ck(same(id(f(n)),v),"READY exact member "+n);
 ck(Object.keys(B.files).length===51&&Object.keys(M.files).length===50&&Object.keys(cfg.payload_inventory).length===51,"Complete original fifty-one-file payload and non-self manifest");
 ck(f("EXPECTED_CONTROL.json")===bf("PREPARED_CONTROL_REPRODUCED.json")&&same(id(f("EXPECTED_CONTROL.json")),cfg.frozen_control),"Whole original prepared control bytes are exact");
 ck(f("EXPECTED_PAYLOAD_MANIFEST.json")===bf("payload_manifest.json")&&same(id(f("EXPECTED_PAYLOAD_MANIFEST.json")),cfg.frozen_manifest),"Whole original payload manifest bytes are exact");
 for(const [n,v]of Object.entries(B.files)){
   ck(same(id(body(v)),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}),"Original raw payload identity "+n);
   ck(same(cfg.payload_inventory[n],id(body(v))),"Complete expected original payload pin "+n);
   if(n!=="payload_manifest.json")ck(M.files[n].bytes===v.bytes&&M.files[n].sha256===v.sha256,"Manifest original member "+n);
 }
 const tree=(files)=>{
   const root={};let directories=0;
   for(const [path,v]of Object.entries(files)){
     const parts=path.split("/");let node=root;
     for(const name of parts.slice(0,-1)){if(typeof node[name]==="string")throw Error("Tree prefix collision");node=node[name]??(node[name]={});}
     if(node[parts.at(-1)]!==undefined)throw Error("Tree duplicate");
     node[parts.at(-1)]=v.git_blob;
   }
   const rec=node=>{
     directories++;
     const rows=Object.entries(node).map(([name,value])=>typeof value==="string"?{name,mode:"100644",oid:value,sort:name}:{name,mode:"40000",oid:rec(value),sort:name+"/"}).sort((x,y)=>x.sort<y.sort?-1:x.sort>y.sort?1:0);
     const data=[];for(const r of rows){data.push(...utf8(r.mode+" "+r.name+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(r.oid.slice(i,i+2),16));}
     return sha1([...utf8("tree "+data.length+"\0"),...data]);
   };
   return {tree:rec(root),directories};
 };
 const originalTree=tree(cfg.payload_inventory),proposedTree=tree(Object.fromEntries(Object.entries(P.files).map(([n,v])=>[n,id(body(v))])));
 ck(originalTree.tree==="3b9546162db7e352e5504dd6c1fbf1732c653f6d"&&originalTree.tree===B.computed_payload_tree&&originalTree.tree===cfg.frozen_payload_tree,"Independent binary Git tree reproduces all original payload files",originalTree);
 ck(P.repository===cfg.repository&&cfg.repository==="taco-jpg/p196-algorithm","Single exact repository");
 ck(P.branch===cfg.collector_branch&&cfg.collector_branch==="research/serotine91-generic-five-custody-51901177548"&&N.owned_branch===P.branch&&R.branch===P.branch,"One literal dedicated collector branch across every current authority");
 ck(P.directory===cfg.collector_directory&&P.workflow_path===cfg.workflow_path&&cfg.custody_prefix==="reports/research/Serotine91MirroredGenericFive/51901177548_1","Separate immutable inputs, workflow, and exact result custody prefix");
 ck(P.required_primary_parent===cfg.native_candidate&&cfg.native_candidate==="4745e0a6c18319c934634f1482749f4b6c4d6b89"&&P.required_additional_parents.length===0,"Only the completed native candidate is the required first and sole parent");
 ck(cfg.native_run===51901177548&&cfg.native_job===160464767267&&cfg.native_attempt===1&&cfg.native_branch==="research/serotine91-mirrored-generic-five-verify-20261224","Exact original run, job, attempt and native branch");
 ck(same(cfg.original_artifact,{id:17893377655,name:"serotine91-mirrored-generic-five-51901177548-1",bytes:18908365,sha256:"b8cb38a26627c7ec5b475b2b6bfd9dddaf44c2e36e99b7e414fea1790933500d"})&&same(R.original_artifact,cfg.original_artifact)&&same(P.original_identity.artifact,cfg.original_artifact),"One exact original archive identity in all authorities");
 ck(same(cfg.scope,{modules:5,full_endpoints:8,original_native_stages:15,old_modules:1,old_native_stages:0,closure:6})&&same(P.original_scope,cfg.scope),"Original scope five/full8/fifteen stages/old1-native0/closure6");
 ck(cfg.root_acceptance_pending===true&&cfg.maximum_original_acquisition_attempts===1&&P.one_acquisition_claim_required===true&&P.expected_ref_transitions===2,"One acquisition with two dedicated custody CAS transitions; acceptance remains Root-owned");


 const available=new Set(["P196.Foundations.LychrelDigitSums"]),names=C.modules.map(r=>r.module),counts=C.modules.map(r=>r.endpoints.length);
 ck(same(counts,[1,1,2,2,2])&&same(names,Object.keys(cfg.source_bodies))&&same(names,Object.keys(cfg.audit_bodies)),"All five original sources and full8 audits retain their frozen order");
 for(const [i,row]of C.modules.entries()){
   const n=row.module,short=n.split(".").at(-1),s=cfg.source_bodies[n],a=cfg.audit_bodies[n],prefix="targets/"+short+"/";
   ck(s===bf("sources/"+short+".lean.txt")&&a===bf("audits/"+short+".lean.txt"),"Whole exact original source and full audit "+short);
   ck(id(s).bytes===row.source_bytes&&id(s).sha256===row.source_sha256&&id(a).bytes===row.audit_bytes&&id(a).sha256===row.audit_sha256,"Control binds both complete byte strings "+short);
   ck(same(row.source_origin,C.source_origins[n])&&row.source_origin.source_owner_commit===null&&row.original_source_commit===null,"Honest immutable packet authority "+short);
   const sp=bf(prefix+"SOURCE_PACKET.json"),sr=bf(prefix+"support_source_review.json");
   ck(id(sp).git_blob===row.source_origin.packet_blob&&id(sp).bytes===row.source_origin.packet_bytes&&id(sp).sha256===row.source_origin.packet_sha256,"Original source packet custody "+short);
   ck(id(sr).git_blob===row.source_origin.review_blob&&id(sr).bytes===row.source_origin.review_bytes&&id(sr).sha256===row.source_origin.review_sha256,"Original full independent source review custody "+short);
   ck(id(s).git_blob===row.source_origin.source_blob&&id(a).git_blob===row.source_origin.audit_blob,"Original raw source and audit Git identities "+short);
   ck(row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(e=>"#print axioms "+e+"\n").join("")===a,"Exact complete batched type and axiom renderer "+short);
   ck(row.type_examples.length===counts[i]&&row.audit_print_names.length===counts[i]&&row.audit_layout==="batched","Every intended full endpoint example remains present "+short);
   const imports=[...s.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
   ck(same(imports,row.imports)&&row.imports.every(n=>available.has(n)),"Exact ordered original import dependency "+short);
   available.add(n);
 }
 ck(available.size===6&&C.modules[1].imports.length===1&&C.modules[1].imports[0]===C.modules[0].module,"The only new intermodule edge is original NoTwelve to preceding UpperSixteen");
 ck(Object.keys(C.dependencies).join("|")==="P196.Foundations.LychrelDigitSums"&&C.dependency_compilations===0&&C.dependency_replays===0,"Original accepted Foundation only and zero old native");
 const policy=bf("lean_source.py").slice(bf("lean_source.py").indexOf("_STRING =")).trimEnd();
 ck(S.includes(policy),"Complete lexical source policy copied byte-for-byte from the original accepted helper");
 const h=bf("successor_gate.py"),parseStart=h.indexOf("def parse_axioms("),parseEnd=h.indexOf("\ndef ",parseStart+1),parseBody=h.slice(parseStart,parseEnd).trimEnd();
 ck(S.includes(parseBody),"Complete endpoint axiom parser copied byte-for-byte from the accepted helper");
 ck(S.includes("ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}"),"Only the original three allowed axioms are accepted");
 const statements=[
  ["Original ZIP identity before parsing","exact_pin(archive_bytes, {key: cfg['original_artifact'][key]"],
  ["Duplicate JSON keys rejected","raise ValueError('Duplicate JSON key')"],
  ["Non-finite JSON numbers rejected","parse_constant=invalid_constant"],
  ["Complete fifty-one-file original membership","require(a.under(frozen) == set(cfg['payload_inventory'])"],
  ["Whole prepared packet membership","require(a.under(packet) == set(control['files']) | {'control.json'}"],
  ["Frozen input preserved","a.parsed(frozen + 'input.json') == a.parsed(packet + 'provenance/input.json')"],
  ["Original preparation identity","preparation['source_commit'] == cfg['native_candidate']"],
  ["Original control serialization retained","run_control_raw == serialized_control"],
  ["Preflight zero native","preflight_result['native_processes'] == 0"],
  ["Foundation source object trace unchanged","a.read(run + 'work/' + foundation_path + extension) == original"],
  ["Accepted runtime manifest identity","runtime['manifest_sha256'] == control['runtime']['manifest_sha256']"],
  ["Full runtime file-count receipt","runtime['regular_files_verified'] == 4672"],
  ["No runtime proof launch claimed","('native_processes_launched', 'runtime_builds', 'p196_compilations'"],
  ["Original all-step outcomes and no publication","outcomes['publisher_executed'] is False"],
  ["Five successful terminal module records","len(result['accepted_modules']) == 5"],
  ["All fifteen original stages","result['native_processes'] == 15"],
  ["Every exact source and audit body","body == cfg['source_bodies'][name].encode()"],
  ["No new object before original compile","packet + 'work/' + module_path + '.olean' not in a.files"],
  ["Actual predecessor object context","'accepted_prior_targets': prior"],
  ["Original per-module whole control","a.parsed(base + 'evidence/control.json') == row"],
  ["Exact original stage command","record['command'] == commands[stage]"],
  ["Exact original cwd and Lean path","record['cwd'] == work"],
  ["Exact thread count and limits","record['LEAN_NUM_THREADS'] == '1'"],
  ["Exact source audit object hash binding","record['object_sha256'] == digest(obj)"],
  ["Exact raw stage log binding","record['log_sha256'] == digest(log)"],
  ["Exact prior prefix receipt hash","record['dependency_reuse_sha256'] == digest(reuse_raw)"],
  ["Finite bounded actual stage duration","math.isfinite(record['seconds'])"],
  ["Same replay/audit input object","else record['input_object_sha256'] == digest(obj)"],
  ["No hidden launch/binding errors","('binding_error', 'launch_error')"],
  ["Exact selected original module result","selected == {**module_result"],
  ["All three full module records","module_result['records'] == records"],
  ["Complete original endpoint axiom sets","axioms == module_result['axioms']"],
  ["Reachable exact import closure","closure == available == set(sources)"],
  ["Exactly the expected six objects","name.endswith('.olean')} == available"],
  ["Exactly the expected six sources","name.endswith('.lean')} == available"],
  ["Original final progress unchanged","progress['accepted_modules'] == result['accepted_modules']"],
  ["Original terminal no pending target","progress['next_module'] is None"],
  ["Final full15/full8 counts","sum(len(item['records']) for item in validated) == 15"],
  ["Custody report does not claim acceptance","'canonical_acceptance_claimed': False, 'root_acceptance_pending': True"]
 ];
 for(const [label,needle]of statements)ck(S.includes(needle),label);
 const driver=bf("mirrored_generic_five_gate.py"),prepare=bf("prepare_generic.py"),outcome=bf("save_job_outcomes.py");
 for(const token of ["FIVE_MODULES_EIGHT_ENDPOINTS_PASS","STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS","PREPARED_ONLY","ALL_MODULES_ACCEPTED"])
   ck(driver.includes(token)&&S.includes(token),"Receipt status is emitted by the exact original driver "+token);
 ck(prepare.includes("EXACT_FIVE_TARGET_EIGHT_ENDPOINTS_PREPARED_NO_NATIVE")&&outcome.includes('"canonical_acceptance_claimed": False'),"Preparation and workflow outcome expectations match their actual original producers");
 ck(driver.includes('"native_processes": h.NATIVE_PROCESSES - before')&&driver.includes('h.require(h.NATIVE_PROCESSES == 15'),"Original stage count checks match the emitted driver counters");
 ck(S.includes("'compile': [cfg['compiler'], '-DwarningAsError=true', '-j1', '-o', object_path, source_path]")&&S.includes("'replay': [cfg['checker'], '-v', name]")&&S.includes("'audit': [cfg['compiler'], '-DwarningAsError=true', '-j1', audit_path]"),"Original compile, same-object checker and full audit commands are only compared as data");
 ck(cfg.compiler==="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"&&cfg.checker==="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"&&same(cfg.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}),"Exact original runtime executable paths and unchanged limits");


 function pythonLexical(s){
   let out="",i=0;const stack=[],pairs={")":"(","]":"[","}":"{"};
   while(i<s.length){
     if(s[i]==="#"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}
     if(s[i]==="'"||s[i]==='"'){
       const q=s[i],triple=s.slice(i,i+3)===q.repeat(3),delim=triple?q.repeat(3):q;out+='"';i+=delim.length;let closed=false;
       while(i<s.length){
         if(s[i]==="\\"){out+=" ";i++;if(i<s.length){out+=s[i]==="\n"?"\n":" ";i++;}continue;}
         if(s.slice(i,i+delim.length)===delim){i+=delim.length;closed=true;break;}
         out+=s[i]==="\n"?"\n":" ";i++;
       }
       if(!closed)throw Error("Unclosed Python string");out+='"';continue;
     }
     const c=s[i++];out+=c;
     if("([{".includes(c))stack.push(c);
     if(")]}".includes(c)&&stack.pop()!==pairs[c])throw Error("Python delimiter mismatch");
   }
   if(stack.length)throw Error("Unclosed Python delimiter");
   return out;
 }
 const clean=pythonLexical(S);
 ck(!/(?:^|\n)from\s|(?:^|\n)\s*import\s+(?:subprocess|importlib|runpy|ctypes)/.test(clean),"Only explicit standard-library imports; no original payload module loader");
 ck(!/(?<![\w.])(?:exec|eval|compile|__import__)\s*\(/.test(clean)&&!/\b(?:Popen|check_call|check_output|system|execv|execve|spawnv)\s*\(/.test(clean),"No dynamic executable loader or subprocess/native launch");
 ck(!/\bextract(?:all)?\s*\(/.test(clean)&&S.includes("raw = z.read(info)"),"Original archive members are decoded as data; never extracted or executed");
 ck(!clean.includes("\t"),"Python indentation uses spaces; strings and delimiters lexically complete");
 const importsList=[...clean.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 ck(same(importsList,["hashlib","io","json","math","re","stat","zipfile","argparse","base64","datetime","os","pathlib","sys","time","urllib.error","urllib.parse","urllib.request"]),"Complete standalone import allowlist");
 const span=(start,end)=>{const i=S.indexOf(start),j=end?S.indexOf(end,i+start.length):S.length;if(i<0||j<i)throw Error("Missing inspected block "+start);return S.slice(i,j);};
 const boot=span("def boot_files(args):","def main():");
 const main=span("def main():","\nif __name__ == '__main__':");
 const acquire=span("def acquire_once(api):","def validate_frozen_expectations");
 const publish=span("def publish_exact(","def original_metadata");
 const cas=span("    def cas(","\ndef tree_oid");
 const api=span("    def api(","    def ref_head");
 const blob=span("    def put_blob(","    def cas");
 const meta=span("def original_metadata(","def acquire_once");
 const arc=span("class OriginalArchive:","def validate_original");
 const checkOrder=(s,tokens)=>{let before=-1;for(const t of tokens){const i=s.indexOf(t,before+1);if(i<0)return false;before=i;}return true;};
 ck(boot.includes("digest(ready_raw) == args.expected_ready")&&boot.includes("set(ready['files']) == required")&&boot.includes("exact_pin(bodies[name], expected"),"Boot checks exact READY and every whole executable/data input before network");
 ck(boot.includes("validate_frozen_expectations(cfg, bodies)")&&S.includes("Pre-acquisition complete literal audit"),"All expected source/audit/control/tree checks precede original acquisition");
 for(const guard of ["GITHUB_ACTIONS","GITHUB_EVENT_NAME","GITHUB_REPOSITORY","GITHUB_REF","GITHUB_REF_NAME","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW_REF","GITHUB_SHA","GITHUB_EVENT_PATH","GITHUB_RUN_ID"])
   ck(boot.includes(guard),"Exact hosted event/identity guard "+guard);
 ck(boot.includes("candidate != cfg['native_candidate']")&&boot.includes("os.environ['GITHUB_RUN_ID'] != str(cfg['native_run'])"),"Collector commit and run are distinct from the original native run");
 ck(boot.includes("event['after'] == candidate")&&boot.includes("event.get('deleted') is False"),"Original push after/ref/repository are bound and deletion is rejected");
 ck(boot.includes("output.parent.resolve() == runner_temp and not output.exists()")&&boot.includes("output.mkdir(mode=0o700)"),"Only a fresh private output directory directly under RUNNER_TEMP");
 ck(main.includes("api.ref_head('collector-initial-head') == candidate")&&main.includes("== [cfg['native_candidate']]"),"Initial dedicated head and exact sole original primary parent are freshly checked");
 ck(main.includes("api.path_tree(candidate_commit['tree']['sha'], cfg['custody_prefix'].split('/')) is None"),"Existing one-shot claim or custody stops a new acquisition");
 ck(checkOrder(main,["metadata = original_metadata(api)","claim_blob = api.put_blob","claim_binding = publish_exact","state['claim_commit'] = claim_binding['commit']","archive_bytes = acquire_once(api)","report, original = validate_original","binding = publish_exact(api, claim_binding['commit']"]),"Durable fully published claim dominates the one archive call; result CAS follows validation and complete data publication");
 ck((main.match(/archive_bytes = acquire_once\(api\)/g)||[]).length===1&&(main.match(/publish_exact\(/g)||[]).length===2,"Exactly one archive acquisition call and two custody publication transitions");
 ck(main.includes("'acquisition_budget_consumed': True, 'actual_acquisitions_at_claim_time': 0")&&main.includes("'automatic_retry_authorized': False"),"Durable claim conservatively spends the acquisition budget before the request");
 ck(acquire.includes("state.get('claim_commit') == state.get('confirmed_branch_head')")&&acquire.includes("state['artifact_redirect_request_attempts'] == state['original_archive_request_attempts'] == 0"),"Acquisition requires the confirmed claim and zero previous request attempts");
 ck(checkOrder(acquire,["state['artifact_redirect_request_attempts'] = 1","write_state(api.output, state)","response = api.opener.open(request","state['original_archive_request_attempts'] = 1","archive_path.open('xb')","with api.opener.open(request"]),"Both request-attempt counters are persisted before their individual network operations");
 ck((acquire.match(/api\.opener\.open\(/g)||[]).length===2&&S.includes("class NoRedirect(urllib.request.HTTPRedirectHandler)")&&S.includes("return None\n\ndef json_bytes"),"Only one redirect request and one signed archive GET; automatic redirects are disabled");
 ck(acquire.includes("response.status != 302")&&acquire.includes("stream.status != 200"),"Only the expected one-hop artifact response statuses are accepted");
 ck(acquire.includes("parsed.scheme == 'https'")&&acquire.includes("parsed.username is None and parsed.password is None")&&acquire.includes("parsed.port in (None, 443)"),"Signed storage endpoint must be credential-free HTTPS on the normal port");
 ck(acquire.includes("host.endswith('.blob.core.windows.net')")&&acquire.includes("host.endswith('.githubusercontent.com')")&&acquire.includes("host.endswith('.amazonaws.com')"),"Signed storage host is restricted to the documented archive-provider domains");
 const secondRequest=acquire.slice(acquire.indexOf("request = urllib.request.Request(location"));
 ck(!secondRequest.includes("'Authorization'")&&secondRequest.includes("'Accept': 'application/octet-stream'"),"GitHub bearer token is never forwarded to signed archive storage");
 ck(acquire.includes("total <= cfg['original_artifact']['bytes']")&&acquire.includes("int(declared) == cfg['original_artifact']['bytes']")&&acquire.includes("Original downloaded ZIP byte length and SHA256"),"Archive stream is bounded and the complete original size/hash is required");
 ck(acquire.includes("partial_original_bytes_written")&&acquire.includes("original-archive-incomplete-or-invalid-no-retry"),"A failed or uncertain download preserves partial bytes and stops without reacquisition");
 ck(meta.includes("run['run_attempt'] == 1")&&meta.includes("run['head_sha'] == cfg['native_candidate']")&&meta.includes("job['id'] == cfg['native_job']"),"Original metadata checks the exact first run, head, and job");
 ck(meta.includes("all(step['status'] == 'completed' and step['conclusion'] == 'success'")&&meta.includes("native_name = 'Compile five targets in order replay each same object and audit all eight complete types'"),"The expected original native step and all hosted steps must have succeeded");
 ck(meta.includes("artifact['digest'] == 'sha256:' + expected['sha256']")&&meta.includes("artifact['expired'] is False")&&meta.includes("artifact['workflow_run']['head_sha'] == cfg['native_candidate']"),"Exact unexpired artifact size/digest and original run owner are checked before acquisition");
 ck(!/\/logs\b/.test(S)&&!S.includes("/actions/runs/'+")&&!S.includes("runtime.zip"),"Collector has no job-log or runtime archive acquisition endpoint");
 ck(api.includes("allowed_post = {self.repo_path + suffix for suffix in\n                        ('/git/blobs', '/git/trees', '/git/commits')} | {'/graphql'}")&&api.includes("raise ValueError('Forbidden HTTP method')"),"Writes are limited to content-addressed Git objects and the single explicit GraphQL ref operation");
 ck(api.includes("label not in self.post_labels")&&api.includes("self.post_labels.add(label)")&&api.includes("1.25 - (time.monotonic() - self.last_post_started)"),"Every distinct write is single-attempt and throttled; no retry loop");
 ck(blob.includes("value['sha'] == oid")&&blob.includes("readback['size'] == len(raw)")&&blob.includes("restored == raw"),"Each created exact original blob is checked by Git identity, complete envelope and raw byte readback");
 ck(blob.includes("if oid in self.created_blobs:")&&blob.includes("self.created_blobs[oid] == identity"),"Only byte-identical content-addressed bodies are deduplicated");
 ck(publish.includes("prefix = api.cfg['custody_prefix']")&&publish.includes("'path': prefix + '/' + path")&&publish.includes("'parents': [expected]"),"Every committed file is within the fixed custody prefix and the commit has one exact parent");
 ck(publish.includes("replaced_root_oid(api, base_tree, prefix, subtree)")&&publish.includes("value['sha'] == root_oid"),"The complete resulting root tree is independently recomputed; unrelated paths cannot change");
 ck(cas.includes("self.ref_head(label + '-fresh-head') == expected")&&cas.includes("== [expected]"),"Before each update, the owned head is fresh and the new commit is its verified direct child");
 ck(cas.includes("UpdateRefsInput!")&&cas.includes("'beforeOid': expected, 'afterOid': after, 'force': False")&&cas.includes("'name': 'refs/heads/' + self.cfg['collector_branch']"),"Atomic updateRefs uses one literal owned ref, exact before/after OIDs and force=false");
 ck(cas.includes("value.get('errors')")&&cas.includes("clientMutationId")&&cas.includes("self.ref_head(label + '-exact-readback') != after"),"Mutation result and exact resulting ref are required; uncertainty stops without retry");
 ck(!/\/git\/refs|\/contents\/|DELETE|PATCH/.test(clean),"No alternative ref, Contents, deletion, or patch write route");
 ck(main.includes("'archive/' + cfg['original_archive_filename']")&&main.includes("api.put_blob(archive_bytes, 'complete-original-provider-ZIP')"),"The complete unchanged provider ZIP is preserved as a Git blob");
 ck(main.includes("for path in sorted(original.files):")&&main.includes("api.put_blob(original.files[path], 'original/' + path)"),"Every validated original member is preserved byte-for-byte");
 ck(main.includes("'ORIGINAL_DATA_VALIDATION_FAILED_PRESERVED_WITHOUT_ACCEPTANCE'")&&main.includes("'validated_original_modules': []"),"Original-data mismatch produces failure custody and no accepted-module claim");
 ck(main.includes("'ROOT_ACCEPTANCE_REVIEW_READY' if validation_ok else 'ORIGINAL_FAILURE_CUSTODY_ONLY'")&&main.includes("return 0 if validation_ok else 1"),"Result status and process exit distinguish validated custody from preserved failure");
 ck(S.includes("except urllib.error.HTTPError as error:\n            self.fail(label, error.code)")&&!S.includes("repr(error)"),"Raw HTTP exceptions, tokens and signed URLs are not printed or recorded");
 ck(arc.includes("No encrypted ZIP entry")&&arc.includes("No duplicate or case-colliding ZIP path")&&arc.includes("No file-directory prefix collision"),"ZIP validation rejects encrypted, duplicate, colliding and unsafe archive members");
 ck(arc.includes("Only regular files or directories")&&arc.includes("Relative non-traversing ZIP name")&&arc.includes("Bounded total expanded archive"),"ZIP paths, modes and total decompression bounds are checked before data custody");


 ck(W.includes("branches: ["+cfg.collector_branch+"]")&&W.includes("      - '"+cfg.collector_directory+"/**'")&&W.includes("      - '"+cfg.workflow_path+"'"),"Workflow triggers only on the dedicated input paths and branch");
 ck(!W.includes(cfg.custody_prefix)&&W.includes("github.run_attempt == 1"),"Result custody paths do not retrigger this collector and rerun attempts are skipped");
 ck(W.includes("permissions:\n  contents: write\n  actions: read")&&!W.includes("write-all")&&!W.includes("id-token"),"Only contents-write and actions-read are requested");
 ck(W.includes("defaults:\n  run:\n    shell: bash")&&W.includes("cancel-in-progress: false")&&W.includes("group: serotine91-original-artifact-17893377655-one-acquisition"),"Explicit Bash and artifact-specific non-cancelling concurrency");
 ck(W.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&W.includes("persist-credentials: false"),"Checkout action is pinned and does not persist credentials");
 ck(W.includes("python3 -I -B "+cfg.collector_directory+"/collect_original.py --expected-ready "+id(f("READY.json")).sha256),"The only executable action runs the exact isolated collector with the pinned READY hash");
 ck((W.match(/python3 /g)||[]).length===1&&!/\b(?:lean4checker|curl|wget|sudo|pip|npm)\b/.test(W),"Workflow has one data-only Python command and no proof/runtime downloader");
 ck(W.includes("if: always()")&&W.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&W.includes("retention-days: 30"),"Pinned always-run upload preserves complete or partial local custody after any outcome");
 ck(P.original_archives_acquired_by_author===0&&P.original_logs_acquired_by_author===0&&P.native_executions_by_author===0&&P.ref_mutations_by_author===0,"Author explicitly reports zero original acquisitions, native work, and ref mutations");
 ck(N.original_archive_requests.github_redirect_endpoint===1&&N.original_archive_requests.signed_archive_GET===1&&N.original_archive_requests.retries===0&&N.original_archive_requests.redirect_authorization_forwarded===false,"Recorded network contract matches the inspected one-hop transport");
 ck(N.subprocesses===0&&N.native_processes===0&&N.canonical_acceptance_writes===0&&N.main_or_continuation_ref_changes===0,"Recorded scope excludes native processes and unrelated acceptance/ref writes");
 findings.push(
 {id:"C1",finding:"The exact reviewed proposal has eight files and one workflow. Its READY pin binds the standalone collector and all executable data; no candidate, ref creation, or original acceptance is claimed."},
 {id:"C2",finding:"The independently read original 78c6 packet binds all fifty-one frozen payload bodies, the complete 32659-byte prepared control, the 8341-byte manifest, all five exact source packets/reviews and eight full type examples. No original proof is re-reviewed or rerun."},
 {id:"C3",finding:"The original scope is UpperSixteen, NoTwelve, FourteenAdvance, RepeatZero, ThirteenAdvance, with endpoint counts [1,1,2,2,2]. NoTwelve imports the exact preceding UpperSixteen object; all other new targets import the copied Foundation."},
 {id:"C4",finding:"The only original archive authority is artifact17893377655 from run51901177548/job160464767267/attempt1/head4745. The collector checks original metadata and its stored archive size/digest before consuming the acquisition budget."},
 {id:"C5",finding:"The collector must be a new commit with sole parent4745 on the literal dedicated custody branch. The live head, push event, workflow identity, repository and first attempt are checked before any claim."},
 {id:"C6",finding:"The durable claim records the budget as consumed before an archive request. It is fully blob-readback verified, committed, atomically published, and ref-readback confirmed before acquire_once is reached."},
 {id:"C7",finding:"An existing custody prefix prevents another acquisition. A duplicate workflow attempt is skipped; concurrent claim attempts must both pass the exact same-head CAS, so only one can reach the archive request."},
 {id:"C8",finding:"There is one artifact redirect request and one signed storage GET, with no automatic redirects or retry. Both attempt counters are saved before their requests; any uncertain result stops."},
 {id:"C9",finding:"The signed request carries no GitHub bearer token. The redirect must use HTTPS, no embedded user/password, the standard port and one of the explicit artifact-storage host suffixes."},
 {id:"C10",finding:"The downloaded archive is size-bounded and must match the exact SHA256. The unchanged ZIP is retained even when later validation fails; local partial bytes survive an uncertain download."},
 {id:"C11",finding:"ZIP processing reads member bytes as data, validates CRCs, unique paths, directory/file consistency, safe modes and bounded expansion. It never extracts files or imports original payload code."},
 {id:"C12",finding:"The validator requires all frozen and prepared members, both original control serializations, all unchanged Foundation source/object/trace copies, the accepted runtime receipt, and zero prior-native counters."},
 {id:"C13",finding:"Every one of the fifteen original receipts is bound to its actual command, cwd, LEAN_PATH, single thread, original resource limits, source/audit/object hashes, raw log and prior-prefix receipt. Replay and audit must use the same compiled object."},
 {id:"C14",finding:"Each original module result must agree with the terminal result, complete record list, source packet and independent review authority. Every full imported example and endpoint axiom output is required; the allowed axiom parser is copied exactly."},
 {id:"C15",finding:"The final original work tree must contain exactly the six expected project sources and objects, including Foundation. The complete reachable import graph and final progress are validated."},
 {id:"C16",finding:"All created original blobs are independently content-addressed and fully read back. Only exactly identical bytes may be deduplicated; the complete ZIP, safe members, metadata, reviewed collector snapshot and manifests are retained."},
 {id:"C17",finding:"The whole repository root tree is recomputed with changes confined to the fixed custody prefix. The only ref mutation is updateRefs with one dedicated ref, exact beforeOid/afterOid and force=false, after verifying the new commit is a direct child."},
 {id:"C18",finding:"Official GitHub documentation confirms the inspected atomic beforeOid guard and UpdateRefsInput/RefUpdate shape. No reference creation, deletion, main/continuation update, or alternative Contents-write endpoint exists in this collector.",reference:"https://docs.github.com/en/graphql/reference/git#updaterefs"},
 {id:"C19",finding:"Failure custody contains no accepted modules and exits nonzero. Successful validation still states Root acceptance pending and does not mutate any acceptance registry."},
 {id:"C20",finding:"The workflow has only contents-write/actions-read, pinned checkout/upload actions, no persisted checkout credential, one isolated Python command and an always-run fallback upload. It has no native compiler/checker or runtime hydration step."},
 {id:"C21",finding:"The receipt expectations were checked against the exact original prepare, native driver, stage helper and workflow-outcome producer. The collector compares those outputs as data and never executes the imported producers."},
 {id:"C22",finding:"The proposal retains its construction-time Root-review assignment; this report records the current independently delegated Support review. Root retains fresh candidate binding, exclusive activation, and final original acceptance."},
 {id:"C23",finding:"Python string/delimiter and import checks are lexical and the complete code was inspected. No host Python AST execution or collector execution occurred; a hosted syntax/runtime failure must stop before acquisition or preserve its one-shot custody state."},
 {id:"C24",finding:"No blocking correction was identified in the exact proposal. Its future original-data result has not been observed by this reviewer; the current verdict certifies controller design and byte bindings only."}
 );
 return {
 schema:"p196-independent-original-custody-controller-review-v1",
 status:"PASS_INACTIVE_CONTROLLER_SOURCE_BINDINGS_ROOT_ACTIVATION_PENDING",
 reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",activation_and_acceptance_owner:"/root",
 proposal:id(proposalRawInput),program:id(S),workflow:id(W),ready:id(f("READY.json")),
 expected_control:id(f("EXPECTED_CONTROL.json")),expected_manifest:id(f("EXPECTED_PAYLOAD_MANIFEST.json")),expectations:id(f("EXPECTATIONS.json")),
 original_controller_packet:id(baselineRawInput),original_payload_tree:originalTree,current_proposal_tree:proposedTree,
 repository:P.repository,branch:P.branch,workflow_path:P.workflow_path,directory:P.directory,custody_prefix:cfg.custody_prefix,
 required_primary_parent:P.required_primary_parent,required_additional_parents:[],original_identity:P.original_identity,scope:cfg.scope,
 check_count:checks.length,checks,finding_count:findings.length,findings,correction_requested:false,
 source_authorities:C.modules.map(r=>({module:r.module,source:r.source_origin.source_blob,audit:r.source_origin.audit_blob,packet:r.source_origin.packet_blob,independent_review:r.source_origin.review_blob,endpoints:r.endpoints})),
 acquisition_contract:{durable_claim_before_provider:true,artifact_redirect_requests:1,signed_archive_GETs:1,retries:0,provider_job_log_requests:0,owned_ref_transitions:2,ref_force:false,acceptance_registry_writes:0},
 independent_execution:{javascript_static_checks:true,immutable_Git_reads:true,official_API_documentation_read:true,Python_AST_executed:false,Python_collector_executed:false,host_calls:0,native_processes:0,old_native_processes:0,original_archives_acquired:0,original_logs_acquired:0,provider_metadata_requests:0,ref_mutations:0},
 limitations:["No original archive, stage receipt, or object has been acquired by this reviewer.","No native original acceptance is asserted; all future original evidence must satisfy the exact collector and Root review.","This is inactive-proposal review; actual candidate/parent/workflow binding and fresh activation guards remain Root-owned.","No hosted Python parse or runtime success is claimed."],
 documentation:[{url:"https://docs.github.com/en/graphql/reference/git#updaterefs",reference:"turn688467077search0",use:"Atomic beforeOid guard and exact GraphQL input/return shape only."}],
 reviewer_program_history:refs.programHistory??[],validation_program:refs.program
 };
}

