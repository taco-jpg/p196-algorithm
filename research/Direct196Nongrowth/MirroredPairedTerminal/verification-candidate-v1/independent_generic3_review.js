"use strict";

function utf8(s){let n=0;for(const c of s){const v=c.codePointAt(0);n+=v<128?1:v<2048?2:v<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const v=c.codePointAt(0);if(v<128)a[i++]=v;else if(v<2048){a[i++]=192|(v>>6);a[i++]=128|(v&63);}else if(v<65536){a[i++]=224|(v>>12);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}else{a[i++]=240|(v>>18);a[i++]=128|((v>>12)&63);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}}return a;}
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

function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}}

function reviewGenericThree(P, programPin) {
  const checks=[], findings=[], groups={}, failures=[];
  let group="identity";
  const C=(ok,label)=>{const r={group,check:label,passed:!!ok};checks.push(r);if(!ok){failures.push(r);throw Error(group+": "+label);}};
  const E=(a,b,label)=>C(canon(a)===canon(b),label);
  const D=x=>JSON.stringify(x,null,2)+"\n";
  const shape=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const two=x=>({bytes:x.bytes,sha256:x.sha256});
  const textOf=path=>{C(!!P.files[path]&&typeof P.files[path].content==="string","Complete current body "+path);return P.files[path].content;};
  const obj=path=>JSON.parse(textOf(path));
  const at=(o,path)=>path.reduce((v,k)=>v[k],o);
  const safe=p=>typeof p==="string"&&/^[A-Za-z0-9_.\/-]+$/.test(p)&&!p.startsWith("/")&&!p.endsWith("/")&&!p.split("/").some(x=>x===""||x==="."||x==="..");
  const pinCache=new Map();
  const hp=s=>{if(pinCache.has(s))return pinCache.get(s);const v=pinText(s);pinCache.set(s,v);return v;};
  const includes=(s,need,label)=>C(s.includes(need),label);
  const sorted=x=>[...x].sort();
  const imports=s=>s.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.replace(/^import\s+/,"").trim().split(/\s+/));
  function funSpans(s) {
    const l=s.match(/[^\n]*\n|[^\n]+$/g)||[], out={};
    for(let i=0;i<l.length;i++){
      const m=l[i].match(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)\b/);if(!m)continue;
      let j=i+1;while(j<l.length&&(!l[j].trim()||/^[ \t]/.test(l[j])||/^#/.test(l[j])))j++;
      let e=j;while(e>i+1&&!l[e-1].trim())e--;
      out[m[1]]=l.slice(i,e).join("");
    } return out;
  }
  function tree(entries) {
    const root={}, records=[];
    for(const [path,pin]of Object.entries(entries)){
      C(safe(path),"Safe tree path "+path);
      let q=root;const ps=path.split("/");
      for(const part of ps.slice(0,-1)){C(!q[part]||typeof q[part]==="object","No tree/file collision "+path);q=q[part]||(q[part]={});}
      C(!q[ps.at(-1)],"No duplicate tree leaf "+path);q[ps.at(-1)]=pin.git_blob;
    }
    function walk(node,path){
      const es=Object.entries(node).map(([name,v])=>{const isDir=typeof v==="object";return{name,isDir,sha:isDir?walk(v,path?path+"/"+name:name):v};});
      es.sort((a,b)=>{const x=a.name+(a.isDir?"/":""),y=b.name+(b.isDir?"/":"");return x<y?-1:x>y?1:0;});
      let length=0;const pieces=[];
      for(const e of es){const prefix=utf8((e.isDir?"40000":"100644")+" "+e.name+"\0");const id=new Uint8Array(e.sha.match(/../g).map(x=>parseInt(x,16)));pieces.push(prefix,id);length+=prefix.length+id.length;}
      const header=utf8("tree "+length+"\0"),raw=new Uint8Array(header.length+length);raw.set(header);let at=header.length;for(const p of pieces){raw.set(p,at);at+=p.length;}
      const sha=sha1(raw);records.push({path,sha,entries:es.map(e=>({path:e.name,mode:e.isDir?"040000":"100644",type:e.isDir?"tree":"blob",sha:e.sha}))});return sha;
    }
    return{sha:walk(root,""),records,leaf_count:Object.keys(entries).length,tree_count:records.length};
  }
  const expectedProposal={bytes:5949534,sha256:"a4e39ecf6e27a43a64e055b87c92ddce2a299ee6dca90e46e488ed0e17f20033",git_blob:"169b8819819e763d35c0d514681db882dd5ad8a4"};
  E(hp(D(P)),expectedProposal,"Exact six-part frozen proposal; full Git identity is computed only");
  E(P.schema,"p196-generic-three-paired-terminal-controller-ready-v1","Current proposal schema");
  E(P.status,"FROZEN_FOR_INDEPENDENT_CONTROLLER_REVIEW_NOT_ACTIVATED","No candidate execution or acceptance claimed");
  const MOD=["P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit","P196.Direct196Nongrowth.ElevenFiveFourMirroredTerminalRows","P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal"];
  const F="P196.Foundations.LychrelDigitSums",N="P196.Direct196Nongrowth.";
  const OLD=[F,N+"ElevenFiveFourMirroredInletCore",N+"ElevenFiveFourMirroredFourNineInlet",N+"ElevenFiveFourMirroredSevenFiveReturn",N+"ElevenFiveFourMirroredSeventeenNineIncoming"];
  const VALID=[N+"QNineCarryLocalControl",N+"ElevenFiveFourMirroredNext",N+"ElevenFiveFourMirroredEightOneIncoming"];
  const SCOPE={new_module_count:3,new_endpoint_count:4,new_native_processes:9,old_module_count:5,old_native_processes:0,project_import_closure_count:8};
  E(P.scope,SCOPE,"Authorized new3 full4 stages9 old5 native0 closure8");
  E(P.branch,"research/serotine91-mirrored-paired-terminal-verify-20261224","Dedicated new branch");
  E(P.directory,"research/checkpoints/serotine91-mirrored-paired-terminal-verification-20261224","Exact isolated payload directory");
  E(P.required_primary_parent,"685ab527c7d56dd810724fed04f89b52c0bc4db5","Genuine admitted suffix-three primary");
  E(P.primary_commit_evidence.sha,P.required_primary_parent,"Held actual primary commit object");
  C(P.publication.candidate===null&&!P.publication.activated&&P.publication.root_only&&P.publication.review_metadata_outside_payload,"Root exclusive candidate and activation; review outside strict payload");
  E([P.publication.native_execution_by_author,P.publication.provider_original_acquisition_by_author,P.publication.ref_mutations_by_author],[0,0,0],"Author native/provider/ref counters zero");

  group="payload and retention";
  E(Object.keys(P.files).length,434,"Complete434 payload member count");
  let inline=0,refs=0;
  for(const [path,v]of Object.entries(P.files)){
    C(safe(path),"Safe payload member "+path);
    C(v.mode==="100644"&&v.type==="blob"&&Number.isInteger(v.bytes)&&v.bytes>=0&&/^[0-9a-f]{64}$/.test(v.sha256)&&/^[0-9a-f]{40}$/.test(v.git_blob),"Full regular-file pin "+path);
    if(typeof v.content==="string"){inline++;E(hp(v.content),shape(v),"Whole current inline body "+path);}else{refs++;C(!("content"in v),"Reference honestly omits raw body "+path);}
  }
  E([inline,refs],[99,335],"99 exact inline bodies and335 retained immutable references");
  const fullTree=tree(P.files);
  E([fullTree.sha,fullTree.leaf_count,fullTree.tree_count],["b815d9ba05fa8c4d6806717d083d3701f3a58f30",434,136],"Independently reconstructed complete binary Git tree");
  E([P.payload_tree,P.payload_file_count,P.payload_tree_count],[fullTree.sha,434,136],"Declared payload tree/counts");
  E(P.trees.length,136,"All computed directory records present");
  const normTree=t=>({path:t.path,sha:t.sha,entries:sorted(t.entries.map(e=>canon({path:e.path,mode:e.mode==="40000"?"040000":e.mode,type:e.type,sha:e.sha})))});
  for(const t of fullTree.records){const supplied=P.trees.find(v=>v.path===t.path);C(!!supplied,"Directory record "+t.path);E(normTree(t),normTree(supplied),"Exact directory children and Git identity "+t.path);}
  const historyPrefix="history/suffix3-controller/", historical={};
  for(const [path,v]of Object.entries(P.files))if(path.startsWith(historyPrefix))historical[path.slice(historyPrefix.length)]=v;
  const historyTree=tree(historical);
  E([historyTree.sha,historyTree.leaf_count,historyTree.tree_count],["75b795746d870b0f3a4ac3114eb8ca2e0157a42e",333,97],"All333 accepted baseline file identities preserved with exact binary tree");
  E(P.baseline,{candidate:"85449a52e891f9664f5fc2bce7fbe96926f0a59f",tree:historyTree.sha,file_count:333,history_prefix:historyPrefix},"Exact original suffix3 baseline authority");
  const manifest=obj("payload_manifest.json");
  E(hp(textOf("payload_manifest.json")),P.manifest,"Manifest full raw identity");
  E(sorted(Object.keys(manifest.files)),sorted(Object.keys(P.files).filter(x=>x!=="payload_manifest.json")),"Strict433 manifest members plus manifest itself");
  for(const[path,v]of Object.entries(manifest.files))E(shape(v),shape(P.files[path]),"Manifest member identity "+path);
  E(manifest.branch,P.branch,"Manifest branch binding");E(manifest.scope,SCOPE,"Manifest scope binding");
  E(manifest.prepared_control,P.prepared_control,"Manifest actual prepared-control guard");

  group="reversible controller deltas";
  const delta=obj("construction/CONTROLLER_DELTA.json"), oldBodies={};
  E(delta.targets.map(t=>[t.from,t.to,t.edits.length]),[
    ["prepare_physical_four.py","prepare_paired_terminal.py",24],
    ["physical_four_gate.py","paired_terminal_gate.py",20],
    ["workflow.template.yml","workflow.template.yml",40],
    ["export_console_evidence.py","export_console_evidence.py",115],
    ["save_job_outcomes.py","save_job_outcomes.py",1]],"Complete200 declared forward/inverse edits");
  for(const t of delta.targets){
    const current=textOf(t.to);let previous=current;
    for(let i=t.edits.length-1;i>=0;i--){const z=t.edits[i];C(Number.isInteger(z.offset)&&z.offset>=0&&previous.slice(z.offset,z.offset+z.after.length)===z.after,"Exact inverse location "+t.to+"/"+i);previous=previous.slice(0,z.offset)+z.before+previous.slice(z.offset+z.after.length);}
    E(hp(previous),shape(historical[t.from]),"Whole original controller restored "+t.from);oldBodies[t.from]=previous;
    let next=previous;
    for(let i=0;i<t.edits.length;i++){const z=t.edits[i];C(next.slice(z.offset,z.offset+z.before.length)===z.before,"Exact forward location "+t.to+"/"+i);next=next.slice(0,z.offset)+z.after+next.slice(z.offset+z.before.length);}
    E(next,current,"Whole current controller reproduced "+t.to);
  }
  const protectedPins={"successor_gate.py":"1168180f307e7f4dd05e81a8a07198923e75fbac","lean_source.py":"e5be91155c1263d12742047dee17bfc1a831b411","consumer_runtime_hydrate.py":"c8523ab3ec2d26bc584ef08ac2f0432c52f46970","accepted_context_binding.py":"22b2c9e53fac8ac070a2fb49ad7c0c170df882aa"};
  E(delta.protected_files,Object.keys(protectedPins),"Explicit protected helper/policy/runtime/base-adapter set");
  for(const[path,git]of Object.entries(protectedPins)){E(P.files[path].git_blob,git,"Known previously reviewed protected identity "+path);E(shape(P.files[path]),shape(historical[path]),"Whole protected baseline file preserved "+path);}
  const python=obj("construction/ACTUAL_PYTHON_MODEL_REPORT.json");
  E(python.check_count,694,"Recorded real-Python694 count");
  E(python.checks.length,694,"Real Python report contains all694 entries");
  C(python.checks.every(x=>x.pass===true),"All recorded Python checks passed");
  E(python.program,hp(textOf("construction/model_check.py")),"Exact actually executed Python program body");
  E(python.input,P.reproduction.model.expected_input,"Python model input exact reconstructed-input descriptor");
  E(python.execution,{native:0,binary_reads:0,provider_original:0,refs:0},"Real Python scope remains data/AST only");
  C(python.negative_cases.length===2&&python.negative_cases.every(x=>x.rejected===true),"Actual missing/fake copied-material rejection tests");
  E(python.unchanged_function_spans.length,17,"17 inherited function/class spans declared");
  for(const span of python.unchanged_function_spans){
    const from=span.file==="prepare_paired_terminal.py"?"prepare_physical_four.py":span.file==="paired_terminal_gate.py"?"physical_four_gate.py":span.file;
    const old=funSpans(oldBodies[from]),now=funSpans(textOf(span.file));
    C(typeof old[span.function]==="string"&&typeof now[span.function]==="string","Inherited function found "+span.file+":"+span.function);
    E(now[span.function],old[span.function],"Exact inherited function/class "+span.file+":"+span.function);
    E(hp(now[span.function]),span.pin,"Independent span hash matches real AST report "+span.file+":"+span.function);
  }
  const gate=textOf("paired_terminal_gate.py"),prep=textOf("prepare_paired_terminal.py"),engine=textOf("successor_gate.py");
  const nativeStart='            records.append(h.run_stage("compile",', nativeEnd='            axioms = h.parse_axioms';
  const native=s=>s.slice(s.indexOf(nativeStart),s.indexOf(nativeEnd));
  E(native(gate),native(oldBodies["physical_four_gate.py"]),"Whole accepted compile/replay/audit command block unchanged");
  E(hp(native(gate)),python.native_block,"Actual686-byte native-block pin");E(python.native_block.bytes,686,"Native block byte count");
  const runStage=funSpans(engine).run_stage;
  E(hp(runStage),python.run_stage,"Actual2118-byte run_stage pin");E(python.run_stage.bytes,2118,"run_stage byte count");
  const sourceDelta=obj("construction/SOURCE_ADAPTER_R1_DELTA.json");
  E(sourceDelta.edits.length,2,"Only two source-metadata schema corrections");
  let oldSourceAdapter=textOf("source_authority_binding.py");
  for(const z of [...sourceDelta.edits].reverse()){C(oldSourceAdapter.split(z.after).length===2,"Unique inverse source-metadata correction");oldSourceAdapter=oldSourceAdapter.replace(z.after,z.before);}
  E(hp(oldSourceAdapter),sourceDelta.original_adapter,"Whole original9594-byte source-policy adapter recovered");
  E(hp(textOf("source_authority_binding.py")),sourceDelta.current_adapter,"Exact current9509-byte source adapter");
  E(sourceDelta.source_and_audit_changes,0,"No mathematical source or audit change in metadata repair");
  E(P.files["e17_context_binding.py"].git_blob,"8aa86e91e406dddaf0b7560f8df69c03882de10f","Earlier independently reviewed E17 data adapter reused exactly");

  group="current source and full audit authorities";
  const input=obj("input.json"), srcSpec=obj("SOURCE_AUTHORITIES.json"), accepted=obj("ACCEPTED_IMPORTS.json"), model=obj("construction/PREPARATION_MODEL.json"), control=obj("PREPARED_CONTROL.json");
  E(input.scope,SCOPE,"Input complete authorized scope");
  E(input.expected_branch,P.branch,"Input isolated branch");
  E(input.modules.map(x=>x.module),MOD,"Exact current module order");
  E(srcSpec.module_order,MOD,"Source authority module order");
  E(srcSpec.endpoint_counts,[2,1,1],"Complete current endpoint counts");
  E(input.semantic_old_order,OLD,"Input old5 semantic order");
  E(input.source_authorities,{spec_file:"SOURCE_AUTHORITIES.json",spec:hp(textOf("SOURCE_AUTHORITIES.json"))},"Input full source-authority pin");
  E(input.accepted_imports,{spec_file:"ACCEPTED_IMPORTS.json",spec:hp(textOf("ACCEPTED_IMPORTS.json"))},"Input full accepted-import pin");
  E(accepted.semantic_order,OLD,"Exactly five accepted semantic imports");
  E(accepted.validation_only_modules,VALID,"Three prior context modules explicitly validation-only");
  E(Object.keys(accepted.dependencies),OLD,"No invented dependency or extra staged target");
  E(Object.keys(accepted.materials),OLD,"Only five actual material suppliers");
  E(input.dependencies,accepted.dependencies,"Input dependency projection exact");
  E(input.runtime,accepted.runtime,"Input and old runtime binding exact");
  E(input.toolchain,accepted.toolchain,"Input and old toolchain binding exact");
  E(input.checker_commit,accepted.checker_commit,"Input and old checker commit exact");
  const authorityRows=[
    ["eca72f176ffb3403ccc0304a75ca315cc77fd342","b14423bf8640f1cdb340a8721f2eb190334818c9",225,22,12282,"67ad9fc21a74b226a2967494ae3b3f820506de07871ef16956e92aee3f4f13a1",6714,"69e9f46808d28ea41e52071747a51257cd812f7151a5c57eaea821b2e464ea48"],
    ["20ebc2d40e5c54fc077eb9b5b6ea21c5aee2c98e","a88d3ec4f296ec97f9a24180c1cd7f38390979ae",170,14,11041,"fd94263b0bcfccff25c63926463b3f669978979b6b1fe4aaebf05ecf4db6a925",2568,"c200db0fce40fe8e5f138480a30de610554e115011dccc550cb09ba158153402"],
    ["86cc9fc01e350b9145ed6ec674da7c1463c844aa","9f9784113d73ca7f06417703a085c63507422bb1",236,18,6115,"8ec86ea85033b495a3ce847b7966b05cab267377f083a18a00d3825666909d2e",15372,"f5a4b2cf6e98eacbc5491a3e119905e12680edc7dce4c43b8b8fe81d05ef9a2e"]
  ];
  const expectedAudit=row=>row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(x=>"#print axioms "+x+"\n").join("");
  const sourceBindings=[], newSources={}, sourceRequired=new Set(["SOURCE_AUTHORITIES.json"]), endpointTable=[];
  for(let i=0;i<3;i++){
    const item=srcSpec.modules[i],row=input.modules[i],auth=authorityRows[i],name=MOD[i];
    E(item.module,name,"Current source module "+i);E(item.canonical_row,row,"Full canonical source metadata "+name);
    E([item.packet.git_blob,item.reviews[0].pin.git_blob],[auth[0],auth[1]],"Prior genuine packet/review authority "+name);
    E([item.source.bytes,item.source.sha256,item.audit.bytes,item.audit.sha256],[auth[4],auth[5],auth[6],auth[7]],"Independent frozen source/audit identities "+name);
    const source=textOf(item.source_file),audit=textOf(item.audit_file),packetRaw=textOf(item.packet_file),metaRaw=textOf(item.metadata_file),packet=JSON.parse(packetRaw),meta=JSON.parse(metaRaw);
    for(const[key,raw]of[["source",source],["audit",audit],["packet",packetRaw],["metadata",metaRaw]]){E(hp(raw),item[key],"Actual raw "+key+" "+name);sourceRequired.add(item[key+"_file"]);}
    C(item.source_packet_body_pointers.length>0&&item.audit_packet_body_pointers.length>0,"Explicit whole-packet body pointers "+name);
    for(const pointer of item.source_packet_body_pointers)E(at(packet,pointer),source,"Whole supplied source body "+name);
    for(const pointer of item.audit_packet_body_pointers)E(at(packet,pointer),audit,"Whole supplied audit body "+name);
    for(const key of ["module","imports","endpoints","audit_header","type_examples","audit_layout"])E(meta[key],row[key],"Original metadata "+key+" "+name);
    E(meta.source,item.source,"Original metadata source "+name);E(meta.audit,item.audit,"Original metadata audit "+name);
    C(!Object.hasOwn(meta,"audit_query_order")&&!Object.hasOwn(meta,"source_packet"),"Absent original metadata keys honestly handled "+name);
    E([row.source_bytes,row.source_sha256,row.audit_bytes,row.audit_sha256],[auth[4],auth[5],auth[6],auth[7]],"Current row exact source/audit "+name);
    E([row.audit_layout,row.audit_query_order],["batched","examples_then_queries"],"Current full audit renderer "+name);
    E([row.endpoints.length,row.type_examples.length],[srcSpec.endpoint_counts[i],srcSpec.endpoint_counts[i]],"Complete endpoint/example cardinality "+name);
    E(audit,expectedAudit(row),"Entire expanded intended-type and axiom audit "+name);
    E(audit.split("\n").filter(x=>x==="example"||/^example[ :]/.test(x)).length,srcSpec.endpoint_counts[i],"Literal complete example count "+name);
    E(imports(source),row.imports,"Literal current source imports "+name);
    E(imports(audit),[name],"Audit imports only current target "+name);
    C(source.includes("set_option autoImplicit false"),"Source-local autoImplicit false "+name);
    C(!/\b(sorry|axiom|unsafe|native_decide)\b/.test(source.replace(/--[^\n]*/g,"")),"No new unchecked source proof primitive "+name);
    E(row.original_source_commit,null,"No invented commit for immutable source packet "+name);
    E(row.source_origin,input.source_origins[name],"Exact source-origin projection "+name);
    const reviewIds=[];
    for(const r of item.reviews){
      const raw=textOf(r.file),review=JSON.parse(raw);sourceRequired.add(r.file);
      E(hp(raw),r.pin,"Whole independent review "+name);
      E(at(review,r.status_pointer),r.expected_status,"Independent source verdict "+name);
      for(const [key,value]of Object.entries(r.identity_fields))E(review[key],value,"Independent reviewer identity "+name+":"+key);
      const rc=at(review,r.checks_pointer),rf=at(review,r.findings_pointer);
      E([rc.length,rf.length],[r.declared_check_count,r.declared_finding_count],"Review actual cardinalities "+name);
      E([r.declared_check_count,r.declared_finding_count],[auth[2],auth[3]],"Known original independent review counts "+name);
      C(r.checks_format.kind==="result_field"&&rc.every(x=>x[r.checks_format.field]===r.checks_format.value),"All independent source checks pass "+name);
      C(r.source_pin_pointers.length>0&&r.audit_pin_pointers.length>0,"Current source and full-audit pins both required "+name);
      for(const ptr of r.source_pin_pointers)E(at(review,ptr),item.source.sha256,"Reviewed current source bound "+name);
      for(const ptr of r.audit_pin_pointers)E(at(review,ptr),item.audit.sha256,"Reviewed full current audit bound "+name);
      reviewIds.push(r.pin.git_blob);
    }
    const origin=input.source_origins[name];
    E([origin.packet_blob,origin.packet_bytes,origin.packet_sha256],[item.packet.git_blob,item.packet.bytes,item.packet.sha256],"Origin whole-packet binding "+name);
    E([origin.source_blob,origin.audit_blob,origin.review_blob],[item.source.git_blob,item.audit.git_blob,auth[1]],"Origin source/audit/active review "+name);
    E(origin.review_blobs,reviewIds,"All exact active peer reviews "+name);
    E(P.source_authorities[name],origin,"Proposal source-origin projection "+name);
    newSources[name]=source;
    sourceBindings.push({module:name,source:item.source,audit:item.audit,packet:item.packet,review_blobs:reviewIds,full_endpoint_count:srcSpec.endpoint_counts[i]});
    row.endpoints.forEach((endpoint,j)=>endpointTable.push({module:name,endpoint,full_type_example:row.type_examples[j]}));
  }
  E(endpointTable.length,4,"Four full endpoint contracts retained");E(new Set(endpointTable.map(x=>x.endpoint)).size,4,"No endpoint duplication");
  const sourceReceipt={schema:"p196-r91-paired-first-exit-source-review-binding-v1",status:"ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_3_REVIEWS_VALIDATED_NO_NATIVE",module_count:3,full_endpoint_count:4,independent_review_record_count:3,modules:sourceBindings,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  E(sourceReceipt,model.expected_source_validation,"Independently reconstructed complete source-review receipt");

  group="genuine suffix original acceptance and restoration";
  const suffix=obj("SUFFIX_ORIGINAL_CONTEXT.json"),e17=obj("E17_ORIGINAL_CONTEXT.json"),base=obj("ACCEPTED_CONTEXTS.json");
  const expectedSuffixPin={bytes:54393,sha256:"578b84976f1f0c772a51b5429f154544a6b77bc756aeff46c94894e31055508b",git_blob:"b58865f218d7e5deb7ec35bba1cdca2bccdb82bb"};
  const expectedE17Pin={bytes:22424,sha256:"545d511aea054e346a11088753e003307985add6db05f95cb21114388e9aa861",git_blob:"f93b69f1ed46931473590e7d7ee4aa929a54ff2d"};
  const expectedLaterPin={bytes:4511,sha256:"7c93886ac5863f5e7736321d3948d43fc50a3ee3db376986c63193343823731d",git_blob:"2142165466991f53de1c4740624a4e7ab64df07c"};
  E(suffix.current_reuse_indices,[1,2],"Only original FourNine/SevenFive are current suffix suppliers");
  E(suffix.validation_only_indices,[0],"Original EightOne target remains validation-only");
  E([suffix.current_binary_reads,suffix.current_native_processes,suffix.provider_original_requests],[0,0,0],"Context descriptor makes no fresh object/proof/provider claim");
  E(Object.keys(suffix.files).length,63,"Complete59 original texts plus4 original authority bodies");
  for(const [path,v]of Object.entries(suffix.files)){C(typeof v.content==="string","Complete original suffix text "+path);E(hp(v.content),shape(v),"Whole original suffix raw pin "+path);}
  E(hp(suffix.files["ROOT_ADMISSION.json"].content),expectedSuffixPin,"Actual Root suffix admission b588 whole bytes");
  E(hp(suffix.files["ORIGINAL_COMPLETION_REVIEW.json"].content).git_blob,"62bbafc2a7de550e47ac1dc75c247729f572cb18","Our prior independent3336+21 original completion review retained exact");
  E(hp(suffix.files["PRIOR_MIRRORED_NEXT_ROOT_ADMISSION.json"].content),{bytes:20741,sha256:"cd327a4891bb6a750157f51413c0605be3398e898dc53fa186a3b2b44a380ce3",git_blob:"7a7546a5cc439f909b9339d7135aebafef64ac1f"},"Actual earlier mixed-prefix MirroredNext admission retained");
  const root=JSON.parse(suffix.files["ROOT_ADMISSION.json"].content),custody=JSON.parse(suffix.files["CONSOLE_MEMBER_MANIFEST.json"].content);
  E(root.status,"ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT","Root actual acceptance status");
  E([root.accepted_module_count,root.accepted_full_endpoint_count,root.accepted_original_stage_count],[3,6,9],"Original full3/full6/nine-stage context retained");
  E(root.scope,{new_module_count:3,new_endpoint_count:6,new_native_processes:9,old_module_count:4,old_native_processes:0,project_import_closure_count:7},"Original old4 context remains distinct from current old5");
  E(root.original_identity,suffix.original_identity,"Whole original identity equals descriptor");
  E([custody.candidate,custody.run,custody.job,custody.attempt],["85449a52e891f9664f5fc2bce7fbe96926f0a59f",51974244433,160695872530,1],"Exact actual supplier run/candidate/job/attempt");
  E(hp(suffix.files["CONSOLE_MEMBER_MANIFEST.json"].content),root.custody.manifest,"Original custody manifest whole pin");
  E([root.custody.decoded_files,root.custody.absent_traces,root.custody.original_log_attempts,root.custody.original_archive_attempts,root.custody.original_status],[62,3,1,0,"SPENT_CLOSED"],"Original acquisition and trace-absence custody preserved");
  E(root.root_actual_replay.exact_report.git_blob,"62bbafc2a7de550e47ac1dc75c247729f572cb18","Genuine Root replay matches independent report");
  E([root.root_actual_replay.checks,root.root_actual_replay.findings,root.root_actual_replay.failure_count],[3336,21,0],"Root actual replay3336+21/no failure");
  E(custody.files.length,62,"Complete original exported-member inventory");
  const originalText=Object.entries(suffix.files).filter(([k,v])=>k.startsWith("original/"));
  E(originalText.length,59,"59 original text members retained separately from3 binary descriptors");
  for(const [path,v]of originalText){const descriptor=custody.files.find(x=>x.path===path.slice("original/".length));C(!!descriptor,"Text listed in original inventory "+path);E(shape(v),shape(descriptor),"Original text matches actual custody "+path);}
  E(suffix.binary_refs.length,3,"Exactly three original binary references without re-reading bodies");
  for(const v of suffix.binary_refs){const d=custody.files.find(x=>x.path===v.path);E(shape(d),shape(v),"Actual original binary identity "+v.path);}
  const O="original/r91-mirrored-physical-four-",get=path=>JSON.parse(suffix.files[path].content),getRaw=path=>suffix.files[path].content;
  const pcRaw=getRaw(O+"prepare/packet/control.json"),rcRaw=getRaw(O+"run/control.json"),pc=JSON.parse(pcRaw),rc=JSON.parse(rcRaw);
  E(hp(pcRaw),shape(root.original_control.prepared),"Original prepared raw control identity");
  E(hp(rcRaw),shape(root.original_control.run),"Original run raw control identity");
  E(pc,rc,"Original UTF8 prepared and ASCII-escaped run controls are semantically equal");
  C(pcRaw!==rcRaw,"Distinct original raw encodings not falsely conflated");
  E(pc.modules.map(x=>x.module),[VALID[2],OLD[2],OLD[3]],"Exact original accepted batch order");
  E(Object.keys(pc.dependencies),[F,VALID[0],OLD[1],VALID[1]],"Exact original four copied imports");
  for(const key of ["runtime","toolchain","checker_commit"])E(pc[key],input[key],"Original runtime identity preserved "+key);
  const bindings=[], prior=[];
  for(let i=0;i<3;i++){
    const item=root.accepted_modules[i],row=pc.modules[i],name=row.module,short=name.split(".").at(-1),dir=O+"run/modules/"+String(i).padStart(2,"0")+"-"+short;
    const resultRaw=getRaw(dir+"/result.json"),result=JSON.parse(resultRaw),reuseRaw=getRaw(dir+"/evidence/dependency-reuse.json"),reuse=JSON.parse(reuseRaw),auditRaw=getRaw(dir+"/ImportedAudit.lean"),sourceRaw=getRaw(O+"run/work/"+name.replaceAll(".","/")+".lean");
    E([item.index,item.module,item.status],[i,name,"ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"],"Original accepted module/index "+name);
    for(const[k,raw]of[["source",sourceRaw],["audit",auditRaw],["original_result",resultRaw]])E(hp(raw),shape(item[k]),"Root accepted actual "+k+" body "+name);
    E(result.status,"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS","Original strict three-stage result "+name);
    E([result.source_sha256,result.audit_sha256,result.object_sha256,result.object_bytes],[item.source.sha256,item.audit.sha256,item.object.sha256,item.object.bytes],"Original source/audit/object identities "+name);
    E(result.control_sha256,hp(pcRaw).sha256,"Module result binds original PREPARED control raw bytes "+name);
    E([result.source_commit,String(result.workflow_run)],["85449a52e891f9664f5fc2bce7fbe96926f0a59f","51974244433"],"Original run/candidate result "+name);
    E([result.native_processes,result.dependency_compilations,result.dependency_replays],[3,0,0],"Exactly three original stages and no old-native "+name);
    E(get(dir+"/evidence/control.json"),row,"Exact original per-module control "+name);
    E(auditRaw,expectedAudit(row),"Original entire full2 audit renderer "+name);
    E(result.endpoints,row.endpoints,"Original endpoint identities "+name);
    E(result.explicit_type_examples,row.type_examples,"Original complete intended types "+name);
    E([row.endpoints.length,row.type_examples.length,result.full_type_examples,item.full_endpoint_count],[2,2,2,2],"Original complete endpoint cardinalities "+name);
    E(item.full_types,row.type_examples,"Root original expanded full types "+name);
    E(item.records,result.records,"Root full original stage records "+name);
    E(reuse.original_dependencies,pc.dependencies,"Original dependency context "+name);
    E(reuse.accepted_prior_targets,prior,"Exact original ordered accepted prefix "+name);
    E([reuse.dependency_compilations,reuse.dependency_replays],[0,0],"Original copy-only dependency status "+name);
    E(hp(reuseRaw),shape(item.dependency_snapshot),"Root exact original dependency receipt "+name);
    E(item.dependency_snapshot.value,reuse,"Root retains complete original dependency value "+name);
    E(result.records.map(x=>x.stage),["compile","replay","audit"],"Original stage order "+name);
    for(const rec of result.records){
      E(get(dir+"/evidence/"+rec.stage+".json"),rec,"Exact original stage receipt "+name+"/"+rec.stage);
      E(hp(getRaw(dir+"/evidence/"+rec.stage+".log")).sha256,rec.log_sha256,"Exact original stage log "+name+"/"+rec.stage);
      E([rec.exit_code,rec.status],[0,"PASS"],"Actual completed original stage "+name+"/"+rec.stage);
      E(rec.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},"Unchanged original stage budgets "+name+"/"+rec.stage);
      E([rec.source_sha256,rec.audit_source_sha256,rec.object_sha256,rec.object_bytes],[item.source.sha256,item.audit.sha256,item.object.sha256,item.object.bytes],"Same original source/audit/object through stage "+name+"/"+rec.stage);
      E(rec.dependency_reuse_sha256,hp(reuseRaw).sha256,"Stage binds exact prior-context receipt "+name+"/"+rec.stage);
      E(rec.LEAN_NUM_THREADS,"1","Single original native thread "+name+"/"+rec.stage);
      if(rec.stage!=="compile")E(rec.input_object_sha256,item.object.sha256,"Same original compiled input object "+name+"/"+rec.stage);
    }
    E(item.axioms,result.axioms,"Root original endpoint axioms "+name);
    for(const ax of Object.values(result.axioms))C(Array.isArray(ax)&&ax.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"Only established logical axioms "+name);
    const br=root.root_object_readbacks.find(x=>x.git_blob===item.object.git_blob);
    C(!!br&&br.whole_actual_git_binary_readback===true&&br.encoding==="base64","Qualified actual Root binary readback "+name);
    E(shape(br),shape(item.object),"Recorded original binary readback identity "+name);
    prior.push({module:name,source_sha256:item.source.sha256,object_sha256:item.object.sha256,result_sha256:hp(resultRaw).sha256});
    bindings.push({index:i,module:name,source:shape(item.source),audit:shape(item.audit),object:shape(item.object),result:hp(resultRaw),endpoints:result.endpoints,full_type_examples:result.explicit_type_examples,trace:item.trace,original_prior_targets:reuse.accepted_prior_targets,current_copy:i>0});
  }

  const suffixValidation={schema:"p196-generic-three-original-suffix-context-validation-v1",status:"EXACT_ROOT_ADMITTED_SUFFIX_ORIGINAL_CONTEXT_VALIDATED",root_admission:expectedSuffixPin,original_identity:suffix.original_identity,original_module_count:3,original_endpoint_count:6,original_native_processes:9,original_old_count:4,current_copy_modules:[OLD[2],OLD[3]],validation_only_current_target:VALID[2],bindings,prepared_control:hp(pcRaw),run_control:hp(rcRaw),current_native_processes:0,current_binary_body_reads:0,dependency_compilations:0,dependency_replays:0,provider_original_requests:0};
  E(suffixValidation,model.expected_context_validation.suffix_context,"Independent original suffix receipt projection exact");
  const baseValidation=get(O+"prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json");
  E(baseValidation,model.expected_context_validation.base_context,"Original exact3 base validation receipt reused without reinterpretation");
  E(baseValidation.semantic_old_modules,[F,VALID[0],OLD[1]],"Original base3 separate from current5");
  E([baseValidation.native_processes,baseValidation.dependency_compilations,baseValidation.dependency_replays],[0,0,0],"Base3 copy validation did not run old proofs");
  for(const[name,descriptor]of Object.entries(accepted.evidence)){E(hp(textOf(name)),shape(descriptor),"Exact required old-context text "+name);}
  for(const[name,v]of Object.entries(accepted.base_validation_sources))E(hp(textOf(v.path)),shape(v),"Literal validation-only/source context "+name);
  for(const key of ["runtime","toolchain","checker_commit"])E(accepted[key],base[key],"One unchanged runtime across all supplier groups "+key);
  for(const name of [F,OLD[1]]){E(accepted.materials[name],base.materials[name],"Original accepted material projection "+name);E(accepted.dependencies[name],base.dependencies[name],"Original accepted identity projection "+name);}
  const originalAggregate=get(O+"run/result.json"),originalProgress=get(O+"run/progress.json");
  E(originalAggregate.status,"THREE_MODULES_SIX_ENDPOINTS_PASS","Genuine complete suffix-three original succeeded");
  E([originalAggregate.native_processes,originalAggregate.dependency_compilations,originalAggregate.dependency_replays],[9,0,0],"Genuine original aggregate stage accounting");
  E(originalProgress.status,"ALL_MODULES_ACCEPTED","All original suffix targets completed");
  E(originalProgress.next_module,null,"No incomplete original suffix target");
  for(let i=0;i<3;i++){const name=pc.modules[i].module,path="modules/"+String(i).padStart(2,"0")+"-"+name.split(".").at(-1)+"/result.json";const rr=get(O+"run/"+path),full={...rr,result_path:path,result_sha256:hp(getRaw(O+"run/"+path)).sha256};E(originalAggregate.accepted_modules[i],full,"Aggregate full original result "+name);E(originalProgress.accepted_modules[i],full,"Progress full original result "+name);}
  E(originalAggregate.endpoints,pc.modules.flatMap(x=>x.endpoints),"All six original endpoint names preserved");
  const originalRuntime=get(O+"runtime-receipt.json");
  E(originalRuntime,root.runtime,"Genuine original runtime receipt equals admission");
  E([originalRuntime.records_verified,originalRuntime.regular_files_verified,originalRuntime.source_workflow_catalogue_failure_preserved],[5145,4672,true],"Original runtime catalogue qualification retained");
  E([originalRuntime.native_processes_launched,originalRuntime.runtime_builds,originalRuntime.p196_compilations,originalRuntime.p196_replays],[0,0,0,0],"Runtime hydration never compiled project proofs");
  E([originalRuntime.manifest_sha256,originalRuntime.export_receipt_sha256],[input.runtime.manifest_sha256,input.runtime.export_receipt_sha256],"Unchanged runtime export/manifest identity");

  group="separate accepted E17 context";
  E(hp(textOf("E17_ORIGINAL_CONTEXT.json")),{bytes:284854,sha256:"2825c9a311744d4101f94b37e81f8abe6c439bae45afb6c296d64b57be41aa80",git_blob:"a9f7276f94a59690b56bc4e732d5e276c73e647a"},"Previously independently reviewed complete E17 context descriptor");
  for(const[path,v]of Object.entries(e17.files)){C(typeof v.content==="string","Whole retained E17 text "+path);E(hp(v.content),shape(v),"E17 original context body "+path);}
  const eRoot=JSON.parse(e17.files["custody/ROOT_NATIVE_ACCEPTANCE.json"].content),eLater=JSON.parse(e17.files["ROOT_REUSE_CUSTODY_BINDING.json"].content),eDescriptor=JSON.parse(e17.files["ACCEPTED_IMPORT.json"].content);
  E(hp(e17.files["custody/ROOT_NATIVE_ACCEPTANCE.json"].content),expectedE17Pin,"Genuine original E17 Root admission");
  E(hp(e17.files["ROOT_REUSE_CUSTODY_BINDING.json"].content),expectedLaterPin,"Genuine later E17 complete encoded-object custody binding");
  E(eDescriptor,model.expected_context_validation.e17_context.accepted_import,"Same previously reviewed E17 semantic descriptor");
  E([eDescriptor.module,eDescriptor.full_endpoint_count,eDescriptor.argument_count],[OLD[4],1,33],"Exact original E17 full1/33-argument contract");
  E(eDescriptor.full_type_examples,[eRoot.full_endpoint_example],"Complete E17 intended-type example preserved");
  E(eDescriptor.source,eRoot.source,"Accepted E17 source exact");
  E(eDescriptor.audit,eRoot.audit,"Accepted E17 audit exact");
  E(eDescriptor.object,{bytes:eRoot.object.bytes,sha256:eRoot.object.sha256,git_blob:eRoot.object.git_blob_sha1},"Accepted E17 original binary identity exact with actual legacy Git field");
  E(eDescriptor.object,{bytes:eLater.object.bytes,sha256:eLater.object.sha256,git_blob:eLater.object.git_blob_sha1},"Later actual E17 custody binds the same original object");
  E(eDescriptor.trace,{status:"ABSENT",claimed:false},"Original E17 trace absence remains explicit");
  E(eDescriptor.original_context.dependencies,{[F]:accepted.dependencies[F]},"Original E17 Foundation-only context preserved");
  E(eDescriptor.original_context.accepted_prior_targets,[],"Original E17 has no prior target prefix");
  E([eDescriptor.original_context.run,eDescriptor.original_context.job,eDescriptor.original_context.attempt],[51951524217,160624276555,1],"Exact E17 actual original run/job/attempt");
  E(eDescriptor.root_admission,expectedE17Pin,"Descriptor original admission binding");
  E(eDescriptor.later_root_custody_binding,expectedLaterPin,"Descriptor later binary-custody binding");
  E(model.expected_context_validation.e17_context.binary_material_validation,"REQUIRED_WHEN_ACTUAL_BYTES_ARE_COPIED","E17 object guards remain future actual-byte checks");
  for(const key of ["current_native_processes","dependency_compilations","dependency_replays","provider_original_requests","current_binary_body_reads"])E(model.expected_context_validation.e17_context[key],0,"E17 no new acquisition/native claim "+key);
  for(const item of root.accepted_modules.slice(1)){
    const name=item.module;
    const identity={status:"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",source_sha256:item.source.sha256,object_sha256:item.object.sha256,acceptance_source_commit:"85449a52e891f9664f5fc2bce7fbe96926f0a59f",acceptance_workflow_run:"51974244433",acceptance_result_sha256:item.original_result.sha256,acceptance_audit_sha256:item.audit.sha256,root_acceptance_sha256:expectedSuffixPin.sha256,original_batch_index:item.index,original_batch_module_count:3,original_batch_full_endpoint_count:6,original_accepted_prefix_count:item.index,dependency_compilations:0,dependency_replays:0};
    E(accepted.dependencies[name],identity,"Exact accepted original suffix identity "+name);
    E(accepted.materials[name],{module:name,identity,material:{".lean":{...item.source,encoding:"raw"},".olean":{...item.object,encoding:"raw"}}},"Exact source/object copy locations "+name);
  }
  const eIdentity={status:"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",source_sha256:eDescriptor.source.sha256,object_sha256:eDescriptor.object.sha256,accepted_key:eDescriptor.accepted_key,acceptance_source_commit:eDescriptor.original_context.candidate,acceptance_workflow_run:String(eDescriptor.original_context.run),root_acceptance_sha256:expectedE17Pin.sha256,later_custody_binding_sha256:expectedLaterPin.sha256,original_batch_index:0,original_batch_module_count:1,original_batch_full_endpoint_count:1,original_accepted_prefix_count:0,dependency_compilations:0,dependency_replays:0};
  E(accepted.dependencies[OLD[4]],eIdentity,"Exact E17 standalone accepted identity projection");
  E(accepted.materials[OLD[4]],{module:OLD[4],identity:eIdentity,material:{".lean":{...eDescriptor.source_material,encoding:"raw"},".olean":{...eDescriptor.object_material,encoding:"raw"}}},"Exact E17 actual source/object Git locations");
  E(accepted.scope,{semantic_old_count:5,copied_file_count:11,current_native_processes:0,dependency_compilations:0,dependency_replays:0},"Exactly eleven copied files and no old proof action");
  const oldSources={},containers=[P.files,suffix.files,e17.files];
  for(const name of OLD){
    const desc=accepted.materials[name].material[".lean"];
    let raw=null;
    for(const files of containers){const hit=Object.values(files).find(v=>v.git_blob===desc.git_blob&&typeof v.content==="string");if(hit){raw=hit.content;break;}}
    C(raw!==null,"Exact old source is available as retained text "+name);
    E(hp(raw),shape(desc),"Whole old source exact "+name);
    E(accepted.dependencies[name].source_sha256,desc.sha256,"Old source identity binds material "+name);
    E(accepted.dependencies[name].object_sha256,accepted.materials[name].material[".olean"].sha256,"Old original object identity binds material "+name);
    oldSources[name]=raw;
    E(sorted(Object.keys(accepted.materials[name].material)),name===F?[".lean",".olean",".trace"]:[".lean",".olean"],"Only actual source/object/optional Foundation trace "+name);
    for(const[suffixName,material]of Object.entries(accepted.materials[name].material)){
      C(/^[0-9a-f]{40}$/.test(material.commit)&&safe(material.path)&&material.encoding==="raw","Pinned immutable copy location "+name+suffixName);
      C(material.bytes>0&&material.bytes<=33554432,"Bounded exact material size "+name+suffixName);
    }
  }
  const actualContext={schema:"p196-generic-three-five-accepted-context-validation-v1",status:"EXACT_FIVE_ACCEPTED_IMPORT_CONTEXTS_VALIDATED_NO_NATIVE",semantic_old_modules:OLD,validation_only_modules:VALID,base_context:baseValidation,suffix_context:suffixValidation,e17_context:model.expected_context_validation.e17_context,dependencies:accepted.dependencies,material:accepted.materials,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_original_requests:0};
  E(actualContext,model.expected_context_validation,"Complete old5 acceptance-context serialization projection");
  const contextPython=obj("construction/CONTEXT_PYTHON_REPORT.json");
  E(contextPython.program,hp(textOf("construction/CONTEXT_PYTHON_CHECK.py")),"Actual context-Python program body pin");
  E(contextPython.status,"PASS_ACTUAL_PYTHON_DATA_VALIDATION","Recorded actual Python context validator success");
  E(contextPython.unique_checks.length,604,"604 distinct actual Python context guards");
  C(contextPython.unique_checks.every(x=>x.pass===true),"All original-context Python guards passed");
  E(contextPython.negative_case_count,6,"Six actual context/copy rejection cases");
  C(contextPython.rejection_cases.length===6&&contextPython.rejection_cases.every(x=>x.rejected===true),"Missing evidence, altered context, wrong scope/object and absent copied bytes rejected");
  E(contextPython.positive_validation,actualContext,"Recorded real Python context output matches independently bound contexts");
  E([contextPython.native_processes,contextPython.provider_original_requests,contextPython.binary_body_reads,contextPython.ref_mutations],[0,0,0,0],"Actual Python test scope is data only");
  const copyEntries=[];
  for(const name of OLD)for(const[suffixName,material]of Object.entries(accepted.materials[name].material))copyEntries.push({module:name,suffix:suffixName,...shape(material)});
  const copyReceipt={schema:"p196-generic-three-five-accepted-copy-receipt-v1",status:"EXACT_FIVE_ACCEPTED_SOURCE_OBJECT_IMPORTS_COPIED_NO_NATIVE",semantic_old_modules:OLD,copied_file_count:11,files:copyEntries,suffix_root_admission:expectedSuffixPin,e17_root_admission:expectedE17Pin,e17_later_custody_binding:expectedLaterPin,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_original_requests:0};
  E(copyEntries.length,11,"Exactly five source/object pairs and Foundation trace");
  E(copyReceipt,model.expected_copy_receipt,"Exact descriptor-only expected copy-receipt bytes projection");
  C(model.qualification.includes("descriptor-only")&&model.qualification.includes("No binary object or trace body was read"),"Descriptor fixture is explicitly not an actual hosted copy");
  const adapter=textOf("accepted_generic_contexts.py");
  includes(adapter,"actual = pin(materials[name][suffix])","Hosted copy always hashes actual supplied bytes");
  includes(adapter,'require(actual == shape(descriptor), "Actual old copied bytes differ:',"Hosted exact old-byte identity rejection remains enforced");
  C(!adapter.includes("descriptor_only_fixture"),"Test fixture override does not enter hosted adapter");

  group="independent exact preparation model";
  const allSources={...oldSources,...newSources},todo=[...MOD],closure=new Set(),available=new Set(OLD);
  for(const row of input.modules){const deps=imports(newSources[row.module]).filter(x=>x.startsWith("P196."));C(deps.every(x=>available.has(x)),"Current topological source order "+row.module);available.add(row.module);}
  while(todo.length){const name=todo.pop();if(closure.has(name))continue;C(typeof allSources[name]==="string","Actual transitive project source "+name);closure.add(name);todo.push(...imports(allSources[name]).filter(x=>x.startsWith("P196.")));}
  E(sorted(closure),sorted([...MOD,...OLD]),"Exact reachable project closure new3+old5");
  C(VALID.every(x=>!closure.has(x)),"QNine/MirroredNext/EightOne excluded from semantic work");
  const staged={};
  function stage(path,raw,descriptor){
    C(!Object.hasOwn(staged,path),"No duplicate future staged member "+path);
    const p=raw===null?shape(descriptor):hp(raw);staged[path]=two(p);
  }
  for(const name of ["paired_terminal_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py","accepted_generic_contexts.py","e17_context_binding.py"])stage(name,textOf(name));
  for(const name of OLD)for(const[suffixName,material]of Object.entries(accepted.materials[name].material))stage("work/"+name.replaceAll(".","/")+suffixName,suffixName===".lean"?oldSources[name]:null,material);
  for(const row of input.modules){stage("work/"+row.module.replaceAll(".","/")+".lean",newSources[row.module]);stage(row.audit_path,textOf(row.audit_path));}
  for(const name of sorted(sourceRequired))if(!name.startsWith("sources/")&&!name.startsWith("audits/"))stage("provenance/"+name,textOf(name));
  for(const name of sorted(Object.keys(accepted.evidence)))stage("provenance/"+name,textOf(name));
  for(const name of ["input.json","ACCEPTED_IMPORTS.json"])stage("provenance/"+name,textOf(name));
  stage("provenance/ACCEPTED_CONTEXT_VALIDATION.json",D(actualContext));
  stage("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",D(copyReceipt));
  stage("provenance/SOURCE_VALIDATION.json",D(sourceReceipt));
  const pathCompare=(a,b)=>{const x=a.split("/"),y=b.split("/");for(let i=0;i<Math.min(x.length,y.length);i++){if(x[i]<y[i])return-1;if(x[i]>y[i])return 1;}return x.length-y.length;};
  const sortedFiles={};for(const path of Object.keys(staged).sort(pathCompare))sortedFiles[path]=staged[path];
  E(Object.keys(sortedFiles).length,94,"Exact94 staged members excluding control.json");
  E(Object.keys(sortedFiles),Object.keys(control.files),"Actual Python Path-component file order independently reconstructed");
  for(const[path,v]of Object.entries(sortedFiles))E(v,control.files[path],"Exact future staged member pin "+path);
  E(sortedFiles,model.packet_files,"Independent staged-file model matches recorded Python output");
  const rebuiltControl={schema:"p196-r91-mirrored-paired-terminal-control-v1",status:input.status,modules:input.modules,dependencies:input.dependencies,accepted_imports:input.accepted_imports,source_authorities:input.source_authorities,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files:sortedFiles};
  E(rebuiltControl,control,"Complete independently rebuilt prepared-control JSON values");
  E(D(rebuiltControl),textOf("PREPARED_CONTROL.json"),"Entire actual expected UTF8 prepared-control bytes independently reconstructed");
  E(hp(D(rebuiltControl)),{bytes:55288,sha256:"96acf7d57ea6bd7b9a83381c989f150f61db3b27b8d417e1922072203c6a8aac",git_blob:"beedb36414da1d095fca33f52c01db274e3414b8"},"Actual55288-byte prepared-control identity");
  E(model.control_raw,D(rebuiltControl),"Recorded actual Python complete serialization exact");
  E(model.control_pin,hp(D(rebuiltControl)),"Recorded Python serialization pin exact");
  E(P.prepared_control,hp(D(rebuiltControl)),"Proposal prepared-control guard exact");
  E(python.prepared_control,hp(D(rebuiltControl)),"Actual Python694 report binds the same bytes");
  E(python.prepared_file_count,94,"Real Python exact94 staged member count");
  E([model.native_processes,model.binary_body_reads,model.provider_original_requests],[0,0,0],"Model makes no binary/native/provider claim");
  C(!D(rebuiltControl).includes("PENDING"),"All source and old-admission prerequisites resolved");

  group="hosted gate and unchanged proof policy";
  const gateGuards=[
    ['digest(packet / "control.json") != args.expected_control',"Reject wrong actual prepared-control bytes"],
    ['actual != set(control["files"]) | {"control.json"}',"Strict prepared membership"],
    ['if f.is_symlink() or not f.resolve().is_relative_to(packet):',"Reject symlink/path escape"],
    ['digest(__file__) != control["files"]["paired_terminal_gate.py"]["sha256"]',"Bind actual executed driver"],
    ['old_adapter.validate_contexts(old_spec, old_evidence, h, base_adapter, e17_adapter)',"Validate both original accepted contexts"],
    ['old_adapter.make_copy_receipt(old_spec, original_context, old_materials)',"Rehash all actual copied old bytes before stages"],
    ['and json.loads((packet / "provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json").read_bytes()) == copied',"Compare original-context and actual copy receipts"],
    ['source_adapter.validate_sources(',"Revalidate current source authorities"],
    ['h.require(h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs")',"Zero native before new proof loop"],
    ['and len(closure) == 8',"Exact closure count"],
    ['h.require(not (packet / rel).with_suffix(".olean").exists(), "New object present before execution")',"No pre-existing new compiled object"],
    ['h.require(not output.exists(), "Each attempt needs a fresh output directory")',"Fresh output directory"],
    ['if args.prepare_only:',"Preflight stays data-only"],
    ['"native_processes": 0, "accepted_modules": []',"Preflight makes no native acceptance claim"],
    ['os.environ.get("GITHUB_ACTIONS") == "true"',"Hosted-only proof execution"],
    ['os.environ.get("GITHUB_REF_NAME") == BRANCH',"Exact isolated branch gate"],
    ['rt = Path("/workspace/scratch/ffba608bf883/native_runtime")',"Unchanged runtime destination"],
    ['h.validate_runtime(args, control)',"Actual immutable runtime validation"],
    ['LEAN_NUM_THREADS="1"',"Single Lean thread"],
    ['os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})',"Single CPU affinity"],
    ['for index, row in enumerate(rows):',"Only current ordered targets enter proof loop"],
    ['for item in accepted',"Only completed prior targets reused"],
    ['snapshots[str(obj)] = object_hash',"Freeze actual compiled object"],
    ['h.require(digest(obj) == object_hash, "Target object changed between proof stages")',"Same compiled object across replay/audit"],
    ['h.check_snapshots(snapshots)',"Preserve source/dependency/audit snapshots"],
    ['h.require(result["native_processes"] == 3, "Exactly three stages for this target required")',"Exactly3 native stages per new target"],
    ['h.require(h.NATIVE_PROCESSES == 9, "Exactly nine new native proof stages required")',"Exactly9 total new proof stages"],
    ['"control_sha256": args.expected_control',"Original result will bind PREPARED control raw hash"],
    ['"status": "FAILED", "module": current, "error": repr(error), "completed_records": records',"Partial failed target evidence retained"],
    ['"accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES',"Completed prefix retained on failure"]
  ];
  for(const [fragment,label]of gateGuards)includes(gate,fragment,label);
  const prepGuards=[
    ["set(manifest['files'])|{'payload_manifest.json'}","Strict payload membership before staging"],
    ["require(engine.NATIVE_PROCESSES==0,'Preparation executed native')","No preparation native"],
    ["raw=fetch(descriptor)","Actual pinned Git material retrieval"],
    ["copy_receipt=old_adapter.make_copy_receipt(old_spec,context_receipt,materials)","Actual copied bytes validated"],
    ["for p in sorted(packet.rglob('*')) if p.is_file()","Correct Python path-component order"],
    ["json.dumps(control,ensure_ascii=False,indent=2)+'\\n'","Exact deterministic UTF8 control encoding"],
    ["require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs')","Expected-control guard remains strict"],
    ["copied_old_module_count=5,copied_old_file_count=11","Accurate current copy-only count"],
    ["status='FAILED',error=repr(error),copied_old_blobs=copied","Partial preparation failure custody retained"]
  ];
  for(const [fragment,label]of prepGuards)includes(prep,fragment,label);
  includes(engine,"memory_bytes", "Existing stage helper retains memory-limit receipts");
  includes(engine,"1200","Existing stage helper retains1200-second limit");
  includes(engine,"MEMORY = 8 * 1024**3","Existing stage helper retains8GiB limit");
  C(!native(gate).includes("autoImplicit"),"No invented autoImplicit command-line option");
  for(const item of srcSpec.modules)includes(textOf(item.source_file),"set_option autoImplicit false","Source-local implicit policy "+item.module);
  const combinedAdapterGuards=[
    ['set(payload) == required_files(spec)',"Exact original-context evidence membership"],
    ['pin(payload[name]) == shape(descriptor)',"Every original-context body pin checked"],
    ['root["root_actual_replay"]',"Actual independent Root replay authority is required"],
    ['spec["materials"][name] == base_spec["materials"][name]',"Foundation/Inlet material identity unchanged"],
    ['original_batch_index": item["index"]',"Original suffix indices preserved"],
    ['original_accepted_prefix_count": item["index"]',"Original accepted prefixes preserved"],
    ['original_batch_module_count": 1',"E17 standalone context not mislabelled"],
    ['"dependency_compilations": 0, "dependency_replays": 0',"Old-native zero remains explicit"],
    ['list(materials) == OLD',"Exactly ordered old5 actual bytes"],
    ['set(materials[name]) == set(expected)',"Exact material suffix membership"],
    ['len(entries) == 11',"Exactly11 actual copied files"]
  ];
  for(const[fragment,label]of combinedAdapterGuards)includes(adapter,fragment,label);
  const sourceAdapter=textOf("source_authority_binding.py");
  for(const[fragment,label]of [
    ['pin(raw) == item[key]',"All source/audit/packet/metadata bytes required"],
    ['at(packet, pointer).encode("utf-8") == source',"Literal supplied source body required"],
    ['at(packet, pointer).encode("utf-8") == audit',"Literal supplied audit body required"],
    ['audit.decode("utf-8") == expected_audit(row)',"Entire expanded audit exact"],
    ['current_source_bound and current_audit_bound',"Review binds both current source and full audit"],
    ['len(distinct_reviews) == 3',"Exactly three active source review records"],
    ['engine.NATIVE_PROCESSES == 0',"Source validation native0"]])includes(sourceAdapter,fragment,label);
  C(!sourceAdapter.includes('metadata["source_packet"]')&&!sourceAdapter.includes('metadata["audit_query_order"]'),"Only actually absent metadata projections removed; active independent guards remain");
  const nativeCounts=(gate.match(/h\.run_stage\(/g)||[]).length;
  E(nativeCounts,3,"Only compile/replay/audit call sites exist");
  C(!/(?:^|\n)(?:import|from) subprocess\b|(?:subprocess\.\w+|os\.system|Popen)\s*\(/.test(adapter+sourceAdapter+textOf("e17_context_binding.py")),"New context/source adapters launch no processes");
  C(!/urllib|requests\.|urlopen|http\.client/.test(adapter+sourceAdapter+textOf("e17_context_binding.py")),"Data adapters perform no network acquisition");

  group="workflow and complete bounded outcome export";
  const template=textOf("workflow.template.yml"),workflow=P.workflow.content;
  C(typeof workflow==="string","Complete rendered workflow body supplied");
  E(hp(workflow),shape(P.workflow),"Rendered workflow full pin");
  E(P.workflow.path,".github/workflows/serotine91-mirrored-paired-terminal.yml","Exact isolated workflow path");
  E((template.match(/__PAYLOAD_MANIFEST_SHA256__/g)||[]).length,1,"One exact payload-manifest replacement");
  E((template.match(/__PREPARED_CONTROL_SHA256__/g)||[]).length,3,"Three exact prepared-control replacements");
  E(template.replaceAll("__PAYLOAD_MANIFEST_SHA256__",P.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P.prepared_control.sha256),workflow,"Whole deterministic installed workflow rendering");
  for(const[fragment,label]of [
    ["permissions:\n  contents: read\n  actions: read","Read-only repository/actions permissions"],
    ["defaults:\n  run:\n    shell: bash","Explicit Bash pipeline failure semantics"],
    ["cancel-in-progress: false","No cancellation of current proof job"],
    ["timeout-minutes: 210","Existing210-minute job budget"],
    ["actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683","Pinned existing checkout action"],
    ["persist-credentials: false","No persisted checkout credentials"],
    ["sudo mkdir -p /workspace/scratch/ffba608bf883","Exact authorized isolated runtime directory"],
    ['sudo chown "$USER" /workspace/scratch/ffba608bf883',"Narrow nonrecursive runtime-directory ownership"],
    ["17786433755","Same authorized runtime artifact"],
    ["--prepare-only","Data-only preflight retained"],
    ["if: always()","Partial failure outcomes/export/upload retained"]
  ])includes(workflow,fragment,label);
  C(!/workflow_dispatch|contents: write|actions: write|update_ref|force: true|chown.*-R/.test(workflow),"No manual duplicate trigger, write permission, ref mutation, or broad ownership change");
  E((workflow.match(/paired_terminal_gate\.py.*--prepare-only/g)||[]).length,1,"One data-only preflight gate");
  E((workflow.match(/paired_terminal_gate\.py.*--packet/g)||[]).length,2,"One preflight plus one actual proof gate");
  const exporter=textOf("export_console_evidence.py"),allow=Array.from(exporter.matchAll(/^\s+\("([^"]+)", (\d+)\),$/gm),m=>({path:m[1],limit:Number(m[2])}));
  E(allow.length,63,"Exact63-path exporter allowlist");
  E(new Set(allow.map(x=>x.path)).size,63,"No duplicate console member");
  C(allow.every(x=>safe(x.path)&&x.path.startsWith("r91-mirrored-paired-terminal-")&&x.limit>0),"Literal bounded current-run allowlist");
  for(const[i,name]of MOD.entries()){
    const short=name.split(".").at(-1),folder="r91-mirrored-paired-terminal-run/modules/"+String(i).padStart(2,"0")+"-"+short;
    for(const suffixName of [".lean",".olean",".trace"])C(allow.some(x=>x.path==="r91-mirrored-paired-terminal-run/work/"+name.replaceAll(".","/")+suffixName),"Exact new source/object/trace export "+name+suffixName);
    for(const stageName of ["compile","replay","audit"])for(const ext of [".json",".log"])C(allow.some(x=>x.path===folder+"/evidence/"+stageName+ext),"Exact new original stage export "+name+"/"+stageName+ext);
    for(const rel of ["/result.json","/ImportedAudit.lean","/evidence/control.json","/evidence/dependency-reuse.json"])C(allow.some(x=>x.path===folder+rel),"Exact current full result/audit/context export "+name+rel);
  }
  C(allow.filter(x=>/\.olean$/.test(x.path)).length===3,"Only three NEW binary objects are exported");
  C(OLD.every(name=>!allow.some(x=>x.path.endsWith(name.replaceAll(".","/")+".olean")||x.path.endsWith(name.replaceAll(".","/")+".lean"))),"No copied old source or binary body export");
  for(const[fragment,label]of [
    ["CHUNK_BYTES = 32768","Fixed original chunk framing"],
    ["MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024","Unchanged24MiB raw console bound"],
    ["MAX_CONSOLE_BYTES = 36 * 1024 * 1024","Unchanged36MiB encoded console bound"],
    ["FOOTER_RESERVE_BYTES = 262144","Preserved complete footer reserve"],
    ["os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK","Read-only no-follow regular-file checks"],
    ['"CHANGED_DURING_READ"',"Reject concurrent file mutation"],
    ['"OMITTED"',"Bounds do not falsely claim omitted originals"],
    ['"members_sha256"',"Complete canonical member inventory hash"],
    ['"acceptance_claimed": False',"Console exporter makes no proof admission claim"],
    ['"complete_original_archive_remains_authoritative": True',"Full uploaded original archive remains authoritative"]
  ])includes(exporter,fragment,label);
  C(!/subprocess|os\.system|Popen|urllib|requests\.|urlopen/.test(exporter),"Exporter has no process/network action");
  E(funSpans(exporter).main,funSpans(oldBodies["export_console_evidence.py"]).main,"Whole bounded exporter main remains exact");
  const expected=obj("EXPECTED_ACCEPTANCE_CONTEXT.json");
  E(expected.scope,SCOPE,"Future acceptance scope exact");
  E(expected.module_order,MOD,"Future acceptance current target order");
  E(expected.endpoint_counts,[2,1,1],"Future acceptance full4 endpoint counts");
  E(expected.semantic_old_modules,OLD,"Future admission old5 semantic set");
  E(expected.validation_only_modules,VALID,"Future admission retains validation-only distinction");
  E(expected.old_file_count,11,"Future admission old material count");
  E(expected.dependencies,accepted.dependencies,"Future actual acceptance binds exact old identities");
  E(expected.prepared_control,P.prepared_control,"Future acceptance actual prepared bytes");
  E(expected.stage_contract,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,threads:1,warningAsError:true,autoImplicit_false:"SOURCE_LOCAL_NO_INVENTED_COMMAND_FLAG",allowed_axioms:["propext","Classical.choice","Quot.sound"],replay:"lean4checker -v exact_current_module",full_audit:"Exact expanded imported type examples plus complete endpoint axiom queries",copied_old_native_stages:0},"Complete unchanged stage/axiom/source-policy contract");
  for(const[i,row]of input.modules.entries()){const item=expected.modules[i];E(item.module,row.module,"Acceptance row module "+i);E(item.endpoints,row.endpoints,"Acceptance row full endpoints "+i);E(item.full_type_examples,row.type_examples,"Acceptance row complete intended types "+i);E(item.required_prior_new_module_order,MOD.slice(0,i),"Future accepted-prefix validation "+i);}
  E(P.author_validation.check_count,1456,"Recorded author validation1456 entries");
  C(P.author_validation.checks.length===1456&&P.author_validation.checks.every(x=>x.pass===true),"All author checks are retained as author evidence");
  E(P.author_validation.actual_python,{context:604,context_rejections:6,controller:694,copy_rejections:2,source_adapter_prior:65,source_adapter_rejections:8,e17_prior:120,e17_rejections:5},"Actual Python evidence counts honestly separated");
  E(P.author_validation.payload_tree,fullTree.sha,"Author tree agrees with independent binary construction");
  E(P.author_validation.prepared_control,P.prepared_control,"Author exact bytes agree with independent control reconstruction");
  C(P.author_validation.binary_copy_test_qualification.includes("descriptor-only"),"Author preserves absent positive binary-copy fixture qualification");

  const findingsText=[
    "The fixed scope is three new generic modules, four complete endpoint audits and nine new proof stages; five accepted semantic imports are copied with zero old proof stages.",
    "All434 payload members and136 binary Git directory records were reconstructed independently, including all333 retained suffix-three baseline file identities.",
    "The current99 inline bodies were hashed in full. The335 inherited references remain content-addressed references; this review does not falsely claim fresh reads of every historical body.",
    "The five controller derivations have200 reversible edits. Each exact inverse recovers its known baseline identity and each forward replay reproduces the complete current file.",
    "All17 inherited function/class spans, the entire686-byte native block,2118-byte run_stage, whole runtime hydrator, source policy and accepted-base adapter are unchanged.",
    "The two source-adapter schema corrections remove accesses to fields absent from the real ENDPOINTS metadata. Independent packet/body/source/audit/review checks remain mandatory.",
    "The first-exit full2 and two terminal full1 sources use their exact earlier independent reviews. This controller review does not re-author or claim new proof verification of those sources.",
    "The suffix supplier context retains original3/full6/old4, all59 original text bodies, three binary descriptors, all original accepted prefixes and the genuine b588 Root admission.",
    "EightOne remains necessary to validate the original FourNine/SevenFive batch prefix but is not a semantic import or staged binary in the new job.",
    "The E17 supplier retains its separate original1/full1/Foundation-only context and genuine f93 admission plus later214 complete encoded-object readback binding.",
    "Prepared UTF8 and saved run ASCII-escaped controls are compared semantically while their distinct raw identities remain separately bound.",
    "Exactly five source/object pairs and one Foundation trace are selected. No QNine, MirroredNext or EightOne object is copied into the semantic work tree.",
    "Current hosted copy receipts must hash actual material bytes. The author positive fixtures model descriptor serialization only; their missing/fake-byte rejection cases remain explicit.",
    "The actual694 Python controller/model checks and604 context guards are preserved with their programs and input pins. This independent review executes pure JavaScript data checks and does not claim a new Python run.",
    "Literal source imports independently yield closure8 and the declared topological order, with no unavailable or future project dependency.",
    "The94-member staged inventory and55288-byte prepared control were independently rebuilt using Python path-component ordering and exact UTF8 JSON serialization.",
    "The source-local autoImplicit policy is preserved. No unsupported separate command-line flag is invented in the native receipt contract.",
    "Each new target still requires compile, same-object lean4checker replay and its entire literal type/axiom audit before later targets can rely on it.",
    "Runtime provenance,8GiB/1200-second/thread1 constraints, snapshot checks and standard logical axioms remain unchanged.",
    "The isolated workflow retains explicit Bash, read-only permissions, one native gate, data-only preflight, bounded runtime hydration and always-on outcome/export/artifact preservation.",
    "The63-path console exporter retains exact framing and bounded output, captures partial failures, exports only new objects and makes no acceptance claim.",
    "This is an independent pre-activation controller verdict. Root must bind the actual candidate/tree/ref and exclusively activate and collect new original results; no candidate or new proof result is claimed here.",
    "GitHub rate-limit exhaustion prevented new remote publication during the review. Cached exact inputs were sufficient; final artifact remote creation/readback is a separate custody status.",
    "Three reviewer-only harness corrections are preserved: the original E17 git_blob_sha1 field, exact source-text indentation/memory spelling, and a no-subprocess docstring false positive. No source or controller body changed."
  ];
  findingsText.forEach((text,i)=>findings.push({id:i+1,finding:text}));
  for(const ch of checks)groups[ch.group]=(groups[ch.group]||0)+1;
  return {
    schema:"p196-independent-generic-three-controller-review-v1",
    status:"PASS_INDEPENDENT_COMPLETE_CONTROLLER_REVIEW_PENDING_ROOT_ACTUAL_BINDING",
    reviewer:"verification_route",controller_author:"support_witness_lean",
    proposal:expectedProposal,transfer:{git_blob:"e6fa7a1519d2c13c3c1f1c852231c27e9de6776c",bytes:9639,sha256:"91ee8e27bc923f2b368a4f1c28b826bd2197c43dd01187d96151a3bd422fe157"},
    program:programPin,check_count:checks.length,checks,failure_count:failures.length,findings_count:findings.length,findings,check_groups:groups,
    scope:SCOPE,module_order:MOD,endpoint_counts:[2,1,1],full_endpoint_table:endpointTable,
    source_authorities:sourceBindings,semantic_old_modules:OLD,validation_only_modules:VALID,
    accepted_material:accepted.materials,original_suffix_context:suffixValidation,
    original_e17_admission:expectedE17Pin,e17_later_custody_binding:expectedLaterPin,
    retained_baseline:{tree:historyTree.sha,files:333,trees:97,candidate:P.baseline.candidate},
    payload:{tree:fullTree.sha,files:434,trees:136,inline_bodies:99,inherited_references:335},
    prepared_control:hp(D(rebuiltControl)),prepared_file_count:94,workflow:shape(P.workflow),manifest:P.manifest,
    inverse_recipes:delta.targets.map(t=>({before:t.from,after:t.to,edit_count:t.edits.length})),
    actual_python_evidence:{controller_checks:694,context_guards:604,context_rejections:6,copy_rejections:2,program:python.program,input:python.input,not_reexecuted_by_this_review:true},
    native_block:python.native_block,run_stage:python.run_stage,
    execution:{javascript_data_checks:true,python_controller_validator_execution_by_reviewer:0,local_file_hash_verification_with_python:true,native_execution:0,binary_object_reads:0,provider_original_acquisitions:0,ref_mutations:0,candidate_creation:0},
    independent_review_metadata_outside_payload:true,
    root_activation_required:true,new_proof_acceptance_claimed:false,payload_corrections_required:false
  };
}


if (typeof module === "object" && module.exports) {
  module.exports={reviewGenericThree};
  if (typeof require === "function" && require.main === module) {
    const fs=require("fs");
    if(process.argv.length!==4)throw Error("Usage: node independent_generic3_review.js PROPOSAL.json REVIEW.json");
    const programRaw=fs.readFileSync(__filename,"utf8");
    const proposalRaw=fs.readFileSync(process.argv[2],"utf8");
    const report=reviewGenericThree(JSON.parse(proposalRaw),pinText(programRaw));
    fs.writeFileSync(process.argv[3],JSON.stringify(report,null,2)+"\n","utf8");
    process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,findings:report.findings_count,report:pinText(JSON.stringify(report,null,2)+"\n")})+"\n");
  }
}
