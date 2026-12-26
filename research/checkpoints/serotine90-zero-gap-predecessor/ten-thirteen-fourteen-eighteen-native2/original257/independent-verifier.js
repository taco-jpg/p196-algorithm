function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}


function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}

const ORIGINAL257_PINNED_SOURCES = {
  "foundation_authority.py": "488fbe8c5ed4a1831020ec8e09a28f41da65ce63",
  "foundation-parent-spec.json": "ea398f4d04597ef5f7d9abfe214d4170cb9e4bfb",
  "native2_inputs.py": "c0f5a9d2da44edd9870ff7ff6f27856c2d38fc46",
  "fetch_foundation_parent.py": "a8cf1efee2fabad79dce4d0be3c103df2d1b275d",
  "target_constants.py": "90fd0f14d9ba3c33e09a72c09bbee967da7e2620",
  "Registry.json": "764502f9d41f6621a22b6f146e16fc0d7b91c5ff",
  "original251-provider.json": "0e4b02b83c47f7a3149b4d3634b195345bfcf21b",
  "original251-collector-summary.json": "dc7dba80ff745d5ea710f0aa0dd678c0dc1c67ea",
  "check.py": "868561ac808d6864d63e14953b48f0942bbeb21b",
  "preflight.py": "e27171beb608971276347a723ed286db07f8e8a3",
  "run_imported_audits.py": "07d3d4f7eaa06026b6b45c9a4aae1b3b0e92a465",
  "sources/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt": "5cd13eac750431f537675684831466c226b25506",
  "audits/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt": "c516394faa122d194ea823348983dbf1c1e1089b",
  "sources/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt": "210ae1c68db4f26908094d3a831105f7bab9fb85",
  "audits/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt": "5c23b6becba0e4efdbbb785af320d54cd3211ebb",
  "restore_inputs.py": "c15cbae3b1dbc95309466fcd696602a4510fb7ef",
  "collect_evidence.py": "bfbe5629d762706a0ac0ca318398bd6de0a22d46",
  "candidate-inputs.json": "cf3c7f942bc97a118b15f46837c3f6a06d1061c0",
  "workflow.yml": "348e33508edfbc713232797f906c950b3ed682fb",
  "original255-carrier-spec.json": "b1f1263e587dc68597ef49c48da174d1b42deed4",
  "original255-provider.json": "b7ca59334081aeaf8755d366d08cf0d2c826c971",
  "original255-collector-summary.json": "9d4d782afbea8c7c150a6bce153e4d6cee877135",
  "fetch_original255.py": "a06a853c0efc08b9a97f3786cac9adcb4314afe6"
};

function verifyOriginal257Native2(input) {
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const normalized=x=>Array.isArray(x)?x.map(normalized):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalized(x[k])])):x;
  const equal=(a,b)=>same(normalized(a),normalized(b));
  function ok(name,condition,detail) {
    if(!condition)throw Error(name);
    checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});
  }
  const count=(s,t)=>s.split(t).length-1;
  const contains=(body,parts)=>parts.every(x=>body.includes(x));
  const pinRecord=r=>r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256);
  ok("Input schema",input.schema==="p196-original257-independent-log-and-source-input-v1");
  ok("Known-byte hash standard vectors",sha256Text("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"&&sha256Text("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"&&gitBlob("")==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  ok("Reviewer only saved-source and saved-log operations",input.scope.original_provider_acquisitions_by_reviewer===0&&input.scope.artifact_acquisitions_by_reviewer===0&&input.scope.python_or_lean_execution_by_reviewer===0);
  ok("Complete held source review provenance",input.scope.historical_source_peer==="247b044590fd6098deb9e18436c6d4ed9131968f"&&input.scope.historical_source_checks===418&&input.scope.historical_author_checks===210);
  const log=input.log.body;
  ok("Whole raw saved-log Git identity",gitBlob(log)==="ec7066badbfdbe5a389df13d0904467fdf553cca"&&input.log.git_blob==="ec7066badbfdbe5a389df13d0904467fdf553cca");
  ok("Whole raw saved-log exact bytes and characters",utf8(log).length===65223&&log.length===65217&&input.log.bytes===65223&&input.log.characters===65217);
  ok("Whole raw saved-log SHA256",sha256Text(log)==="cb35cdc2193719b1d72e694f5d36ae710c9a32dfa5ed24c892da7a8db22c1100"&&input.log.sha256===sha256Text(log));
  ok("Original UTF8 BOM retained",log.charCodeAt(0)===0xfeff);
  const rawLines=log.split("\n");
  const rows=rawLines.map((raw,i)=>{
    const m=raw.match(/^\uFEFF?(\d{4}-\d\d-\d\dT[0-9:.]+Z) (.*)$/);
    return {line:i+1,timestamp:m?m[1]:null,payload:(m?m[2]:raw).replace(/\u001b\[[0-9;]*m/g,"")};
  });
  ok("Exact complete line count",rows.length===756);
  const all=rows.map(x=>x.payload).join("\n");
  const objects=rows.filter(x=>x.payload.startsWith("{")).map(x=>({...x,value:JSON.parse(x.payload)}));
  ok("Exactly eight complete original stdout JSON records",same(objects.map(x=>x.line),[345,359,372,456,457,458,471,483]));
  const at=n=>objects.find(x=>x.line===n).value;
  const compiler=at(345),fetch=at(359),ready=at(372),audits=[at(456),at(457)],full=at(458),accept=at(471),collect=at(483);
  ok("No raw JSON or product DATA transfer in this log",!rows.some(x=>/^(?:DATA|RAW_DATA|BEGIN_DATA|P196_DATA|BASE64|CHUNK)(?:[\s:_-]|$)/i.test(x.payload))&&!all.includes('"encoding": "base64"')&&!all.includes('"transport_encoding": "base64_text"'));
  ok("Explicit artifact-only evidence boundary retained",equal(input.evidence_boundaries,{
    eight_raw_stdout_json_records:true,raw_receipt_json_or_product_bytes_exported_in_log:false,
    raw_compiler_streams_exported_in_log:false,artifact_only_receipt_identities_are_not_recomputed_raw_bytes:true,
    runtime_checker_enforced_preservation_and_key_identity_is_source_linked:true,
    no_global_63_module_or_general_P196_claim:true,no_new_census_or_source_execution:true
  }));
  const files=Object.fromEntries(input.files.map(x=>[x.name,x]));
  ok("Exactly the held23 source bodies",input.files.length===23&&new Set(input.files.map(x=>x.name)).size===23&&equal(Object.keys(files).sort(),Object.keys(ORIGINAL257_PINNED_SOURCES).sort()));
  for(const [name,pin] of Object.entries(ORIGINAL257_PINNED_SOURCES)) {
    const f=files[name];
    ok("Held source byte identity: "+name,f.git_blob===pin&&gitBlob(f.body)===pin&&utf8(f.body).length===f.bytes);
  }
  const support=input.support;
  ok("Unchanged canonical verifier body",support.length===1&&support[0].name==="CanonicalVerifier.py"&&support[0].git_blob==="10fbd2b28ebef21370adac7f9a18f0a91632b5d3"&&gitBlob(support[0].body)===support[0].git_blob&&utf8(support[0].body).length===26746);
  const constants=JSON.parse(files["target_constants.py"].body.match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const core=files["restore_inputs.py"].body,workflow=files["workflow.yml"].body,preflight=files["preflight.py"].body;
  const collector=files["collect_evidence.py"].body,reader=files["fetch_original255.py"].body;
  const c=constants,p=input.provider_context,manifest=JSON.parse(files["candidate-inputs.json"].body);
  const source="a5fa58692cafa02bcfcfb319c3ac948f7f37d6a4",base="56d85cbdcc0996d0f8292c7be9ee035c3b363093";
  ok("Root-supplied source/base/run/job/attempt binding",p.source_commit===source&&p.base_commit===base&&p.run_id===51960791595&&p.job_id===160653351296&&p.run_attempt===1&&p.terminal_status==="success");
  ok("Job-ID qualification",p.source.includes("job ID is not printed there"));
  ok("Exact source checkout printed",all.includes("origin +"+source+":refs/remotes/origin/research/serotine90-zero-gap-predecessor-20261224")&&rows.some(x=>x.payload===source));
  ok("Bound base observed by preflight/native/final receipt",all.includes("BASE_COMMIT: "+base)&&all.includes("ALL CHECKS PASSED (changed files only, against "+base+")")&&accept.base_commit===base);
  ok("Attempt1 guard actually printed",all.includes('assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
  ok("Held manifest is an unbound source template, not claimed as actual bound bytes",manifest.base_commit===null&&Object.keys(manifest).length===54);
  ok("Actual manifest checked against source-built expected_manifest",all.includes('assert manifest == t.expected_manifest(pins["restore_inputs.py"], manifest["base_commit"])')&&preflight.includes("assert manifest == t.expected_manifest(core_blob, base)"));
  const gate=all.match(/pins = \{([\s\S]*?)\n\}/);
  ok("Executed complete source pin gate",!!gate);
  const gatePins=Object.fromEntries([...gate[1].matchAll(/"([^"]+)": "([0-9a-f]{40})"/g)].map(m=>[m[1],m[2]]));
  ok("Seventeen pre-intake source pins",Object.keys(gatePins).length===17);
  for(const [name,pin] of Object.entries(gatePins))ok("Printed source gate pin: "+name,files[name]?.git_blob===pin);
  ok("Active workflow equality guard",preflight.includes('assert t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")'));
  ok("Exact five-path activation passed",all.includes("Exact native2 activation:5 paths;2 new roots/FIRSTs;6 full statements/51 arguments;1 preserved Foundation module7 products;final21."));
  ok("Fixed2 module order and6 endpoints",c.APPLICATION_MODULES.length===2&&c.APPLICATION_AUDITS.length===6&&new Set(c.APPLICATION_AUDITS).size===6);
  ok("All6 full argument counts",same(c.APPLICATION_AUDITS.map(x=>c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[x]),[8,8,8,8,10,9])&&Object.values(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===51);
  ok("Foundation-only accepted closure",same(c.APPLICATION_ACCEPTED_MODULES,["P196.Foundations.LychrelDigitSums"])&&same(c.APPLICATION_IMPORTED_MODULES,c.APPLICATION_ACCEPTED_MODULES)&&c.APPLICATION_SOURCE_GRAPH.length===3);
  ok("Original Foundation source/key authority",c.FOUNDATION_SOURCE.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&c.FOUNDATION_KEY==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"&&c.FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER===true);
  ok("Exact genuine original239 ledger pin and absence",equal(c.ORIGINAL239_LEDGER,{bytes:10148,computed_git_blob:"f96ff5093e88ba8a05c919b83bb1702bd4e8c43c",sha256:"58b940bcd742fb434204e7056219ccaa1d7e52578c743601087868950c8e4dd3"}));
  for(const row of c.APPLICATION_SOURCE_INPUTS) {
    const f=files["sources/"+row.module.split(".").pop()+".lean.txt"];
    ok("Current source input: "+row.module,f.git_blob===row.git_blob&&f.bytes===row.bytes&&c.APPLICATION_BLOBS[row.module]===row.git_blob);
    const graph=c.APPLICATION_SOURCE_GRAPH.find(x=>x.module===row.module);
    const imports=[...f.body.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
    ok("Exact source imports: "+row.module,equal(imports,graph.imports));
  }
  for(const endpoint of c.APPLICATION_AUDITS) {
    const mod=endpoint.slice(0,endpoint.lastIndexOf("."));
    const sourceFile=files["sources/"+mod.split(".").pop()+".lean.txt"];
    ok("Full source declaration and proof boundary: "+endpoint,count(sourceFile.body,c.APPLICATION_PUBLIC_TYPES[endpoint]+" := by")===1);
    ok("Exact source axiom print: "+endpoint,count(sourceFile.body,"#print axioms "+endpoint.split(".").pop())===1||count(sourceFile.body,"#print axioms "+endpoint)===1);
  }
  for(let i=0;i<2;i++){
    const spec=c.APPLICATION_IMPORTED_AUDIT_INPUTS[i],f=files["audits/"+spec.module.split(".").pop()+".lean.txt"],r=audits[i];
    ok("Full imported source bytes: "+i,f.git_blob===spec.git_blob&&f.bytes===spec.bytes&&equal(r.source,{bytes:f.bytes,computed_git_blob:f.git_blob,sha256:sha256Text(f.body)})&&r.source_git_blob===f.git_blob);
    for(let j=0;j<spec.full_example_headers.length;j++)ok("Complete example boundary: "+i+"/"+j,count(f.body,spec.full_example_headers[j]+" := by")===1);
    ok("Full imported endpoints/order: "+i,equal(r.endpoints,spec.endpoints)&&equal(r.explicit_arguments,spec.explicit_arguments)&&r.module===spec.module);
    ok("Read-only Lean imported command: "+i,equal(r.command,["lake","env","lean","/home/runner/work/_temp/"+c.APPLICATION_RUNTIME+"-full-imported-audits/Audit"+i+".lean"])&&!r.command.some(x=>["-o","-i","-c"].includes(x)));
    ok("Successful bounded imported result: "+i,r.returncode===0&&r.timeout===false&&r.elapsed_seconds>=0&&r.elapsed_seconds<=60&&pinRecord(r.log));
    ok("Owned imported group cleanup: "+i,r.cleanup.parent_reaped===true&&r.cleanup.group_absent===true&&r.cleanup.output_pipe_complete===true&&r.cleanup.pid===r.cleanup.pgid&&Number.isSafeInteger(r.cleanup.pid)&&r.cleanup.pid>0&&r.cleanup.term_sent===false&&r.cleanup.kill_sent===false);
  }
  ok("Full imported summary6/2/51/21",full.status==="ALL_SIX_FULL_IMPORTED_EXAMPLES_PASSED"&&full.examples===6&&full.files===2&&same(full.explicit_arguments,[8,8,8,8,10,9])&&full.protected_products===21);
  ok("Compiler pre-intake exact result",compiler.schema==="COMPACT_NATIVE2_COMPILER_OBSERVATION_V1"&&compiler.status==="EXACT_COMPILER_VERSION_PASSED"&&compiler.acceptance_claimed===false&&compiler.source_commit===source&&compiler.compiler_version===c.COMPILER_VERSION&&pinRecord(compiler.observation));
  ok("Compiler is exact Lean4.19",c.COMPILER_VERSION==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
  ok("Actual pre-intake compiler precedes sole archive request",objects[0].line<objects[1].line&&all.indexOf("restore_inputs.py check_compiler")<all.indexOf("timeout 300 python3 -B "+c.APPLICATION_PACKET+"/fetch_original255.py"));
  ok("Complete original255/retained251 selection reported",fetch.status==="COMPLETE255_RETAINED251_AND_FIFTEEN_RAW_MEMBERS_AUTHENTICATED"&&fetch.acceptance_claimed===false&&fetch.current_parent_acquisitions===1&&fetch.original251_provider_acquisitions===0);
  const carrier=JSON.parse(files["original255-carrier-spec.json"].body);
  ok("Actual consumed original255 bytes/SHA",fetch.archive.bytes===carrier.parent.artifact.bytes&&fetch.archive.sha256===carrier.parent.artifact.sha256&&fetch.archive.bytes===1844315770&&pinRecord(fetch.archive));
  ok("Exact retained original251 bytes/SHA",fetch.retained_original251.bytes===1796851896&&fetch.retained_original251.sha256==="1516763ccb6a735ec27f83df431eb05d6fa88487bc603104e80f5d07f3caf3f1"&&pinRecord(fetch.retained_original251));
  ok("Selection and download receipt identities printed",pinRecord(fetch.receipt)&&pinRecord(fetch.selection)&&fetch.selection.bytes===20010&&fetch.receipt.bytes===7422);
  ok("Seven old objects and untouched ledger ready before native",ready.status==="EXACT_ACCEPTED_FOUNDATION_SEVEN_PRODUCTS_READY"&&ready.retained_products===7&&ready.genuine_ledger_bytes===10148&&ready.foundation_ledger_key_present===false&&ready.fresh_builds_pending===2&&ready.first_replays_pending===2&&ready.full_endpoints_pending===6&&ready.explicit_arguments===51);
  const built=rows.filter(x=>/ Built P196\./.test(x.payload)).map(x=>x.payload.match(/ Built (P196\.[A-Za-z0-9_.]+)/)[1]);
  ok("Two exact Built module observations",equal(built,c.APPLICATION_MODULES));
  ok("No visible accepted Foundation Built/Building line",!rows.some(x=>/\b(?:Built|Building)\b/.test(x.payload)&&x.payload.includes(c.FOUNDATION)));
  ok("Canonical actual changed-scope line",all.includes("[changed] against "+base+": 2 new/changed Lean file(s), 0 removed module(s); building 2 module(s); auditing 1 project(s)"));
  ok("Serial build and bounded resources printed",contains(all,["[build] up to 1 Lean file(s) at a time","ulimit -v 8388608","ulimit -t 1800","timeout 1800 python3 -B tools/verify.py","LEAN_NUM_THREADS: 1","KERNEL_REPLAY_JOBS: 1","KERNEL_REPLAY_BATCH_SIZE: 1"]));
  ok("Native build completion",all.includes("Build completed successfully.")&&all.includes("[build] OK"));
  ok("Two FIRST replay request no unchanged shortcuts",all.includes("[kernel replay] 2 module(s); 0 unchanged since lean4checker last accepted them; 2 to re-check"));
  ok("Both actual replay completions",all.includes("[kernel replay] 1/2 re-checked")&&all.includes("[kernel replay] 2/2 re-checked")&&all.includes("[kernel replay] 2 module(s) re-checked by lean4checker"));
  ok("Six canonical source axiom audits complete",all.includes("[axioms] 6 endpoints checked"));
  const axioms={};
  for(const m of all.matchAll(/'([^'\n]+)' depends on axioms: \[([^\]]*)\]/g))axioms[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean);
  for(const ep of c.APPLICATION_AUDITS) {
    ok("Observed allowed source axioms: "+ep,equal(axioms[ep],["propext","Classical.choice","Quot.sound"])&&equal(accept.observed_axioms[ep],axioms[ep]));
  }
  ok("No execution error marker in complete saved log",!rows.some(x=>/^##\[error\]|^Traceback \(most recent call last\):|^Error: Process completed with exit code /.test(x.payload)));
  ok("Final acceptance exact schema/status/source",accept.schema==="COMPACT_NATIVE2_ACCEPTANCE_V1"&&accept.status==="TWO_FIRST_AND_SIX_FULL_STATEMENTS_ACCEPTED"&&accept.source_commit===source);
  ok("Final target order and endpoints",equal(accept.target_modules,c.APPLICATION_MODULES)&&equal(accept.endpoints,c.APPLICATION_AUDITS));
  ok("Final full argument map",equal(accept.full_arguments,c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS));
  const expectedKeys={
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion":"6093f09e423266fa9554a0d4d842fcc11b4388113771de01ea8a7a761eebd2f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion":"1c3d2832908a43e51fe1a51b82d16af97ed29dba6f8d07bb10faf69bad2e61bf"
  };
  ok("Printed SAME-object key identities",equal(accept.accepted_module_keys,expectedKeys));
  ok("No old compilation/replay/synthetic key acceptance",accept.old_compilations===0&&accept.old_replays===0&&accept.synthetic_keys===0&&accept.foundation_key_present===false);
  ok("Runtime old7 and imported21 preservation reported",accept.retained7_unchanged===true&&accept.final21_unchanged===true);
  ok("Runtime exact genuine ledger plus two keys reported",accept.genuine_original239_ledger_plus_two_actual_first_keys===true&&accept.current_ledger.bytes===10474&&pinRecord(accept.current_ledger));
  ok("Final carrier identity same as acquisition",equal(accept.archive,fetch.archive)&&accept.current_parent_acquisitions===1&&accept.old_original_provider_acquisitions===0);
  for(const field of ["acceptance","intake","after","canonical_report","full_imported_audits","current_ledger"])ok("Artifact-only complete receipt identity: "+field,pinRecord(accept[field]));
  const expectedReceiptBytes={acceptance:96665,intake:100330,after:99798,canonical_report:827635,full_imported_audits:23151,current_ledger:10474};
  ok("Exact reported raw receipt sizes",Object.entries(expectedReceiptBytes).every(([k,v])=>accept[k].bytes===v));
  const observed=pyfn(core,"compiler_observation_record"),measure=pyfn(core,"measured_compiler"),prepare=pyfn(core,"prepare_restore_admit"),intake=pyfn(core,"validate_intake"),native=pyfn(core,"validate_current_canonical"),imported=pyfn(core,"validate_full_imported"),finish=pyfn(core,"finish_after_and_check");
  const obligations=[
    ["Separate binary compiler streams",measure,['stdout=subprocess.PIPE, stderr=subprocess.PIPE','timeout=30, check=False','f._owned_file_write(tmp, stdout_name, stdout_raw)','f._owned_file_write(tmp, stderr_name, stderr_raw)']],
    ["Raw compiler streams durable before strict result",measure,['"RAW_STREAMS_RETAINED"','require(observation["returncode"] == 0','stdout_raw.decode("utf-8", errors="strict").strip()','require(text == COMPILER_VERSION']],
    ["Compiler record exact raw/status/phase checks",observed,['observation["status"] == "EXACT_COMPILER_VERSION_PASSED"','observation["source_commit"] == os.environ["GITHUB_SHA"]','observation["timeout_seconds"] == 30 and observation["returncode"] == 0','observation["timed_out"] is False','observation["stderr_used_for_version"] is False','"record": record(stdout_raw)','"record": record(stderr_raw)']],
    ["Actual pre-install compiler call",prepare,['compiler = measured_compiler(root, "before-installation")','compiler_capture = compiler_observation_record(root, tmp, "before-installation")']],
    ["Fresh admission only original7 plus raw ledger",prepare,['authority = a.authenticate_foundation(root, view)','acquisition = validate_acquisition(tmp, archive, authority)','install = {**authority["products"], LEDGER: authority["ledger_raw"]}','len(install) == 8 and len(authority["products"]) == 7','module_key(root, FOUNDATION) == FOUNDATION_KEY','regular_bytes(root, LEDGER) == authority["ledger_raw"]','c.require_fresh_products_absent(root)']],
    ["Live seven-object byte/stat before epoch",prepare,['before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)','require(len(before) == 7','"installed_dependency_fingerprints": before']],
    ["Fresh final original reauthentication",finish,['authority = a.authenticate_foundation(root, view)','measured_compiler(root, "after-native")','validate_intake(root, tmp, manifest_raw, manifest, authority)','canonical = validate_current_canonical(root, tmp, manifest, authority)','full_raw, full = validate_full_imported(root, tmp, canonical)']],
    ["All three strict compiler phases mandatory",finish,['compiler_captures = {phase: compiler_observation_record(root, tmp, phase)','for phase in ("before-acquisition", "before-installation", "after-native")','"compiler_observations": compiler_captures']],
    ["Final current old7 stats and key",intake,['fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)','module_key(root, FOUNDATION) == FOUNDATION_KEY','regular_bytes(root, name) == data','compiler_observation_record(root, tmp, "before-installation")']],
    ["Canonical report source/base/compiler exact",native,['report["status"] == "passed" and report["errors"] == []','report["source_commit"] == os.environ["GITHUB_SHA"]','report["base"] == manifest["base_commit"]','report["compiler_version"] == COMPILER_VERSION']],
    ["Canonical build and complete phase scope",native,['report["requested_build_modules"] == sorted(APPLICATION_MODULES)','report["phases"]["build"]["selected_module_count"] == 2','report["phases"]["build"]["returncode"] == 0','report["phases"]["axioms"]["endpoint_entries_checked"] == 6','for phase in ("rules", "build", "kernel_replay", "axioms")']],
    ["Actual current same-object replay keys",native,['keys = {m: module_key(root, m) for m in APPLICATION_MODULES}','replay["module_count"] == replay["requested_replay_count"] == 2','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','replay["accepted_module_keys"] == keys']],
    ["Source and registry reports tied to current files",native,['source_hashes[module] == hashlib.sha256(source).hexdigest()','report["source_tree_sha256"] == expected_tree','report["verification_script_sha256"]','report["verification_support_sha256"]']],
    ["Exactly genuine ledger plus actual two keys",native,['ledger == {**parent["ledger"], **keys}','not set(parent["ledger"]) & set(APPLICATION_MODULES)','FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger']],
    ["Complete six endpoint audit fields",native,['audit["requested"] == APPLICATION_AUDITS','set(audit["observed_axioms"]) == set(APPLICATION_AUDITS)','set(value) <= AXIOMS']],
    ["Final21 computed from actual current products",native,['fingerprint_modules(root, [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES])','require(len(final) == 21']],
    ["Complete imported input and count equality",imported,['receipt["inputs"] == APPLICATION_IMPORTED_AUDIT_INPUTS','receipt["full_example_count"] == 6','receipt["accepted_input_compilations"] == receipt["kernel_replay_invocations"] == 0']],
    ["All21 before/after and ledger equality",imported,['before == after == canonical["final_fingerprints"] and len(after) == 21','receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])']],
    ["No imported output objects",imported,['("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")','{path.name for path in work.iterdir()} == wanted','row["command"] == ["lake", "env", "lean", str(work / ("Audit" + str(ordinal) + ".lean"))]']],
    ["Imported actual result and cleanup",imported,['row["returncode"] == 0 and row["timeout"] is False','cleanup["parent_reaped"] is True and cleanup["group_absent"] is True','cleanup["output_pipe_complete"] is True']],
    ["Final old7 fingerprint comparison",finish,['old_after == intake["installed_dependency_fingerprints"]','"all7_product_fingerprints_before"','"all7_product_fingerprints_after"']],
    ["Full typed receipt preserves all statements",finish,['"complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES)','"public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES)','"explicit_endpoint_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS)']],
    ["Compact acceptance only after raw receipts written",finish,['after_pin = write_receipt(after_path, after)','acceptance_pin = write_receipt(acceptance_path, result)','print(text)']],
    ["Collector preserves nine compiler raw files before archive",collector,['("raw_compiler_observations", preserve_compiler_observations)','("whole_original_archive", preserve_archive)','"original/original255.zip"','"raw_json_reserialized": False']],
    ["Collector preserves current full receipts",collector,['"-verification.json"','"-full-imported-audits.json"','"-after.json"','"-acceptance.json"','"binding": c.record(raw)']]
  ];
  for(const [name,body,needles] of obligations)ok("Reviewed successful-runtime predicate: "+name,contains(body,needles));
  ok("SAME-object key algorithm includes exact toolchain plus olean plus trace",contains(pyfn(core,"module_key"),['hashlib.sha256(TOOLCHAIN.encode("utf-8"))','regular_bytes(root, stem + ".olean")','regular_bytes(root, stem + ".trace")']));
  ok("All strict phases precede acceptance output",finish.indexOf('measured_compiler(root, "after-native")')<finish.indexOf('acceptance_pin =')&&finish.indexOf("validate_current_canonical")<finish.indexOf("acceptance_pin =")&&finish.indexOf("validate_full_imported")<finish.indexOf("acceptance_pin ="));
  ok("Raw compiler stream retention precedes version assertion",measure.indexOf("f._owned_file_write(tmp, stderr_name")<measure.indexOf('require(observation["returncode"] == 0')&&measure.indexOf("RAW_STREAMS_RETAINED")<measure.indexOf('require(text == COMPILER_VERSION'));
  ok("Exactly one current parent intake and zero251 network receipt",accept.current_parent_acquisitions===fetch.current_parent_acquisitions&&fetch.original251_provider_acquisitions===0&&collect.current_parent_acquisitions===1);
  ok("Complete current custody summary",collect.copied_files===97&&same(collect.missing,[])&&same(collect.custody_errors,[])&&equal(collect.unverified_diagnostic_files,{})&&collect.original255_complete_zip_retained===true&&collect.current_parent_acquisition_count_known===true&&collect.acceptance_claimed===false&&pinRecord(collect.binding));
  ok("Original255 retained complete, separate from mathematical acceptance",collect.acceptance_claimed===false&&accept.status==="TWO_FIRST_AND_SIX_FULL_STATEMENTS_ACCEPTED");
  ok("Source collector has no raw base64 exporter",!/\bb64encode\b|\bbase64\b|BEGIN_DATA|P196_DATA/.test(collector));
  const artifact=p.artifact;
  ok("Actual current output artifact ID and full size printed",artifact.id===17917555409&&artifact.bytes===1910172905&&all.includes("Final size is 1910172905 bytes. Artifact ID is 17917555409"));
  ok("Actual current output artifact SHA printed",artifact.sha256==="380dc451901e27ad1f1e08780624bf78a848c10734a3913d97a658467fe32f21"&&all.includes("SHA256 digest of uploaded artifact zip is "+artifact.sha256));
  ok("Run/attempt bound by artifact name and URL",all.includes("serotine90-ten-thirteen-fourteen-eighteen-native2-evidence-51960791595-1")&&all.includes("/actions/runs/51960791595/artifacts/17917555409"));
  ok("Output artifact remains unacquired by reviewer",artifact.acquired_by_reviewer===false);
  ok("Collector precedes actual upload completion",objects[7].line<rows.find(x=>x.payload.includes("successfully finalized. Artifact ID 17917555409")).line);
  ok("Post-job cleanup present",all.includes("Post job cleanup.")&&all.includes("Cleaning up orphan processes"));
  ok("No raw compiler stream claims in compact acceptance",!("compiler_observations" in accept)&&!("stdout" in compiler)&&!("stderr" in compiler));
  const receipts={compiler_before_acquisition:compiler.observation,download:fetch.receipt,selection:fetch.selection,intake:accept.intake,canonical_report:accept.canonical_report,full_imported_audits:accept.full_imported_audits,after:accept.after,acceptance:accept.acceptance,current_ledger:accept.current_ledger,artifact_bindings:collect.binding};
  return {
    schema:"p196-original257-independent-log-and-source-result-v1",status:"PASS_SCOPED_ORIGINAL257_NATIVE2",checks_passed:checks.length,checks,
    source_commit:source,base_commit:base,run_id:p.run_id,job_id:p.job_id,run_attempt:1,
    whole_log:{git_blob:input.log.git_blob,bytes:65223,characters:65217,sha256:input.log.sha256},
    directly_observed:{built_modules:built,first_replays:2,source_axiom_endpoints:6,full_imported_files:2,full_imported_examples:6,explicit_arguments:[8,8,8,8,10,9],accepted_module_keys:accept.accepted_module_keys,observed_axioms:accept.observed_axioms,stdout_json_records:objects.map(x=>({line:x.line,timestamp:x.timestamp,raw_payload:x.payload,value:x.value})),collector:collect,output_artifact:artifact},
    successful_reviewed_checker_contract:{same_object_replay_keys:true,retained_foundation_products:7,final_products:21,original239_ledger_bytes:10148,current_ledger_bytes:10474,exact_new_keys:2,foundation_key_stays_absent:true,old_compilations:0,old_replays:0,synthetic_keys:0,all_three_strict_compiler_phases:true,full_source_and_imported_types_preserved:true},
    artifact_only_raw_identities:receipts,
    evidence_limitations:[
      "Only the immutable whole original257 log and previously reviewed source bytes were read. No provider, original artifact, product object, or current raw receipt was acquired.",
      "The log prints eight exact JSON observations, not the complete receipt bodies. Raw receipts, compiler streams, product bytes and nanosecond fingerprints remain artifact-only.",
      "SAME-object, ledger-plus-two, old7/final21 preservation and all strict compiler phases are established as predicates enforced by the exact successful reviewed checker; they were not independently recomputed from unavailable artifact bytes.",
      "Run, attempt, source, base and artifact agree with the log. The exact job ID and terminal provider status are root-supplied metadata, not a new provider query.",
      "This accepts only the six exact conditional/supplied-row and actual-orbit incoming exclusion endpoints. It makes no global63-module or general P196 conclusion."
    ],
    reviewer_actions:{provider_acquisitions:0,artifact_acquisitions:0,native_or_python_execution:0,new_census:0,ref_mutations:0}
  };
}
