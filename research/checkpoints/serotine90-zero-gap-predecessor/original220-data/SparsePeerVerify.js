"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function verifyOriginal220SparseSupplement(I) {
  const checks=[];
  function check(name,ok,evidence){if(!ok)throw new Error(name);checks.push({name,status:"PASS",evidence});}
  const pins={
    baseline:"91a7fcc4dc0299e1e720beddfd890649eac5185b",
    selected:"c568f6883ea33a21f61542305ca705a742a3dd15",
    inverse:"70ffc2246e1029c8aaccf34b831445a7104ad935",
    official:"62ff189231984d6f4fcb7a816956d2b659e21c78",
    downloader:"6cdb8d713546082b73de58e064d52c909d58ef3a",
    collector:"254039f596f46629fec866cd5380cebd32989614",
    spec:"58bed8453c2a2a77ad81516e223363d2f5e52034",
    manifest:"4cf6aa5de6eb8286cda297f8b5047c89442f77d2"
  };
  for(const [key,pin]of Object.entries(pins))
    check("immutable_"+key,git(I[key])===pin,{git_blob:pin,utf8_bytes:utf8(I[key]).length});
  const d=JSON.parse(I.inverse),w=I.selected,old=I.baseline;
  const paths=["/AGENTS.md","/.github/workflows/research-serotine90-original220-data.yml",
    "/research/checkpoints/serotine90-zero-gap-predecessor/original220-data/"];
  check("full_journal_endpoints",d.before===old&&d.after===w&&d.before_git_blob===pins.baseline&&d.after_git_blob===pins.selected,"Complete source bodies match both immutable endpoints.");
  check("single_checkout_stage",d.stages.length===1&&d.stages[0].offset===377&&
    d.stages[0].before==="        with:\n          fetch-depth: 2\n",
    {stages:d.stages.length,offset:377});
  const s=d.stages[0];
  const added="          sparse-checkout: |\n"+paths.map(p=>"            "+p+"\n").join("")+
    "          sparse-checkout-cone-mode: false\n";
  check("exact_added_sparse_block",s.after===s.before+added&&utf8(added).length===251,{added_utf8_bytes:251,patterns:paths});
  check("whole_forward",old.slice(s.offset,s.offset+s.before.length)===s.before&&
    old.slice(0,s.offset)+s.after+old.slice(s.offset+s.before.length)===w,"Exact positioned forward replacement.");
  check("whole_inverse",w.slice(s.offset,s.offset+s.after.length)===s.after&&
    w.slice(0,s.offset)+s.before+w.slice(s.offset+s.after.length)===old,"Exact positioned reverse replacement.");
  check("all_other_workflow_bytes_exact",old.slice(0,s.offset)===w.slice(0,s.offset)&&
    old.slice(s.offset+s.before.length)===w.slice(s.offset+s.after.length)&&
    utf8(w).length-utf8(old).length===251,
    "Everything before and after the checkout input block is byte-exact.");
  const section=w.slice(w.indexOf("      - uses: actions/checkout@v4"),w.indexOf("      - name: Verify the exact DATA-only"));
  check("checkout_version_depth_noncone",section.includes("actions/checkout@v4\n")&&
    (section.match(/fetch-depth: 2/g)||[]).length===1&&
    (section.match(/sparse-checkout-cone-mode: false/g)||[]).length===1&&!section.includes("filter:"),
    "Existing checkout@v4 and depth2 retained; sparse non-cone explicitly selected; no filter override.");
  check("exact_sparse_patterns",JSON.stringify(d.materialized_paths)===JSON.stringify(paths)&&
    section.split("\n").filter(l=>l.startsWith("            /")).map(l=>l.trim()).join("\n")===paths.join("\n"),
    "Only the three specified positive anchored patterns.");
  const packet="research/checkpoints/serotine90-zero-gap-predecessor/original220-data";
  const files=["AGENTS.md",".github/workflows/research-serotine90-original220-data.yml",
    ...["fetch_original220.py","collect_original220.py","original220-data-spec.json",
      "candidate-inputs.json","workflow.yml"].map(f=>packet+"/"+f)];
  function included(file){return paths.some(p=>p.endsWith("/")?("/"+file).startsWith(p):"/"+file===p);}
  check("seven_worktree_paths_covered",files.length===7&&files.every(included),files);
  check("all_preflight_parent_file_paths_covered",w.includes("fixed=['fetch_original220.py','collect_original220.py','original220-data-spec.json','workflow.yml']")&&
    w.includes("manifest=json.loads((packet/'candidate-inputs.json').read_bytes())")&&
    w.includes("assert (root/workflow).read_bytes()==(packet/'workflow.yml').read_bytes()"),
    "Current packet files and both active/template workflow copies are included.");
  check("helper_import_and_spec_paths_covered",I.collector.includes('packet = root / PACKET')&&
    I.collector.includes('fetch_path = packet / "fetch_original220.py"')&&
    I.collector.includes('importlib.util.spec_from_file_location("original220_read_only_data_authority", fetch_path)')&&
    I.downloader.includes('Path(__file__).resolve(strict=True).with_name("original220-data-spec.json").read_bytes()'),
    "Only local runtime import is the pinned downloader; its spec is a covered sibling.");
  const tempSnippets=[
    'directory = tmp / (RUNTIME + "-original220-donor")',
    'download_receipt = tmp / (RUNTIME + "-original220-download.json")',
    'metadata_path = tmp / (RUNTIME + "-original220-artifact-metadata.json")',
    'zip_path = tmp / (RUNTIME + "-original220.zip")',
    'out = tmp / (RUNTIME + "-evidence")'
  ];
  check("carrier_and_outputs_are_temp_paths",tempSnippets.every(x=>I.collector.includes(x))&&
    I.collector.includes('tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)')&&
    w.includes('path: ${{ runner.temp }}/serotine90-original220-data-evidence'),
    "Acquired carrier, receipts, ZIP and outputs are generated under RUNNER_TEMP.");
  const m=JSON.parse(I.manifest),sp=JSON.parse(I.spec);
  const literal=/expected=json\.loads\(r'''([\s\S]*?)'''\)/.exec(w);
  check("complete_manifest_literal_exact",!!literal&&JSON.stringify(JSON.parse(literal[1]))===JSON.stringify(m)&&
    Object.keys(m).length===20&&m.base_commit===null,
    "The complete existing twenty-field NULL manifest remains identical to the embedded expected object.");
  check("source_pins_exact",m.helper_blobs["fetch_original220.py"]===pins.downloader&&
    m.helper_blobs["collect_original220.py"]===pins.collector&&m.specification_blob===pins.spec&&
    I.collector.includes(pins.downloader),
    "No helper or specification pin change.");
  const expectedResources={download_wall_seconds:300,download_internal_seconds:290,
    collection_wall_seconds:300,memory_kib:8388608,job_minutes:20,max_expanded_bytes:17179869184,
    pre_download_free_bytes:8589934592};
  check("all_resource_limits_exact",JSON.stringify(m.resources)===JSON.stringify(expectedResources)&&
    JSON.stringify(sp.resources)===JSON.stringify(expectedResources)&&
    w.includes("timeout-minutes: 20")&&(w.match(/timeout 300 python3/g)||[]).length===2&&
    (w.match(/ulimit -v 8388608/g)||[]).length===2,
    expectedResources);
  check("one_archive_zero_proof_scope_exact",m.original220.artifact.id===17898324247&&
    m.original220.artifact.bytes===1593955067&&m.original220.artifact.sha256===
    "8e64fa387d765da0d901e6e8daf843b9daf57f67431522d4c788bfbb90784e25"&&
    m.expected_bound_payloads===19494&&m.expected_product_files===35&&
    m.expected_export_chunks===18&&m.expected_export_bytes===826199&&
    m.native_compilations===0&&m.official_replays===0&&m.source_audits===0&&m.mathematical_acceptance_claim===false,
    "Exact original220 identity, DATA quantities and zero-proof status unchanged.");
  const commitChecks=[
    "assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']",
    "assert git('rev-parse','HEAD^')==base",
    "git('diff','--name-only',base,'HEAD')",
    "['git','cat-file','-e',base+':'+workflow]",
    "['git','show',base+':'+current_input]",
    "['git','show',base+':'+relative]",
    "['git','diff','--exit-code',base,'HEAD','--',",
    "'lean','tools','AGENTS.md','.github/workflows/verify.yml'"
  ];
  check("commit_object_checks_retained",commitChecks.every(x=>w.includes(x)),
    "Both diff calls specify base and HEAD; protected paths are commit comparisons, not worktree reads.");
  check("permissions_and_failure_collection_unchanged",
    w.includes("permissions:\n  contents: read\n  actions: read\n")&&
    (w.match(/if: always\(\)/g)||[]).length===2&&
    w.includes("include-hidden-files: true")&&w.includes("if-no-files-found: error"),
    "Read-only token and always-run collection/upload retained.");
  const o=JSON.parse(I.official);
  const expectedOfficial={
    "git-source-provider.ts":"2d3513897655e0ea2eb4efc2b2c9d6132a69549f",
    "git-command-manager.ts":"9c789ac803e4d3b99463037d0ada654b79d8b863",
    "action.yml":"24e73e5a12126edc2adb9e5cd1bf245ce85bde56"
  };
  check("official_sources_exact",o.files.length===3&&o.files.every(f=>
    expectedOfficial[f.path]===f.git_blob&&git(f.content)===f.git_blob&&f.repository==="actions/checkout"&&f.ref==="v4"),
    expectedOfficial);
  const provider=o.files.find(f=>f.path==="git-source-provider.ts").content;
  const manager=o.files.find(f=>f.path==="git-command-manager.ts").content;
  const action=o.files.find(f=>f.path==="action.yml").content.replace(/\r\n/g,"\n");
  check("official_sparse_filter_selection",provider.includes("} else if (settings.sparseCheckout) {\n      fetchOptions.filter = 'blob:none'")&&
    provider.includes("fetchOptions.fetchDepth = settings.fetchDepth"),
    "The recorded provider chooses blob:none for sparse checkout and retains the requested depth.");
  check("official_noncone_before_checkout",provider.includes("await git.sparseCheckoutNonConeMode(settings.sparseCheckout)")&&
    provider.indexOf("await git.sparseCheckoutNonConeMode(settings.sparseCheckout)")<
    provider.indexOf("await git.checkout(checkoutInfo.ref, checkoutInfo.startPoint)"),
    "Non-cone pattern installation precedes checkout.");
  check("official_noncone_exact_pattern_write",manager.includes("async sparseCheckoutNonConeMode(sparseCheckout: string[])")&&
    manager.includes("await this.execGit(['config', 'core.sparseCheckout', 'true'])")&&
    manager.includes("sparseCheckoutPath,")&&manager.includes("sparseCheckout.join('\\n')"),
    "The non-cone helper writes the supplied paths to .git/info/sparse-checkout.");
  check("official_fetch_filter_and_depth",manager.includes("args.push(`--filter=${options.filter}`)")&&
    manager.includes("args.push(`--depth=${options.fetchDepth}`)")&&
    action.includes("sparse-checkout-cone-mode:")&&action.includes("filter:"),
    "The command implementation passes filter/depth and exposes sparse input options.");
  check("baseline_review_preserved",I.baseline_reviewed_index==="99eb91bd20e4a1d833cd84cc8e63916188c7738c"&&
    I.boundary.native_execution===false&&I.boundary.original_archive_acquisition===false&&
    I.boundary.ref_mutation===false,
    "This is a source-only supplement to the completed DATA53 review.");
  return {schema:"p196-original220-data-sparse-supplement-independent-checks-v1",
    verdict:"PASS",checks:checks.length,selected_workflow:pins.selected,
    baseline_workflow:pins.baseline,full_forward_inverse:true,findings:checks,
    runtime_worktree_files:files,qualification:[
      "No runtime checkout benchmark or archive acquisition was performed.",
      "The recorded actions/checkout v4 source is immutable evidence; the retained workflow reference remains the existing v4 tag.",
      "Git show may lazily fetch a missing blob in a partial clone; commit checks are not skipped.",
      "The clean parent must carry the same selected workflow template; the unchanged preflight enforces active/template equality."
    ]};
}
