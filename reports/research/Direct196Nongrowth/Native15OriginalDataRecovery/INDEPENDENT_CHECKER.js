function utf8(s){let n=0;for(let i=0;i<s.length;i++){const p=s.charCodeAt(i);if(p<128)n++;else if(p<2048)n+=2;else if(p>=0xD800&&p<=0xDBFF&&s.charCodeAt(i+1)>=0xDC00&&s.charCodeAt(i+1)<=0xDFFF){n+=4;i++;}else n+=3;}const a=new Uint8Array(n);let j=0;for(let i=0;i<s.length;i++){let p=s.charCodeAt(i);if(p>=0xD800&&p<=0xDBFF){const q=s.charCodeAt(i+1);if(q>=0xDC00&&q<=0xDFFF){p=0x10000+((p-0xD800)<<10)+q-0xDC00;i++;}else p=0xFFFD;}else if(p>=0xDC00&&p<=0xDFFF)p=0xFFFD;if(p<128)a[j++]=p;else if(p<2048){a[j++]=0xC0|(p>>6);a[j++]=0x80|(p&63);}else if(p<65536){a[j++]=0xE0|(p>>12);a[j++]=0x80|((p>>6)&63);a[j++]=0x80|(p&63);}else{a[j++]=0xF0|(p>>18);a[j++]=0x80|((p>>12)&63);a[j++]=0x80|((p>>6)&63);a[j++]=0x80|(p&63);}}return a;}
function padded(bytes){const n=Math.ceil((bytes.length+9)/64)*64,a=new Uint8Array(n);a.set(bytes);a[bytes.length]=128;const v=new DataView(a.buffer),bits=bytes.length*8;v.setUint32(n-8,Math.floor(bits/4294967296),false);v.setUint32(n-4,bits>>>0,false);return a;}
function hx(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(bytes){const b=padded(bytes),v=new DataView(b.buffer),w=new Uint32Array(80),H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=v.getUint32(p+j*4,false);for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=H;for(let j=0;j<80;j++){const z=j<20?(c&d)|(~c&e):j<40?c^d^e:j<60?(c&d)|(c&e)|(d&e):c^d^e,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+z+f+k+w[j])>>>0;f=e;e=d;d=rol(c,30);c=a;a=t;}[a,c,d,e,f].forEach((x,i)=>H[i]=(H[i]+x)>>>0);}return hx(H);}
function sha256(bytes){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n)),b=padded(bytes),v=new DataView(b.buffer),w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=v.getUint32(p+4*j,false);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2],a=r(x,7)^r(x,18)^(x>>>3),c=r(y,17)^r(y,19)^(y>>>10);w[j]=(w[j-16]+a+w[j-7]+c)>>>0;}let[a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const s1=r(f,6)^r(f,11)^r(f,25),ch=(f&g)^(~f&h),t1=(i+s1+ch+K[j]+w[j])>>>0,s0=r(a,2)^r(a,13)^r(a,22),maj=(a&c)^(a&d)^(c&d),t2=(s0+maj)>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((x,j)=>H[j]=(H[j]+x)>>>0);}return hx(H);}
function pin(s){const b=utf8(s),hd=utf8("blob "+b.length+"\0"),all=new Uint8Array(hd.length+b.length);all.set(hd);all.set(b,hd.length);return{bytes:b.length,sha256:sha256(b),git_blob:sha1(all)};}


function reviewNative15Collector(packetRaw,evidenceRaw) {
  const checks=[], records={};
  const canonical=x=>Array.isArray(x)?"["+x.map(canonical).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}":JSON.stringify(x);
  const equal=(a,b)=>canonical(a)===canonical(b);
  const ck=(name,passed,detail)=>{const r={check:name,passed:!!passed};if(detail!==undefined)r.detail=detail;checks.push(r);if(!passed)throw Error(name);};
  const pk=s=>pin(s);
  const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(!b.git_blob&&!b.git_blob_sha1||(a.git_blob===(b.git_blob||b.git_blob_sha1)));
  const concat=(a,b)=>{const c=new Uint8Array(a.length+b.length);c.set(a);c.set(b,a.length);return c;};
  const gitBlob=b=>sha1(concat(utf8("blob "+b.length+"\0"),b));
  const safe=n=>typeof n==="string"&&!n.startsWith("/")&&!/[\\:\u0000-\u001f\u007f]/.test(n)&&n.split("/").every(x=>x&&x!=="."&&x!==".."&&x.toUpperCase()!=="TRANSFER_PRIVATE.JSON");
  function gitTree(entries) {
    const order=entries.slice().sort((a,b)=>{const x=utf8(a.path+(a.type==="tree"?"/":"")),y=utf8(b.path+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;});
    let body=[];for(const r of order){body.push(...utf8((r.type==="tree"?"40000":r.mode)+" "+r.path+"\0"));for(let i=0;i<40;i+=2)body.push(parseInt(r.sha.slice(i,i+2),16));}
    return sha1(concat(utf8("tree "+body.length+"\0"),new Uint8Array(body)));
  }
  const norm=r=>({path:r.path,mode:r.mode,type:r.type,sha:r.sha});
  const sorted=x=>x.slice().sort((a,b)=>a.path.localeCompare(b.path));
  ck("established SHA256 known input",sha256(utf8("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  ck("exact frozen full packet",pinEq(pk(packetRaw),{bytes:1740242,sha256:"e3b7f89a83f874247c25b8a36ca411d8206b9d04b2826e986a32bfffc4b25d9c",git_blob:"5d3695cc4db7a475dbf5877c217101e0b727502b"}));
  ck("exact independent readback evidence",pinEq(pk(evidenceRaw),{bytes:1096671,sha256:"c982d5644468525b66ed88a245a801cbfc1340244c30b8b06a6f29c71c1778b2",git_blob:"3e710659ed4b53a9f2bf028a9a98264aac0d3c27"}));
  const p=JSON.parse(packetRaw), ev=JSON.parse(evidenceRaw),f=p.files,j=n=>JSON.parse(f[n]),cfg=j("INPUTS.json"),src=f["collect_original.py"],wf=f["WORKFLOW.yml"],base=f["baseline/r64/collect_original.py"];
  const files=Object.keys(f),pins=Object.fromEntries(files.map(n=>[n,pk(f[n])]));
  ck("exact 35 payload files",files.length===35&&p.payload_file_count===35);
  const snapshots=Object.fromEntries(Object.entries(ev.snapshots).map(([k,v])=>[k,JSON.parse(v.raw)]));
  const commit=snapshots.candidateCommit, parent=snapshots.parentCommit;
  ck("actual inactive candidate identity",commit.sha==="37aa404dbd1bb41cb438c59b955d61b9e1b5c5a6"&&commit.tree.sha==="bb6d084f6b65b31d529bb3d2b7ff5071ac24a3e8");
  ck("actual sole canonical parent",equal(commit.parents.map(x=>x.sha),["d17e79ee063d70362950243ca5c388cd78863834"])&&parent.sha===commit.parents[0].sha);
  const remote=snapshots.candidateSubtree,leafMap=Object.fromEntries(remote.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  ck("complete actual inactive subtree",remote.sha==="fef405079316b68ec0e0caadf092b218ba185612"&&remote.truncated===false&&Object.keys(leafMap).length===35);
  ck("subtree contains only ordinary directories or blobs",remote.tree.every(r=>r.type==="blob"?r.mode==="100644":r.type==="tree"&&r.mode==="040000"));
  for(const name of files) {
    ck("safe exact payload path "+name,safe(name));
    const r=leafMap[name],h=pins[name];
    ck("actual candidate leaf "+name,!!r&&r.sha===h.git_blob&&r.size===h.bytes&&r.mode==="100644",h);
  }
  ck("actual leaf membership equals frozen membership",equal(Object.keys(leafMap).sort(),files.slice().sort()));
  const builtTrees={},nodes={};
  for(const name of files){let n=nodes;const a=name.split("/");for(const d of a.slice(0,-1))n=n[d]||(n[d]={});n[a.at(-1)]={file:pins[name]};}
  function build(n,path){const entries=Object.entries(n).map(([name,v])=>v.file?{path:name,mode:"100644",type:"blob",sha:v.file.git_blob}:{path:name,mode:"040000",type:"tree",sha:build(v,path==="."?name:path+"/"+name)});const sha=gitTree(entries);builtTrees[path]={sha,entries};return sha;}
  ck("independent payload tree reconstruction",build(nodes,".")===remote.sha&&p.computed_payload_tree===remote.sha);
  ck("all five frozen subtree identities",Object.keys(builtTrees).length===5&&equal(Object.keys(builtTrees).sort(),Object.keys(p.computed_trees).sort()));
  for(const [path,t]of Object.entries(builtTrees)){
    ck("frozen nested tree "+path,t.sha===p.computed_trees[path].sha&&equal(sorted(t.entries),sorted(p.computed_trees[path].entries)));
    if(path!==".")ck("actual nested tree "+path,remote.tree.find(r=>r.path===path)?.sha===t.sha);
  }
  for(const k of ["candidateRootTree","candidateResearchTree","candidateCheckpointsTree","parentRootTree","parentResearchTree","parentCheckpointsTree"]) {
    const t=snapshots[k];ck("complete independent tree read "+k,t.truncated===false&&gitTree(t.tree)===t.sha);
  }
  ck("actual roots bind both commits",snapshots.candidateRootTree.sha===commit.tree.sha&&snapshots.parentRootTree.sha===parent.tree.sha);
  function onlyTreeChange(oldRows,newRows,path,newSha,add) {
    const oldRest=sorted(oldRows.filter(r=>r.path!==path).map(norm)),newRest=sorted(newRows.filter(r=>r.path!==path).map(norm));
    return equal(oldRest,newRest)&&newRows.find(r=>r.path===path)?.sha===newSha&&(!add||!oldRows.some(r=>r.path===path));
  }
  ck("whole root changes only research",onlyTreeChange(snapshots.parentRootTree.tree,snapshots.candidateRootTree.tree,"research",snapshots.candidateResearchTree.sha,false));
  ck("research changes only checkpoints",onlyTreeChange(snapshots.parentResearchTree.tree,snapshots.candidateResearchTree.tree,"checkpoints",snapshots.candidateCheckpointsTree.sha,false));
  ck("exact one new checkpoint directory",onlyTreeChange(snapshots.parentCheckpointsTree.tree,snapshots.candidateCheckpointsTree.tree,p.directory.split("/").at(-1),remote.sha,true));
  ck("exact parent root hierarchy",snapshots.parentRootTree.tree.find(r=>r.path==="research").sha===snapshots.parentResearchTree.sha&&snapshots.parentResearchTree.tree.find(r=>r.path==="checkpoints").sha===snapshots.parentCheckpointsTree.sha);
  ck("exact new root hierarchy",snapshots.candidateRootTree.tree.find(r=>r.path==="research").sha===snapshots.candidateResearchTree.sha&&snapshots.candidateResearchTree.tree.find(r=>r.path==="checkpoints").sha===snapshots.candidateCheckpointsTree.sha);
  for(const r of snapshots.parentCheckpointsTree.tree)ck("retained canonical checkpoint "+r.path,equal(norm(r),norm(snapshots.candidateCheckpointsTree.tree.find(z=>z.path===r.path))));
  const gh=snapshots.candidateGithubTree;
  ck("actual github tree unchanged",snapshots.parentRootTree.tree.find(r=>r.path===".github").sha===gh.sha&&snapshots.candidateRootTree.tree.find(r=>r.path===".github").sha===gh.sha&&gh.truncated===false);
  ck("active collector workflow absent",!gh.tree.some(r=>".github/"+r.path===p.workflow_path));
  ck("normalized changed filenames agree with exact tree delta",equal(ev.normalized_commit_changed_filenames.slice().sort(),files.map(n=>p.directory+"/"+n).sort()));
  for(const [key,v]of Object.entries(ev.readbacks)){
    ck("full independent body readback "+key,v.complete_body_observed===true&&v.raw===f[v.packet_path]&&(!v.remote_sha||v.remote_sha===pins[v.packet_path].git_blob),{path:v.packet_path,...pk(v.raw)});
  }
  ck("independent original/network authority unchanged",ev.provider_original_acquisitions===0&&ev.provider_logs_acquired===0&&ev.native_executions===0&&ev.ref_mutations===0);

  ck("inactive config and pending review",cfg.enabled===false&&j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_CURRENT_INDEPENDENT_COLLECTOR_REVIEW"&&j("INDEPENDENT_CONTROL_REVIEW.json").data_only_intake_approved===false);
  ck("pending review descriptor",cfg.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&cfg.review.sha256===pins[cfg.review.file].sha256);
  ck("immutable map excludes only activation inputs",equal(Object.keys(cfg.immutable_files).sort(),files.filter(n=>!["INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(n)).sort()));
  for(const [n,sha]of Object.entries(cfg.immutable_files))ck("approved immutable hash "+n,pins[n].sha256===sha);
  const sm=j("SOURCE_MANIFEST.json");
  ck("source-manifest exact exclusion set",equal(sm.excluded.slice().sort(),["SOURCE_MANIFEST.json","INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json"].sort()));
  ck("source-manifest membership",equal(Object.keys(sm.files).sort(),files.filter(n=>!sm.excluded.includes(n)).sort()));
  for(const [n,h]of Object.entries(sm.files))ck("complete source-manifest pin "+n,pinEq(pins[n],h)&&h.mode==="100644");
  const projection=Object.fromEntries(Object.entries(cfg).filter(([k])=>!["enabled","review"].includes(k)));
  const projectionSha=sha256(utf8(canonical(projection)));
  ck("whole approved input projection",projectionSha==="3ceec2be02b50c00184c1560818f8d9c006c08033f13cb1ec90eadd1f9d2d799"&&projectionSha===p.current_input_projection_sha256);
  ck("exact source and workflow pins",pins["collect_original.py"].bytes===60622&&pins["collect_original.py"].sha256==="6a13fb6774202b3c2520450fdcab362a80471e0cccb17fe675dd1d1e9b4ae576"&&pins["WORKFLOW.yml"].bytes===5837&&pins["WORKFLOW.yml"].sha256==="87d6398a6782fdff6d5f602a0c0ff5f992f9300d76b805635c690a3ff4fff638");
  const span=(s,a,b)=>{const i=s.indexOf(a),k=s.indexOf(b,i+a.length);ck("unique complete source boundary "+a,i>=0&&k>i&&s.indexOf(a,i+a.length)<0);return s.slice(i,k);};
  const oldMeta='            allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN),\n                "/actions/jobs/" + str(ORIGINAL_JOB),\n                "/actions/artifacts/" + str(ORIGINAL_ARTIFACT)}\n';
  const newMeta='            allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN),\n                "/actions/runs/" + str(ORIGINAL_RUN) + "/attempts/1/jobs?per_page=100",\n                "/actions/runs/" + str(ORIGINAL_RUN) + "/artifacts?per_page=100"}\n';
  const uOld=span(base,"def check(","def preflight("),uNew=span(src,"def check(","def preflight(");
  ck("exact metadata-only utility inverse",uNew.split(newMeta).length===2&&uNew.replace(newMeta,oldMeta)===uOld);
  const download=uNew.slice(uNew.indexOf("    def download_original_once("));
  ck("entire original transfer inherited literally",download===uOld.slice(uOld.indexOf("    def download_original_once(")));
  const archiveOld=span(base,"def archive_inventory(","def runtime_guard("),archiveNew=span(src,"def archive_inventory(","class RegularArchiveView:");
  ck("entire inventory and bounded CRC reader inherited literally",archiveOld===archiveNew);
  const pubOld=span(base,"class DetachedPublisher:","def publish_custody("),pubNew=span(src,"class DetachedPublisher:","def phase_configuration(");
  const oldMsg="DATA only: preserve exact successful Twenty/Nineteen original 51935118968 attempt 1",newMsg="DATA only: preserve Native15 original 51948832002 attempt 1 without theorem admission";
  ck("entire detached publisher inverse",pubNew.split(newMsg).length===2&&pubNew.replace(newMsg,oldMsg)===pubOld);
  records.literal_spans={utility_before:pk(uOld),utility_current:pk(uNew),download:pk(download),archive_inventory_and_reader:pk(archiveNew),publisher_before:pk(pubOld),publisher_current:pk(pubNew)};
  const bi=j("BUILD_INPUTS.json"),wd=j("WORKFLOW_DELTA.json");
  ck("exact six workflow recipes",bi.workflow_deltas.length===6&&equal(bi.workflow_deltas,wd.groups));
  let forward=f["baseline/r64/WORKFLOW.yml"];
  for(const row of bi.workflow_deltas){
    const positions=[];let i=-1;while((i=forward.indexOf(row.before,i+1))>=0)positions.push(i);
    ck("workflow forward count and positions "+row.before,equal(positions,row.before_offsets)&&positions.length===row.count);
    forward=forward.split(row.before).join(row.after);
  }
  ck("whole workflow reconstructed",forward===wf);
  let inverse=wf;
  for(const row of bi.workflow_deltas.slice().reverse()){
    for(const off of row.after_offsets.slice().reverse()){
      ck("workflow inverse recorded position "+row.before+"@"+off,inverse.slice(off,off+row.after.length)===row.after);
      inverse=inverse.slice(0,off)+row.before+inverse.slice(off+row.after.length);
    }
  }
  ck("whole R64 workflow recovered exactly",inverse===f["baseline/r64/WORKFLOW.yml"]);
  ck("all new source sections accounted for",equal(Object.keys(bi.sections).sort(),["header","preflight","interpret","publication"].sort()));
  const rebuilt=bi.sections.header+uOld.replace(oldMeta,newMeta)+bi.sections.preflight+archiveOld+bi.sections.interpret+pubOld.replace(oldMsg,newMsg)+bi.sections.publication;
  ck("independent complete source reconstruction",rebuilt===src);
  for(const [n,v]of Object.entries(bi.sections))records["new_section_"+n]=pk(v);
  const r64=j("baseline/r64/GENUINE_ROOT_REVIEW.json"),nr=j("authority/NATIVE15_INDEPENDENT_CONTROLLER_REVIEW.json"),tm=j("authority/NATIVE15_TRANSFER_MANIFEST.json");
  ck("genuine R64 review bound only to prior source",r64.source.sha256===pins["baseline/r64/collect_original.py"].sha256&&r64.data_only_intake_approved===true&&r64.native_proof_execution_approved===false);
  ck("current collector is not approved by R64 review",j("CONTROL_REVIEW_REQUIREMENTS.json").baseline_review_is_not_current_approval===true&&cfg.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&src!==base);
  const target=j("TARGET_BINDINGS.json"),control=j("authority/EXPECTED_PREPARED_CONTROL.json"),allow=j("CONSOLE_ALLOWLIST.json");
  const scope={new_module_count:15,new_endpoint_count:19,new_native_processes:45,old_module_count:43,old_native_processes:0,project_import_closure_count:58};
  ck("exact original native scope across three authorities",equal(target.scope,scope)&&equal(nr.scope,scope)&&equal(tm.scope,scope));
  ck("original native-controller review retained verbatim with 2692 checks",nr.check_count===2692&&nr.checks.length===2692&&nr.checks.every(r=>r.pass===true)&&nr.status==="PASS_2692_INDEPENDENT_NATIVE15_FULL_CONTROLLER_REVIEW");
  ck("exact review-transfer connection",pinEq(pins["authority/NATIVE15_TRANSFER_MANIFEST.json"],nr.transfer)&&equal(nr.proposal,tm.full)&&nr.payload_tree===tm.payload_tree);
  ck("exact current prepared control authority",pinEq(pins["authority/EXPECTED_PREPARED_CONTROL.json"],target.prepared_control)&&pinEq(pins["authority/EXPECTED_PREPARED_CONTROL.json"],nr.prepared_control)&&pinEq(pins["authority/EXPECTED_PREPARED_CONTROL.json"],tm.prepared_control));
  ck("source/current target bindings pin",cfg.target_bindings.sha256===pins["TARGET_BINDINGS.json"].sha256);
  ck("source/current original review pin",pinEq(pins["authority/NATIVE15_INDEPENDENT_CONTROLLER_REVIEW.json"],target.original_controller_review));
  ck("source/current original transfer pin",pinEq(pins["authority/NATIVE15_TRANSFER_MANIFEST.json"],target.proposal_transfer_manifest));
  ck("original workflow exact review",pinEq(pins["authority/ORIGINAL_WORKFLOW.yml"],nr.workflow));
  ck("original exporter exact target",pinEq(pins["authority/export_console_evidence.py"],target.exporter));
  ck("exact ordered source/audit count",target.modules.length===15&&target.modules.reduce((s,r)=>s+r.endpoints.length,0)===19&&control.modules.length===15);
  ck("43 original imports and 91 material records",Object.keys(target.old_modules).length===43&&target.old_materials.length===91&&equal(target.old_modules,control.dependencies));
  ck("397 controlled files excludes its own control",Object.keys(control.files).length===397&&!Object.hasOwn(control.files,"control.json")&&target.prepared_file_count_without_control===397&&target.prepared_total_files_including_control===398);
  for(const [n,v]of Object.entries(control.files))ck("original controlled descriptor "+n,safe(n)&&Number.isInteger(v.bytes)&&v.bytes>=0&&/^[0-9a-f]{64}$/.test(v.sha256));
  for(const row of target.modules){
    const c=control.modules[row.index];
    ck("ordered original module "+row.index,c.module===row.module&&row.directory==="modules/"+String(row.index).padStart(2,"0")+"-"+row.module.split(".").at(-1));
    ck("whole original endpoint list "+row.module,equal(c.endpoints,row.endpoints)&&c.type_examples.length===row.endpoints.length);
    ck("original source pin "+row.module,c.source_bytes===row.source.bytes&&c.source_sha256===row.source.sha256&&control.files[row.source_path].sha256===row.source.sha256);
    ck("original full-audit pin "+row.module,c.audit_bytes===row.audit.bytes&&c.audit_sha256===row.audit.sha256&&control.files[row.audit_path].sha256===row.audit.sha256);
    ck("original module material paths "+row.module,row.source_path==="work/"+row.module.replaceAll(".","/")+".lean"&&row.object_path==="work/"+row.module.replaceAll(".","/")+".olean"&&row.trace_path==="work/"+row.module.replaceAll(".","/")+".trace");
  }
  for(const [name,dep]of Object.entries(target.old_modules))ck("complete original accepted import descriptor "+name,equal(dep,control.dependencies[name])&&/^[0-9a-f]{64}$/.test(dep.source_sha256)&&/^[0-9a-f]{64}$/.test(dep.object_sha256));
  for(const row of target.old_materials){const c=control.files["work/"+row.module.replaceAll(".","/")+row.suffix];ck("exact reused source/object/trace "+row.module+row.suffix,!!c&&c.bytes===row.bytes&&c.sha256===row.sha256);}
  for(const [path,h]of Object.entries(target.expected_receipts)){const n="authority/expected_receipts/"+path.split("/").at(-1);ck("exact original copy-only receipt "+path,pinEq(pins[n],h)&&control.files[path].bytes===h.bytes&&control.files[path].sha256===h.sha256);}
  ck("runtime and toolchain preserved as data",equal(target.runtime,control.runtime)&&target.toolchain===control.toolchain&&target.checker_commit===control.checker_commit&&equal(target.native_limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}));

  const exporter=f["authority/export_console_evidence.py"],lit=/^ALLOWLIST = \(\n([\s\S]*?)^\)\n/m.exec(exporter);
  ck("literal original exporter tuple declaration",!!lit);
  const derived=lit[1].trimEnd().split("\n").map((line,i)=>{const m=/^    \("([^"]+)", ([0-9]+)\),$/.exec(line);ck("original exporter tuple syntax "+i,!!m);return[m[1],Number(m[2])];});
  ck("all 242 exporter paths and limits exact",allow.length===242&&equal(allow,derived)&&new Set(allow.map(r=>r[0])).size===242);
  const pathSet=new Set(allow.map(r=>r[0]));
  for(const [n,limit]of allow)ck("bounded selected original path "+n,safe(n)&&Number.isInteger(limit)&&limit>0&&limit<=67108864);
  for(const row of target.modules){
    const prefix="r91-q5-whole-parent-fifteen-run/"+row.directory+"/";
    for(const s of ["result.json","ImportedAudit.lean","evidence/dependency-reuse.json","evidence/control.json","evidence/compile.json","evidence/compile.log","evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log"])ck("all ordered target status/log paths "+row.index+"/"+s,pathSet.has(prefix+s));
    for(const s of [row.object_path,row.trace_path])ck("original target binary/trace selection "+row.index+"/"+s,pathSet.has("r91-q5-whole-parent-fifteen-run/"+s));
  }
  const envelope=j("authority/ROOT_TERMINAL_PROVIDER_METADATA.json");
  ck("exact saved original metadata envelope",pinEq(pins[cfg.original.terminal_metadata_envelope.file],cfg.original.terminal_metadata_envelope));
  for(const [kind,b]of Object.entries(envelope.metadata_bodies))ck("saved provider metadata body "+kind,pinEq(pk(b.content),b.pins));
  const run=JSON.parse(envelope.metadata_bodies.run.content),jobs=JSON.parse(envelope.metadata_bodies.jobs.content),arts=JSON.parse(envelope.metadata_bodies.artifacts.content),job=jobs.jobs[0],art=arts.artifacts[0];
  const original=cfg.original;
  ck("actual original unique run identity",run.id===51948832002&&run.head_sha===original.head&&run.run_attempt===1&&run.workflow_id===469151688&&run.conclusion==="failure"&&run.status==="completed");
  ck("actual original job identity",job.id===160615882341&&job.run_id===run.id&&job.conclusion==="failure"&&job.status==="completed"&&jobs.jobs.length===1);
  ck("actual original artifact identity",art.id===17912855771&&art.name===original.artifact_name&&art.size_in_bytes===78974707&&art.digest==="sha256:"+original.outer.sha256&&arts.artifacts.length===1);
  ck("actual original branch and head",original.head==="5f4d64d5b56c921a2e21beba0ed86e087d231f70"&&original.branch==="research/serotine91-q5-whole-parent-fifteen-verify-20261224");
  ck("zero usable original log and archive0 preserved",envelope.original_log_usable_bytes===0&&envelope.original_archive_downloads===0&&original.log.requests_spent===1&&original.log.usable_bytes===0&&original.log.transport==="Transport closed");
  ck("no inferred failed prefix in saved metadata",envelope.interpretation.failing_module==="UNKNOWN_UNTIL_ORIGINAL_ARCHIVE_RECOVERED");
  ck("all ten original terminal steps retained",equal(job.steps.map(r=>r.number),[1,2,3,4,5,6,7,8,16,17])&&job.steps.every(r=>r.status==="completed"&&r.conclusion===(r.number===5?"failure":"success")));
  ck("single new original request budget",equal(cfg.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false}));
  ck("root-owned original counter",cfg.root_counters.new_artifact_requests_before_collector===0&&cfg.root_counters.new_joblog_requests_before_collector===1&&cfg.root_counters.usable_joblog_bytes===0&&cfg.root_counters.new_joblog_requests_by_collector===0);
  ck("all fixed data bounds",equal(cfg.bounds,{metadata_bytes:8388608,archive_bytes:134217728,member_count:8192,member_bytes:67108864,expanded_bytes:1073741824,chunk_bytes:1048576,api_json_bytes:67108864}));
  ck("76 exact raw chunks",Math.ceil(original.outer.bytes/cfg.bounds.chunk_bytes)===76&&original.outer.bytes-75*cfg.bounds.chunk_bytes===331507&&p.expected_complete_raw_chunks===76);
  const retainedTrees=j("PARENT_TREES.json"),oldHead=j("authority/ORIGINAL_HEAD_COMMIT.json");
  ck("detached publication original parent",oldHead.sha===original.head&&oldHead.tree.sha==="54a33eb411e9222749d59e2b01658573c08866ff"&&cfg.publication.parent_commit===oldHead.sha&&cfg.publication.parent_tree===oldHead.tree.sha);
  for(const [name,t]of Object.entries(retainedTrees))ck("original publication tree "+name,t.truncated===false&&gitTree(t.tree)===t.sha);
  ck("original publication hierarchy",retainedTrees.root.sha===oldHead.tree.sha&&retainedTrees.root.tree.find(r=>r.path==="research").sha===retainedTrees.research.sha&&retainedTrees.research.tree.find(r=>r.path==="checkpoints").sha===retainedTrees.checkpoints.sha);
  const destinations=["reservation_root","raw_root","semantic_root"];
  ck("three distinct detached destinations",new Set(destinations.map(k=>cfg.publication[k])).size===3);
  for(const k of destinations){const parts=cfg.publication[k].split("/");ck("fresh exact detached destination "+k,parts.length===4&&parts[0]==="research"&&parts[1]==="checkpoints"&&parts[3]==="actual_51948832002_1"&&!retainedTrees.checkpoints.tree.some(r=>r.path===parts[2]));}
  ck("all object writes detached with complete readback",cfg.publication.git_object_writes_only===true&&cfg.publication.ref_updates===0&&cfg.publication.full_blob_readbacks===true&&cfg.publication.raw_archive_before_interpretation===true);
  const functionSpans={};
  const declarations=[...src.matchAll(/^(?:class|def) ([A-Za-z_]\w*)[(:]/gm)];
  for(let i=0;i<declarations.length;i++){const m=declarations[i];functionSpans[m[1]]=src.slice(m.index,i+1<declarations.length?declarations[i+1].index:src.length);}
  records.source_declarations=Object.fromEntries(Object.entries(functionSpans).map(([n,v])=>[n,pk(v)]));
  const has=(group,code,fragments)=>{for(const item of fragments){const v=typeof item==="string"?item:item[1],name=typeof item==="string"?item:item[0];ck(group+": "+name,code.includes(v));}};
  has("fixed original constants",src,['ORIGINAL_RUN = 51948832002','ORIGINAL_JOB = 160615882341','ORIGINAL_ARTIFACT = 17912855771','ORIGINAL_HEAD = "5f4d64d5b56c921a2e21beba0ed86e087d231f70"']);
  has("network allowlist",functionSpans.GitHub,[
    'method in ("GET", "POST")','path in allowed_metadata or allowed_git','path in ("/git/blobs", "/git/trees", "/git/commits")',
    '"/actions/runs/" + str(ORIGINAL_RUN) + "/attempts/1/jobs?per_page=100"',
    '"/actions/runs/" + str(ORIGINAL_RUN) + "/artifacts?per_page=100"',
    'response.read(self.max_json + 1)','len(raw) <= self.max_json'
  ]);
  has("single original transfer",download,[
    'NETWORK["original_artifact_requests"] == 0','with latch.open("xb")','os.fsync(stream.fileno())',
    'NETWORK["original_artifact_requests"] = 1','for hop in range(4):','parsed.scheme == "https"',
    'parsed.username is None','parsed.password is None','parsed.port in (None, 443)',
    'host.endswith(".blob.core.windows.net")','host.endswith(".githubusercontent.com")','host.endswith(".amazonaws.com")',
    'headers = {"User-Agent": "p196-twenty-nineteen-data-custody", "Accept-Encoding": "identity"}',
    'bool(location) and hop < 3','destination.open("xb")','length is None or int(length) == limit',
    'response.read(min(1048576, limit - total + 1))','total <= limit','total == limit',
    'identity("root-bound original outer archive", raw, cfg["original"]["outer"])',
    'NETWORK["original_artifact_completed_transfers"] = 1'
  ]);
  ck("latch fsync precedes request count and first network call",download.indexOf('os.fsync(stream.fileno())')<download.indexOf('NETWORK["original_artifact_requests"] = 1')&&download.indexOf('NETWORK["original_artifact_requests"] = 1')<download.indexOf("self.opener.open"));
  ck("only one archive acquisition call site",src.split("client.download_original_once(cfg, out)").length===2);
  ck("no provider log or ref route",!src.includes('"/logs"')&&!src.includes('"/git/refs')&&!src.includes('"/actions/jobs/"'));
  ck("no archived-code import, evaluation, extraction or native process imports",!/\b(?:eval|exec|compile|__import__)\s*\(/.test(src)&&!/\.(?:extract|extractall|system|popen|spawnv|spawnl|execv|execve|fork)\s*\(/.test(src)&&!/\b(?:subprocess|importlib|ctypes|multiprocessing)\b/.test(src));
  has("exact detached publisher",pubNew,[
    'base64.b64encode(data).decode("ascii")','readback == data','self.readbacks.append',
    'sum(row["bytes"] for row in chunks) == len(raw)','self.post_tree(entries)',
    'all(r["path"] != pieces[2] for r in checkpoint_rows)','"parents": [ORIGINAL_HEAD]',
    'readback_commit["tree"]["sha"] == tree_sha','tree["truncated"] is False',
    'actual == expected','"ref_updates": 0'
  ]);

  has("safe archive inventory",archiveNew,[
    'info.orig_filename == info.filename','name not in result','stat.S_IFMT(mode) in (0, stat.S_IFREG)',
    'not (info.flag_bits & 1)','zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED','expanded <= bounds["expanded_bytes"]',
    'total <= cap','len(data) == info.file_size','(binascii.crc32(data) & 0xffffffff) == info.CRC'
  ]);
  has("direct directory adapter",functionSpans.direct_archive_inventory,[
    'name.endswith("/") and not name.endswith("//")','core = safe_name(name[:-1])','core not in seen',
    'stat.S_IFMT(mode) in (0, stat.S_IFDIR)','info.file_size == 0 and info.CRC == 0',
    'raw = bounded_member(archive, info, 0)','name not in seen','archive_inventory(RegularArchiveView(regular), "direct original ZIP", bounds)'
  ]);
  has("complete byte custody and 242 statuses",functionSpans.inspect_archive,[
    'state["selection"] = [{"path": name, "limit_bytes": cap, "status": "UNINSPECTED"}',
    'with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:',
    'for name, info in infos.items():','body = bounded_member(archive, info, cfg["bounds"]["member_bytes"])',
    'state["full_archive_crc_checked"] = True','publisher.add_bytes("ARCHIVE_INVENTORY.json", inventory_raw)',
    '"ABSENT_FROM_ORIGINAL_ARCHIVE"','"SKIPPED_LITERAL_FILE_LIMIT"','complete_body_preserved_in_raw_zip=True',
    '"PRESENT_EXACT"','"MALFORMED_OR_DUPLICATE_KEY_JSON"','"PARSED_DATA_ONLY"',
    'len(state["selection"]) == 242','all(row["status"] != "UNINSPECTED"','state["new_acceptance"] = 0'
  ]);
  ck("all ordinary CRC reads precede selected-record interpretation",functionSpans.inspect_archive.indexOf('state["full_archive_crc_checked"] = True')<functionSpans.inspect_archive.indexOf('for number, (name, cap)'));
  has("original-record DATA projection",functionSpans.inspect_original_records,[
    'for rel, expected in control["files"].items():','actual_prepared == set(control["files"]) | {"control.json"}',
    'for base in (prepare_base, preflight_base, run_base):','selected_json.get(path) == control',
    'prefix_names == expected_names[:len(prefix_names)]','progress.get("accepted_modules") == claimed_prefix',
    '"NO_RECORDS_AFTER_ORIGINAL_REPORTED_FAILURE"','"reported_prefix_is_not_collector_acceptance": True',
    '"new_acceptance": 0'
  ]);
  has("reservation before archive",functionSpans.publish_reservation,[
    'NETWORK["original_artifact_requests"] == 0','"root_counter_owner": "/root"',
    '"archive_requests_at_reservation": 0, "one_attempt_budget": 1',
    '"no_cross_run_lock_is_claimed": True','return finish_phase(publisher, cfg, "reservation_root", parent_trees, out)'
  ]);
  has("raw publication",functionSpans.publish_raw_archive,[
    'pin["bytes"] == cfg["original"]["outer"]["bytes"]','pin["sha256"] == cfg["original"]["outer"]["sha256"]',
    '"archive_parse_attempted": False, "archive_crc_checked": False',
    '"raw": publisher.add_chunks("raw_outer", original_raw, cfg["bounds"]["chunk_bytes"])',
    'publisher.add_bytes("ARCHIVE_CHUNKS.json"','publisher.add_bytes("ROOT_RESERVATION.json"',
    '"partial_or_mismatched_transfer_preserved": not complete','return finish_phase(publisher, cfg, "raw_root", parent_trees, out)'
  ]);
  ck("raw publication has no ZIP parser or semantic call",!functionSpans.publish_raw_archive.includes("zipfile.")&&!functionSpans.publish_raw_archive.includes("inspect_archive("));
  has("separate failed interpretation custody",functionSpans.publish_interpretation,[
    'state["raw_custody"] = raw_publication','state["new_acceptance"] = 0',
    'state["native_processes_launched"] = 0','state["old_native_processes_launched"] = 0',
    'publisher.add_bytes("ALLOWLIST_242_STATUS.json"','publisher.add_bytes("ORIGINAL_RECORD_PROJECTION.json"',
    '"PARTIAL_ARCHIVE_INVENTORY.json"','return finish_phase(publisher, cfg, "semantic_root", parent_trees, out)'
  ]);
  has("phase readback qualification",functionSpans.finish_phase,[
    'list(publisher.readbacks)','This record precedes its own blob and the following tree/commit writes; no self-reference is claimed.',
    'result = publisher.finish(phase_configuration(cfg, phase), parent_trees)'
  ]);
  const main=functionSpans.main;
  const ordered=['preflight(packet)','acquire_metadata(client, cfg, packet, out)','reservation = publish_reservation(','original_raw = client.download_original_once(','raw_publication = publish_raw_archive(','raw complete remote custody is established before opening the ZIP','inspect_archive(','semantic_publication = publish_interpretation('];
  for(let i=0;i<ordered.length;i++)ck("entry-point custody sequence "+ordered[i],main.indexOf(ordered[i])>=0&&(i===0||main.indexOf(ordered[i-1])<main.indexOf(ordered[i])));
  has("failure paths retain observed bytes without replay",main,[
    'check("fresh output directory", not out.exists())','raw_publication_attempted = False',
    'not raw_publication_attempted and NETWORK["original_artifact_requests"] == 1',
    'read_regular(partial, cfg["bounds"]["archive_bytes"]) if partial.is_file() else b""',
    '"SEMANTIC_INTERPRETATION_FAILED_RAW_ARCHIVE_ALREADY_PRESERVED"',
    '"PARTIAL_OR_MISMATCHED_TRANSFER_PRESERVED_DATA_ONLY"',
    '"Detached raw preservation incomplete; wrapper retains captured local bytes."',
    'report["raw_blob_readbacks_completed"] = list(raw_publisher.readbacks)',
    'native_acceptance=None, new_acceptance=0','new_Lean_checker_controller_helper_model_processes=0'
  ]);
  ck("archive constructor exists only in guarded inspection",src.split("zipfile.ZipFile(").length===2&&functionSpans.inspect_archive.includes("zipfile.ZipFile("));
  ck("one current main invocation only",src.split('sys.exit(main())').length===2);
  has("workflow activation controls",wf,[
    "branches: [research/serotine91-native15-original-data-20261224]","cancel-in-progress: false",
    "github.run_attempt == 1","timeout-minutes: 45","persist-credentials: false",
    'cfg["enabled"] is True','review["status"] == "PASS_NATIVE15_ORIGINAL_DATA_COLLECTOR_INACTIVE"',
    'review["approved_immutable_input_sha256"] == cfg["immutable_files"]',
    'review["approved_original"] == cfg["original"]','if k not in ("enabled","review")',
    'review["approved_input_projection_sha256"] == value','parents[1:] == [review["candidate"]["commit"]]',
    'expected={str(packet/"INPUTS.json"):"M",str(packet/"INDEPENDENT_CONTROL_REVIEW.json"):"M",cfg["workflow"]:"A"}',
    'len(rows) == len(delta) and delta == expected','Path(cfg["workflow"]).read_bytes() == (packet/"WORKFLOW.yml").read_bytes()',
    'path.is_file() and not path.is_symlink()','hashlib.sha256(path.read_bytes()).hexdigest() == expected_sha',
    'syntax=ast.parse((packet/"collect_original.py").read_text()',
    'node.func.id not in {"eval","exec","compile","__import__"}',
    'node.func.attr not in {"system","popen","spawnl","spawnv","execv","fork","execve"}',
    'python3 -I -B "$P196_DATA_PACKET/collect_original.py"','if: always()','actions/upload-artifact@v4'
  ]);
  ck("bootstrap precedes one collector execution",wf.indexOf("syntax=ast.parse")<wf.indexOf('python3 -I -B "$P196_DATA_PACKET/collect_original.py"')&&wf.split('python3 -I -B "$P196_DATA_PACKET/collect_original.py"').length===2);
  const required=j("CONTROL_REVIEW_REQUIREMENTS.json");
  ck("sole activation owner is root",required.activation.root_owner===true&&cfg.activation.root_owner===true&&equal(required.activation.allowed_finalization,cfg.activation.allowed_finalization));
  ck("preflight retains current review status and exact controlled-map guard",functionSpans.preflight.includes('review["status"] == REQUIRED_REVIEW')&&functionSpans.preflight.includes('len(control["files"]) == 397'));
  ck("saved author corrections retained",j("AUTHORING_HISTORY.json").length===3&&j("AUTHORING_HISTORY.json").some(x=>x.exact_before==='          and len(control["files"]) + 1 == 397'&&x.exact_after==='          and len(control["files"]) == 397'));
  const hashAdapter={utf8,sha256,sha1,gitBlob};
  const authorFn=new Function(f["AUTHOR_DATA_CHECKER.js"]+";return verifyNative15Collector;")();
  const replay=authorFn(f,cfg,hashAdapter),author=j("AUTHOR_DATA_CHECKS.json");
  ck("pure-JS author construction checker replays exactly",equal(replay,author)&&replay.check_count===855&&replay.failed.length===0);
  records.author_replay={check_count:replay.check_count,report:pk(f["AUTHOR_DATA_CHECKS.json"]),not_added_to_independent_count:true,Python_executed:false,collector_executed:false};
  const findings=[
    {id:"F01",finding:"The review binds the genuine inactive 37aa candidate, sole d17 canonical parent, 35 exact additions, five reconstructed payload trees, and unchanged .github tree. The active collector workflow is absent."},
    {id:"F02",finding:"Five actual candidate raw bodies and six existing authority raw bodies were independently read in full. All 35 payload bodies also bind through the complete actual Git subtree. These are distinct evidence scopes."},
    {id:"F03",finding:"The R64 utility block, original transfer method, safe inventory/CRC reader and detached publisher are retained literally except the three current metadata routes and documentary commit message. The prior review does not approve current changes."},
    {id:"F04",finding:"The complete source reconstructs from four frozen new sections plus exact borrowed spans. Six workflow substitution groups reverse exactly using recorded positions, including the authorized 20-to-45-minute DATA job budget."},
    {id:"F05",finding:"The terminal root envelope binds one failed original run/job/artifact, LOG1 with zero usable bytes, and ZIP0. No failing theorem or completed prefix is inferred before recovery."},
    {id:"F06",finding:"Fresh execution permits exactly three metadata GETs for the original run, first-attempt job list and artifact list. Identity and terminal steps are checked against the saved envelope; no original log route exists."},
    {id:"F07",finding:"A detached reservation commit is fully published before the original archive call. The local attempt latch is exclusive and fsynced before the request counter increments. The reservation explicitly does not claim a global atomic cross-run lock; Root owns one activation."},
    {id:"F08",finding:"The original artifact endpoint is invoked once. Up to four network hops allow at most three redirects, with HTTPS/storage-host constraints and bearer-token removal after the API hop. Failures do not retry acquisition."},
    {id:"F09",finding:"The complete 78,974,707-byte ZIP must match the root SHA256. The exact raw split is 75 full 1-MiB chunks plus a 331,507-byte final chunk, 76 total."},
    {id:"F10",finding:"Every raw chunk is created and fully read back before its manifest, complete subtree and detached custody commit are verified. Raw publication does not parse the archive or check CRC; ZipFile begins only after that raw commit completes."},
    {id:"F11",finding:"Detached publication preserves every original parent-tree entry and adds only one new checkpoint subtree per phase. APIs permit only Git blob/tree/commit writes; no ref mutation route exists."},
    {id:"F12",finding:"Partial, empty or mismatched transfers retain actually observed bytes and explicit incomplete status. A failed publication is not automatically retried. The always-run workflow upload preserves local captured bytes and diagnostics."},
    {id:"F13",finding:"ZIP interpretation uses bounded regular-file reads, unique canonical paths, restricted member types/compression, aggregate limits and full CRC32. Empty ordinary directories receive separate validation. No extraction or archive-code execution occurs."},
    {id:"F14",finding:"All regular archive members receive CRC and digest inventory before the exact 242-path projection. Every selected path retains PRESENT_EXACT, ABSENT_FROM_ORIGINAL_ARCHIVE, SKIPPED_LITERAL_FILE_LIMIT or UNINSPECTED as appropriate."},
    {id:"F15",finding:"The literal 242 paths and caps match the original exporter read at original 5f4d. The actual workflow confirms direct multi-directory upload; no inner ZIP is assumed."},
    {id:"F16",finding:"The preserved Native15 authority binds 15 targets, 19 complete endpoints, 45 planned stages, 43 reused modules and closure58. Its 397 controlled entries exclude control.json; the complete prepared set is 398."},
    {id:"F17",finding:"The 91 old source/object/trace descriptors and three original copy/source/context receipts remain exact. Their recovered instances are compared as data; no old compilation or replay is authorized."},
    {id:"F18",finding:"Reported successful-prefix entries, stage records, objects and failure location remain original DATA. Missing later records are not promoted into proof of nonexecution. The collector emits no accepted_import or theorem-admission claim."},
    {id:"F19",finding:"Malformed or duplicate-key selected JSON is preserved with its parse status. DATA semantic_consistency_passed refers to recorded original consistency observations, not proof acceptance or a claim that every optional JSON was valid."},
    {id:"F20",finding:"Semantic failure cannot erase completed raw custody. A separate interpretation commit carries all 242 statuses, partial inventory and the raw/reservation references when the semantic phase fails."},
    {id:"F21",finding:"The bootstrap binds the exact current review, immutable map, original identity, whole config projection, sole inactive parent and exact three-file activation delta before token-bearing collection. Python AST checks remain a mandatory execution-time gate."},
    {id:"F22",finding:"The review preserves all three author construction/checker corrections and replays the frozen 855-check JavaScript construction checker separately. No Python, Python AST, collector, Lean, checker, provider-original or ref operation was executed by this review."},
    {id:"F23",finding:"Approval is limited to the reviewed DATA collector under Root's single-attempt authority. Actual transfer completion, ZIP CRC outcome, failing Native15 target and theorem acceptance remain unknown until original DATA is acquired and separately assessed."}
  ];
  return {schema:1,status:"PASS_NATIVE15_ORIGINAL_DATA_COLLECTOR_INACTIVE",reviewer:"/root/direct196_frontier",controller_author:"/root/support_witness_lean",
    data_only_intake_approved:true,native_proof_execution_approved:false,
    candidate:{commit:commit.sha,tree:commit.tree.sha,parents:commit.parents.map(r=>r.sha),payload_tree:remote.sha,payload_files:35,payload_trees:5,whole_delta:{additions:35,modifications:0,deletions:0},active_workflow_present:false},
    approved_immutable_input_sha256:cfg.immutable_files,approved_input_projection_sha256:projectionSha,approved_original:cfg.original,approved_code_sha256:{"collect_original.py":pins["collect_original.py"].sha256},
    packet:pk(packetRaw),independent_evidence:pk(evidenceRaw),source:pins["collect_original.py"],workflow:pins["WORKFLOW.yml"],config:pins["INPUTS.json"],scope,
    checks,check_count:checks.length,failed_checks:checks.filter(r=>!r.passed),findings,finding_count:findings.length,records,
    full_actual_candidate_body_readbacks:5,full_existing_authority_body_readbacks:6,
    host_calls:0,Python_executions:0,Python_AST_executions:0,collector_executions:0,provider_original_archive_acquisitions:0,provider_original_log_acquisitions:0,native_processes:0,old_native_processes:0,ref_mutations:0,
    source_or_control_changes:[],activation_owner:"/root",independent_review_only:true};
}

