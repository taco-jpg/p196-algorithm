
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}




function verifyOriginal233Data(input) {
  const checks=[];
  function check(name,ok,details=null){if(!ok)throw Error(name);checks.push({name,status:"PASS",...(details===null?{}:{details})});}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=o=>Array.isArray(o)?o.map(norm):o&&typeof o==="object"?Object.fromEntries(Object.keys(o).sort().map(k=>[k,norm(o[k])])):o;
  const equal=(a,b)=>same(norm(a),norm(b));
  const files=input.files,s=JSON.parse(files.spec.source),m=JSON.parse(files.manifest.source);
  const f=files.fetch.source,c=files.collector.source,w=files.workflow.source;
  const hash=gitBlob;
  check("five complete selected source identities",Object.keys(files).length===5&&Object.values(files).every(r=>hash(r.source)===r.git_blob&&utf8(r.source).length===r.bytes));
  let stages=0,positions=0;
  for(const r of input.inverse.files){
    let text=r.before_source;
    check("whole baseline identity "+r.name,hash(text)===r.before_git_blob&&utf8(text).length===r.before_utf8_bytes);
    for(const st of r.stages){
      if(hash(text)!==st.before_git_blob)throw Error("stage baseline "+st.label);
      for(const e of [...st.edits].reverse()){
        if(text.slice(e.before_offset,e.before_offset+e.old.length)!==e.old)throw Error("stage position "+st.label);
        text=text.slice(0,e.before_offset)+e.new+text.slice(e.before_offset+e.old.length);
        positions++;
      }
      if(hash(text)!==st.after_git_blob)throw Error("stage result "+st.label);
      stages++;
    }
    check("complete forward "+r.name,text===r.after_source&&hash(text)===r.after_git_blob&&utf8(text).length===r.after_utf8_bytes);
    for(const st of [...r.stages].reverse()){
      for(const e of [...st.edits].reverse()){
        if(text.slice(e.after_offset,e.after_offset+e.new.length)!==e.new)throw Error("inverse position "+st.label);
        text=text.slice(0,e.after_offset)+e.old+text.slice(e.after_offset+e.new.length);
      }
      if(hash(text)!==st.before_git_blob)throw Error("inverse result "+st.label);
    }
    check("whole inverse "+r.name,text===r.before_source);
  }
  check("exact staged journal totals",stages===60&&positions===149&&input.inverse.stage_count===stages&&input.inverse.position_count===positions);
  const log=input.saved_original_log.source;
  check("saved sole original log identity",hash(log)==="ccc1de6b1db7b57d34e051d4bbefb4621ed7d06b"&&utf8(log).length===84930);
  function originalLine(mark){const ls=log.split("\n").filter(x=>x.includes(mark));if(ls.length!==1)throw Error("original record count "+mark);return JSON.parse(ls[0].slice(ls[0].indexOf("{")));}
  const raw=originalLine("ORIGINAL_RECEIPT_IDENTITIES");
  const collection=originalLine('"copied_files": 19995');
  const progress=originalLine("FAILED_OR_INTERRUPTED_NO_ACCEPTANCE").receipt;
  check("all eleven exact raw pins come from saved original stdout",Object.keys(raw.pins).length===11&&equal(raw.pins,s.raw_receipt_pins)&&raw.source_commit===s.original.source_commit&&String(raw.run_id)===String(s.original.run_id));
  check("original complete binding count and custody errors",collection.copied_files===19995&&s.expected_bound_payloads===19995&&equal(collection.custody_errors,[])&&equal(s.expected_custody_errors,[]));
  check("exact original absence set61",equal(collection.missing,s.exact_missing)&&s.exact_missing.length===61&&new Set(s.exact_missing).size===61);
  check("exact56 missing products plus five absent final receipts",s.missing_product_paths.length===56&&s.missing_product_paths.every(p=>s.exact_missing.includes(p))&&s.exact_missing.filter(p=>!s.missing_product_paths.includes(p)).length===5);
  check("no invented final receipt",["verification.json","verification.log","acceptance.json","full-imported-audits.json","compiled-prefix-after.json"].every(t=>s.exact_missing.includes("serotine90-thirteen-post220-streamed-"+t)));
  check("original233 immutable producer coordinates",equal(s.original,input.original_expected)&&s.original.artifact.bytes===1632399650&&s.original.artifact.id===17905057380);
  check("artifact upload name corroborated by saved log",log.includes("Artifact "+s.original.artifact.name+" has been successfully uploaded!")&&log.includes("Final size is 1632399650 bytes. Artifact ID is 17905057380"));
  check("actual rules pass followed by sole failed build",progress.steps.length===2&&progress.steps[0].returncode===0&&progress.steps[1].returncode===1&&progress.steps[1].requested_module==="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates"&&progress.active_step===null);
  check("actual stack diagnostic and exact full01 raw log identity",progress.steps[1].diagnostic_tail_utf8_replacement_view.includes("Stack overflow detected. Aborting.")&&progress.steps[1].diagnostic_tail_utf8_replacement_view.includes("Lean exited with code 134")&&equal(progress.steps[1].raw_log_identity,s.raw_receipt_pins["streamed-build/01.log"]));
  check("observed1087seconds with no invented later stage",(Date.parse(progress.steps[1].finished_utc)-Date.parse(progress.steps[1].started_utc))/1000===1087&&progress.status==="FAILED_OR_INTERRUPTED_NO_ACCEPTANCE"&&progress.pending_keys_created_by_wrapper===0);
  check("unchanged genuine6535 ledger pin",equal(s.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"],input.basis_spec.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"])&&s.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"].bytes===6535);
  check("thirteen original source pins unchanged",equal(s.source_blobs,input.basis_spec.source_blobs)&&Object.keys(s.source_blobs).length===13);
  const om=JSON.parse(input.original_manifest.source);
  check("actual original233 manifest source bindings",hash(input.original_manifest.source)==="2a89819529fb138b0fd3d0e31e671822741d8962"&&equal(Object.fromEntries(om.targets.map(r=>[r.module,r.source_git_blob])),s.source_blobs)&&om.base_commit===s.original.base_commit);
  check("five selected sets and35 exact product routes unchanged",equal(s.selected_modules,input.basis_spec.selected_modules)&&equal(s.selected_product_paths,input.basis_spec.selected_product_paths)&&equal(s.selected_source_paths,input.basis_spec.selected_source_paths)&&Object.values(s.selected_product_paths).flat().length===35&&new Set(Object.values(s.selected_product_paths).flat()).size===35);
  check("all35 present-set paths disjoint from known absence",Object.values(s.selected_product_paths).flat().every(p=>!s.exact_missing.includes(p))&&s.selected_modules.every(p=>s.selected_classification[p].includes("RETAINED")));
  check("eight missing modules unchanged",equal(s.missing_modules,input.basis_spec.missing_modules)&&s.missing_modules.length===8&&equal(s.missing_product_paths,input.basis_spec.missing_product_paths));
  check("all16 exact original authority routes",Object.keys(s.saved_source_authorities).length===16&&Object.entries(s.saved_source_authorities).every(([key,r])=>{const a=input.original_sources[key];return a&&a.path===r.path&&hash(a.source)===r.git_blob;}));
  check("source and archive stage bounds unchanged",equal(s.resources,input.basis_spec.resources)&&f.includes("MAX_SECONDS = 290")&&f.includes("MAX_EXPANDED_BYTES = 16 * 1024 ** 3")&&c.includes("MAX_SECONDS = 290"));
  check("literal initial downloader only routing and spec pin changes",f.replaceAll("original233","original220").replaceAll("Original233","Original220").replaceAll("ORIGINAL233","ORIGINAL220").replaceAll(files.spec.git_blob,input.basis_files.spec.git_blob)===input.basis_files.fetch.source);
  const fragment=(src,a,b)=>{const p=src.indexOf(a),q=src.indexOf(b,p+a.length);if(p<0||q<0)throw Error("fragment");return src.slice(p,q);};
  const normalizeRoute=src=>src.replaceAll("original233","original220").replaceAll("Original233","Original220").replaceAll("ORIGINAL233","ORIGINAL220");
  check("exact whole-file stat and digest reader preserved",fragment(c,"def file_record(","def inventory(")===fragment(input.basis_files.collector.source,"def file_record(","def inventory("));
  check("exact path and whole inventory checks preserved",fragment(c,"def regular_path(","def file_record(")===fragment(input.basis_files.collector.source,"def regular_path(","def file_record(")&&normalizeRoute(fragment(c,"def inventory(","def main("))===fragment(input.basis_files.collector.source,"def inventory(","def main("));
  check("exact original copy and authenticated ZIP fallback preserved",normalizeRoute(fragment(c,"    def copy(","    try:\n        require(download_receipt"))===fragment(input.basis_files.collector.source,"    def copy(","    try:\n        require(download_receipt"));
  check("exact initial full binding/member authentication preserved",normalizeRoute(fragment(c,"    try:\n        require(download_receipt","        for name, expected in spec[\"raw_receipt_pins\"]"))===fragment(input.basis_files.collector.source,"    try:\n        require(download_receipt","        for name, expected in spec[\"raw_receipt_pins\"]"));
  check("single API archive request, no collector network",f.split('api + "/zip"').length===2&&!/urllib|urlopen|requests\.|https?:\/\//.test(c)&&c.includes('"archive_acquisitions_by_this_collector": 0'));
  check("same isolated disk credential guards",f.includes('os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"')&&f.includes('os.environ.get("RUNNER_OS") == "Linux"')&&f.includes('signed.scheme == "https"')&&f.includes("urllib.request.Request(location)")&&!f.includes("urllib.request.Request(location, headers=headers)"));
  check("ZIP duplicate traversal symlink encrypted and file-dir checks retained",["Truncated ZIP member name","Duplicate ZIP member path","Special or symlink ZIP member","Encrypted ZIP member","File/directory ZIP path collision","Noncanonical ZIP member path","Unsafe ZIP member spelling"].every(x=>f.includes(x)));
  check("case-sensitive complete set required; no alias synthesis",f.includes('set(entries) == set(files) | {"artifact-bindings.json"}')&&f.includes("actual == set(entries)")&&f.includes('"case_aliases_synthesized": 0'));
  check("all bound members streamed and source identities checked",f.includes("digest.hexdigest() == identity[\"sha256\"]")&&c.includes("actual = file_record(regular_path(directory, name, authority.canonical_name), remaining)")&&c.includes('verified_files[row["path"]]["computed_git_blob"] == row["git_blob"]'));
  check("eleven all-record exports; eight stdout subset",s.export_members.length===11&&equal([...s.export_members].sort(),Object.keys(s.raw_receipt_pins).sort())&&s.stdout_export_members.length===8&&s.stdout_export_members.every(n=>s.export_members.includes(n)&&s.raw_receipt_pins[n].bytes<=1048576));
  const rows=s.export_members.map(path=>({path,bytes:s.raw_receipt_pins[path].bytes,chunks:Math.ceil(s.raw_receipt_pins[path].bytes/s.export_chunk_bytes),stdout:s.stdout_export_members.includes(path)}));
  check("all38956225 raw bytes in800 chunks",rows.reduce((a,r)=>a+r.bytes,0)===38956225&&rows.reduce((a,r)=>a+r.chunks,0)===800&&s.expected_export_total_bytes===38956225&&s.expected_export_chunk_count===800,rows);
  check("stdout875361 raw bytes in24 chunks",rows.filter(r=>r.stdout).reduce((a,r)=>a+r.bytes,0)===875361&&rows.filter(r=>r.stdout).reduce((a,r)=>a+r.chunks,0)===24&&s.expected_stdout_total_bytes===875361&&s.expected_stdout_chunk_count===24);
  check("three large records retained, never called full stdout readback",rows.filter(r=>!r.stdout).length===3&&rows.filter(r=>!r.stdout).every(r=>r.bytes>1048576)&&s.evidence_scope.large_receipt_stdout_readback_claim===false&&c.includes('"large_receipt_stdout_readback_claim": False'));
  check("exact raw bytes precede chunking; no JSON reserialization",c.includes("raw = source.read_bytes()")&&c.includes("require(record(raw) == pin")&&c.includes('"json_reserialization": False')&&c.includes("chunk = raw[offset:offset + spec[\"export_chunk_bytes\"]]"));
  check("every chunk written before optional stdout",c.indexOf("transport_pin = write(name_out, encoded)")<c.indexOf("                if on_stdout:\n")&&c.includes("base64.b64decode(encoded, validate=True) == chunk")&&c.includes("sum(row[\"raw_identity\"][\"bytes\"] for row in chunks) == len(raw)"));
  check("line and full stdout are bounded",c.includes("encoded_bytes <= 70001")&&c.includes('stdout_bytes <= spec["stdout_max_total_bytes"]')&&s.stdout_max_total_bytes===2097152&&c.includes('require(not on_stdout or len(raw) <= 1024 * 1024'));
  check("complete reconstruction index retained without printing its whole body",c.includes('write("original233-raw-export-index.json"')&&!c.includes("print(json.dumps(export_index")&&c.includes('"index_identity": export_identity'));
  check("all original files linked once, no successful raw ZIP duplicate",c.includes('"original/original233/" + name, identity, link_original=True')&&c.includes('(out / "transport/original233.zip").unlink()')&&c.includes('del copied["transport/original233.zip"]')&&s.retention.successful_raw_zip_duplicate===false);
  check("original ZIP is retained before complete acquisition-status guard",c.indexOf("        retain_verified_zip(download)")<c.indexOf('download["status"] == "EXACT_ORIGINAL233_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"')&&c.includes("if not original_linked:\n            try:\n                retain_verified_zip(download)"));
  check("missing original final records are never synthesized",!c.includes('write("serotine90-thirteen-post220-streamed-')&&!f.includes('write_text("serotine90-thirteen-post220-streamed-')&&c.includes('"mathematical_acceptance_claim": False'));
  check("additional historical boundary receipt retained by authentic binding",equal(s.preserved_additional_receipts,["serotine90-thirteen-post220-streamed-host-boundary.json"])&&c.includes('all(name in verified_files for name in spec["preserved_additional_receipts"])'));
  check("DATA collector imports only current pinned DATA downloader",c.includes('fetch_path = packet / "fetch_original233.py"')&&c.includes('record(fetch_path.read_bytes())["computed_git_blob"] == FETCH_BLOB')&&c.includes('module_spec.loader.exec_module(authority)')&&!/authority\.(main|validate|restore|admit)\s*\(/.test(c)&&!c.includes("restore_inputs.py"));
  check("neither DATA helper invokes subprocess or native tools",!/\bsubprocess\b|\bos\.system\s*\(|\bexec\s*\(|\beval\s*\(/.test(f+c)&&!/\[\s*["'](?:lake|lean|lean4checker)["']/.test(f+c));
  check("DATA helpers have only ordinary stdlib imports",["fetch","collector"].every(k=>files[k].source.split("\n").filter(x=>/^(?:import|from) /.test(x)).every(x=>/^(?:import (?:base64|hashlib|importlib\.util|json|os|shutil|stat|sys|time|urllib\.(?:error|parse|request)|zipfile)|from pathlib import Path(?:, PurePosixPath)?)$/.test(x))));
  check("NULL manifest exact23 fields and helper pins",Object.keys(m).length===23&&m.base_commit===null&&m.helper_blobs["fetch_original233.py"]===files.fetch.git_blob&&m.helper_blobs["collect_original233.py"]===files.collector.git_blob&&m.specification_blob===files.spec.git_blob&&equal(m.original233,s.original));
  check("workflow full literal candidate matches manifest",w.includes("expected=json.loads(r'''"+JSON.stringify(m)+"''')")&&w.includes("manifest==expected and len(manifest)==23"));
  check("workflow only bound manifest and new active file allowed",w.includes("=={current_input,workflow}")&&w.includes("git('rev-parse','HEAD^')==base")&&w.includes("assert baseline==expected")&&w.includes("expected['base_commit']=None"));
  check("workflow exact clean-source and parser guards retained",w.includes("assert (root/workflow).read_bytes()==(packet/'workflow.yml').read_bytes()")&&w.includes("ast.parse(raw.decode('utf-8'),filename=name)")&&w.includes("'lean','tools','AGENTS.md','.github/workflows/verify.yml'"));
  check("distinct non-cancelling DATA concurrency",w.includes("group: p196-serotine90-original233-data-exact-source")&&w.includes("cancel-in-progress: false")&&!w.includes("cancel-in-progress: true"));
  check("read-only permissions and no native bootstrap",w.includes("contents: read")&&w.includes("actions: read")&&!/contents: write|actions: write|lake build|lean4checker|elan-init|tools\/verify\.py/.test(w));
  check("exact unchanged300second8GiB20minute bounds",w.includes("timeout-minutes: 20")&&w.split("timeout 300 python3 -B").length===3&&w.split("ulimit -v 8388608").length===3&&w.split("ulimit -t 300").length===3);
  check("always collect and upload complete hidden evidence",w.includes("- name: Retain the original once and export exact DATA records\n        if: always()")&&w.includes("- name: Upload original233 DATA custody\n        if: always()")&&w.includes("include-hidden-files: true")&&w.includes("if-no-files-found: error"));
  check("workflow exact recovery scope guards",w.includes("len(spec['exact_missing'])==61")&&w.includes("spec['expected_bound_payloads']==19995")&&w.includes("spec['expected_export_chunk_count']==800")&&w.includes("spec['expected_stdout_chunk_count']==24"));
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function encode(a){let out="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]||0)<<8)|(a[i+2]||0);out+=alphabet[(n>>>18)&63]+alphabet[(n>>>12)&63]+(i+1<a.length?alphabet[(n>>>6)&63]:"=")+(i+2<a.length?alphabet[n&63]:"=");}return out;}
  function decode(str){const out=[];for(let i=0;i<str.length;i+=4){const n=(alphabet.indexOf(str[i])<<18)|(alphabet.indexOf(str[i+1])<<12)|((str[i+2]==="="?0:alphabet.indexOf(str[i+2]))<<6)|(str[i+3]==="="?0:alphabet.indexOf(str[i+3]));out.push((n>>>16)&255);if(str[i+2]!=="=")out.push((n>>>8)&255);if(str[i+3]!=="=")out.push(n&255);}return out;}
  const sample=utf8('{"mtime_ns": 9223372036854775807, "label": "raw\\\\nbytes"}\r\n');
  check("lossless raw integer/newline base64 fixture",same(decode(encode(sample)),Array.from(sample))&&encode(sample)===encode(decode(encode(sample))));
  const chunkFixture=Array.from({length:49155},(_,i)=>(i*37)%256);
  const joined=[...decode(encode(chunkFixture.slice(0,49152))),...decode(encode(chunkFixture.slice(49152)))];
  check("exact49152-boundary reconstruction fixture",same(joined,chunkFixture)&&encode(chunkFixture.slice(0,49152)).length===65536);
  let maxLine=0,totalChunkStdout=0;
  const fake=n=>({bytes:n,sha256:"a".repeat(64),computed_git_blob:"b".repeat(40)});
  function pyJson(v){if(v===null)return"null";if(Array.isArray(v))return"["+v.map(pyJson).join(", ")+"]";if(typeof v==="object")return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+": "+pyJson(v[k])).join(", ")+"}";return JSON.stringify(v);}
  for(const [fileOrdinal,name] of s.export_members.entries()){
    if(!s.stdout_export_members.includes(name))continue;
    const pin=s.raw_receipt_pins[name];
    for(let offset=0,ordinal=0;offset<pin.bytes;offset+=49152,ordinal++){
      const count=Math.min(49152,pin.bytes-offset),encodedSize=4*Math.ceil(count/3);
      const line=pyJson({schema:"p196-original233-selected-raw-base64-chunk-v1",original_source_commit:s.original.source_commit,original_run_id:s.original.run_id,original_artifact_id:s.original.artifact.id,original_member:name,original_identity:pin,file_ordinal:fileOrdinal,chunk_ordinal:ordinal,offset,chunk_identity:fake(count),transport_identity:fake(encodedSize),encoding:"base64_text",data:"A".repeat(encodedSize),mathematical_acceptance_claim:false});
      maxLine=Math.max(maxLine,utf8(line).length+1);totalChunkStdout+=utf8(line).length+1;
    }
  }
  check("all24 stdout payload lines fit70001",maxLine<=70001,{maximum_line_bytes:maxLine,total_24_chunk_line_bytes:totalChunkStdout});
  check("bounded output retains ample non-chunk metadata budget",totalChunkStdout+250000<s.stdout_max_total_bytes,{available_after_chunk_lines:s.stdout_max_total_bytes-totalChunkStdout,reserved_non_chunk_bytes:250000});
  const validName=n=>typeof n==="string"&&n.length>0&&!n.includes("\0")&&!n.includes("\\")&&!n.startsWith("/")&&n.split("/").every(p=>p&&p!=="."&&p!==".."&&!p.includes(":"));
  check("traversal/symlink/path fixture policy",["../x","a/../x","/x","a//x","a\\x","a\u0000x","C:/x"].every(x=>!validName(x))&&validName("A/TARGET_CONSTANTS.py")&&validName("A/target_constants.py"));
  check("case aliases remain distinct inventory members",new Set(["A/TARGET_CONSTANTS.py","A/target_constants.py"]).size===2&&!f.includes(".lower()")&&!f.includes(".casefold()"));
  check("no original binary/data acquired or native source execution by author",input.execution.provider_acquisitions===0&&input.execution.python_runs===0&&input.execution.lean_runs===0&&input.execution.workflow_activations===0);
  return {schema:"p196-original233-data-source-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,summary:{files:5,stages,positions,original_payloads:19995,original_missing:61,complete_product_sets:5,complete_products:35,retained_raw_files:11,retained_raw_bytes:38956225,retained_raw_chunks:800,stdout_raw_files:8,stdout_raw_bytes:875361,stdout_raw_chunks:24,original_archive_acquisitions:0,python_runs:0,lean_runs:0,native_acceptance:false}};
}
