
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

function verifyOriginal192Exporter(input){
 const s=input.source,w=input.workflow,c=input.collector,f=input.fixtures,checks=[];
 const check=(name,p,detail)=>{checks.push({name,passed:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error(name);};
 const has=(a,...b)=>b.every(x=>a.includes(x));
 check("Exact source/workflow/collector identities",gitBlob(s)==="9748fce8b11b019eef3ec0f19d292a63d02ea0e3"&&gitBlob(w)==="ebc00705c120f6902572305e2fbd32e321802ad3"&&gitBlob(c)==="4a4a6db316a567c6f2524a0f610c416c8f60e87d");
 const prefix=s.match(/^PREFIX = "([^"]+)"$/m)[1],block=s.match(/SELECTED = \(([\s\S]*?)\)\nCHUNK_BYTES/)[1];
 const selected=block.split(",").map(x=>x.trim()).filter(Boolean).map(x=>x==="BINDING"?"artifact-bindings.json":x.startsWith("PREFIX + ")?prefix+JSON.parse(x.slice(9)):JSON.parse(x));
 check("Exact ten DATA paths",JSON.stringify(selected)===JSON.stringify(f.selected_paths)&&selected.length===10&&selected.every(x=>/\.(json|log)$/.test(x)));
 check("Paths confirmed against original collector",selected.slice(2).every(n=>c.includes('"'+n.slice(prefix.length+1)+'"'))&&has(c,'name = "'+prefix+'-" + suffix','manifest["workflow_path"], t.LEDGER','(out / "artifact-bindings.json").write_text'));
 check("Exact original producer identities",has(s,'"run_id": 51879520723','"job_id": 160395364662','"run_attempt": 1','"source_commit": "584578508a163f051f00c79f41dcfe42854330e6"','"artifact_id": 17885261653'));
 check("Exact original ZIP identity",has(s,'"archive_bytes": 1397815498','"archive_sha256": "e3cee3e363e509c4325924b84df736d2893ed31dd9d4030fc7b78f797d83e00d"'));
 check("Whole ZIP authenticated before member reads",s.indexOf('archive_identity["sha256"] == ORIGINAL["archive_sha256"]')<s.indexOf('with zipfile.ZipFile(archive_file, "r") as archive:')&&has(s,'before.st_size == ORIGINAL["archive_bytes"]','stable_stat(os.fstat(archive_file.fileno())) == stable_stat(before)'));
 check("ZIP traversal, duplicate and name guards",has(s,'info.orig_filename == info.filename','name not in seen','not name.startswith("/")','p not in ("", ".", "..")','unicodedata.normalize("NFC", name)'));
 check("ZIP type, encryption, compression and parent guards",has(s,'not (info.flag_bits & 1)','mode in (0, stat.S_IFREG, stat.S_IFDIR)','(zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)','"/".join(parts[:cut]) not in files'));
 check("ZIP inventory resource guards",has(s,'len(infos) <= MAX_ARCHIVE_MEMBERS','info.file_size <= MAX_ARCHIVE_MEMBER_BYTES','total_uncompressed <= MAX_ARCHIVE_TOTAL_BYTES','total_compressed <= ORIGINAL["archive_bytes"]'));
 check("Bounded exact-integer original binding parser",has(s,'info.file_size <= MAX_BINDING_BYTES','object_pairs_hook=unique_object','parse_int=int, parse_float=reject_json_number','parse_constant=reject_json_number'));
 check("Binding producer source/run/attempt authentication",has(s,'binding.get("source_commit") == ORIGINAL["source_commit"]','str(binding.get("run_id")) == str(ORIGINAL["run_id"])','str(binding.get("run_attempt")) == str(ORIGINAL["run_attempt"])'));
 check("Complete bound file inventory and sizes",has(s,'set(files) == set(records) | {BINDING} and BINDING not in records','type(record.get("bytes")) is int','record["bytes"] == files[name].file_size'));
 check("No unselected payload extraction",has(s,'for ordinal, name in enumerate(SELECTED):','export_member(archive, files[name], ordinal, staging,')&&(s.match(/archive\.open\(info, "r"\)/g)||[]).length===2&&!/\.(extract|extractall)\(/.test(s));
 check("Original raw JSON bytes are not reserialized",has(s,'raw = handle.read(wanted)','write_exact(staging / relative, raw)')&&!s.includes('json.dumps(binding')&&(s.match(/raw\.decode\("utf-8"\)/g)||[]).length===1);
 check("Selected CRC/size/SHA identities",has(s,'offset == size and (crc & 0xFFFFFFFF) == info.CRC','original_identity["sha256"] == original_record["sha256"]','original_identity["bytes"] == original_record["bytes"]'));
 check("8MiB raw chunks and exact offsets",has(s,'CHUNK_BYTES = 8 * 1024 * 1024','chunked = size > CHUNK_BYTES','wanted = min(CHUNK_BYTES, size - offset)','str(number).zfill(5)','part["offset"] == joined_count','len(raw) <= CHUNK_BYTES'));
 check("Per-part write/readback and whole reconstruction",has(s,'path.open("xb")','os.fsync(handle.fileno())','actual == identity_bytes(raw)','"computed_git_blob": joined_git.hexdigest()} == original_identity'));
 check("Unverified staging excluded from uploaded directory",has(s,'staging = work / "payload-staging"','out == work / "selected-data"','staging.rename(out / "payload")','manifest["unpublished_staging_is_not_exported"] = True'));
 check("Incomplete export and failure remain nonzero and explicit",has(s,'missing = [name for name in SELECTED if name not in files]','"DATA_ONLY_EXPORT_COMPLETE" if not missing else "DATA_ONLY_EXPORT_INCOMPLETE"','exit_code = 0 if not missing else 2','"DATA_ONLY_EXPORT_FAILED_CLOSED"'));
 check("No fabricated original acceptance",has(s,'"original_proof_or_acceptance_status_asserted": False','"proof_or_acceptance_status_asserted": False')&&!s.includes('binding["custody_errors"] == []')&&!s.includes('acceptance["status"]'));
 check("No payload/process/network execution in Python",!/^(?:import|from)\s+(?:subprocess|importlib|ctypes|requests|urllib)\b/m.test(s)&&!/\b(?:eval|exec|compile)\s*\(/.test(s)&&!/\bos\.(?:system|popen|exec\w*)\s*\(/.test(s));
 check("Manual-only first-attempt workflow",has(w,'on:\n  workflow_dispatch:',"github.run_attempt == '1'")&&!/\n\s*(?:push|schedule|pull_request):/.test(w)&&s.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 check("Read-only permissions and source pin before acquisition",has(w,'contents: read\n  actions: read','persist-credentials: false',"'9748fce8b11b019eef3ec0f19d292a63d02ea0e3'")&&!w.includes(': write')&&w.indexOf('id: preflight')<w.indexOf('id: download'));
 check("Isolated hosted storage",has(w,"RUNNER_ENVIRONMENT')=='github-hosted'","shutil.disk_usage(tmp).free>=8*1024**3","('/workspace/','/tmp/','/dev/shm/')"));
 check("One exact original artifact request and zero retries",(w.match(/\bcurl\b/g)||[]).length===1&&(w.match(/actions\/artifacts\/17885261653\/zip/g)||[]).length===1&&has(w,'--retry 0','--max-filesize 1397815498'));
 check("HTTPS-only redirects without trusted auth forwarding",has(w,"--proto '=https' --proto-redir '=https' --max-redirs 3")&&!w.includes('--location-trusted')&&!w.includes('--verbose')&&!w.includes('--dump-header'));
 check("Bounded time/memory/CPU",has(w,'timeout-minutes: 35','timeout 900 curl','--max-time 900','ulimit -v 2097152','ulimit -t 600','timeout 600 python3 -B'));
 check("No native/replay/compiler workflow commands",!/\b(?:lake|lean|lean4checker|gcc|clang)\b/.test(w)&&!w.includes('tools/verify.py')&&w.includes('original192-data-export/export_original192.py'));
 check("Exact CLI and failure provenance wiring",has(w,'"$RUNNER_TEMP/p196-original192-data-export/original.zip"','"$RUNNER_TEMP/p196-original192-data-export/selected-data"',"always() && steps.preflight.outcome == 'success'",'ORIGINAL192_DOWNLOAD_OUTCOME: ${{ steps.download.outcome }}'));
 check("Only selected-data artifact uploaded",has(w,'path: ${{ runner.temp }}/p196-original192-data-export/selected-data','include-hidden-files: true','if-no-files-found: error'));
 function valid(n,d){if(typeof n!=="string"||n.length===0||n.length>4096||n!==n.normalize("NFC")||/[\\:]/.test(n)||[...n].some(c=>c.codePointAt(0)<32||c.codePointAt(0)===127)||n.startsWith("/"))return false;const p=d?n.slice(0,-1):n;return !!p&&!p.endsWith("/")&&p.split("/").every(x=>x!==""&&x!=="."&&x!=="..");}
 const paths=f.path_cases.map(([name,directory,allowed],i)=>{const actual=valid(name,directory);check("Path-policy fixture "+i,actual===allowed,{name,directory,allowed,actual});return{name,directory,allowed,actual};});
 const chunks=f.chunk_sizes.map(size=>{const n=Math.max(1,Math.ceil(size/8388608)),parts=[];let offset=0;for(let i=0;i<n;i++){const bytes=Math.min(8388608,size-offset);parts.push({ordinal:i,offset,bytes});offset+=bytes;}check("Chunk boundary "+size,offset===size&&parts.every(p=>p.bytes>=0&&p.bytes<=8388608)&&((size>8388608)===(n>1)),{size,parts});return{size,parts};});
 const raw=utf8(f.raw_integer_sample),parts=[];for(let i=0;i<raw.length;i+=7)parts.push(raw.slice(i,i+7));
 check("Large-integer UTF8/CRLF sample reconstructs byte-exact",JSON.stringify(parts.flat())===JSON.stringify(raw)&&f.raw_integer_sample.includes("18446744073709551615")&&f.raw_integer_sample.endsWith("\r\n"),{bytes:raw.length,parts:parts.length,git_blob:gitBlob(f.raw_integer_sample)});
 return{schema:"p196-original192-data-exporter-author-static-review-v1",status:"PASS_SOURCE_ONLY_NOT_EXECUTED",check_count:checks.length,checks,selected_paths:selected,path_fixtures:paths,chunk_fixtures:chunks,source_git_blob:gitBlob(s),workflow_git_blob:gitBlob(w),collector_git_blob:gitBlob(c),limits:{Python:0,workflow:0,native:0,provider_artifact_requests:0,provider_logs:0,ref_changes:0,original_archive_bytes_acquired:0}};
}
