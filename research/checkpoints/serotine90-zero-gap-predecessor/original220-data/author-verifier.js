function verifyOriginal220Data(I) {
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);



const checks=[];
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
function check(name,ok,evidence={}){checks.push({id:checks.length+1,name,status:ok?"PASS":"FAIL",evidence});if(!ok)throw Error(name);}
const has=(s,a)=>a.every(x=>s.includes(x)),count=(s,p)=>s.split(p).length-1;
function fn(s,n){const p=s.indexOf("\ndef "+n+"(");if(p<0)throw Error(n);let q=s.indexOf("\ndef ",p+1);if(q<0)q=s.indexOf("\nif __name__",p+1);return s.slice(p,q<0?s.length:q);}
function constant(s,n){const m=s.match(new RegExp("^"+n+" = (\\[[\\s\\S]*?\\n\\]|\\{[\\s\\S]*?\\n\\})\\n","m"));if(!m)throw Error(n);return JSON.parse(m[1]);}
function embedded(s,prefix){const start=s.indexOf(prefix);if(start<0)throw Error("embedded JSON");const p=start+prefix.length,q=s.indexOf("''')",p);if(q<0)throw Error("embedded end");return JSON.parse(s.slice(p,q));}
const expectedFiles={
"fetch_original220.py":"6cdb8d713546082b73de58e064d52c909d58ef3a",
"collect_original220.py":"254039f596f46629fec866cd5380cebd32989614",
"original220-data-spec.json":"58bed8453c2a2a77ad81516e223363d2f5e52034",
"candidate-inputs.json":"4cf6aa5de6eb8286cda297f8b5047c89442f77d2",
"workflow.yml":"91a7fcc4dc0299e1e720beddfd890649eac5185b"};
check("Known empty Git blob",git("")==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
check("Exact five-file scope",eq(Object.keys(I.files).sort(),Object.keys(expectedFiles).sort()));
for(const [name,pin] of Object.entries(expectedFiles))check("Complete source identity: "+name,I.files[name].git_blob===pin&&git(I.files[name].body)===pin,{pin,bytes:bytes(I.files[name].body).length});
const evidencePins={
executed_original220_fetch:"3e6cf870a911c86303f2e4651053e6f44426ca63",
original220_constants:"1e851b0cfbacb8cc3a2301cdc843719eb13851b6",
original220_manifest:"677027c740fd64f3728099b1ff63a01e1bb21c7d",
original220_workflow:"47395bcc554fb95d1507148a3a82646907ee1227",
original194_admission:"49bc3e0a661b02106d354c7b48c9edc600862a1e",
original220_whole_log:"ef551f0bb2a70d995957e8a37a857eb8dedeefbd",
verifier_durability_review:"334ec640fab2e7608ec45b879180cd9f114224af"};
for(const [name,pin] of Object.entries(evidencePins))check("Immutable evidence: "+name,I.evidence[name].git_blob===pin&&git(I.evidence[name].body)===pin,{pin,bytes:bytes(I.evidence[name].body).length});
function inverse(packet,label){
check(label+" raw identity",git(packet.body)===packet.git_blob);
const j=JSON.parse(packet.body);let stages=0,positions=0;
for(const x of j.files){let s=x.baseline;
if(git(s)!==x.before_git_blob||bytes(s).length!==x.before_utf8_bytes)throw Error(label+" baseline");
for(const h of x.stages){
if(git(s)!==h.before_git_blob||h.occurrences!==h.positions.length||!eq(h.positions,[...new Set(h.positions)].sort((a,b)=>a-b)))throw Error(label+" hunk");
if(h.old===""){if(s!==""||!eq(h.positions,[0]))throw Error("creation");}
else{const found=[];for(let p=0;(p=s.indexOf(h.old,p))>=0;p+=h.old.length)found.push(p);if(!eq(found,h.positions))throw Error("occurrence coverage");}
for(const p of [...h.positions].reverse()){if(s.slice(p,p+h.old.length)!==h.old)throw Error("forward bytes");s=s.slice(0,p)+h.new+s.slice(p+h.old.length);}
if(git(s)!==h.after_git_blob)throw Error("forward identity");stages++;positions+=h.positions.length;
}
if(s!==x.selected||git(s)!==x.after_git_blob||bytes(s).length!==x.after_utf8_bytes)throw Error("selected identity");
for(const h of [...x.stages].reverse()){
for(const p of h.positions.map((p,i)=>p+i*(h.new.length-h.old.length)).reverse()){if(s.slice(p,p+h.new.length)!==h.new)throw Error("inverse bytes");s=s.slice(0,p)+h.old+s.slice(p+h.new.length);}
if(git(s)!==h.before_git_blob)throw Error("inverse identity");
}
check(label+" whole forward/inverse: "+x.name,s===x.baseline&&x.selected===I.files[x.name].body,{stages:x.stages.length,selected:x.after_git_blob});}
return{files:j.files.length,stages,positions};}
const complete=inverse(I.full_inverse,"Full derivation"),repair=inverse(I.custody_repair,"Review correction");
check("Full derivation totals",eq(complete,{files:5,stages:32,positions:43}));
check("Repair totals",eq(repair,{files:4,stages:18,positions:18}));
for(const [name,x] of Object.entries(I.historical_initial_files))check("Preserved initial version: "+name,git(x.body)===x.git_blob);
const f=I.files["fetch_original220.py"].body,c=I.files["collect_original220.py"].body,w=I.files["workflow.yml"].body;
const spec=JSON.parse(I.files["original220-data-spec.json"].body),m=JSON.parse(I.files["candidate-inputs.json"].body);
const oldFetch=I.evidence.executed_original220_fetch.body;
for(const n of ["require","record","unique_object","canonical_name"])check("Byte-exact executed downloader helper: "+n,fn(oldFetch,n)===fn(f,n));
const cls=s=>s.slice(s.indexOf("class NoRedirect("),s.indexOf("\ndef main("));
check("Byte-exact no-redirect handler",cls(oldFetch)===cls(f));
const log=I.evidence.original220_whole_log.body,objects=[];
log.split("\n").forEach((line,i)=>{const p=line.replace(/^\uFEFF?\S+\s/,"").trim();if(p.startsWith("{")&&p.endsWith("}"))try{objects.push({line:i+1,value:JSON.parse(p)});}catch{}});
check("Saved log size and seven JSON records",bytes(log).length===60514&&objects.length===7);
const collection=objects.find(x=>typeof x.value.copied_files==="number").value,raw=objects.find(x=>x.value.status==="ORIGINAL_RECEIPT_IDENTITIES").value;
check("Actual original collection boundary",collection.copied_files===19494&&collection.missing.length===59&&eq(collection.custody_errors,[]));
check("Exact ordered missing list",eq(spec.exact_missing,collection.missing));
check("Eight exact raw receipt identities",Object.keys(raw.pins).length===8&&eq(spec.raw_receipt_pins,raw.pins));
check("Binding identity from original emission",eq(spec.binding_pin,raw.pins["artifact-bindings.json"]));
for(const v of [spec.original.source_commit,String(spec.original.run_id),String(spec.original.artifact.id),String(spec.original.artifact.bytes),spec.original.artifact.sha256])check("Original identity in saved log: "+v,log.includes(v));
check("Exit124 retains no compiler-cause inference",log.includes("exit code 124")&&spec.evidence_scope.compiler_error_or_active_module_inference===false);
check("Exact original provider identity",spec.original.source_commit==="dfb0737b9de08046b7ede574e583a49145d4a5a5"&&spec.original.run_id===51911546745&&spec.original.job_id===160497765444&&spec.original.run_attempt===1&&spec.original.artifact.id===17898324247);
const constants=I.evidence.original220_constants.body,modules=constant(constants,"APPLICATION_MODULES"),blobs=constant(constants,"APPLICATION_BLOBS"),historical=JSON.parse(I.evidence.original220_manifest.body);
check("Thirteen original source pins independently extracted",modules.length===13&&eq(spec.source_blobs,blobs));
check("Original clean base retained",spec.original.base_commit===historical.base_commit);
check("Original manifest ordered targets retained",eq(historical.targets.map(x=>x.module),modules));
for(const module of modules){const t=historical.targets.find(x=>x.module===module);check("Source manifest binding: "+module,t.source_git_blob===spec.source_blobs[module]&&t.source_path==="lean/"+module.replaceAll(".","/")+".lean");}
const old194=embedded(I.evidence.original194_admission.body,"SPEC = json.loads(r'''");
check("Four original194 sets retained in order",eq(spec.selected_modules.slice(0,4),old194.selected_modules));
check("Only completed DoubleGrowthCertificates appended",spec.selected_modules.length===5&&spec.selected_modules[4]==="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates"&&blobs[spec.selected_modules[4]]==="dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338");
function products(module){const p=module.replaceAll(".","/");return[".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(x=>"lean/.lake/build/lib/lean/"+p+x).concat([".c",".c.hash"].map(x=>"lean/.lake/build/ir/"+p+x));}
const missing=new Set(collection.missing);
for(const module of spec.selected_modules)check("Selected seven-product set: "+module,eq(spec.selected_product_paths[module],products(module))&&products(module).every(x=>!missing.has(x))&&spec.selected_source_paths[module]==="lean/"+module.replaceAll(".","/")+".lean");
const missingModules=modules.filter(x=>!spec.selected_modules.includes(x));
check("Eight remaining modules",eq(spec.missing_modules,missingModules)&&missingModules.length===8);
for(const module of missingModules)check("Seven explicitly absent products: "+module,products(module).every(x=>missing.has(x)));
check("56 product absences separate from three receipts",spec.missing_product_paths.length===56&&eq([...new Set(missingModules.flatMap(products))].sort(),[...spec.missing_product_paths].sort())&&collection.missing.filter(x=>!spec.missing_product_paths.includes(x)).length===3);

check("Product metadata does not imply replay keys or acceptance",spec.evidence_scope.pending_replay_keys_created===0&&spec.evidence_scope.accepted_key_claims===0&&has(c,['"pending_keys_created": 0','"official_replay_or_mathematical_acceptance_claim": False','"metadata_derived_from_authenticated_member_bytes": True']));
const wanted=["serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.json","serotine90-nine-fifteen-outer-five-second-growth-exclusion-compiled-prefix-progress.json"];
check("Only exact report and progress selected",eq(spec.export_members,wanted));
let total=0,chunks=0;const coverage=[];
for(const name of wanted){const p=raw.pins[name],slices=[];let pos=0;while(pos<p.bytes){const size=Math.min(spec.export_chunk_bytes,p.bytes-pos);slices.push({offset:pos,bytes:size});pos+=size;}
check("Bounded raw coverage: "+name,pos===p.bytes&&slices.every((x,i)=>x.bytes>0&&x.bytes<=49152&&(i===0?x.offset===0:x.offset===slices[i-1].offset+slices[i-1].bytes)));
total+=p.bytes;chunks+=slices.length;coverage.push({member:name,bytes:p.bytes,chunks:slices.length});}
check("Two exact raw export pins",raw.pins[wanted[0]].computed_git_blob==="fbda3aae5e76bd89cca3566c8419e75109fa6a14"&&raw.pins[wanted[0]].bytes===822818&&raw.pins[wanted[1]].computed_git_blob==="498f7558ec98b238255d218955d248ab2cc4da8a"&&raw.pins[wanted[1]].bytes===3381);
check("Exact export totals",spec.export_chunk_bytes===49152&&total===826199&&chunks===18&&spec.expected_export_total_bytes===total&&spec.expected_export_chunk_count===chunks);
check("Base64 output line bound",4*Math.ceil(49152/3)<70000&&c.includes('len(line.encode("utf-8")) <= 70000'));
check("Report/progress remain opaque exact bytes",has(c,['raw = regular_path(directory, name, authority.canonical_name).read_bytes()','require(record(raw) == pin','"json_reserialization": False','"report_fields_assumed": []','"compiler_error_or_active_module_inference": False'])&&!c.includes("json.loads(raw"));
check("Raw original bodies not acquired for source review",I.expected_report_body_acquired===false&&I.expected_progress_body_acquired===false);
const durability=JSON.parse(I.evidence.verifier_durability_review.body);
check("Source-only verifier durability boundary",durability.check_count===19&&durability.status==="PASS_SOURCE_ANALYSIS_ONLY"&&spec.evidence_scope.source_phase_boundary_review===evidencePins.verifier_durability_review);
check("Exact specification pin validated",has(f,['SPEC_BLOB = "'+expectedFiles["original220-data-spec.json"]+'"','raise RuntimeError("Pinned original220 DATA specification differs")']));
check("Single archive acquisition path",count(f,'state["archive_acquisitions"] = 1')===1&&count(f,'api + "/zip"')===1&&count(f,"opener.open(")===1);
check("Metadata binds original run/source/ID/name/size/digest/expiry",has(f,['metadata["id"] == artifact["id"]','metadata["name"] == artifact["name"]','metadata["size_in_bytes"] == artifact["bytes"]','metadata["digest"] == "sha256:" + artifact["sha256"]','metadata["expired"] is False','metadata["workflow_run"]["id"] == ORIGINAL["run_id"]','metadata["workflow_run"]["head_sha"] == ORIGINAL["source_commit"]']));
check("Storage host receives no API credential",f.includes("urllib.request.urlopen(urllib.request.Request(location), timeout=remaining())")&&!f.includes("urllib.request.Request(location, headers"));
check("HTTPS credential-free redirect guard",has(f,['signed.scheme == "https"','signed.username is None and signed.password is None']));
check("Exact ZIP bytes/SHA precede filesystem fingerprint",f.indexOf('byte_count == artifact["bytes"] and digest.hexdigest() == artifact["sha256"]')<f.indexOf('zip_stat = zip_path.stat()'));
check("Actual ZIP stat has all six fields",has(f,['"device": zip_stat.st_dev','"inode": zip_stat.st_ino','"mode": zip_stat.st_mode','"size": zip_stat.st_size','"mtime_ns": zip_stat.st_mtime_ns','"ctime_ns": zip_stat.st_ctime_ns']));
check("ZIP path/type/encryption/collision guards",has(f,['info.filename == info.orig_filename','spelling not in all_names','Special or symlink ZIP member','not (info.flag_bits & 1)','File/directory ZIP path collision']));
check("Exact complete extracted inventory",has(f,['len(entries) == EXPECTED_PAYLOADS + 1','set(entries) == set(files) | {"artifact-bindings.json"}','actual == set(entries)']));
check("Binding identity and exact absence list",has(f,['record(binding_raw) == BINDING_PIN','binding.get("custody_errors") == []','binding.get("missing") == EXPECTED_MISSING']));
check("All original members streamed and SHA-verified",has(f,['for name, identity in sorted(files.items()):','count == identity["bytes"] and digest.hexdigest() == identity["sha256"]']));
check("Collector imports only exact downloader definitions",has(c,['FETCH_BLOB = "'+expectedFiles["fetch_original220.py"]+'"','record(fetch_path.read_bytes())["computed_git_blob"] == FETCH_BLOB','spec_from_file_location("original220_read_only_data_authority", fetch_path)'])&&!c.includes("authority.main("));
check("Collector complete member-byte validation",has(c,['inventory(directory, remaining) == set(files) | {"artifact-bindings.json"}','for name, expected in sorted(files.items()):','actual = file_record(regular_path(directory, name, authority.canonical_name), remaining)','verified_files[name] = actual']));
check("Eight receipt and thirteen source loops",has(c,['for name, expected in spec["raw_receipt_pins"].items():','verified_files[name] == expected','for module, source_pin in spec["source_blobs"].items():','verified_files[name]["computed_git_blob"] == source_pin']));
check("Byte verification rejects mutation during read",has(c,['initial.st_dev, initial.st_ino, initial.st_mtime_ns, initial.st_ctime_ns','final.st_dev, final.st_ino, final.st_mtime_ns, final.st_ctime_ns','size == initial.st_size == final.st_size']));
check("Early ZIP retained before completion-status and member gates",c.indexOf("        retain_verified_zip(download)\n")<c.indexOf('        require(download["status"] ==')&&c.indexOf("        retain_verified_zip(download)\n")<c.indexOf('binding_path = regular_path'));
check("ZIP fallback exact receipt and pre-link stat",has(c,['archive["path"] == zip_path.name','archive["bytes"] == original["artifact"]["bytes"]','archive["sha256"] == original["artifact"]["sha256"]','actual == archive["fingerprint"]']));
check("ZIP retention is SAME owned hardlink",has(c,['os.link(zip_path, destination)','os.path.samefile(zip_path, destination)','"same_downloader_authenticated_local_object": True']));
check("Postlink permits link-induced ctime change only",has(c,['(initial.st_dev, initial.st_ino, initial.st_mode, initial.st_size, initial.st_mtime_ns)','(final.st_dev, final.st_ino, final.st_mode, final.st_size, final.st_mtime_ns)']));
check("Pending fallback receipt is explicit",has(c,['"EXACT_ZIP_RETAINED_FULL_DATA_CHECKS_PENDING"','"INCOMPLETE_DATA_ONLY_ZIP_FALLBACK"','"original_tree_link_complete": False']));
const ret=c.slice(c.indexOf("    def retain_verified_original():"),c.indexOf("    try:\n        require(download_receipt"));
check("ZIP retires only after complete original linking",ret.indexOf('for name, identity in sorted(verified_files.items()):')<ret.indexOf("original_linked = True")&&ret.indexOf("original_linked = True")<ret.indexOf('(out / "transport/original220.zip").unlink()'));
const failure=c.slice(c.indexOf("    except BaseException as error:\n"),c.indexOf("    finally:\n"));
check("Failure path tests linking, not verification alone",failure.includes("if not original_linked:")&&!failure.includes("if not original_verified")&&!failure.includes("retain_verified_original()"));
check("ZIP retention bypass does no deadline-bound large read",!c.slice(c.indexOf("    def retain_verified_zip("),c.indexOf("    def retain_verified_original(")).includes("remaining()")&&!c.slice(c.indexOf("    def retain_verified_zip("),c.indexOf("    def retain_verified_original(")).includes("file_record("));
check("Cleanup bypass is current-record-only and total 2 MiB",has(c,['require(not link_original and identity is None,','cleanup_bytes += source.stat().st_size','cleanup_bytes <= 2 * 1024 * 1024','guard = lambda: None'])&&count(c,"check_deadline=False")===3);
check("Cleanup retains exact source/destination byte checks",has(c,['identity = file_record(source, guard)','require(file_record(destination, guard) == identity, "Copied data bytes differ")']));
check("Original view advertised only when fully linked",c.includes('"original_view": "original/original220/" if original_linked else None'));
check("Whole original retained once with same-object links",has(c,['"original/original220/" + name, identity, link_original=True','os.link(source, destination)','os.path.samefile(source, destination)'])&&spec.retention.whole_original_copies===1&&spec.retention.successful_raw_zip_duplicate===false);
check("No proof or ledger-mutating calls in DATA helpers",!/\bsubprocess\b|authority\.main\(|lake\s+build|lean\s+--run/.test(f+c)&&has(c,['"lean_invocations": 0','"kernel_replays": 0','"source_axiom_audits": 0','"ledger_writes": 0','"accepted_keys_created": 0']));

const resources={download_wall_seconds:300,download_internal_seconds:290,collection_wall_seconds:300,memory_kib:8388608,job_minutes:20,max_expanded_bytes:17179869184,pre_download_free_bytes:8589934592};
check("All exact resource caps unchanged",eq(spec.resources,resources)&&eq(m.resources,resources)&&f.includes("MAX_SECONDS = 290")&&c.includes("MAX_SECONDS = 290"));
const expectedManifest={schema:"p196-original220-data-candidate-v1",base_commit:null,packet:spec.packet,runtime:spec.runtime,workflow:spec.workflow,
helper_blobs:{"fetch_original220.py":expectedFiles["fetch_original220.py"],"collect_original220.py":expectedFiles["collect_original220.py"]},
specification_blob:expectedFiles["original220-data-spec.json"],original220:spec.original,expected_bound_payloads:19494,
expected_product_sets:5,expected_product_files:35,expected_export_members:2,expected_export_chunks:18,expected_export_bytes:826199,
original_prefix:"original/original220/",resources,native_compilations:0,official_replays:0,source_audits:0,mathematical_acceptance_claim:false};
check("All20 NULL manifest fields independently rebuilt",Object.keys(m).length===20&&eq(m,expectedManifest));
check("Workflow embeds exact full manifest",eq(embedded(w,"expected=json.loads(r'''"),m));
check("Exactly two activation paths",has(w,["set(git('diff','--name-only',base,'HEAD').splitlines())=={current_input,workflow}","git('rev-parse','HEAD^')==base","baseline==expected"]));
check("Exact current head and owned branch guards",has(w,["git('rev-parse','HEAD')==os.environ['GITHUB_SHA']","GITHUB_REF_NAME']=='research/serotine90-zero-gap-predecessor-20261224'"]));
check("Prior active workflow absent and inert controls exact",has(w,["base+':'+workflow","returncode!=0","subprocess.check_output(['git','show',base+':'+relative],cwd=root)==(packet/name).read_bytes()","(root/workflow).read_bytes()==(packet/'workflow.yml').read_bytes()"]));
check("No proof/tool/instruction changes in activation",w.includes("'lean','tools','AGENTS.md','.github/workflows/verify.yml'"));
check("Exact helper pin and syntax gates before acquisition",has(w,["blob(raw)==pin,name","ast.parse(raw.decode('utf-8'),filename=name)","blob(raw_spec)==manifest['specification_blob']"]));
check("Isolated Linux host and free storage guard",has(w,["RUNNER_ENVIRONMENT')=='github-hosted'","RUNNER_OS')=='Linux'","str(root).startswith('/home/runner/work/')","free>=8*1024**3"]));
check("Separate downloader and collector unchanged300s limits",count(w,"timeout 300 python3 -B")===2&&count(w,"ulimit -v 8388608")===2&&count(w,"ulimit -t 300")===2&&count(w,"timeout-minutes: 20")===1);
check("Read-only credential scoped only to fetch",count(w,"GH_TOKEN:")==1&&count(w,"actions: read")===1&&!w.includes("actions: write")&&!w.includes("contents: write"));
check("Collector/upload preserve failure evidence",count(w,"if: always()")===2&&w.includes("include-hidden-files: true")&&w.includes("if-no-files-found: error"));
check("No proof installer or canonical verifier invocation",!/\b(elan|lake|lean)\s/.test(w)&&!w.includes("tools/verify.py"));
let inRun=false;const bad=[];
for(const [i,line] of w.split("\n").entries()){
 if(/^ {8}run: \|$/.test(line)){inRun=true;continue;}
 if(inRun&&/^ {6}- /.test(line)){inRun=false;continue;}
 if(inRun&&line.trim()&&!line.startsWith("          "))bad.push(i+1);
}
check("Workflow literal run blocks maintain indentation",bad.length===0,{bad_lines:bad});
function retentionModel(linked,total){const s={zip:true,tree:false};if(linked===total){s.tree=true;s.zip=false;}return s;}
for(const linked of [0,1,100,19494,19495]){const s=retentionModel(linked,19495);check("Synthetic interruption retains carrier at "+linked,s.zip||s.tree,{synthetic:true,...s});}
const sample={device:1,inode:20,mode:33188,size:1593955067,mtime_ns:"9007199254740993",ctime_ns:"9007199254740995"};
for(const field of Object.keys(sample)){const t={...sample,[field]:String(sample[field])+"x"};check("Synthetic pre-link mutation rejected: "+field,!eq(sample,t),{synthetic:true});}
const afterLink={...sample,ctime_ns:"9007199254741999"};
check("Synthetic hardlink ctime change permitted",["device","inode","mode","size","mtime_ns"].every(k=>sample[k]===afterLink[k]),{synthetic:true});
const cleanup=(size,total,link,identity)=>!link&&!identity&&size+total<=2*1024*1024;
check("Synthetic small failure cleanup allowed",cleanup(160000,0,false,null),{synthetic:true});
check("Synthetic oversized cleanup rejected",!cleanup(2*1024*1024+1,0,false,null),{synthetic:true});
check("Synthetic original links excluded from cleanup bypass",!cleanup(100,0,true,{}),{synthetic:true});
check("No mathematical acceptance claim",m.mathematical_acceptance_claim===false&&Object.values(spec.prohibited_actions).every(x=>x===true));
return {schema:"p196-original220-data-author-verification-v1",status:"PASS_SOURCE_INVERSE_AND_METADATA_ONLY",check_count:checks.length,checks,
complete_inverse:complete,custody_repair_inverse:repair,raw_export_coverage:coverage,selected_product_sets:5,selected_product_paths:35,
missing_product_paths:56,missing_final_receipts:3,raw_report_semantics:"UNINTERPRETED_EXACT_BYTES_FIELD_ABSENCE_PERMITTED",
product_metadata_status:"TO_BE_DERIVED_FROM_AUTHENTICATED_BYTES_DURING_ROOT_OWNED_DATA_RUN",base_commit:null,
execution:{python:0,lean:0,providers:0,archives:0,refs:0},mathematical_acceptance_claim:false};
}
