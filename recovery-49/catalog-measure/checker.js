return function review(H, sourceRaw, external) {
"use strict";
const EXPECTED={"measurement-helper":{"bytes":11594,"sha256":"62372222c5a1d62e010db879a8ea31d568f7c9ccc14d990e9b6eea2f06065e27","git_blob":"29895748bd535f03adcd73caa628dbe7d5002fd4"},"config-builder":{"bytes":2734,"sha256":"8b7dfe32d8182b8426899c2b4635a3d1f297301921aa82bcc59ea15df4b1574b","git_blob":"adc4fb8c26870ab2febb664aabd93bb7178ebf0c"},"prior-config":{"bytes":39729,"sha256":"9ffacdd8f5ae014b4ba265bd2b5919664bc712ccd87b187b34cdcae433822651","git_blob":"77c3d505206a629a9d8b6a012fad558460c447b8"},"measurement-config":{"bytes":29059,"sha256":"d7320285bf1aba573d9944b8d80491e35e5df493c08407b22f8933ecb70ad1c8","git_blob":"6a06430651caf886c3acd1df14a34e48fad5ee60"},"prior-workflow":{"bytes":14046,"sha256":"2324bfaaf54ea1f0666e5a1a30bfe6513102697a52bd7437b5f8b8acf7f17557","git_blob":"6ab005c44af0804bb8313f92b412f20dacd9208b"},"measurement-workflow":{"bytes":15970,"sha256":"8b3f155052e7b748751b2e8812a07ae2e6483bd6dbeba7b701d74a3a151d5c99","git_blob":"2c3dbc857f136125ce30cbf5e0cb15d42ecd1bcb"},"whole-correspondence":{"bytes":54889,"sha256":"8469e14a3e2d4d290ead251adce05c4c008f243d61ddb4af6c57d7cf23d9542d","git_blob":"5440c987f8f4a415835ffb381d03da4d885d56f7"},"complete-original-stderr":{"bytes":566,"sha256":"3a46fa6033c848b548b89f5cf8f9be9884592d64222b82ddfd2c5852d9fc05b4","git_blob":"8c881527a8b68eb3df2320dbad57d51a05f0b686"},"failure-observation":{"bytes":11403,"sha256":"1aa2201266795354b6161a053fe812d8093271868873d3149178cdd4c5dc68a7","git_blob":"5e477004ffbd089d7af37ae24edbe39cfa6949f5"},"original-LOG":{"bytes":589171,"sha256":"1872025a5794746863226cde75def2b6587413041ed98d0c9d87c03c3584cfa4","git_blob":"d949979dd8c4366a12e1ac934bc28f9a94e19072"},"literal-catalog":{"bytes":114588,"sha256":"1d0d653692899fbee4f288c494eec0b4751ac6d3661252db0045254cb36497c1","git_blob":"497a3c67661447e0249086468b7595fde5771f9d"},"literal-driver":{"bytes":13286,"sha256":"3a4620e05961ac4d16f2056eebeb14fcc05ca7f16996e33f3c93b74dc96eb97b","git_blob":"23c99d53bdc4fbd90c038a2b0ab6bfd387933e91"},"literal-runtime":{"bytes":23330,"sha256":"e7a102b55584d757827d0fbc6dce49d3340a94f6d8f456fa61e9c1e59ce15517","git_blob":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6"},"literal-generated-binder":{"bytes":12055,"sha256":"f49c8075441e1561a07962a459d8733d7f057af0a2181bd471fc00b4538ab383","git_blob":"5c1c9319a6a6f4c8eac796b0f02ac849125faabe"},"literal-CLI":{"bytes":32279,"sha256":"e89c27dbaea237022f09e59853ea0142816567e55c7281ad076a0a5c292078ec","git_blob":"ed337df838b73d2d7c177e2bf3c81e16c4382774"},"literal-publisher":{"bytes":45553,"sha256":"3d42eca2beb0176164fa840b3e997c8c83ca19fb459993d98f0be8923c431348","git_blob":"4a3a337579626b8f041baeb8fcfbe513253be108"}};
const S=JSON.parse(sourceRaw), raw={}, rows=[], models=[];
function check(ok,name){if(!ok)throw Error(name);rows.push(name);}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
check(S.schema==="p196.public-catalog-output-measurement.SOURCE.v1","source schema");
check(S.records.length===9&&S.external_records.length===7,"finite record domain");
for(const r of S.records){check(!Object.hasOwn(raw,r.role),"unique inline:"+r.role);check(typeof r.complete_utf8==="string","whole inline:"+r.role);check(same(H.pin(r.complete_utf8),r.identity)&&same(r.identity,EXPECTED[r.role]),"identity:"+r.role);raw[r.role]=r.complete_utf8;}
for(const r of S.external_records){check(!Object.hasOwn(raw,r.role),"unique external:"+r.role);check(typeof external[r.role]==="string","whole external:"+r.role);check(same(H.pin(external[r.role]),r.identity)&&same(r.identity,EXPECTED[r.role]),"identity:"+r.role);raw[r.role]=external[r.role];}
check(Object.keys(raw).length===16,"complete role domain");
const before=JSON.parse(raw["prior-config"]), after=JSON.parse(raw["measurement-config"]);
const made=new Function(raw["config-builder"])()(H,raw["prior-config"],raw["measurement-helper"]);
check(made===raw["measurement-config"],"exact configuration reproduction");
check(before.commands.length===39&&after.commands.length===6,"finite39 antecedent and6 diagnostic");
for(let i=0;i<5;i++)check(same(before.commands[i],after.commands[i]),"literal prerequisite:"+i);
check(after.commands[0].argv[4].includes("testsRun==108")&&after.commands[0].argv[4].includes("not result.skipped")&&after.commands[0].argv[4].includes("not result.expectedFailures"),"literal108 strict same-job gate");
check(after.commands[5].stage==="measure-exact-catalog-output-sizes"&&after.commands[5].critical===true,"only measure final selected command");
check(same(after.source_pins,before.source_pins)&&same(after.target,before.target),"all source inputs and target literal");
for(const [k,p]of Object.entries(before.control_pins))check(same(after.control_pins[k],p),"literal control:"+k);
check(Object.keys(after.control_pins).length===40&&same(after.control_pins.measure_catalog_output_sizes_py,undefined),"only one added control count");
check(same(after.control_pins["measure_catalog_output_sizes.py"],EXPECTED["measurement-helper"]),"exact new helper pin");
check(same(after.source_review.antecedent,before.source_review)&&after.source_review.Root_authority===null,"complete prior authority history with current authority null");
const pairs=JSON.parse(raw["whole-correspondence"]).pairs;
check(pairs.length===2,"two whole source pairs");
let spanCount=0;
for(const p of pairs){
 const b=raw[p.before_role],a=raw[p.after_role];
 check(same(H.pin(b),p.before)&&same(H.pin(a),p.after),"pair identities:"+p.role);
 let f=b,i=a;
 for(const s of [...p.spans].reverse()){check(f.slice(s.before_offset_utf16,s.before_offset_utf16+s.before.length)===s.before,"forward span:"+p.role+":"+spanCount);check(i.slice(s.after_offset_utf16,s.after_offset_utf16+s.after.length)===s.after,"inverse span:"+p.role+":"+spanCount);f=f.slice(0,s.before_offset_utf16)+s.after+f.slice(s.before_offset_utf16+s.before.length);i=i.slice(0,s.after_offset_utf16)+s.before+i.slice(s.after_offset_utf16+s.after.length);spanCount++;}
 check(f===a&&i===b,"complete forward and inverse:"+p.role);
}
const probe=raw["measurement-helper"],w=raw["measurement-workflow"],oldW=raw["prior-workflow"];
for(const token of ["BLOB_CAP = 100663296","MEASUREMENT_TOTAL_CAP = 2147483648","REPORT_CAP = 1048576","BLOCK = 65536",
 'resource.getrlimit(resource.RLIMIT_FSIZE) == (BLOB_CAP, BLOB_CAP)','resource.getrlimit(resource.RLIMIT_AS) == (8589934592,8589934592)',
 'resource.getrlimit(resource.RLIMIT_CPU) == (1200,1200)','resource.getrlimit(resource.RLIMIT_STACK) == (67108864,67108864)',
 "os.O_NOFOLLOW","Whole input unchanged during read",'len(rows) == 8','except (ValueError, zlib.error)',
 'outputs, summary = C.render()','tuple(outputs) == ORDER','Every generated file remains byte-identical',
 'memoryview(raw)[position:position + len(decoded)] == decoded','not decoder.unused_data','decoder.eof',
 'not decoder.unconsumed_tail','position == len(raw)','len(raw) <= REPORT_CAP','path.open("xb")',
 'file_pin(path.parent, path.name, expected)','P196_CATALOG_ALL_OUTPUT_SIZES','P196_CATALOG_LOSSLESS_SIZE',
 '"consumer_or_path_selected":False','traceback.format_exc()'])check(probe.includes(token),"probe guard:"+token);
for(const forbidden of ["C.main(","C.atomic_write(","os.replace(",".unlink(","subprocess.","requests.","urllib.","setrlimit("])check(!probe.includes(forbidden),"probe no direct mutation/network:"+forbidden);
check(probe.indexOf("P196_CATALOG_ALL_OUTPUT_SIZES")<probe.indexOf('compressed = C.deterministic_gzip(payload)'),"all14 sizes emitted before oversized compression");
const order=probe.match(/ORDER = \(([\s\S]*?)\n\)/)[1].match(/"[^"]+"/g).map(x=>JSON.parse(x));
check(order.length===14&&new Set(order).size===14,"complete14 unique output order");
check(order[0]==="docs/catalog/files.csv"&&order[1]==="docs/catalog/sources.json"&&order[13]==="docs/COMPUTATION_INDEX.md","exact render write boundaries");
for(const path of order)check(raw["literal-catalog"].includes("'"+path+"'"),"literal catalog output:"+path);
check(w.includes("contents: read")&&w.match(/persist-credentials: false/g).length===2,"ordinary read-only credentials");
check(!w.includes("secrets.")&&!w.includes("git push")&&!w.includes("contents: write"),"no publication token or remote write");
check(w.includes("'.github/public-p196-catalog-measurement/**'")&&w.includes("'.github/workflows/measure-public-p196-catalog.yml'"),"narrow diagnostic trigger");
check(!w.includes("      - '.github/public-p196-reconcile/**'"),"unrelated reconciliation pushes do not trigger measurement");
const selectLines=x=>x.split("\n").filter(l=>l.includes(' fetch --no-tags --depth=1 ')||l.includes("rev-parse '"));
check(same(selectLines(oldW),selectLines(w)),"all exact baseline and adopted-object fetch/assertions literal");
check(w.includes(EXPECTED["measurement-config"].sha256)&&w.includes(EXPECTED["measurement-helper"].sha256),"whole helper/config prechecks");
for(const token of ["if: always()","include-hidden-files: true","retention-days: 30","overwrite: false","compression-level: 6","Display bounded failure diagnostics","python3 -I -B -c 'import ast","len(result[\"commands\"]) == 15","len(before) == 20",'only_derived_manifest_changed'])check(w.includes(token),"workflow preservation:"+token);
check(w.includes('all(before[p] == after[p] for p in before if p != "docs/history/physical_migration.json")'),"all19 generated outputs remain literal");
const runs=w.split("        run: |\n").slice(1).map(x=>x.split("\n      - name:")[0]);
for(let i=0;i<runs.length;i++)check(runs[i].length<=21000,"run block bound:"+i);
check(raw["literal-driver"].includes("MAX_BLOB = 100663296")&&raw["literal-driver"].includes('"object_bytes":MAX_BLOB'),"literal driver96MiB");
check(raw["literal-runtime"].includes('(resource.RLIMIT_FSIZE, limits["object_bytes"])')&&raw["literal-runtime"].includes("resource.setrlimit(limit, (value, value))"),"exact inherited hard file limit");
check(raw["literal-CLI"].includes("MAX_BLOB = 100663296"),"CLI individual cap");
check(raw["literal-generated-binder"].includes('len(item["body"]) <= core.MAX_MANIFEST_BYTES'),"binder individual cap");
check(raw["literal-publisher"].includes("BLOB_CAP = 100663296"),"publisher individual cap");
const log=raw["original-LOG"].split("\n").map(x=>x.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z /,"")).join("\n");
check(log.includes(raw["complete-original-stderr"].trimEnd()),"complete original stderr byte join");
check(log.includes("Ran 1419 tests")&&log.includes("OSError: [Errno 27] File too large"),"original full-suite success and write failure retained");
const O=JSON.parse(raw["failure-observation"]);
check(O.original.phases.length===15&&O.original.phases.filter(x=>x.status==="FAILED").length===1,"complete original15 phase domain");
const actualPhases=log.split("\n").filter(x=>x.startsWith('{"cleanup_complete":')&&x.includes('"phase":')).map(x=>JSON.parse(x));
for(const p of O.original.phases)check(actualPhases.some(x=>same(x,p)),"original exact typed phase:"+p.phase);
check(O.exact_failure.failed_payload_path===null&&O.exact_failure.failed_payload_size===null,"unknown actual failed payload retained");
check(O.current_map.identity.bytes===97504440&&O.current_map.remaining_bytes===3158856,"exact existing map bound only");
check(log.includes(O.current_map.identity.git_blob)&&log.includes(O.current_map.identity.sha256),"original derived map identity joins");
check(S.proposal.changes.length===3&&S.proposal.changes.every(x=>x.kind==="A"&&x.mode==="100644"),"three additions only inert proposal");
for(const c of S.proposal.changes)check(Object.values(EXPECTED).some(x=>same(x,c.identity)),"whole proposed file:"+c.path);
check(S.proposal.actual_commit===null&&S.proposal.actual_tree===null&&S.proposal.Root_activation===null&&S.proposal.ref_writes===0,"actual and authority null");
check(S.actual.Python_models===null&&S.actual.required_Python_models===8&&S.actual.catalog_payload_sizes===null,"runtime outcomes explicitly pending");
function refusal(name,fn){let failed=false;try{fn();}catch(e){failed=true;}check(failed,"owned selector refusal:"+name);models.push({name,result:"REFUSED"});}
const make=new Function(raw["config-builder"])();
refusal("different-config-byte",()=>make(H,raw["prior-config"]+" ",probe));
refusal("different-helper-byte",()=>make(H,raw["prior-config"],probe+"\n"));
for(const n of [100663295,100663296,100663297]){
 const fit=n<=100663296;check(fit===(n<100663297),"unchanged arithmetic boundary:"+n);models.push({name:"file-limit-"+n,within_bound:fit,qualification:"Arithmetic model only; no payload is generated or Python invoked."});
}
return {schema:"p196.public-catalog-output-measurement.source-check.v1",status:"PASS_SOURCE_ONLY",
 SOURCE:H.pin(sourceRaw),conditions:rows.length,checks:rows,pairs:2,spans:spanCount,models,
 Python_models:null,actual_payload_sizes:null,original_endpoint_requests:0,ref_writes:0,
 qualification:"Whole source/config/workflow/inverse and exact original-log joins only. No actual Python or output-size result is claimed."};
};