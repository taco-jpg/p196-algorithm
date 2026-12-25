(I,H)=>{
const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(pass?{}:{detail})});
const bytes=s=>encodeURIComponent(s).replace(/%[0-9A-F]{2}/g,"x").length;
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b);
const occurrence=(s,v)=>{const a=[];let i=0;while((i=s.indexOf(v,i))>=0){a.push(i);i+=v.length;}return a;};
function transform(name,original,current,record){check(name+" parent hash",H(original)===record.parent_sha256);let s=original;const layers=[];for(const [i,o] of record.operations.entries()){const positions=occurrence(s,o.before);check(name+" operation "+i+" occurrences",positions.length===o.occurrences,{got:positions.length,want:o.occurrences});check(name+" operation "+i+" offsets",eq(positions,o.offsets_before));const changed=positions.map((p,j)=>p+j*(o.after.length-o.before.length));s=s.split(o.before).join(o.after);layers.push({...o,changed});}check(name+" exact forward",s===current);for(let i=layers.length-1;i>=0;i--){const o=layers[i];for(let j=o.changed.length-1;j>=0;j--){const p=o.changed[j];check(name+" inverse "+i+" occurrence "+j,s.slice(p,p+o.after.length)===o.after);s=s.slice(0,p)+o.before+s.slice(p+o.after.length);}}check(name+" exact inverse",s===original);}
const texts=I.texts;
transform("reader",I.parents["accepted_Z_failure_reader.py.txt"],texts["read_original_official.py"],JSON.parse(texts["source_derivation.json"]));
transform("workflow",I.parents["accepted_Z_failure_workflow.yml.txt"],texts["workflow.yml.draft"],JSON.parse(texts["workflow_derivation.json"]));
const pd=JSON.parse(texts["plan_derivation.json"]),originalPlan=JSON.parse(I.parents["accepted_Z_failure_plan.json"]),plan=JSON.parse(texts["plan.json"]);
check("plan original raw hash",H(I.parents["accepted_Z_failure_plan.json"])===pd.parent_sha256);
let v=JSON.parse(JSON.stringify(originalPlan));for(const [i,o] of pd.operations.entries()){let t=v;for(const k of o.path.slice(0,-1))t=t[k];const k=o.path.at(-1);check("plan op "+i+" prior presence",Object.hasOwn(t,k)===o.before_present);if(o.before_present)check("plan op "+i+" prior value",eq(t[k],o.before));if(o.after_present)t[k]=o.after;else delete t[k];}check("plan exact forward",eq(v,plan));
for(const [i,o] of [...pd.operations].reverse().entries()){let t=v;for(const k of o.path.slice(0,-1))t=t[k];const k=o.path.at(-1);check("plan inverse "+i+" present",Object.hasOwn(t,k)===o.after_present);if(o.after_present)check("plan inverse "+i+" value",eq(t[k],o.after));if(o.before_present)t[k]=o.before;else delete t[k];}check("plan exact inverse",eq(v,originalPlan));
const manifest=JSON.parse(texts["source_manifest.json"]),fileMap=new Map(I.files.map(x=>[x.path,x]));
check("44 exact package files",I.files.length===44&&fileMap.size===44);check("43 manifest rows",manifest.files.length===43&&manifest.payload_count===43);
for(const row of manifest.files){const file=fileMap.get(row.path);check("Git identity "+row.path,!!file&&file.sha===row.git_blob&&file.size===row.bytes);if(Object.hasOwn(texts,row.path)){check("raw SHA "+row.path,H(texts[row.path])===row.sha256);check("raw bytes "+row.path,bytes(texts[row.path])===row.bytes);}}
check("manifest excludes itself only",eq([...fileMap.keys()].filter(x=>x!=="source_manifest.json").sort(),manifest.files.map(x=>x.path).sort()));
const source=texts["read_original_official.py"],parentSource=I.parents["accepted_Z_failure_reader.py.txt"];
function body(s,n){const a=s.split("\n"),i=a.findIndex(l=>l.startsWith("def "+n+"(")||l.startsWith("class "+n+"(")||l.startsWith("class "+n+":"));if(i<0)throw Error("missing body "+n);let j=i+1;while(j<a.length&&(!a[j].trim()||/^\s/.test(a[j])))j++;return a.slice(i,j).join("\n").trimEnd();}
for(const row of JSON.parse(texts["source_derivation.json"]).original_parent_helpers_unchanged){const a=body(source,row.name),b=body(parentSource,row.name);check("unchanged helper "+row.name,a===b);const recorded = row.name==="request" ? source.slice(source.indexOf("def request("),source.indexOf("def blob(")).trimEnd() : a;check("helper hash "+row.name,H(recorded+"\n")===row.sha256);}
check("NoRedirect unchanged",body(source,"NoRedirect")===body(parentSource,"NoRedirect"));
const contract=I.contract;check("review status",contract.required_status==="PASS_PROFILE_STRENGTHENED_WITNESS_ORIGINAL_OFFICIAL_DIAGNOSTIC_REVIEW");
for(const [k,w] of Object.entries(contract.actual_expected_values)){if(k==="plan_sha256")check(k,H(texts["plan.json"])===w);else if(k==="reader_sha256")check(k,H(source)===w);else if(k==="workflow_sha256")check(k,H(texts["workflow.yml.draft"])===w);else check("contract "+k,eq(plan[k],w));}
check("exact observed commit",I.commit.sha==="3bee552847ab61f356cc600142194376f7f61195"&&eq(I.commit.parents.map(x=>x.sha),["b98642b9e86d6cfb77aacff12805881a22b829b2"]));
check("exact source scope",plan.module==="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness"&&plan.module_count===1&&plan.endpoint_count===1);
check("unknown report retained",plan.official_execution_report_sha256===null&&source.includes("REPORT_SHA = None"));
check("protection expectation unobserved",plan.expected_protection_entries===1537+164&&plan.protection_counts_are_expected_not_observed===true&&plan.actual_full_protection_map_validation===false);
check("no process or dynamic-code interfaces",!/^import .*\b(subprocess|importlib|runpy|ctypes|multiprocessing)\b/m.test(source)&&!/(^|[^A-Za-z_])(eval|exec|compile)\(/m.test(source));
check("all original preservation precedes diagnostic",source.indexOf("members, inventory = archive_members(")<source.indexOf("diagnostic = collect_original_diagnostic("));
check("single download call",occurrence(source,"download_original(archive)").length===1);check("single scan call",occurrence(source,"archive_members(archive, out, publication_cache)").length===2);
check("no success validator",!source.includes("def validate_success")&&!source.includes("PASS_ORIGINAL_OFFICIAL_VERIFICATION"));
check("all 18 reference names unique",plan.references.length===18&&new Set(plan.references.map(x=>x.path)).size===18&&eq(plan.references.map(x=>x.path).sort(),[...plan.required_reference_paths].sort()));
check("raw reference mappings",plan.references.every(x=>{const r=manifest.files.find(f=>f.path===x.path);return r&&r.sha256===x.sha256&&r.bytes===x.bytes;}));
return {schema:"p196-joint-original-failure-reader-root-source-validation-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,total:checks.length,failed:checks.filter(x=>!x.pass),proof_calls:0,archive_downloads:0,archive_scans:0,Python_AST:false};
}
