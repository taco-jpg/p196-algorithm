return function(H,inputRaw,rawByRole){
const input=JSON.parse(inputRaw),checks=[];function need(v,l){if(!v)throw Error(l);checks.push(l);}
const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
const same=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
need(input.schema==="p196.fresh-common03-diagnostic.independent-input.v1"&&input.source_only===true,"Exact source-only INPUT");
need(same(Object.keys(input.roles).sort(),Object.keys(rawByRole).sort()),"Complete seven whole source inputs");
for(const[k,p]of Object.entries(input.roles))need(same(H.pin(rawByRole[k]),p),"Whole source "+k);
const pair=JSON.parse(rawByRole.pair),before=rawByRole.before_workflow,after=rawByRole.after_workflow;
need(pair.schema==="p196.exact-read-only-diagnostic-source-pair.v1"&&pair.spans.length===50,"Exact fifty sequential spans");
need(same(pair.before,H.pin(before))&&same(pair.after,H.pin(after)),"Whole pair endpoints");
let body=before;
for(let n=0;n<pair.spans.length;n++){const s=pair.spans[n];need(Number.isSafeInteger(s.at)&&s.at>=0&&body.slice(s.at,s.at+s.before.length)===s.before,"Forward exact span "+n);body=body.slice(0,s.at)+s.after+body.slice(s.at+s.before.length);}
need(body===after,"Whole forward source");
for(let n=pair.spans.length-1;n>=0;n--){const s=pair.spans[n];need(body.slice(s.at,s.at+s.after.length)===s.after,"Inverse exact span "+n);body=body.slice(0,s.at)+s.before+body.slice(s.at+s.after.length);}
need(body===before,"Whole original inverse");
const line=prefix=>{const row=after.split("\n").find(x=>x.trim().startsWith(prefix));need(typeof row==="string","Exact source binding "+prefix);return JSON.parse(row.trim().slice(prefix.length));};
const activation=line("activation="),scope=line("scope="),wanted=line("wanted=");
need(same(activation.parent,{commit:"332de394167204bb5cbd02ff24960528d01563eb",tree:"2d8f693d953fab3ebc5656eda48b90ee0bdf8734"}),"Current exact Root parent");
need(activation.ref==="refs/heads/organization/synthetic-migration-fixtures-01"
 &&activation.workflow_path===".github/workflows/inspect-public-p196-fresh-common03-failure.yml"
 &&activation.workflow_name==="Inspect exact fresh common03 failure"&&activation.job==="inspect"
 &&activation.actor==="sodium-qed"&&activation.actor_id==="128518157","Exact caller event and actor");
need(scope.repository==="taco-jpg/p196-algorithm"&&scope.repository_id===1417407400&&scope.repository_owner_id===173271134
 &&scope.original.head==="67ced39397b7fe674e8a0a827216b8d988766066"&&scope.original.run_id===53102893263,"Exact original failed native provider");
const selected=[
 ["p196-public-evidence/driver-error.txt","578bc965072b5893142106dea5aef80e9e517e2f",1128],
 ["p196-public-evidence/phases/016-public-shared-compile/receipt.json","8472f2ff64034aac7facbfef267b6dac8d1d958b",13679],
 ["p196-public-evidence/phases/016-public-shared-compile/stdout.log","3166241e697492ef1c625d056a7530ef1170edd5",291567],
 ["p196-public-evidence/phases/016-public-shared-compile/stderr.log","570ca9d76960c15d346dab65dc8b25ca2a0230e4",20]
];
need(same(Object.keys(wanted).sort(),selected.map(x=>x[0]).sort()),"Exactly four selected native diagnostic paths");
for(const[p,id,size]of selected)need(wanted[p].git_blob===id&&wanted[p].bytes===size&&/^[0-9a-f]{64}$/.test(wanted[p].sha256),"Whole selected identity "+p);
need(new Set(selected.map(x=>x[0].split("/").pop())).size===4,"Distinct owned output basenames");
need(Object.values(wanted).reduce((a,p)=>a+p.bytes,0)===306394,"Complete selected byte domain306394");
need(after.includes('expected='+JSON.stringify(input.roles.literal_C)),"Literal C complete caller pin");
for(const role of ["literal_transport","literal_event"])need(rawByRole.literal_C.includes(input.roles[role].git_blob)&&rawByRole.literal_C.includes(input.roles[role].sha256),"C imported exact "+role);
need(rawByRole.literal_transport.includes(input.roles.literal_helpers.git_blob)
 &&rawByRole.literal_transport.includes(input.roles.literal_helpers.sha256),"Literal token/ZIP helper import");
for(const t of ['G.event_scope({"activation":activation}',"2027-01-01T09:14:00Z","2027-01-01T13:14:00Z",
 'resource.RLIMIT_CPU,(300,300)','resource.RLIMIT_AS,(8589934592,8589934592)',
 'resource.RLIMIT_FSIZE,(100663296,100663296)','resource.RLIMIT_CORE,(0,0)','signal.alarm(600)',
 'timeout-minutes: 15','timeout-minutes: 11','actions: read','contents: read','persist-credentials: false']){
 need(after.includes(t),"Caller/resource guard "+t);
}
const calls=[...after.matchAll(/"\/actions\/(?:runs|jobs|artifacts)\/([0-9]+)"/g)].map(x=>x[1]);
need(same(calls,["53102893263","164476233288","18392255613"]),"Exactly three metadata endpoint literals");
need(after.split('O.request(O.API+"/actions/artifacts/18392255613/zip"').length===2
 &&after.split('O.request(location,2870575,auth=False)').length===2,"One ZIP dispatch and at most one unauthenticated signed GET");
for(const t of ['run["id"]==53102893263','run["run_attempt"]==1','run["status"]=="completed"',
 'run["conclusion"]=="failure"','run["path"]==".github/workflows/verify-public-p196-shared.yml"',
 'job["id"]==164476233288','job["run_id"]==53102893263','job["name"]=="common03"',
 'artifact["id"]==18392255613','artifact["name"]=="p196-public-shared-evidence-53102893263-1-common03"',
 'artifact["expired"] is False','artifact["size_in_bytes"]==2870575',
 '45a70743f693d9e0a8ff5ecc5e89106c60cf4867c766e5ccd4005b1dee3c9d18',
 'artifact["workflow_run"]["id"]==53102893263','artifact["workflow_run"]["head_sha"]=="67ced39397b7fe674e8a0a827216b8d988766066"']){
 need(after.includes(t),"Exact completed diagnostic metadata "+t);
}
for(const t of ['len(infos)<=4096','len(files)==676 and set(wanted)<=files','all(x.orig_filename==x.filename for x in infos)',
 'len(names)==len(set(names))','O.ordinary_member(x)','not any("/".join(bits[:i]) in files','x.filename.rstrip("/") not in files',
 'expanded<=2147483648','body=archive.read(x)','len(body)==x.file_size and zlib.crc32(body)&0xffffffff==x.CRC',
 'ip==wanted[x.filename]','set(selected)==set(wanted)','body.decode("utf-8","strict")',
 'O.save("original-native-diagnostics.zip",raw)','len(encoded)<=1048576','if: always()']){
 need(after.includes(t),"Complete data-only archive guard "+t);
}
for(const t of ['parsed.netloc=="api.github.com" and url.startswith(API+"/")','timeout=90',
 'response.read(limit+1)','len(raw)<=limit','class NoRedirect','not info.flag_bits&1',
 'zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED','stat.S_IFREG,stat.S_IFDIR']){
 need(rawByRole.literal_helpers.includes(t),"Carried literal helper guard "+t);
}
for(const t of ['env.get("GITHUB_RUN_ATTEMPT")=="1"','event.get("before")==a["parent"]["commit"]',
 'event.get("forced") is False','event.get("deleted") is False','event.get("created") is False']){
 need(rawByRole.literal_event.includes(t),"Carried exact first-attempt event guard "+t);
}
for(const bad of ["C.main(","O.main(","G.main(","post_blob(","post_verified(","/git/blobs","/git/refs","/logs",
 "18390681241","18392645195","contents: write","actions: write"]){
 need(!after.includes(bad),"Excluded endpoint/operation "+bad);
}
need(after.includes('"original_LOG_requests":0')&&after.includes('"Git_mutations":0')
 &&after.includes('"native_acceptance":False')&&after.includes('"formatting_authority":None'),"Explicit no-promotion receipt boundary");
return JSON.stringify({schema:"p196.fresh-common03-diagnostic.independent-result.v1",status:"PASS_SOURCE_ONLY_NO_CONCRETE_BLOCKER",
 input:H.pin(inputRaw),inputs:input.roles,conditions:checks.length,checks,spans:50,whole_forward:true,whole_inverse:true,
 selection:{run:53102893263,job:164476233288,artifact:18392255613,bytes:2870575,
 sha256:"45a70743f693d9e0a8ff5ecc5e89106c60cf4867c766e5ccd4005b1dee3c9d18",regular_members:676,selected:wanted,selected_bytes:306394},
 original_stdout_read:false,Lean_cause:null,Python_execution:false,original_endpoint_requests:0,ref_updates:0,
 native_acceptance:false,qualifications:["This is source/caller review, not an activated diagnostic or a runtime result.",
 "The journal's wrapper_ZIP_requests label denotes this exact native diagnostic artifact; original_inspection_ZIP_requests remains zero for the unrelated formatting inspection.",
 "All 676 ordinary members are read and CRC/hash recorded; the whole raw ZIP and four exact selected bodies are retained.",
 "Runtime still must satisfy the finite Root lease, exact parent event, metadata, complete hashes and member domain.",
 "No Lean warning or source repair is inferred from a bounded excerpt."]},null,2)+"\n";
};