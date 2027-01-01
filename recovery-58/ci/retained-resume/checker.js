return function(H,inputRaw,rawByRole){
const input=JSON.parse(inputRaw),checks=[],models=[];
const need=(v,label)=>{if(!v)throw Error("SOURCE_CHECK:"+label);checks.push(label);};
const same=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
function sort(v){return Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;}
const encoded=v=>JSON.stringify(sort(v))+"\n";
const identity=p=>p&&typeof p==="object"&&!Array.isArray(p)&&same(Object.keys(p).sort(),["bytes","git_blob","sha256"])
 &&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=2147483648
 &&typeof p.git_blob==="string"&&/^[0-9a-f]{40}$/.test(p.git_blob)&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256);
need(input.schema==="p196.retained-format-custody.source-input.v1"&&input.genuine_Root_INPUT===null,"Inert source INPUT");
need(same(Object.keys(rawByRole).sort(),Object.keys(input.roles).sort()),"Complete22 whole input domain");
for(const [role,p]of Object.entries(input.roles))need(identity(p)&&typeof rawByRole[role]==="string"&&same(H.pin(rawByRole[role]),p),"Whole input "+role);
const cfg=JSON.parse(rawByRole.configuration),old=JSON.parse(rawByRole.literal_configuration);
const source=rawByRole.adapter,tests=rawByRole.tests,wf=rawByRole.workflow_template;
const diagnosis=JSON.parse(rawByRole.Root_diagnosis),failure=JSON.parse(rawByRole.original_failure),journal=JSON.parse(rawByRole.original_journal);
need(cfg.original_configuration.git_blob==="be8448778829292353f8a6665df18e1fc80923be"&&same(cfg.original_configuration,H.pin(rawByRole.literal_configuration)),"Literal original configuration");
need(cfg.original_adapter.git_blob==="cc519564d1d6c965945765f056c1f4201a3db908"&&same(cfg.original_adapter,H.pin(rawByRole.literal_adapter)),"Literal original C");
need(same(cfg.original_tests,H.pin(rawByRole.literal20)),"Literal twenty methods");
need((rawByRole.literal20.match(/^    def test/gm)||[]).length===20&&(rawByRole.literal12.match(/^    def test/gm)||[]).length===12,"Original32 source method domain");
need(same(cfg.limits,old.limits)&&cfg.limits.max_blob_writes===768&&cfg.limits.local_file_bytes===100663296
 &&cfg.limits.local_total_bytes===2147483648,"All original resource and physical caps literal");
need(old.controls.length===90,"All ninety existing control declarations");
const names=new Set();
for(const row of old.controls){need(!names.has(row.path)&&identity(row.identity),"Unique typed old control "+row.path);names.add(row.path);}
need(source.includes('CONFIG_PIN = '+JSON.stringify(H.pin(rawByRole.configuration))),"Exact source configuration pin");
for(const [role,pin]of Object.entries({literal_adapter:cfg.original_adapter,literal_transport:H.pin(rawByRole.literal_transport),literal_helpers:H.pin(rawByRole.literal_helpers),literal_collector:H.pin(rawByRole.literal_collector)})){
 const carrier=role==="literal_adapter"?source:role==="literal_helpers"?rawByRole.literal_transport:rawByRole.literal_adapter;
 need(carrier.includes(pin.git_blob)&&carrier.includes(pin.sha256),"Literal import pin "+role);
}
need(cfg.latest_derivative.artifact===18392645195&&cfg.latest_derivative.run===53115799820
 &&cfg.latest_derivative.job===164479656202&&cfg.latest_derivative.bytes===69539642
 &&cfg.latest_derivative.sha256==="728f7cf33a3e6e2dbc5ac16c56403685fbe42a46ccaf83be5024e48a30bd5263","Only exact latest derivative is selectable");
need(cfg.original_archive.git_blob==="765b7dc89c5938870099f1bb9849c967c5d46f71"
 &&cfg.original_archive.bytes===71074329&&cfg.original_archive.sha256===old.original.sha256,"Exact original whole identity retained");
need(same(cfg.inner_wrapper.members,Object.fromEntries(diagnosis.inventory.map(r=>[r.path,{identity:r.identity,maximum_bytes:r.identity.bytes,crc32:r.crc32}]))),"All12 inner member pins and CRCs literal");
for(const [path,row]of Object.entries(cfg.inner_wrapper.members))need(identity(row.identity)&&row.maximum_bytes===row.identity.bytes,"Exact inner member "+path);
const outerNames=["failure-inspection.json","providers/wrapper-artifact.json","providers/wrapper-job.json","providers/wrapper-run.json",
 "request-journal.json","retained-failure-wrapper.zip","selected/failure.json","selected/request-journal.json"];
need(same(Object.keys(cfg.outer_wrapper.members).sort(),outerNames)&&cfg.outer_wrapper.regular_files===8,"Exact generated outer8 domain");
for(const n of outerNames)need(rawByRole.diagnostic_workflow.includes(n)||n.startsWith("providers/wrapper-")||n.startsWith("selected/"),"Diagnostic source outer role "+n);
need(same(cfg.Root_diagnostic_record,H.pin(rawByRole.Root_diagnosis))&&same(cfg.diagnostic_workflow,H.pin(rawByRole.diagnostic_workflow)),"Whole retained diagnostic source provenance");
need(rawByRole.derived_saved_diagnosis===encoded(diagnosis)
 &&rawByRole.derived_saved_journal===encoded(diagnosis.journal),"Exact literal O.encoded diagnostic derivations");
need(same(cfg.outer_wrapper.members["failure-inspection.json"].identity,H.pin(rawByRole.derived_saved_diagnosis))
 &&same(cfg.outer_wrapper.members["request-journal.json"].identity,H.pin(rawByRole.derived_saved_journal)),"Derived saved file pins, distinct Root pretty record");
need(same(failure.journal,journal)&&same(cfg.historical_failure.record,H.pin(rawByRole.original_failure))
 &&same(cfg.historical_failure.journal,H.pin(rawByRole.original_journal)),"Whole original failure/journal");
need(journal.immutable_blob_create_intents===1&&journal.immutable_blob_readbacks===0
 &&same(failure.published,{})&&journal.pending_immutable_write.state==="INTENT_NO_RETRY"
 &&same(journal.pending_immutable_write.identity,cfg.original_archive),"Uncertain whole CREATE and zero readbacks preserved");
need(!("HTTP_status" in failure)&&!source.includes("size caused")&&!source.includes("HTTP 413"),"No invented HTTP or size diagnosis");
need(source.includes('failure_records(failure_raw,journal_raw,cfg)')&&source.includes('C.validate_new_cases(inner[paths["old20"]],old_files,cfg["historical_provider"])')
 &&source.includes('M.validate_custody_cases(inner[paths["prior12"]],prior_cfg)'),"Historical32 bound separately from fresh cases");
need(cfg.historical_provider.run_id==="53115181999"&&cfg.historical_provider.head==="d4bbf146f778df0c8254e73035f159ac219e9bd3","Exact old actual32 provider");
for(const text of ['all(i.orig_filename==i.filename for i in infos)','len(names)==len(set(names))','regular==set(expected)',
 'crc&0xffffffff==info.CRC','info.file_size<=wanted["maximum_bytes"]','name in prefixes and name.rstrip("/") not in regular',
 'Complete three-archive expansion within2GiB'])need(source.includes(text),"Wrapper guard "+text);
for(const name of ["decode_original_archive","verify_member_pins","reconstruct_pairs","verify_pair_semantics","replay_literal_collector"]){
 need(source.split("C."+name+"(").length===2,"One unchanged complete original "+name);
}
need(source.includes('{"moves":17121,"edits":9197,"new_files":931}')&&source.includes('len(selected)==42')
 &&old.pair_payload.part_count===25&&old.pair_payload.whole.bytes===101369206&&old.limits.regular_files===2085,"Exact original source, parts and row census");
for(const bad of ["C.main(","M.main(","O.main(","G.main(","C.fetch_original_metadata(","C.retain_original_archive(","binary=True","/actions/artifacts/18390681241"]){
 need(!source.includes(bad),"No forbidden caller "+bad);
}
need(source.split("M.post_verified(").length===2&&source.includes("return M.post_verified(role,raw)"),"Only bounded UTF8 immutable caller");
need(source.includes('len(O.encoded({"content":raw.decode("utf-8"),"encoding":"utf-8"}))<=MAX_POST_BYTES')
 &&source.includes('M.J["pending_immutable_write"] is None'),"Strict POST size and no uncertain retry");
need(source.includes("RAW_PART_BYTES=786432")&&source.includes("MAX_PART_BYTES=1048577")&&source.includes("MAX_POST_BYTES=1048640"),"Explicit bounded delivery convention");
need(source.includes('"whole_hosted":False')&&source.includes('"all_three_archives_parts_only":True')
 &&source.includes('base64.b64decode(encoded_part[:-1],validate=True)==block'),"Every archive parts-only exact inverse");
need(source.includes('declared_budget=configuration_budget(cfg,old_cfg)')&&source.indexOf("declared_budget=configuration_budget")<source.indexOf("latest_raw,metadata_raws=acquire_latest"),"Conservative budget before network");
need(source.indexOf("BUDGET=publication_plan(payloads")<source.indexOf('deliver("publication-budget.json"'),"Measured complete budget before first write");
need(source.includes('set(DELIVERIES)==set(BUDGET["roles"])-{"custody-failure.json"}'),"Complete successful role accounting");
need(source.includes('C.limited_local_total(old_cfg)')&&source.includes('C.verify_controls(old_cfg)==controls'),"Whole final source and local evidence accounting");

const rows={};
function add(role,size,parts=false){
 need(!(role in rows),"Unique budget role "+role);
 const transport=parts||size>131072?"base64":"utf8";
 rows[role]={bytes:size,transport,posts:transport==="base64"?Math.max(1,Math.ceil(size/786432)):1};
}
add("archives/latest-derivative.zip",cfg.latest_derivative.bytes,true);
add("archives/retained-failure-wrapper.zip",cfg.inner_wrapper.bytes,true);
add("archives/original-inspection.zip",cfg.original_archive.bytes,true);
for(const[n,r]of Object.entries(cfg.outer_wrapper.members))if(n!=="retained-failure-wrapper.zip")add("outer-members/"+n,r.maximum_bytes);
for(const[n,r]of Object.entries(cfg.inner_wrapper.members))if(n!==cfg.retained_paths.original_zip)add("inner-members/"+n,r.maximum_bytes);
for(const r of Object.values(old.report_members))add("original-members/"+r.path,r.identity.bytes);
for(const[n,p]of Object.entries(old.supporting_members))add("original-members/"+n,p.bytes);
let offset=0;
for(let n=0;n<old.pair_payload.part_count;n++){
 const size=Math.min(old.pair_payload.part_bytes,old.pair_payload.whole.bytes-offset);offset+=size;
 add("original-members/"+old.pair_payload.part_directory+"/"+String(n).padStart(4,"0")+".bin",size,true);
}
need(offset===101369206,"Every original logical pair byte accounted");
for(const n of ["run","job","artifact"])add("providers/latest-"+n+".json",131072);
for(const n of ["Root-INPUT.json","configuration.json"])add("inputs/"+n,131072);
for(const n of ["literal12.json","literal20.json","resume24.json"])add("inputs/"+n,1048576);
for(const[n,r]of Object.entries(cfg.publication_reserves))add(n,r.maximum_bytes,r.transport==="base64");
const budget=JSON.parse(rawByRole.declared_budget);
need(same(rows,budget.roles)&&Object.keys(rows).length===79,"Complete same79 declared delivery roles");
const count=Object.values(rows).reduce((a,b)=>a+b.posts,0),rawMax=Object.values(rows).reduce((a,b)=>a+b.bytes,0);
need(count===607&&count===budget.maximum_posts&&count<=768,"Measured conservative607 below768 without aliases");
need(rawMax===430315015&&rawMax===budget.maximum_raw_bytes&&rawMax<=2147483648,"Complete bounded raw evidence430315015");
need(["archives/latest-derivative.zip","archives/retained-failure-wrapper.zip","archives/original-inspection.zip"]
 .reduce((a,k)=>a+rows[k].posts,0)===269,"All three archive269 bounded parts");
need(Object.entries(rows).filter(([k])=>k.startsWith("original-members/"+old.pair_payload.part_directory+"/"))
 .reduce((a,[,r])=>a+r.posts,0)===145,"Twenty-five original parts require at most145 deliveries");
const methodNames=[...tests.matchAll(/^    def (test[0-9]{2}_[a-z0-9_]+)\(self\):/gm)].map(x=>x[1]);
need(methodNames.length===24&&new Set(methodNames).size===24,"Exact new24 named methods");
for(let n=0;n<24;n++)need(methodNames[n].startsWith("test"+String(n+1).padStart(2,"0")+"_"),"Ordered method "+methodNames[n]);
for(const name of ["decode_wrapper","configuration_budget","publication_plan","deliver","reconstruct_delivery","derivative_metadata",
 "root_scope","failure_records","validate_resume_cases","bounded_post","once"]){
 need(tests.includes("A."+name+"("),"Real new helper exercised "+name);
}
need(tests.includes("zipfile.ZipFile")&&tests.includes("zipfile.BadZipFile")&&tests.includes("stat.S_IFLNK")
 &&tests.includes('mock.patch.object(A.M,"post_verified"')&&!tests.includes("skipTest(")&&!tests.includes("@unittest.skip"),"Real local ZIPs, strict negatives, no skipping");
need(tests.includes("literal_parser_renderer_inverse_and_old32_source_pins")
 &&tests.includes("source_files_before")&&tests.includes("source_files_after"),"Literal parser fixture and complete test input joins");
need(wf.startsWith("name: "+cfg.workflow+"\n")&&wf.includes("      - "+cfg.workflow_path)
 &&wf.includes("      - .github/public-p196-retained-custody-resume/**")
 &&!wf.includes("      - .github/public-p196-row-format-custody/**"),"Isolated new workflow trigger");
need(wf.split("__ROOT_INPUT_PIN_JSON__").length===3,"Exactly two genuine Root pin placeholders");
for(const pin of [H.pin(rawByRole.adapter),H.pin(rawByRole.configuration),H.pin(rawByRole.tests),cfg.original_adapter,cfg.original_tests,cfg.original_configuration])
 need(wf.includes(JSON.stringify(pin)),"Whole caller pin "+pin.git_blob);
for(const text of ["len(observed)!=90","ast.parse(raw","persist-credentials: false","actions: read","contents: write",
 "timeout-minutes: 60","timeout-minutes: 32","compression-level: 6","include-hidden-files: true",
 'test_publish_measurement.py --out','test_archive_inspection.py --out','test_resume_retained.py --out',
 '--original-cases "$RUNNER_TEMP/p196-retained-resume-job/cases.json"'])
 need(wf.includes(text),"Caller gate "+text);
need(wf.split("P196_EVIDENCE_TOKEN:").length===2&&wf.indexOf("Run twenty-four exact")<wf.indexOf("P196_EVIDENCE_TOKEN:")
 &&wf.includes("if: always()"),"Cases before sole token-bearing step and always retained evidence");
need(source.includes('type(row["testsRun"]) is int')||source.includes('type(row.get("testsRun")) is int'),"Strict24 runtime count");
const render=new Function(rawByRole.renderer)();
need(render(H,null,null,null,"interface")===rawByRole.interface,"Exact inert interface replay");
const intf=JSON.parse(rawByRole.interface);
need(intf.selectable_derivative_artifact===18392645195&&intf.original_inspection_ZIP_requests===0
 &&intf.original_inspection_artifact===18390681241&&intf.whole_original_zip_create_requests===0
 &&intf.Root_authorization===null&&intf.total_current_cases===56,"Finite genuine-input interface without old authority");
const four={configuration:rawByRole.configuration,adapter:source,tests,workflow_template:wf};
let refused=false;try{render(H,four,null,null);}catch(e){refused=String(e).includes("GENUINE_SEPARATELY_PINNED");}
need(refused,"Missing genuine Root INPUT refuses before render");
const strictStart=rawByRole.renderer.indexOf("function strictRoot("),strictEnd=rawByRole.renderer.indexOf("\nconst expectedFiles",strictStart);
need(strictStart>=0&&strictEnd>strictStart,"Bounded strict Root parser extraction");
const strict=new Function("need",rawByRole.renderer.slice(strictStart,strictEnd)+"\nreturn strictRoot;")((v,m)=>{if(!v)throw Error(m);});
const model=(label,pass,detail)=>{need(pass,"Qualified JS "+label);models.push({label,pass:true,detail,qualification:"JavaScript model or renderer-only check; no Python, network, Root authority or runtime credit."});};
for(const [raw,okay]of [['{"n":1}',true],['{"n":1.0}',false],['{"n":1e0}',false],['{"n":-0}',false],
 ['{"n":true}',true],['{"a":0,"a":1}',false],['{"\\u0061":0,"a":1}',false],['{"a":[0,1]}',true],
 ['{"a":[0,,1]}',false],['{"a":NaN}',false],['{"n":9007199254740992}',false],['{"n":1}x',false]]){
 let accepted=false;try{strict(raw);accepted=true;}catch{}
 model("strict JSON "+raw,accepted===okay,{accepted,expected:okay});
}
for(const size of [0,1,786431,786432,786433,4194304,69539642,69515532,71074329,101369206]){
 const parts=[];let n=0;for(let at=0;at<Math.max(1,size);at+=786432){const bytes=Math.min(786432,size-at);parts.push({offset:at,end:at+bytes,encoded:4*Math.ceil(bytes/3)+1});n+=bytes;}
 model("finite part arithmetic "+size,n===size&&parts.length===Math.max(1,Math.ceil(size/786432))&&parts.every(p=>p.encoded<=1048577),{parts:parts.length});
}
const post=JSON.stringify({content:"A".repeat(1048576)+"\n",encoding:"utf-8"})+"\n";
model("maximum complete JSON POST",H.utf8(post).length<=1048640,{bytes:H.utf8(post).length,bound:1048640});
model("capacity boundary",607<=768&&768<=768&&!(769<=768),{actualUpper:607,ceiling:768,oneOver:769});
model("old pending write remains distinct",journal.pending_immutable_write.state==="INTENT_NO_RETRY"
 &&!Object.keys(rows).includes("archive/original.zip"),{oldRole:journal.pending_immutable_write.role,newWholeArchivePosts:0});
return JSON.stringify({schema:"p196.retained-format-custody.source-result.v1",status:"PASS_BOUNDED_SOURCE_ONLY",
 input:H.pin(inputRaw),source_inputs:input.roles,condition_count:checks.length,checks,qualified_JS_models:models,
 modeled_cases:models.length,conservative_post_upper_bound:607,delivery_roles:79,conservative_raw_bytes:430315015,
 literal_original_case_methods:32,new_unrun_Python_case_methods:methodNames,
 expected_actual_case_total:56,original_semantics:"Unchanged C functions and literal collector; runtime remains required.",
 Root_authorization:null,positive_authorized_render_executed:false,Python_execution:false,
 original_endpoint_requests:0,ref_updates:0,native_acceptance:false},null,2)+"\n";
};