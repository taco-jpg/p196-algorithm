function reviewExactBlobStage(P,H) {
const R=[],check=(id,ok,detail)=>R.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
const canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const I=P.inputs,M=P.packet,A=JSON.parse(I.selected_activation_raw),O=JSON.parse(I.original_activation_raw);
const S=I.source_bodies,helper=S["stage_one_exact_blob.py"],entry=S["stage_original_blob.py"],workflow=S["workflow.yml"],policy=JSON.parse(S["ORIGINAL_LARGE_BLOB_POLICY.json"]);
const base="a72a6eff95b9a6da45aac012b5bdfed7f7951b5d",root="research/checkpoints/direct196-5c8c/terminal-three-ci";
const pinPart=p=>Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,p[k]]));
function fn(s,name){const m=new RegExp("^def "+name+"\\(","m").exec(s);check("function."+(s===helper?"helper.":"entry.")+name,!!m);if(!m)return "";const tail=s.slice(m.index),next=/\n(?=def |if __name__)/.exec(tail);return next?tail.slice(0,next.index):tail;}
function has(id,s,parts){for(let i=0;i<parts.length;i++)check(id+"."+i,s.includes(parts[i]),parts[i]);}
const pathFor=n=>n==="workflow.yml"?".github/workflows/p196-terminal-three.yml":root+"/"+n;
for(const [n,s]of Object.entries(S)){check("source.pin."+n,eq(H.pin(s),I.source_pins[n]));check("source.manifest."+n,eq(H.pin(s),pinPart(A.reviewed_files[pathFor(n)])));}
for(const row of M.files)check("payload."+row.path,eq(H.pin(P.files[row.path]),pinPart(row)));
check("input.whole_equal",eq(JSON.parse(P.files["author/check_inputs.json"]),I));
for(const[k,sha,path]of[["unchanged_guard","2b44087b2b74cee86505cca80771d16870f10a18","guard.py"],["unchanged_common","f11b611f6815f44ae6f966712e0df0a22e49fc83","native_common.py"]]){
check(k+".literal",H.pin(I[k]).git_blob===sha);check(k+".manifest",eq(H.pin(I[k]),pinPart(A.reviewed_files[root+"/"+path])));}
check("observed.lease",I.current_ref.ref===A.ref&&I.current_ref.object.sha===base);
check("commit.soleparent",eq(I.candidate_commit.parents.map(p=>p.sha),[base]));
check("manifest.lease",A.base_commit===base&&A.event_before===base&&eq(A.parents,[base]));
check("manifest.review_pending",A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING");
check("commit.tree",I.candidate_commit.tree.sha===M.tree&&M.candidate===I.candidate_commit.sha);
check("manifest.no_future_commit",!I.selected_activation_raw.includes(M.candidate));
check("manifest.trailer",I.candidate_commit.message.endsWith("Terminal-CI-Manifest: "+H.pin(I.selected_activation_raw).git_blob));
check("manifest.pin",H.pin(I.selected_activation_raw).git_blob===M.activation.git_blob);
check("compare.normal_one",I.candidate_compare.total_commits===1&&I.candidate_compare.ahead_by===1&&I.candidate_compare.behind_by===0&&I.candidate_compare.base_commit.sha===base);
const expectedNames=Object.keys(S).map(pathFor).sort(),actualNames=I.candidate_compare.files.map(f=>f.filename).sort();
check("delta.exact_four",eq(expectedNames,actualNames)&&eq(A.delta.map(x=>x.path).sort(),expectedNames));
for(const row of A.delta){const file=I.candidate_compare.files.find(f=>f.filename===row.path);check("delta.join."+row.path,file.sha===row.new.git_blob&&row.new.mode==="100644"&&(row.old===null?file.status==="added":file.status==="modified"));check("delta.manifest."+row.path,row.new.git_blob===A.reviewed_files[row.path].git_blob);}
const trees=new Map([["",I.candidate_root_tree],...I.candidate_tree_trace.map(x=>[x.path,x.response])]);
check("tree.root",trees.get("").sha===M.tree);
for(const[path,t]of trees){check("tree.complete."+path,t.truncated===false);if(path){const a=path.split("/"),name=a.pop(),parent=trees.get(a.join("/"));check("tree.edge."+path,parent.tree.some(e=>e.path===name&&e.type==="tree"&&e.sha===t.sha));}}
for(const row of A.delta){const a=row.path.split("/"),name=a.pop(),tree=trees.get(a.join("/")),leaf=tree.tree.find(e=>e.path===name);check("tree.leaf."+row.path,leaf.type==="blob"&&leaf.mode===row.new.mode&&leaf.sha===row.new.git_blob&&leaf.size===A.reviewed_files[row.path].bytes);}
let unchanged=0;for(const[path,pin]of Object.entries(O.reviewed_files))if(path!==".github/workflows/p196-terminal-three.yml"){check("preserved.input."+path,eq(pin,A.reviewed_files[path]));unchanged++;}
check("preserved.exact63",unchanged===63&&Object.keys(A.reviewed_files).length===67);
for(const k of["unchanged_policy_files","reviewed_maintenance_files","reviewed_generated_outputs","unknown_prior_runs_untouched","preserved_original_attempt"])check("preserved."+k,eq(A[k],O[k]));
check("preserved.prior_attempts_literal_prefix",eq(A.preserved_prior_attempts.slice(0,O.preserved_prior_attempts.length),O.preserved_prior_attempts));
check("preserved.prior_custody_addition",A.preserved_prior_attempts.length===O.preserved_prior_attempts.length+1&&A.preserved_prior_attempts.at(-1).run_id===52779019395&&A.preserved_prior_attempts.at(-1).status==="SUCCESS_EXACT_ORIGINAL_CUSTODY_ONLY"&&A.preserved_prior_attempts.at(-1).missing_raw_object==="e00539a1bf4aafd88ddd473e78fc7b32e30d89e8"&&A.preserved_prior_attempts.at(-1).native_actions===0);
check("disabled.helper.pin",H.pin(I.disabled_helper).git_blob===policy.preserved_disabled_helper.git_blob);
let forward=I.disabled_helper,inverse=helper;
for(const[old,next]of I.helper_delta.replacements){check("helper.replace.once."+old.slice(0,25),forward.split(old).length===2&&inverse.split(next).length===2);forward=forward.replace(old,next);inverse=inverse.replace(next,old);}
check("helper.forward",forward===helper);check("helper.inverse",inverse===I.disabled_helper);
check("helper.only_doc_flag",I.helper_delta.replacements.length===2&&I.helper_delta.replacements[1][0]==="WRITE_ENABLED = False\n"&&I.helper_delta.replacements[1][1]==="WRITE_ENABLED = True\n");
const bootstrap=[...workflow.matchAll(/"([^"\n]+)":"([0-9a-f]{64})"/g)].filter(m=>/\.(py|json)$/.test(m[1]));
check("workflow.bootstrap_count",bootstrap.length===9);
for(let j=0;j<bootstrap.length;j++){const m=bootstrap[j];check("workflow.bootstrap."+j+"."+m[1],A.reviewed_files[root+"/"+m[1]].sha256===m[2]);}
has("workflow.permission",workflow,["permissions:\n  contents: read","    permissions:\n      contents: write","persist-credentials: false","fetch-depth: 8","cancel-in-progress: false"]);
check("workflow.no_actions_permission",!/^ *actions:\s*(read|write)/m.test(workflow));
check("workflow.no_dispatch_or_native",!/\bworkflow_dispatch\b|run_native\.py|maintenance\.py|lake build|\blean\b/i.test(workflow));
check("workflow.only_push",workflow.includes("on:\n  push:")&&!/\bpull_request\b/.test(workflow));
check("workflow.token_step_only",(workflow.match(/secrets\.GITHUB_TOKEN/g)||[]).length===2&&workflow.includes("LARGE_BLOB_TOKEN: $"+"{{ secrets.GITHUB_TOKEN }}"));
has("workflow.exactactions",workflow,["actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout-minutes: 25","timeout-minutes: 22","timeout-minutes: 2","timeout-minutes: 3"]);
check("workflow.stage_once",(workflow.match(/stage_original_blob\.py" stage/g)||[]).length===1);
check("workflow.collect_once",(workflow.match(/stage_original_blob\.py" collect/g)||[]).length===1);
check("workflow.artifact_receipts_only",workflow.includes("path: $"+"{{ runner.temp }}/terminal-original-large-blob")&&!workflow.includes("path: $"+"{{ runner.temp }}/exact-generated-blob"));

const L=I.carrier_layout,C=I.actual_custody_receipt,member=pinPart(L.member);
check("custody.original_pins",eq(member,pinPart(policy.original_member))&&eq(policy.carrier,L.carrier));
check("custody.full44_scope",C.status==="ALL44_ORIGINAL_MEMBERS_EXACTLY_RECOVERED"&&C.decode.members===44&&C.raw_git_objects===43&&C.one_large_member.raw_git_created===false);
check("custody.raw_missing",I.original_raw_lookup.structuredContent.error_code==="NOT_FOUND");
check("custody.connector_limit",I.actual_request_rejection.limit===16777216&&I.actual_request_rejection.bytes===42505068&&I.actual_request_rejection.status==="ACTUAL_TOOL_REQUEST_REJECTED_NO_BLOB_CREATE_CONFIRMED");
check("custody.no_promotion",C.maintenance_status.includes("FAILED_MAINTENANCE")&&C.maintenance_status.includes("NOT_RUN")&&C.native_actions===0);
check("custody.member_consistency",eq(C.one_large_member.original_pin,L.member)&&eq(C.one_large_member.carrier,L.carrier)&&eq(C.one_large_member.layout,policy.layout));
check("custody.origin_join",C.original_run===L.original_run&&C.original_artifact===L.original_artifact&&C.original_zip.sha256===L.original_zip_sha256&&C.actual_relay.run_id===L.relay_run&&C.actual_relay.head===L.relay_commit&&eq(C.bundle_manifest,L.bundle_manifest));
check("chunks.count",L.chunks.length===21);
let rawTotal=0,gzipTotal=0;
for(let j=0;j<L.chunks.length;j++){
const c=L.chunks[j],n=Math.min(2097152,member.bytes-j*2097152);
check("chunk.geometry."+j,c.index===j&&c.count===21&&c.offset===j*2097152&&c.raw_chunk.bytes===n&&n>0);
check("chunk.member."+j,c.path===L.member.path&&eq(c.original_member,member));
check("chunk.encoding."+j,c.data_encoding==="base64"&&c.data_characters===4*Math.ceil(c.gzip_chunk.bytes/3)&&c.gzip_chunk.bytes<=3*1024*1024);
for(const k of["raw_chunk","gzip_chunk"])check("chunk.pin."+j+"."+k,/^[0-9a-f]{40}$/.test(c[k].git_blob)&&/^[0-9a-f]{64}$/.test(c[k].sha256));
rawTotal+=c.raw_chunk.bytes;gzipTotal+=c.gzip_chunk.bytes;}
check("chunks.totals",rawTotal===42505068&&gzipTotal===6176476);
const postBytes='{"encoding":"base64","content":"'.length+4*Math.ceil(member.bytes/3)+'"}'.length;
check("post.bytes.independent",postBytes===56673458&&postBytes===policy.limits.post_request_bytes);
check("sizes.raw_file_bound",member.bytes<64*1024*1024&&L.carrier.bytes<64*1024*1024);
const post=fn(helper,"post_single_blob"),get=fn(helper,"get_exact_blob"),decode=fn(helper,"decode_member"),stage=fn(helper,"stage"),auth=fn(helper,"authorize"),collect=fn(entry,"collect"),emit=fn(entry,"emit"),entryStage=fn(entry,"stage");
check("network.fixed_host",helper.includes('API_HOST = "api.github.com"')&&helper.includes('BLOB_ENDPOINT = "/repos/" + REPOSITORY + "/git/blobs"'));
check("network.single_post_syntax",(helper.match(/putrequest\("POST"/g)||[]).length===1&&(entry.match(/stager\.stage\(/g)||[]).length===1&&(stage.match(/post_single_blob\(/g)||[]).length===1);
check("network.no_write_endpoints",!/(?:\/git\/refs|\/git\/trees|\/git\/commits|\/dispatches|\/actions\/artifacts)/.test(helper+entry));
check("network.no_subprocess",!/\b(?:subprocess|Popen|os\.system|os\.exec|exec\(|eval\()/.test(helper+entry));
has("get.scope",get,['pin["git_blob"] in ALLOWED_GETS','validate_response(response, 200, pin["bytes"])','read_response(response, conn, pin["bytes"]','exact(out, pin, "GET_COMPLETE_BLOB_IDENTITY")']);
has("get.no_redirect",helper,['http.client.HTTPSConnection(','context=ssl.create_default_context()','"Accept-Encoding": "identity"']);
has("decode.strict",decode,['exact(layout_raw, LAYOUT','exact(carrier_raw, CARRIER','set(carrier) == set(layout["carrier_top_level_keys"])','len(chunks) == CHUNK_COUNT','set(chunk) == original_keys','chunk["offset"] == index * RAW_CHUNK_MAX','base64.b64decode(encoded, validate=True)','decoder = zlib.decompressobj(31)','decoder.decompress(compressed, raw_size + 1)','and not decoder.unused_data and not decoder.unconsumed_tail','exact(raw, chunk["raw_chunk"]','exact(assembled, MEMBER']);
check("decode.no_reformat_or_recompress",!/\b(?:compress|dumps|write_text)\s*\(/.test(decode));
has("post.identity",post,['exact(raw, MEMBER, "PRE_POST_COMPLETE_MEMBER")','content_length == POST_BYTES','receipt["post_attempts"] = 1','validate_response(response, 201, JSON_RESPONSE_MAX)','result.get("sha") == MEMBER["git_blob"]']);
check("post.persist_before_network",post.indexOf('save_receipt(work, receipt)')<post.indexOf('conn = connection(deadline)')&&post.indexOf('conn = connection(deadline)')<post.indexOf('conn.putrequest("POST"'));
check("post.no_recursive_retry",!post.slice(post.indexOf("\n")+1).includes("post_single_blob(")&&!/\bwhile\s/.test(post.replace(/#.*$/gm,"")));
check("stage.post_then_readback",stage.indexOf("post_single_blob(")<stage.indexOf("readback = get_exact_blob(MEMBER")&&stage.indexOf("require(readback == raw")<stage.indexOf('"BLOB_POST_CONFIRMED_WHOLE_READBACK_VERIFIED"'));
has("unknown.statuses",stage,['"POST_CONFIRMED_READBACK_FAILED_OR_INCOMPLETE"','"POST_OUTCOME_UNCONFIRMED_NO_AUTOMATIC_RETRY"','"FAILED_BEFORE_ANY_POST"','save_receipt(work, receipt)','signal.setitimer(signal.ITIMER_REAL, 0)']);
has("limits.enforced",helper,['resource.RLIMIT_AS, MEMORY_LIMIT','resource.RLIMIT_CPU, CPU_SECONDS','resource.RLIMIT_FSIZE, FILE_BYTES_LIMIT','resource.RLIMIT_CORE, 0','signal.setitimer(signal.ITIMER_REAL, WALL_SECONDS)','MEMORY_LIMIT = 768 * 1024 * 1024','CPU_SECONDS = 300','WALL_SECONDS = 1200']);
has("authorization.actual_context",auth,['GITHUB_ACTIONS','GITHUB_REPOSITORY','GITHUB_SHA','GITHUB_REF','GITHUB_WORKFLOW_REF','GITHUB_EVENT_NAME','GITHUB_RUN_ATTEMPT','== "1"','SELECTED_HELPER_IDENTITY']);
check("authorization.guard_then_policy_then_helper",entryStage.indexOf("load_activation(")<entryStage.indexOf("exact_policy(")&&entryStage.indexOf("exact_policy(")<entryStage.indexOf("stager.stage("));
has("authorization.entry",entryStage,['activation["mode"] == "maintenance_only"','activation["base_commit"] == BASE','activation["parents"] == [BASE]','activation["event_before"] == BASE','review.get("status") == "PASS"','"expected_head": binding["commit"]','"expected_event": "push"','"review_record": review["map"]']);
has("secrets.removal",entryStage,['os.environ.pop("TERMINAL_ACTIONS_TOKEN", None)','os.environ.pop("LARGE_BLOB_TOKEN", None)']);
check("secrets.no_response_error_logging",stage.includes('else "UNEXPECTED_" + type(error).__name__')&&entryStage.includes('re.fullmatch(r"[A-Za-z0-9_ .:/-]{1,240}", message)'));
has("receipt.scope",collect,['len(candidates) <= 1','value["actual_run_id"] == os.environ["GITHUB_RUN_ID"]','value["actual_head"] == os.environ["GITHUB_SHA"]','value["post_attempts"] in (0, 1)','"post_outcome": "NOT_OBSERVED"']);
has("receipt.frames",emit,['EVIDENCE_NAMES','total <= EVIDENCE_TOTAL_MAX','wire_total <= LOG_MAX','3072','P196_EXACT_BLOB_RECEIPT_BEGIN','P196_EXACT_BLOB_RECEIPT_CHUNK','P196_EXACT_BLOB_RECEIPT_END']);
check("receipt.bounds",entry.includes("EVIDENCE_FILE_MAX = 256 * 1024")&&entry.includes("EVIDENCE_TOTAL_MAX = 512 * 1024")&&entry.includes("LOG_MAX = 1024 * 1024"));
const failed=JSON.parse(P.files["author/checks.initial.json"]),passed=JSON.parse(P.files["author/checks.json"]),correction=JSON.parse(P.files["author/checker_correction.json"]);
check("author.original191_1",failed.passed===191&&failed.failed===1);
check("author.selected192_0",passed.passed===192&&passed.failed===0);
check("author.exact_checker_inverse",P.files["author/check.initial.js"].replace(correction.old,correction.new)===P.files["author/check.js"]);
check("author.no_candidate_change",correction.status==="CHECKER_ONLY_SCHEMA_PROJECTION");
return {schema:"p196.exact-original-single-blob.distinct-checks.v1",status:R.every(x=>x.pass)?"PASS_STATIC_CONTROL_REVIEW":"FINDINGS",passed:R.filter(x=>x.pass).length,failed:R.filter(x=>!x.pass).length,checks:R,execution:{javascript:"ACTUALLY_EXECUTED",python:"NOT_RUN",carrier_decode:"NOT_REPEATED",blob_post:"NOT_RUN",native:"NOT_RUN",ref_actions:0},scope:"Complete selected helper/entry/policy/workflow, original identity/custody descriptors and exact candidate tree. This checks source and immutable metadata, not runtime success."};
}
return reviewExactBlobStage;
