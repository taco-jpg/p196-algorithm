return function(H,sourceRaw){
 const S=JSON.parse(sourceRaw),R=S.records,checks=[],models=[];
 const need=(ok,name,detail=null)=>{checks.push({name,pass:Boolean(ok),detail});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=(raw,want,name)=>{const p=H.pin(raw);need(["bytes","sha256","git_blob"].every(k=>p[k]===want[k]),name);};
 const raw=role=>R[role].complete_utf8;
 need(S.schema==="p196.public-full.shared-first-failure.SOURCE.v1"&&S.record_count===14&&Object.keys(R).length===14,"Exact14-role recovery SOURCE");
 for(const [role,row] of Object.entries(R)){need(typeof row.complete_utf8==="string","Complete inline role:"+role);id(row.complete_utf8,row.identity,"Whole exact identity:"+role);}
 need(S.external_records.length===0,"No external replay acquisition");
 need(R.prior_reader.identity.git_blob==="daba433ecbed5c4f1a758c55c5c2e6d2099a8379","Literal accepted read-only reader");
 need(R.reader.identity.git_blob==="7d1dcab8b94923a38789cf506b5ee83c9bec47c8","Exact proposed current reader");
 need(R.workflow.identity.git_blob==="58a91aa463134b34e6724889aadcd9479f368eca","Exact current bounded workflow");
 need(R.original_LOG.identity.git_blob==="388f57add75b972cd581adae27bc2261f3ba67a3","Already consumed original LOG only reused from Git");
 const reader=raw("reader"),prior=raw("prior_reader"),w=raw("workflow"),target=JSON.parse(raw("target")),corr=JSON.parse(raw("correspondence"));
 need(target.artifact_id===18353514321&&target.bytes===1390219&&target.regular_members===33&&target.run_id===53026176308&&target.job_id===164191116800&&target.head==="8fa7f402fce222017ee81f864a615f4fb343e2df","Exact current original target");
 need(target.sha256==="3d3e3384e0f10b9c57ee48e37f727364d67e0185b0e454d646e672d431be01db"&&target.name==="p196-public-shared-evidence-53026176308-1-common00","Exact archive digest/name");
 need(target.execution.git_blob==="8931a902861902b21399bae3bd8b7ca86c2603b2"&&target.execution.bytes===3485&&target.execution.sha256==="6a1cdc6d49a9392c6df37e8ce5c86087f2360326ff54d67a5c78c4d498e2078f","Whole original execution pin");
 const cfg=JSON.parse(raw("original_input")),manifest=JSON.parse(raw("original_controls"));
 need(eq(target.snapshot,cfg.snapshot)&&eq(target.controls,manifest.files),"Whole original controls and exact012e snapshot join");
 id(raw("original_controls"),target.manifest,"Complete original control manifest pin");
 const methods=s=>Array.from(s.matchAll(/^    def (test\d+_\w+)\(self\):/gm),x=>x[1]);
 need(eq(target.old_methods,methods(raw("original_cases25")))&&target.old_methods.length===25,"Literal25-method original domain");
 need(eq(target.shared_methods,methods(raw("original_cases40")))&&target.shared_methods.length===40,"Literal40-method original domain");
 const targetLine=reader.split("\n").find(l=>l.startsWith("TARGET = json.loads("));
 need(targetLine==="TARGET = json.loads("+JSON.stringify(JSON.stringify(target))+")","Complete embedded fixed target");
 need(corr.reader.spans.length===20&&corr.future_display.spans.length===2,"Exact20 current plus2 future display spans");
 for(const [kind,pair,before,after] of [["reader",corr.reader,prior,reader],["future_display",corr.future_display,raw("native_driver_before"),raw("native_failure_display_proposal")]]){
  id(before,pair.before,"Whole pair before:"+kind);id(after,pair.after,"Whole pair after:"+kind);let value=before;
  for(let i=0;i<pair.spans.length;i++){const p=pair.spans[i];id(value,p.whole_before,"Whole intermediate before:"+kind+":"+i);need(value.slice(p.at,p.at+p.before.length)===p.before,"Complete forward span:"+kind+":"+i);value=value.slice(0,p.at)+p.after+value.slice(p.at+p.before.length);id(value,p.whole_after,"Whole intermediate after:"+kind+":"+i);}
  need(value===after,"Complete exact forward:"+kind);
  for(let i=pair.spans.length-1;i>=0;i--){const p=pair.spans[i];need(value.slice(p.at,p.at+p.after.length)===p.after,"Complete inverse span:"+kind+":"+i);value=value.slice(0,p.at)+p.before+value.slice(p.at+p.after.length);id(value,p.whole_before,"Whole intermediate inverse:"+kind+":"+i);}
  need(value===before,"Exact original inverse:"+kind);
 }
 const includes=(r,phrases,label)=>{for(const p of phrases)need(r.includes(p),label+":"+p);};
 includes(reader,[
  'ARTIFACT = 18353514321','RUN = 53026176308','EXPECTED_BYTES = 1390219',
  'state["metadata_requests"] += 1','state["original_archive_requests"] += 1','state["storage_requests"] += 1',
  'response = opener.open(urllib.request.Request(API + "/zip", headers=headers), timeout=30)',
  'response = opener.open(urllib.request.Request(location, headers={"User-Agent": headers["User-Agent"]}), timeout=30)',
  'metadata["workflow_run"]["repository_id"] == 1417407400',
  'response.read(EXPECTED_BYTES + 1)','hashlib.sha256(raw).hexdigest() != EXPECTED_SHA256',
  '(OUT / "original.zip").write_bytes(raw)','emit_payload("original-zip", raw)',
  'archive.read(entry)','"crc32": entry.CRC','entry.compress_type not in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)',
  'entry.file_size > 67108864 or total > 268435456','len(entries) > 128','SELECTED_TOTAL_LIMIT = 4194304',
  'payloads[entry.filename] = member','diagnostic = diagnostic_scope(payloads, rows)',
  'if len(by_path) != TARGET["regular_members"]','pin(raw) != TARGET["execution"]',
  'original cases' 
 ].filter(p=>p!=="original cases"),"Current exact recovery guard");
 need(reader.indexOf('emit_payload("original-zip", raw)')<reader.indexOf('with zipfile.ZipFile(io.BytesIO(raw))'),"Complete original ZIP emitted before member parsing");
 need(reader.indexOf('display_body(name, payloads[name])')<reader.indexOf('execution = exact_json(raw)'),"Failure detail emitted before a later typed-report refusal");
 need(reader.includes('if name in REQUIRED_SMALL:')&&reader.includes('if name.startswith(PREFIX + "phases/007-literal-source-rules/"):')&&reader.includes('for entry in sorted(entries, key=order_member):'),"Required small failure bodies prioritized over large data");
 includes(reader,[
  'body["expected"] != count or body["ran"] != count','type(body.get("expected")) is not int',
  'body.get("methods") != methods','body.get("failures") != []',
  'body.get("errors") != [] or body.get("skipped") != []','len(phases) != 7',
  '["owned-cases", "shared-owned-cases", "git", "git", "git", "git", "literal-source-rules"]',
  'pin(payloads[path]) != phase["identity"]','pin(payloads[member]) != wanted',
  'body.get("complete_streams") is not True','argv[3:5] != ["--rules-only", "--report-json"]',
  'type(counters.get(key)) is not int or counters[key] != 0',
  '"compiler_setup_executed": False','"recovery_native_execution": False','"original_failure_preserved": True',
  'limit = 65536','"complete_display": len(take) == len(raw)'
 ],"Exact diagnostic scope");
 function region(s,start,end){const a=s.indexOf(start),b=s.indexOf(end,a);if(a<0||b<0)throw Error("REGION");return s.slice(a,b);}
 for(const [start,end] of [
  ["def pin(raw):","TARGET = json.loads("],
  ["class NoRedirect(","opener = "],
  ['    state["original_archive_requests"] += 1','    rows = []']
 ]){if(start==="def pin(raw):"){const old=region(prior,start,"class NoRedirect(");need(region(reader,start,"TARGET = json.loads(").trim()===old.trim(),"Literal whole original pin/framing helpers");}
  else need(region(prior,start,end)===region(reader,start,end),"Literal whole transport region:"+start);}
 need(!reader.includes("subprocess")&&!reader.includes("exec(")&&!reader.includes("extractall")&&!reader.includes("execfile")&&!reader.includes("git push"),"No archived execution, source invocation or ref action");
 need(!reader.includes("\0"),"No raw NUL in proposed Python source");
 need(w.includes("contents: read")&&w.includes("actions: read")&&!/\b(?:contents|actions):\s*write\b/.test(w),"Read-only contents/Actions permissions");
 need(w.includes("github.run_attempt == 1")&&w.includes("github.event.before == '34314c7e4c519663108aba99ece502df588cc109'"),"Exact first-attempt expected-parent workflow boundary");
 need(w.includes("cancel-in-progress: false")&&w.includes("group: p196-original-artifact-18353514321"),"Dedicated no-cancellation original artifact lane");
 need(w.includes("persist-credentials: false")&&w.includes("sparse-checkout: /.github/public-shared-common00-recovery/"),"Exact narrow checkout without persisted credential");
 need(w.includes(R.reader.identity.sha256)&&w.indexOf("sha256sum --check --strict")<w.indexOf('python3 -I -B "$script"'),"Whole reader identity before acquisition");
 need(w.includes("ast.parse")&&w.includes("timeout-minutes: 3")&&w.includes("timeout-minutes: 6"),"Parse guard and finite job/step bounds");
 need(w.includes("if: always()")&&w.includes("compression-level: 0")&&w.includes("overwrite: false")&&w.includes("original-data-recovery"),"Original archive and receipt always preserved");
 need(S.proposed_files.length===2&&S.proposed_files.every(x=>x.mode==="100644")&&!S.proposed_files.some(x=>x.identity.git_blob===R.native_failure_display_proposal.identity.git_blob),"Only two recovery files, future native change unselected");
 const disp=raw("failure_display_method"),proposal=raw("native_failure_display_proposal");
 includes(disp,['self.record.get("status") != "FAILED_OR_INCOMPLETE"','remaining=262144','stream.read(min(65536,remaining))','"driver-error.txt"','"/stdout.log"','"/stderr.log"','whole=C.file_pin(path,1073741824)'],"Bounded future failure-only display");
 need(proposal.includes('except BaseException as display_error:')&&proposal.includes('str(display_error)[:1024]'),"Display refusal retained without replacing original failure");
 const dp=corr.future_display.spans;need(dp[0].before==="    def finish(self,error=None):"&&dp[1].before.startsWith('        print("PUBLIC_P196_FULL_RESULT'),"Future display changes only explicit method insertion and finish hook");
 const log=raw("original_LOG");
 need(log.includes("Artifact ID 18353514321")&&log.includes("Uploaded bytes 1390219")&&log.includes(target.sha256),"Exact retained LOG joins artifact metadata");
 need(log.includes('"git_blob": "8931a902861902b21399bae3bd8b7ca86c2603b2"')&&log.includes('PUBLIC_P196_FULL_RESULT'),"Exact retained execution identity observation");
 function diagModel(v,want){if(typeof v.expected!=="number"||!Number.isInteger(v.expected)||typeof v.ran!=="number"||!Number.isInteger(v.ran)||v.expected!==want||v.ran!==want||v.status!=="PASSED"||v.failures.length||v.errors.length||v.skipped.length)throw Error("case");return true;}
 for(const n of [25,40]){const valid={expected:n,ran:n,status:"PASSED",failures:[],errors:[],skipped:[]};need(diagModel(valid,n),"QualifiedJS actual-case shape:"+n);models.push({kind:"qualified_JS_case_shape",count:n});
  for(const [field,bad] of [["expected",true],["ran",n-1],["status","FAILED"],["failures",["x"]],["errors",["x"]],["skipped",["x"]]]){let refused=false;try{diagModel({...valid,[field]:bad},n);}catch{refused=true;}need(refused,"QualifiedJS refusal:"+n+":"+field);models.push({kind:"qualified_JS_case_refusal",count:n,field});}}
 const sample="complete original-byte model\n".repeat(2000);const chunks=[];for(let i=0;i<sample.length;i+=30720)chunks.push(sample.slice(i,i+30720));
 need(chunks.join("")===sample&&H.pin(chunks.join("")).git_blob===H.pin(sample).git_blob,"QualifiedJS complete ordered archive frame inverse");
 models.push({kind:"qualified_JS_UTF8_frame_model",parts:chunks.length});
 need(eq(S.authority,{Root_activation:null,original_ZIP_requests:0,original_LOG_requests_by_this_lane:0,original_LOG_owner:"Root",original_archive_owner:"Root",private_restore:false,native_execution:false,ref_mutation:false,Git_creation_from_runtime:false}),"No invented original request, native authority or ref action");
 need(S.actual_recovery_outcome===null&&S.actual_original_case_reports===null&&S.compiler_cause===null&&S.native_acceptance===null,"No diagnostic/native result before actual acquisition");
 return {schema:"p196.public-full.shared-first-failure.source-check-result.v1",status:"PASS_SOURCE_ONLY",source:H.pin(sourceRaw),records:S.record_count,conditions:checks.length,checks,qualified_JS_models:models.length,models,source_pairs:2,exact_spans:22,original_requests:0,actual_recovery:null,compiler_cause:null,native_acceptance:null,qualification:"Complete source/pair/control verification and qualified JavaScript models only. No original ZIP/LOG endpoint request, Python execution, native operation or speculative fix."};
};
