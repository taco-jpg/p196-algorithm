function(input,H){
const checks=[];const check=(name,ok,detail)=>{checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
const {baseline,current,reader,inverse,histories,config,workflow}=input;
const blocks=s=>{const m=[...s.matchAll(/^(def|class)\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return m.map((x,i)=>{let end=i+1<m.length?m[i+1].index:s.indexOf("\nif __name__",x.index);if(end<0)end=s.length;return {kind:x[1],name:x[2],text:s.slice(x.index,end),pin:H.pin(s.slice(x.index,end))};});};
for(const [n,r]of Object.entries({baseline,current,reader}))check(n+" full pin",JSON.stringify(H.pin(r.raw))===JSON.stringify(r.pin));
check("baseline bytes equal inverse original_full",baseline.raw===inverse.original_full);
check("current bytes equal inverse current_full",current.raw===inverse.current_full);
check("exact eight complete inverse regions",inverse.operations.length===8);
let forward=baseline.raw;const regions=[];
for(const [i,o]of inverse.operations.entries()){
check("forward "+i+" complete before region",forward.slice(o.at,o.at+o.before.length)===o.before);
forward=forward.slice(0,o.at)+o.after+forward.slice(o.at+o.before.length);
regions.push({label:o.label,at:o.at,before:o.before,after:o.after,before_pin:H.pin(o.before),after_pin:H.pin(o.after)});
}
check("whole forward exact",forward===current.raw);
let backward=current.raw;
for(let i=inverse.operations.length-1;i>=0;i--){const o=inverse.operations[i];check("inverse "+i+" complete after region",backward.slice(o.at,o.at+o.after.length)===o.after);backward=backward.slice(0,o.at)+o.before+backward.slice(o.at+o.after.length);}
check("whole predecessor exact",backward===baseline.raw);
const bb=blocks(baseline.raw),cb=blocks(current.raw),rb=blocks(reader.raw),bm=new Map(bb.map(x=>[x.name,x])),cm=new Map(cb.map(x=>[x.name,x])),rm=new Map(rb.map(x=>[x.name,x]));
check("25 complete baseline blocks",bb.length===25);check("26 complete current blocks",cb.length===26);check("16 complete reader blocks",rb.length===16);
const changed=new Set(["mock_main","test_02_fixed_config_and_three_histories","test_03_exact_live_original_identity","test_10_exclusive_output_stream_and_acquisition_latch","main"]);
const pairs=[];
for(const b of bb){const c=cm.get(b.name);check("retained complete block "+b.name,!!c);const exact=b.text===c.text;if(!changed.has(b.name))check("unchanged complete block "+b.name,exact);else check("only expected block changes "+b.name,!exact);pairs.push({name:b.name,exact,before:b,after:c});}
check("sole new helper",cb.filter(x=>!bm.has(x.name)).map(x=>x.name).join(",")==="invented_live_original");
const oldTests=bb.filter(x=>/^test_/.test(x.name)),newTests=cb.filter(x=>/^test_/.test(x.name));
check("fixed twelve test definitions",oldTests.length===12&&newTests.length===12);
check("same ordered twelve IDs",oldTests.map(x=>x.name).join("\n")===newTests.map(x=>x.name).join("\n"));
check("nine whole old cases exact",oldTests.filter(x=>x.text===cm.get(x.name).text).length===9);
const t10=bm.get("test_10_exclusive_output_stream_and_acquisition_latch").text;
check("case10 sole output prefix",t10.replace("p196-native195-log-recovery2-evidence","p196-native47-log-recovery2-evidence")===cm.get("test_10_exclusive_output_stream_and_acquisition_latch").text);
for(const name of ["deny_external_io","load_context","history_gate","test_08_partial_prefix_and_main_failure_retention","test_11_real_activation_inverse_with_mocked_git","test_12_mocked_api_redirect_download_and_no_token_forwarding"])check("full inherited safety body "+name,bm.get(name).text===cm.get(name).text);
const deny=cm.get("deny_external_io").text;
for(const x of ['(socket, "create_connection")','(socket.socket, "connect")','(subprocess, "run")','(subprocess, "Popen")','(os, "system")','(urllib.request, "urlopen")'])check("external entry denied "+x,deny.includes(x));
const fixturePins=current.raw.slice(current.raw.indexOf("READER_PIN ="),current.raw.indexOf("REQUIRED_TESTS"));
for(const pin of [reader.pin,...Object.values(config.bindings)]){check("literal full pin "+pin.git_blob,fixturePins.includes(pin.git_blob)&&fixturePins.includes(pin.sha256)&&fixturePins.includes(String(pin.bytes)));}
const term=histories.terminal_metadata,first=histories.first_request_failure,latch=histories.first_request_latch;
check("actual retained summary lacks job head and attempt",term.jobs.length===1&&!Object.hasOwn(term.jobs[0],"head_sha")&&!Object.hasOwn(term.jobs[0],"run_attempt")&&!Object.hasOwn(term,"job"));
check("exact original identities",term.run.id===52058838562&&first.run_id===52058838562&&latch.run_id===52058838562&&term.jobs[0].id===160966882526&&first.job_id===160966882526&&latch.job_id===160966882526);
check("first unknown retained",first.status==="ORIGINAL_RESPONSE_UNKNOWN_TRANSPORT_CLOSED_NO_RETRY"&&first.original_log_request_count===1&&first.decoded_original_log_bytes_observed===0);
const t2=cm.get("test_02_fixed_config_and_three_histories").text;
const variants=[...t2.matchAll(/^\s+\("([^"]+)", (\[[^\]]*\]), (.+), "([^"]+)"\),$/gm)].map(x=>({label:x[1],path:JSON.parse(x[2]),wrong:JSON.parse(x[3].replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false")),fragment:x[4]}));
check("56 current history negative variants",variants.length===56);
for(const [i,v]of variants.entries()){let z=histories[v.label];for(const p of v.path){check("variant "+i+" existing path "+p,z!==null&&z!==undefined&&Object.hasOwn(z,p));z=z[p];}check("variant "+i+" actual changed value",JSON.stringify(z)!==JSON.stringify(v.wrong));check("variant "+i+" exact actual rejection fragment",rm.get("validate_frozen").text.includes(v.fragment));}
const t3=cm.get("test_03_exact_live_original_identity").text;
for(const field of ["head_sha","run_attempt"]){check("historical omission asserted "+field,t2.includes('"'+field+'" not in historical["jobs"][0]'));check("invented live helper has "+field,cm.get("invented_live_original").text.includes('"'+field+'"'));check("live reader still requires "+field,rm.get("validate_original").text.includes('job["'+field+'"]'));check("live fixture rejects missing "+field,t3.includes('["head_sha", "run_attempt"]')&&t3.includes('missing.pop(field)')&&t3.includes('KeyError'));}
check("mock main only fake API",cm.get("mock_main").text.includes('mock.patch.object(api, "API", FakeAPI)')&&cm.get("mock_main").text.includes('live_run, live_job = invented_live_original(ctx)'));
check("main fixed12 all cases",cm.get("main").text.includes('len(TESTS) == REQUIRED_TESTS == 12')&&cm.get("main").text.includes('for test in TESTS:')&&cm.get("main").text.includes('return 0 if passed == 12 and len(outcomes) == 12 else 1'));
check("main fixed current report schema",cm.get("main").text.includes('"p196-native47-recovery2-synthetic12-result-v1"'));
check("workflow120s2GiB before reader",workflow.includes('120s python3 -')&&workflow.includes('resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))')&&workflow.indexOf('gate/tests.py')<workflow.indexOf('gate/reader.py \\\n'));
check("workflow fixture failure exits",workflow.includes('exit "$fixture_rc"'));
check("workflow exact12",workflow.includes('cfg["required_synthetic_tests"] != 12'));
check("inert stage config",config.ready===false&&config.tests.git_blob===current.pin.git_blob&&config.reader.git_blob===reader.pin.git_blob);
const called=[...new Set([...current.raw.matchAll(/\b(?:api|client|reader)\.([A-Za-z_][A-Za-z0-9_]*)\s*\(/g)].map(x=>x[1]))].sort();
return {schema:"p196-native47-recovery2-independent-fixture-comparison-v1",status:"PASS_STATIC_SOURCE_ONLY_HOSTED12_PENDING",checks,count:checks.length,regions,complete_fixture_blocks:pairs,new_complete_helper:cm.get("invented_live_original"),complete_reader_blocks:rb,actual_history_negative_variants:variants,called_API_names:called,subject_pins:{baseline:baseline.pin,current:current.pin,reader:reader.pin},executions:{Python_AST:0,fixture:0,reader:0,network:0,original_log:0,Lean:0}};
}
