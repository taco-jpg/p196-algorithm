function auditArchiveFixture(d,H,E){
 const checks=[];function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),src=d.source.text;
 for(const key of ["source","reader","contract","source_review","inputs_template","workflow","baseline"])
  check("whole pin "+key,same(H.pin(d[key].text),d[key].pin));
 const cfg=JSON.parse(d.inputs_template.text),contract=JSON.parse(d.contract.text),api=d.api.value;
 const own=E(src,d.source.pin,"tests.py",H),called=E(d.reader.text,d.reader.pin,"reference/reader.py",H);
 check("own top29",own.top.length===29);check("own methods9",own.methods.length===9);
 check("called top21",called.top.length===21);check("called methods8",called.methods.length===8);
 check("all own exact",same(own.top,api.own_top)&&same(own.methods,api.own_class_methods));
 check("all called exact",same(called.top,api.called_top)&&same(called.methods,api.called_class_methods));
 for(const r of [...api.own_top,...api.own_class_methods,...api.called_top,...api.called_class_methods]){
  const text=r.source_file==="tests.py"?src:d.reader.text;
  check("full reconstruction "+r.source_file+" "+r.name,r.type+r.separator+r.body===r.full);
  check("full source interval "+r.source_file+" "+r.name,
    H.utf8(text.slice(0,text.indexOf(r.full))).length===r.start_byte&&r.end_byte-r.start_byte===H.utf8(r.full).length);
  check("all declaration pins "+r.source_file+" "+r.name,
    same(H.pin(r.full),r.full_pin)&&same(H.pin(r.type),r.type_pin)&&same(H.pin(r.body),r.body_pin));
 }
 const cases=own.top.filter(r=>/^test_\d\d_/.test(r.name));
 check("twelve case functions",cases.length===12);
 const registry=/TESTS = \(([\s\S]*?)\n\)/.exec(src);
 check("exact registry",!!registry&&same(registry[1].split(",").map(x=>x.trim()).filter(Boolean),cases.map(x=>x.name)));
 for(let i=0;i<12;i++)check("case ordinal "+(i+1),cases[i].name.startsWith("test_"+String(i+1).padStart(2,"0")+"_"));
 const constants=[["READER_PIN",d.reader.pin],["CONTRACT_PIN",d.contract.pin],["SOURCE_PEER_PIN",cfg.source_peer],["HISTORY_PINS",cfg.bindings]];
 for(const [name,value]of constants)check("literal constant "+name,src.includes(name+" = "+JSON.stringify(value,null,4)));
 check("exact metadata nine",Object.keys(cfg.bindings).length===9);
 check("exact member count17",cfg.expected_members.length===17);
 check("contract fixed12",cfg.required_synthetic_tests===12);
 check("same source and contract input pins",same(cfg.reader,d.reader.pin)&&same(cfg.contract,d.contract.pin));
 check("source review pinned",same(cfg.source_peer,d.source_review.pin));
 check("inert input",cfg.ready===false&&cfg.tests===null&&cfg.fixture_peer===null);
 for(const value of ["--report", "P196_NATIVE47_ARCHIVE_CUSTODY_RESULT_BASE64=", "p196-native47-archive-custody-synthetic12-result-v1",
  "DENIED_BEFORE_EXTERNAL_ACTION","unknown prior blob publication", "complete_receipt_success_revoked"]){
  check("required source contract "+value,src.includes(value)||d.reader.text.includes(value));
 }
 for(const name of ["socket", "create_connection", "connect_ex", "sendto", "urlopen", "OpenerDirector", "Popen", "posix_spawn", "execve"])
  check("denied IO "+name,own.top.find(r=>r.name==="deny_external_io").full.includes('"'+name+'"')||own.top.find(r=>r.name==="deny_external_io").full.includes(name));
 const testAPIs=[
  ["strict_json","verify_bytes","validate_frozen"],["validate_activation","validate_live"],
  ["CustodyAPI","json_request","request"],["download_archive","validate_redirect","NoRedirect"],
  ["stream_body"],["pin_file","verify_archive","split_utf8"],["read_members"],
  ["validate_member_metadata"],["put_blob"],["retain_members"],
  ["run_mocked_main"],["run_mocked_main","api.main"],
 ];
 for(let i=0;i<12;i++)for(const name of testAPIs[i])check("case"+(i+1)+" API "+name,cases[i].full.includes(name));
 const mocked=own.top.find(r=>r.name==="run_mocked_main").full;
 for(const name of ["validate_activation","CustodyAPI","signal","monotonic","pin_file","atomic_json","read_members"])
  check("mocked main boundary "+name,mocked.includes('mock.patch.object(api')&&mocked.includes('"'+name+'"'));
 for(const mode of ["invalid_scope","wrong_fixture_peer","missing_token","latch_collision","partial_download",
  "initial_hash_failure","unknown_blob","final_hash_failure","late_finalization","final_receipt_failure"])
  check("main failure mode "+mode,cases[11].full.includes('"'+mode+'"')&&mocked.includes('"'+mode+'"'));
 check("hash max60 assertion",mocked.includes("deadline <= 60.0"));
 check("final receipt deadline test",mocked.includes('clock.value = api.LIMITS["controller_wall_seconds"] + 1.0'));
 check("archive before interpretation",mocked.includes('require(("archive_published",) in events'));
 check("exclusive output assertion",cases[11].full.includes('"existing custody output"'));
 check("whole source inverse",d.inverse.value.operations.length===1&&d.inverse.value.operations[0].offset===0&&
  d.inverse.value.operations[0].old===d.baseline.text&&d.inverse.value.operations[0].new===src);
 const old=E(d.baseline.text,d.baseline.pin,"history/original_recovery2_tests.py",H);
 const unchanged=["require","pins","json_bytes","Response","SequenceClock","BrokenResponse"];
 for(const name of unchanged)check("retained exact helper "+name,own.top.find(x=>x.name===name).full===old.top.find(x=>x.name===name).full);
 check("workflow fixed12 call",d.workflow.text.includes("required_synthetic_tests\"] != 12")&&d.workflow.text.includes("--report"));
 check("workflow source/API/fixture AST only after activation",d.workflow.text.includes('if cfg["ready"] is not True')&&d.workflow.text.includes('ast.parse'));
 check("source prep no invocation",api.fixture_invocations===0&&api.reader_invocations===0&&api.native_invocations===0);
 return {schema:"p196-native47-archive-custody-synthetic12-author-static-v1",
  status:"PASS_SOURCE_AND_API_COMPARISON_ONLY",checks,check_count:checks.length,
  complete_own_top:29,complete_own_methods:9,complete_called_top:21,complete_called_methods:8,cases:12,
  Python_AST_performed:false,fixture_execution:false,reader_execution:false,archive_access:false,
  real_network_requests:0,subprocess_invocations:0,native_invocations:0,
  limitation:"Source/static checks are not a hosted Python syntax or synthetic execution result."};
}
