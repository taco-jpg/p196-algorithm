function authorCheck(fixture,controller,config,bindings,prior,delta,H,extract){
 const checks=[],yes=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const functions=extract(fixture.text,H),tests=functions.filter(x=>/^test_\d\d_/.test(x.name)),cd=extract(controller.text,H);
 const calls=[...new Set([...fixture.text.matchAll(/\bm\.([A-Za-z_]\w*)\(/g)].map(m=>m[1]))].sort();
 yes("frozen-controller",H.pin(controller.text).git_blob==="5d36405c1190883070642c699dbe45db73c25226");
 yes("fixture-pin",H.pin(fixture.text).git_blob===fixture.pin.git_blob);
 yes("twenty-test-methods",tests.length===20&&new Set(tests.map(d=>d.name)).size===20);
 for(let i=0;i<20;i++)yes("case-number:"+i,tests[i].name.startsWith("test_"+String(i+1).padStart(2,"0")+"_"));
 const fragments=["REQUIRED_TESTS = 20",'parser.add_argument("--report", required=True)',"resource.RLIMIT_AS, (2147483648, 2147483648)","resource.RLIMIT_CPU, (120, 120)","signal.alarm(120)","result.wasSuccessful() and result.testsRun == REQUIRED_TESTS","suite.countTestCases() != REQUIRED_TESTS","and not result.skipped and not result.expectedFailures","and not result.unexpectedSuccesses",'cls.config["controller"] != CONTROLLER_PIN','set(cls.config["bindings"]) != BOUND_NAMES'];
 fragments.forEach((x,i)=>yes("fixed-interface:"+i,fixture.text.includes(x)));
 yes("no-main-call",!/\bm\.main\s*\(/.test(fixture.text));
 yes("no-shell-or-process-call",!/\b(?:subprocess\.|os\.system\(|os\.exec|Popen\()/.test(fixture.text));
 for(const x of ["urllib.request.build_opener","urllib.request.urlopen","socket.create_connection"])yes("network-guard:"+x,fixture.text.includes('mock.patch("'+x+'"'));
 yes("frozen-pin-literals",fixture.text.includes(controller.pin.git_blob)&&fixture.text.includes(controller.pin.sha256));
 yes("staged-metadata-readonly",!/\(STAGE \/ [^\n]+\)\.write_/.test(fixture.text));
 yes("ten-bound-files",Object.keys(config.json.bindings).length===10);
 for(const [name,pin]of Object.entries(config.json.bindings)){const r=bindings[name];const p=H.pin(r.text);yes("metadata-full-pin:"+name,p.git_blob===pin.git_blob&&p.bytes===pin.bytes&&p.sha256===pin.sha256);}
 for(const name of calls)yes("called-complete-controller-API:"+name,cd.some(d=>d.indent===0&&d.name===name));
 const requirements={
 "01":["strict_json","full_pin","verify_bytes"],"02":["symlink_to","FileExistsError","write_new"],
 "03":["99932354","archive.opened","140"],"04":["ZIP_BZIP2","S_IFLNK","total_declared_uncompressed_bytes"],
 "05":["139","19","bind_selection"],"06":["envelope_git_blob","original_result_subject_index","read_from_artifact"],
 "07":["INLINE_PUBLICATION.json","INLINE_RETENTION.json","excluded_failed_or_blocked"],
 "08":["GITHUB_RUN_ATTEMPT","required_synthetic_tests","validate_context"],
 "09":["raw_object_installed","bounded_gzip_verified"],"10":["integer-false","compressed-digest","envelope_bytes"],
 "11":['gzip.compress(b"x"',"compressed[:-8]","git_blob"],
 "12":["acquire_once","ORIGINAL_ACQUISITION_LATCH.json","opener.open.call_count"],
 "13":["transport-before","partial","wrong-whole-hash","overflow"],"14":["PATCH","DELETE","absent_ok=True","created"],
 "15":["git_blob_publish","base64","call_count"],"16":["before_git_blob","check_tree_delta","require_absent_prefix"],
 "17":["ref-retry","publication-unowned-path","reference_create_attempts"],
 "18":["158","unknown-create","PUBLICATION_PREFIX","/git/refs"],
 "19":["standalone_git_blob_readback","scope_completion_independent","SELECTED_PROGRESS.json"],
 "20":["wrong-order","priority-provenance","overflow","truncated"]};
 for(const [number,need]of Object.entries(requirements)){const body=tests.find(d=>d.name.startsWith("test_"+number+"_")).full;for(const text of need)yes("case-contract:"+number+":"+text,body.includes(text));}
 let inverse=fixture.text;for(const e of [...delta.json.edits].reverse()){yes("inverse-unique:"+e.label,inverse.split(e.after).length===2);inverse=inverse.replace(e.after,e.before);}yes("complete-draft-inverse",inverse===prior.text);
 return {checks,fixture_functions:functions,test_methods:tests,complete_called_APIs:calls.map(n=>cd.find(d=>d.indent===0&&d.name===n)),test_count:20,Python_parser_invocations:0,fixture_invocations:0,controller_invocations:0};
}
