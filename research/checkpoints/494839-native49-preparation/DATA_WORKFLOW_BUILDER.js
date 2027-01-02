function buildNative49RawDataWorkflow(prior, cfg, H) {
  const checks = [];
  const require = (ok, label) => { checks.push({label, pass: !!ok}); if (!ok) throw Error(label); };
  const equal = (a,b,label) => require(H.equal(a,b),label);
  equal(H.textPin(prior.raw), prior.pin, "whole prior workflow identity");
  equal(prior.pin.git_blob, "95685a6791667547fe80514cf5f531774de0766a", "exact retained DATA48 workflow");
  require(cfg.raw_transport_selected === true, "final native49 raw transport is explicitly selected");
  for (const key of ["input","controller","helper","tests"]) {
    const p=cfg[key]; require(p && /^[0-9a-f]{40}$/.test(p.git_blob) && /^[0-9a-f]{64}$/.test(p.sha256) && Number.isInteger(p.bytes) && p.bytes>0, "complete "+key+" pin");
  }
  equal(cfg.helper.git_blob, "a19866445f6664a061e0dc1a46078d31736a7d87", "exact reviewed native raw helper");
  equal(cfg.tests.git_blob, "cf41968a11c9ab5bff59a3633912fcae9386608a", "exact six-case synthetic helper tests");
  require(cfg.controller.bytes<=3145728, "same native raw byte cap");
  require(Number.isInteger(cfg.document_count)&&cfg.document_count>=948, "all retained documents included");
  require(Number.isInteger(cfg.document_bytes)&&cfg.document_bytes>=166153826, "all retained document bytes included");
  let text=prior.raw;
  const frames=[];
  function once(before,after,label) {
    require(text.split(before).length-1===1, "one exact frame: "+label);
    frames.push({label,before,after});
    text=text.replace(before,after);
  }
  for (const [before,after] of [["Native48","Native49"],["native48","native49"],["NATIVE48","NATIVE49"]]) {
    const count=text.split(before).length-1;
    require(count>0,"existing route token "+before);
    frames.push({label:"exact route-token replacement",before,after,count,global:true});
    text=text.split(before).join(after);
  }
  once('INPUT_PIN = {"git_blob":"38f467dc39aa43078a39766736671068a5b59bd8","bytes":308190,"sha256":"a8973a2b99504c774a3cf0a801efab10818232f7eb9c1f16769c08895fc789ec"}',
       "INPUT_PIN = "+JSON.stringify(cfg.input)+"\n          CONTROLLER_PIN = "+JSON.stringify(cfg.controller)+"\n          RAW_HELPER_PIN = "+JSON.stringify(cfg.helper)+"\n          RAW_TESTS_PIN = "+JSON.stringify(cfg.tests), "exact input and raw transport pins");
  once('spec["document_count"] <= 948','spec["document_count"] <= '+cfg.document_count,"exact frozen document count");
  once('spec["document_bytes"] <= 166153826','spec["document_bytes"] <= '+cfg.document_bytes,"exact frozen catalog byte sum");
  const setup=[
    "          raw_helper_bytes = get_document(RAW_HELPER_PIN)",
    "          raw_tests_bytes = get_document(RAW_TESTS_PIN)",
    "          fixture_namespace = {}",
    '          exec(compile(raw_tests_bytes.decode("utf-8", errors="strict"),',
    '                       RAW_TESTS_PIN["git_blob"], "exec"), fixture_namespace)',
    '          raw_fixture_result = fixture_namespace["verify_native49_raw_transport_fixtures"](',
    "              raw_helper_bytes, RAW_HELPER_PIN)",
    '          assert raw_fixture_result["status"] == "PASS_EXACT_RAW_HELPER_BOUNDARIES"',
    '          assert raw_fixture_result["case_count"] == 6 and raw_fixture_result["findings"] == []',
    '          assert raw_fixture_result["actual_network_calls"] == 0',
    '          raw_fixture_pin = publish_document((json.dumps(raw_fixture_result, ensure_ascii=False,',
    '              indent=2) + "\\n").encode("utf-8"))',
    '          raw_namespace = {"urllib": urllib, "hashlib": hashlib, "os": os}',
    '          exec(compile(raw_helper_bytes.decode("utf-8", errors="strict"),',
    '                       RAW_HELPER_PIN["git_blob"], "exec"), raw_namespace)',
    "          raw_controller_receipts = []"
  ].join("\n");
  once("          def acquire(row):", setup+"\n          def acquire(row):", "exact helper tests and loader");
  once("              raw = get_document(pin)\n              path = documents / pin[\"git_blob\"]",
       [
         "              if pin == CONTROLLER_PIN:",
         '                  raw, actual = raw_namespace["fetch_exact_native49_controller_raw"](pin)',
         "                  assert actual == pin",
         "                  raw_controller_receipts.append(actual)",
         "              elif pin == RAW_HELPER_PIN:",
         "                  raw = raw_helper_bytes",
         "              elif pin == RAW_TESTS_PIN:",
         "                  raw = raw_tests_bytes",
         "              else:",
         "                  raw = get_document(pin)",
         '              path = documents / pin["git_blob"]'
       ].join("\n"), "one current raw controller acquisition with cache reuse");
  once('          assert len(readback) == spec["document_count"]',
       '          assert len(readback) == spec["document_count"]\n          assert raw_controller_receipts == [CONTROLLER_PIN]', "actual raw request identity and cardinality");
  once('              "execution": execution,',
       [
         '              "execution": execution,',
         '              "raw_transport": {"helper": RAW_HELPER_PIN, "tests": RAW_TESTS_PIN,',
         '                  "synthetic_result": raw_fixture_pin, "synthetic_case_count": 6,',
         '                  "actual_controller": raw_controller_receipts[0],',
         '                  "actual_controller_requests": 1, "raw_byte_cap": 3145728,',
         '                  "retry": False, "fallback": False},'
       ].join("\n"), "original envelope raw transport evidence");
  require(text.includes('CHECKER_PIN = {"git_blob":"424020fe9660fabdc394caa1816be8aa7ae6da83","bytes":26859,"sha256":"6dd12690608a662f36798c908f1f07d930f9dfca163c14be5861124d74740140"}'),"offline checker literal");
  for (const piece of ["timeout-minutes: 15","timeout=300","max_workers=4",'child_environment.pop("GITHUB_TOKEN", None)','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_RUN_NUMBER"] == "1"','assert result["status"] == "PASS_COMPLETE_PINNED_VALIDATION"'])
    require(text.includes(piece),"retained gate "+piece);
  return {schema:"P196_ROOT_NATIVE49_RAW_DATA_WORKFLOW_BUILD_V1",workflow:{raw:text,pin:H.textPin(text)},inverse:{before:prior.pin,after:H.textPin(text),frames},checks,findings:[],actual_calls:0};
}
