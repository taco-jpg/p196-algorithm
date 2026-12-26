
function buildOffsetPairControls(baseline,facts,targets){
 const B=x=>typeof x==="string"?x:x.content,changes=[];
 function line(raw,prefix){const a=raw.split("\n").filter(x=>x.startsWith(prefix));if(a.length!==1)throw Error("Constant line "+prefix);return a[0];}
 function replace(path,raw,from,to,count=1){
  if(from===to||raw.split(from).length-1!==count)throw Error("Replacement count "+path+" "+from.slice(0,90));
  changes.push({path,from,to,count});return raw.split(from).join(to);
 }
 const MODULES=targets.map(x=>x.row.module),AUTHORITIES=Object.fromEntries(targets.map(x=>[x.row.module,[x.origin.packet_blob,x.origin.review_blob]]));
 const INCOMING="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 let prepare=B(baseline.files["prepare_zero_following.py"]);
 const rp=(a,b,n=1)=>{prepare=replace(facts.preparer,prepare,a,b,n);};
 rp("Copy exact accepted objects and stage three new reviewed sources, without proof execution.","Copy exact accepted Foundation, RepeatZero and Incoming objects, then stage two new full1 sources without proof execution.");
 rp(baseline.directory,facts.directory);rp(baseline.branch,facts.branch);
 rp(line(prepare,"MODULES="),"MODULES="+JSON.stringify(MODULES));
 rp(line(prepare,"AUTHORITIES="),"AUTHORITIES="+JSON.stringify(AUTHORITIES));
 rp(line(prepare,"REVIEW_EXPECTATIONS = "),"REVIEW_EXPECTATIONS="+JSON.stringify(targets.map(x=>["PASS_INDEPENDENT_SOURCE_API_MATH_FULL1_NATIVE_PENDING",x.review_check_count])));
 rp(line(prepare,"REPEAT_ZERO="),line(prepare,"REPEAT_ZERO=")+"\nINCOMING="+JSON.stringify(INCOMING));
 rp("p196-zero-following-three-payload-v1","p196-offset-seven-wrap-two-payload-v1");
 rp("p196-r91-zero-following-three-input-v1","p196-r91-offset-seven-wrap-two-input-v1");
 rp("zero_following_three_gate.py",facts.driver);
 const oldBinding="        adapter=load('r91_cohort_original_binding',directory/'repeat_zero_binding.py')\n        binding=adapter.require_ready(spec)\n        require(set(spec['dependencies'])=={FOUNDATION,REPEAT_ZERO} and spec['dependencies'][REPEAT_ZERO]==binding['identity'],'Exact two original dependencies required')";
 const newBinding="        incoming_adapter=load('r91_pair_original_incoming_binding',directory/'incoming_binding.py')\n        incoming_binding=incoming_adapter.require_ready(spec)\n        repeat_spec=incoming_adapter.repeat_zero_view(spec)\n        adapter=load('r91_cohort_original_binding',directory/'repeat_zero_binding.py')\n        binding=adapter.require_ready(repeat_spec)\n        require(set(spec['dependencies'])=={FOUNDATION,REPEAT_ZERO,INCOMING} and spec['dependencies'][REPEAT_ZERO]==binding['identity'] and spec['dependencies'][INCOMING]==incoming_binding['identity'],'Exact three accepted dependencies required')";
 rp(oldBinding,newBinding);
 rp("len(row['endpoints'])==len(row['type_examples'])==[1,2,1][index]","len(row['endpoints'])==len(row['type_examples'])==1");
 rp("Exact target full1/full2/full1 audits required","Both targets require the complete full1 audit");
 rp("repeat_zero_receipt=adapter.validate_repeat_zero(spec,originals,expected_repeat_zero,engine.parse_axioms)","repeat_zero_receipt=adapter.validate_repeat_zero(repeat_spec,originals,expected_repeat_zero,engine.parse_axioms)\n        expected_incoming=json.loads(payload['incoming/EXPECTED_ROW.json'])\n        incoming_originals={role:fetch(descriptor) for role,descriptor in incoming_binding['files'].items()}\n        incoming_receipt=incoming_adapter.validate_incoming(spec,incoming_originals,expected_incoming,engine.parse_axioms)");
 rp("'lean_source.py','repeat_zero_binding.py')","'lean_source.py','repeat_zero_binding.py','incoming_binding.py')");
 rp("        for role,raw in originals.items():","        for role,suffix in [('source','.lean'),('object','.olean')]: install(packet/('work/'+INCOMING.replace('.','/')+suffix),incoming_originals[role])\n        for role,raw in incoming_originals.items():\n            if role not in ('source','object'): install(packet/'provenance/incoming'/role,raw)\n        for role,raw in originals.items():");
 rp("'repeat-zero/EXPECTED_ROW.json'):","'repeat-zero/EXPECTED_ROW.json','incoming/EXPECTED_ROW.json'):");
 rp("        save(packet/'provenance/REPEAT_ZERO_COPY_RECEIPT.json',repeat_zero_receipt)","        save(packet/'provenance/REPEAT_ZERO_COPY_RECEIPT.json',repeat_zero_receipt)\n        save(packet/'provenance/INCOMING_COPY_RECEIPT.json',incoming_receipt)");
 rp("p196-r91-zero-following-three-control-v1","p196-r91-offset-seven-wrap-two-control-v1");
 rp("accepted_repeat_zero=binding,toolchain=","accepted_repeat_zero=binding,accepted_incoming=incoming_binding,toolchain=");
 rp("EXACT_THREE_TARGET_COHORT_PREPARED_NO_NATIVE","EXACT_TWO_TARGET_OFFSET_PAIR_PREPARED_NO_NATIVE");
 let driver=B(baseline.files["zero_following_three_gate.py"]);
 const rd=(a,b,n=1)=>{driver=replace(facts.driver,driver,a,b,n);};
 rd("Verify three new reviewed modules with exact accepted Foundation and RepeatZero; no old native.","Verify two new full1 offset-seven and E17/A9 modules with three exact accepted imports; no old native.");
 rd(line(driver,"MODULES = "),"MODULES = "+JSON.stringify(MODULES));rd("COUNTS = [1, 2, 1]","COUNTS = [1, 1]");
 rd(baseline.branch,facts.branch);
 rd('REPEAT_ZERO = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"\n','REPEAT_ZERO = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"\nINCOMING = '+JSON.stringify(INCOMING)+"\n");
 rd(line(driver,"SOURCE_AUTHORITIES = "),"SOURCE_AUTHORITIES = "+JSON.stringify(Object.fromEntries(targets.map(x=>[x.row.module,{packet_blob:x.origin.packet_blob,review_blob:x.origin.review_blob}]))));
 rd(line(driver,"GROUPS = "),'GROUPS = ["five_four_ten_seven_incoming1","five_four_seventeen_nine_incoming1"]');
 rd(line(driver,"SCOPES = "),'SCOPES = ["New actual offset-seven full1; exact accepted Foundation, RepeatZero and Incoming copied with zero old native.","New actual E17/A9 continuation full1; original Incoming batch context and accepted prefix validated with zero old native."]');
 rd("zero_following_three_gate.py",facts.driver);
 rd("Exactly the three frozen new cohort modules required","Exactly the two frozen new generic modules required");
 rd('["batched"] * 3','["batched"] * 2');
 rd("p196-r91-zero-following-three-control-v1","p196-r91-offset-seven-wrap-two-control-v1");
 rd('{FOUNDATION, REPEAT_ZERO}\n              and len(control["dependencies"]) == 2,\n              "Only exact accepted Foundation and RepeatZero may be staged"','{FOUNDATION, REPEAT_ZERO, INCOMING}\n              and len(control["dependencies"]) == 3,\n              "Only exact accepted Foundation, RepeatZero and Incoming may be staged"');
 rd("All three exact source authorities required","Both exact new source authorities required");
 rd('    adapter = load("r91_cohort_copy_only_binding", packet / "repeat_zero_binding.py")\n    bound = adapter.require_ready(control)','    incoming_adapter = load("r91_pair_copy_only_incoming_binding", packet / "incoming_binding.py")\n    incoming_bound = incoming_adapter.require_ready(control)\n    repeat_spec = incoming_adapter.repeat_zero_view(control)\n    adapter = load("r91_cohort_copy_only_binding", packet / "repeat_zero_binding.py")\n    bound = adapter.require_ready(repeat_spec)');
 rd("Original accepted Inlet identity differs","Original accepted RepeatZero identity differs");
 rd("adapter.validate_repeat_zero(control, material, expected_repeat_zero, h.parse_axioms)","adapter.validate_repeat_zero(repeat_spec, material, expected_repeat_zero, h.parse_axioms)\n    h.require(control['dependencies'][INCOMING] == incoming_bound['identity'], 'Original accepted Incoming identity differs')\n    incoming_material = {}\n    for role in incoming_adapter.REQUIRED:\n        if role in {'source', 'object'}:\n            suffix = '.lean' if role == 'source' else '.olean'\n            path = packet / 'work' / (INCOMING.replace('.', '/') + suffix)\n        else:\n            path = packet / 'provenance/incoming' / role\n        incoming_material[role] = path.read_bytes()\n    expected_incoming = json.loads((packet / 'provenance/incoming/EXPECTED_ROW.json').read_text())\n    incoming_adapter.validate_incoming(control, incoming_material, expected_incoming, h.parse_axioms)");
 rd('len(endpoints) == len(set(endpoints)) == 4, "Exactly four distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 2, "Exactly two distinct endpoints required"');
 rd('set(MODULES) | {FOUNDATION, REPEAT_ZERO}\n              and len(closure) == 5, "Exact three-new/two-old reachable closure differs"','set(MODULES) | {FOUNDATION, REPEAT_ZERO, INCOMING}\n              and len(closure) == 5, "Exact two-new/three-old reachable closure differs"');
 rd('h.NATIVE_PROCESSES == 9, "Exactly nine new native proof stages required"','h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"');
 rd("THREE_MODULES_FOUR_ENDPOINTS_PASS","TWO_MODULES_TWO_ENDPOINTS_PASS",2);
 rd("Three new reviewed targets in fixed order, four complete endpoint audits and nine new stages. Exact original Foundation and accepted RepeatZero are copied with zero old native. Each later target is blocked if an earlier target fails; complete original partial outcomes remain preserved.","Two new reviewed targets in fixed order, two complete endpoint audits and six new stages. Exact original Foundation, RepeatZero and Incoming are copied with zero old native. Incoming retains its genuine original batch context and accepted prefix; every original partial outcome is preserved.");
 rd('"native_processes": 9','"native_processes": 6');
 return {prepare,driver,changes};
}
