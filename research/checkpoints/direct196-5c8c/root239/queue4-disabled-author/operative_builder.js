return function build(I,H,edit){
const doc=x=>JSON.parse(x.body),artifact=x=>{const body=JSON.stringify(x,null,2)+"\n";return{body,pin:H.pin(body)}};
const names=["Four","Two","First","Last","Low"],specs=names.map(n=>doc(I.specs[n]));
const fixed=specs.map((s,i)=>[s.source_git_sha1,s.module,s.ordered_native_events,i===3?[specs[2].source_git_sha1]:[]]);
const locals=Object.values(I.local_descriptors).map(d=>d.source.git_blob);
function pyTuple(xs){return "("+xs.map(x=>typeof x==="string"?JSON.stringify(x):x).join(",")+(xs.length===1?",":"")+")";}
const fixedText="FIXED = (\n"+fixed.map(([s,m,e,d])=>"    ("+JSON.stringify(s)+",\n     "+JSON.stringify(m)+", "+pyTuple(e)+", "+pyTuple(d)+"),").join("\n")+"\n)";
const localText="INITIAL_LOCAL_SOURCES = (\n"+locals.map(s=>"    "+JSON.stringify(s)+",").join("\n")+"\n)";
const oldPolicy=I.policy.body;
const policy=edit(oldPolicy,[
 {label:"exact-five-cap-identities-events-and-real-dependency",before:oldPolicy.slice(oldPolicy.indexOf("FIXED = ("),oldPolicy.indexOf("\nINITIAL_LOCAL_SOURCES")),after:fixedText},
 {label:"six-original-qualified-local-providers",before:oldPolicy.slice(oldPolicy.indexOf("INITIAL_LOCAL_SOURCES = ("),oldPolicy.indexOf("\nINITIAL_PROVIDER_COUNT")),after:localText},
 {label:"exact-initial89-provider-count",before:"INITIAL_PROVIDER_COUNT = 88",after:"INITIAL_PROVIDER_COUNT = 89"},
 {label:"trace-is-required-copy-only-provider",before:'plan["trace_scope"]=="CONSUMPTION_ONLY_NOT_A_PROVIDER"',after:'plan["trace_scope"]=="QUALIFIED_COPY_ONLY_PROVIDER_REQUIRED_BY_SELECTED_CAPS"'},
 {label:"trace-required-message",before:'"Trace must not be inserted as an unused provider"',after:'"Trace is a required original qualified copied provider for these caps"'},
 {label:"six-local-custody-records",before:'len(plan["initial_local_providers"])==5',after:'len(plan["initial_local_providers"])==6'}
],H);
const oldR=I.runner.body;
const start=oldR.indexOf("    three=D.LOCAL_PROVIDER_RULES["),end=oldR.indexOf('    return import_exact("original_four_gate_support"',start);
const rulesText="    rules=json.loads("+JSON.stringify(JSON.stringify(I.local_rules))+")\n"+
"    D.LOCAL_PROVIDER_RULES=rules\n"+
"    need(set(D.LOCAL_VERIFIED_SPECS)==set(rules),\n"+
'         "Wrong six original singleton provider descriptors")\n';
const rchanges=[
 {label:"fourth-queue-header",before:'"""Disabled third fixed-five queue. Copy88 qualified providers; preserve four gates per independent leaf."""',after:'"""Disabled fourth fixed-five cap queue. Copy89 qualified providers; preserve four gates and the exact first-to-last G47 dependency."""'},
 {label:"unique-queue4-context",before:"fixed_five3_v1",after:"fixed_five4_v1"},
 {label:"unique-queue4-control-root",before:"fixed_five_native_queue3_v1",after:"fixed_five_native_queue4_v1"},
 {label:"six-original-singleton-rule-selection",before:oldR.slice(start,end),after:rulesText},
 {label:"immediate-original-queue3-reservation",before:'immediate=C["preceding_fixed_queue2"]["guard"]',after:'immediate=C["preceding_fixed_queue3"]["guard"]'},
 {label:"exact-original-queue3-guard",before:'immediate["pin"]["git_blob"]=="502a1e97a17e1a60170aa08ec9b551f90f921b5a"',after:'immediate["pin"]["git_blob"]=="75ca5508ba9195e873dc92092c4629e40166e8be"'},
 {label:"queue3-reservation-message",before:'"Original queue2 owner reservation prefix differs"',after:'"Original queue3 owner reservation prefix differs"'},
 {label:"seventh-existing-peer-schema",before:'"""Read one of six exact, pinned existing independent-review schemas."""',after:'"""Read one of seven exact, pinned existing independent-review schemas."""'},
 {label:"nested-existing-git-id-peer",before:'    else:\n        raise QueueError("Unsupported original distinct peer format")',
  after:'    elif row["source_peer_format"]=="NESTED_SELECTED_GIT_IDS_FAILED_PACKET":\n'+
'        need(peer["failed"]==0,"Original distinct source peer has findings")\n'+
'        for kind,field in (("source","source"),("full","audit"),("imported","imported_axiom"),("plan","plan")):\n'+
'            need(peer["selected"][kind]==files[field]["pin"]["git_blob"],\n'+
'                 "Original nested peer exact Git identity differs")\n'+
'        return\n'+
'    else:\n        raise QueueError("Unsupported original distinct peer format")'},
 {label:"provider-matrix89",before:'len(P["providers"])==88',after:'len(P["providers"])==89'},
 {label:"shared-union89",before:'len(basis)==len(providers)==88',after:'len(basis)==len(providers)==89'},
 {label:"promotion-cardinality89to94",before:'88<=len(providers)<=93',after:'89<=len(providers)<=94'},
 {label:"context193-plus-accepted-promotions",before:'191+len(providers)-88',after:'193+len(providers)-89'},
 {label:"initial-ready89",before:'"provider_count":88,"initial_provider_count":88',after:'"provider_count":89,"initial_provider_count":89'},
 {label:"prepare-summary89and193",before:'"provider_count":88,"context_files":191',after:'"provider_count":89,"context_files":193'},
 {label:"prepared-provider-count89",before:'R["provider_count"]==88',after:'R["provider_count"]==89'},
 {label:"per-leaf-initial89-metadata",before:'{"initial_provider_count":88',after:'{"initial_provider_count":89'}
];
const runner=edit(oldR,rchanges,H);
const oldA=I.authority.body;
let aBlock=oldA.slice(oldA.indexOf('    prior2=C["preceding_fixed_queue2"]'),oldA.indexOf('    if ENTRY_READY_PIN is not None:'));
aBlock=aBlock.replaceAll("prior2","prior3").replaceAll("queue2","queue3").replaceAll("Queue2","Queue3").replaceAll("QUEUE2","QUEUE3").replaceAll("accepted2","accepted3").replaceAll("done2","done3").replaceAll("result2","result3");
const oldIds=doc(I.old_selection).targets.map(t=>t.source.git_blob),q3=doc(I.queue3_outcome).completion.source_order;
const replace=(a,b)=>{if(!aBlock.includes(a))throw Error("authority append expected "+a);aBlock=aBlock.split(a).join(b);};
oldIds.forEach((s,i)=>replace(s,q3[i]));
replace("53031160724","53039924746");replace("164207650509","164236622218");
replace("709277b64a236cb1afaa3218ac0d0348b9a23942","510bdb0092e7387f27442ab60dd7b4fe305544af");
replace("502a1e97a17e1a60170aa08ec9b551f90f921b5a","75ca5508ba9195e873dc92092c4629e40166e8be");
replace("1029bed9a7316868aa5740baaab915005af749f6","5fb0745959bf6e60b83804b97db27aefe8a32a41");
replace("cb90b8297908391019e4750d3fe1bb7ef1838a61","2d854e1744523d4f42a79e3b35bee79a1023aedb");
replace('F["post_basis_entries"][:13]','F["post_basis_entries"][:18]');
replace("retained13","retained18");
replace('F["post_basis_entries"][13+index]','F["post_basis_entries"][18+index]');
replace("fixed_five2_v1","fixed_five3_v1");
replace("Measured actual5 failure","Measured G47 history failure");
const beforeTail='             "e8c50b0b492e8eb9828aad391840e3f7094bd819"],\n         "Missing exact original646';
const afterTail='             "e8c50b0b492e8eb9828aad391840e3f7094bd819"] and\n'+
'         [x["source"] for x in F["post_basis_entries"][18:]]=='+JSON.stringify(q3)+',\n'+
'         "Missing exact original646';
const authority=edit(oldA,[
 {label:"queue4-authority-header",before:"The third queue retains both partial predecessor queues and all18 post-basis entries.\nOnly clock9187,24c and three exact accepted queue2 results are copied; no old source is retried.",after:"The fourth queue retains three partial predecessor queues and all23 post-basis entries.\nSix already qualified original singleton results are copied; no queue3 provider or source is retried."},
 {label:"23-authentic-post-basis-entries",before:'len(F["post_basis_entries"])==18',after:'len(F["post_basis_entries"])==23'},
 {label:"preserve-exact-five-queue2-entry-slice",before:'F["post_basis_entries"][13:]',after:'F["post_basis_entries"][13:18]'},
 {label:"add-five-actual-queue3-consumed-identities",before:beforeTail,after:afterTail},
 {label:"retain-queue2-reservation-prefix",before:'prior2_guard["root_reserved_sources"]==BASE_ROOT_RESERVED',after:'prior2_guard["root_reserved_sources"]==BASE_ROOT_RESERVED[:len(prior2_guard["root_reserved_sources"])]'},
 {label:"append-exact-original-queue3-result-validation",before:'    if ENTRY_READY_PIN is not None:',after:aBlock+'    if ENTRY_READY_PIN is not None:'},
 {label:"retain-queue3-in-authority-output",before:'"preceding_fixed_queue":prior_queue,"preceding_fixed_queue2":prior2,',after:'"preceding_fixed_queue":prior_queue,"preceding_fixed_queue2":prior2,"preceding_fixed_queue3":prior3,'}
],H);
return{runner,policy,authority,finalizer:I.finalizer,local_rules:artifact(I.local_rules),native_calls:0,python_tests:"NOT_RUN",fixed,locals};
};