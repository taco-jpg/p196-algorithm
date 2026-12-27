function buildSixReceiver(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";
 const files={},frames=[];
 function exact(text,old,next,label,n=1){const got=text.split(old).length-1;if(got!==n)throw Error(label+" expected "+n+" occurrences, found "+got);frames.push({file:label.startsWith("workflow:")?"workflow_candidate.yml.txt":"receive_originals.py",label,before:old,after:next,count:n});return text.split(old).join(next);}
 let receiver=I.baseline.receiver.text;
 receiver=exact(receiver,"Receive four exact original bundles and publish seven accepted module carriers.","Receive two exact original bundles and publish six accepted module carriers.","doc");
 receiver=exact(receiver,'"r95-receive-seven-originals"','"r95-receive-six-originals"',"output-directory");
 receiver=exact(receiver,'"research/checkpoints/serotine95-receive-seven-originals-four-bundles"','"'+I.prefix+'"',"source-prefix");
 receiver=exact(receiver,'"p196-exact-seven-original-receiving"','"p196-exact-six-original-receiving"',"user-agent");
 receiver=exact(receiver,"ORIGINAL_IDS = ((51978201218, 17924315699), (51965385590, 17918488547),\n    (52119975011, 17979653518), (52137135594, 17986867919))","ORIGINAL_IDS = ((52148455639, 17991352850), (52155028193, 17994600286))","original-identities");
 receiver=exact(receiver,'"p196-four-bundle-seven-receiver-plan-v1"','"p196-two-bundle-six-receiver-plan-v1"',"plan-schema");
 receiver=exact(receiver,'"FROZEN_FOUR_ORIGINAL_RECEIVE"','"FROZEN_TWO_ORIGINAL_RECEIVE"',"frozen-status");
 receiver=exact(receiver,'config["original_download_limit"] == 4','config["original_download_limit"] == 2',"request-limit");
 receiver=exact(receiver,'"Four independent one-shot latches"','"Two independent one-shot latches"',"request-label");
 receiver=exact(receiver,'"p196-four-bundle-seven-receiver-control-review-v1"','"p196-two-bundle-six-receiver-control-review-v1"',"report-schema");
 receiver=exact(receiver,'sum(len(row["providers"]) for row in cases) == 7 and\n        sum(row["selected_member_count"] for row in cases) == 61, "Seven providers and61 original members")',
  'sum(len(row["providers"]) for row in cases) == 6 and\n        sum(row["selected_member_count"] for row in cases) == 48, "Six providers and48 original members")\n    require(config["group_count"] == len(cases) == 2 and config["selected_module_count"] == 6 and\n        config["selected_member_count"] == 48 and config["full_endpoint_count"] == 8 and\n        sum(len(p["endpoints"]) for case in cases for p in case["providers"]) == 8,\n        "Exact two-group six-module eight-endpoint contract")',"case-counts");
 receiver=exact(receiver,'len(set(modules)) == 7 and modules == config["module_order"]','len(set(modules)) == 6 and modules == config["module_order"]',"distinct-modules");
 receiver=exact(receiver,'STATE["original_download_requests"] <= 4','STATE["original_download_requests"] <= 2',"single-archive-cap");
 receiver=exact(receiver,"R95_RECEIVE7_","R95_RECEIVE6_","result-markers",4);
 receiver=exact(receiver,'STATE["original_download_requests"] == 4 and len(STATE["published_groups"]) == 4','STATE["original_download_requests"] == 2 and len(STATE["published_groups"]) == 2',"completed-count");
 receiver=exact(receiver,'"All four latches closed once"','"Both original latches closed once"',"closed-latch-label");
 receiver=exact(receiver,'"p196-verified-four-original-bundle-batch-v1"','"p196-verified-two-original-bundle-batch-v1"',"batch-schema");
 receiver=exact(receiver,'"group_count": 4, "selected_module_count": 7, "selected_member_count": 61','"group_count": 2, "selected_module_count": 6, "selected_member_count": 48',"batch-counts");
 receiver=exact(receiver,'"original_stage_receipts": 21','"original_stage_receipts": 18',"stage-receipts");
 receiver=exact(receiver,'"received_original_requests": 4','"received_original_requests": 2',"batch-request-count");
 receiver=exact(receiver,'        "composition_provider_modules": [p["module"] for case in cases if case["purpose"] ==\n            "four-composition-missing-imports" for p in case["providers"]],\n        "remaining_five_provider_modules": [p["module"] for case in cases if case["purpose"] ==\n            "remaining-five-accepted174-provider" for p in case["providers"]],',
  '        "five95_accepted_provider_modules": [p["module"] for case in cases if case["case_id"] ==\n            "run-52148455639" for p in case["providers"]],\n        "five104_accepted_provider_modules": [p["module"] for case in cases if case["case_id"] ==\n            "run-52155028193" for p in case["providers"]],',"accepted-group-labels");
 receiver=exact(receiver,"research: seal seven accepted objects from four one-shot original bundles","research: seal six accepted objects from two one-shot original bundles","publication-message");
 receiver=exact(receiver,'"original_requests": 4','"original_requests": 2',"result-request-count");
 let workflow=I.baseline.workflow.text;
 workflow=exact(workflow,"Receive seven accepted modules from four exact original bundles","Receive six accepted modules from two exact original bundles","workflow:title");
 workflow=exact(workflow,"p196-serotine95-four-original-receive","p196-serotine95-two-original-receive","workflow:concurrency");
 workflow=exact(workflow,"research/checkpoints/serotine95-receive-seven-originals-four-bundles",I.prefix,"workflow:source-prefix",4);
 workflow=exact(workflow,"Receive four pinned bundles and publish only exact accepted members","Receive two pinned bundles and publish only exact accepted members","workflow:step");
 workflow=exact(workflow,"r95-receive-seven-originals","r95-receive-six-originals","workflow:output",3);
 workflow=exact(workflow,"serotine95-received-seven-","serotine95-received-six-","workflow:artifact");
 files["receive_originals.py"]=receiver;files["validate_originals.py"]=I.baseline.validator.text;files["workflow_candidate.yml.txt"]=workflow;
 const cases=[],caseFrames=[],pins={};
 for(const group of I.groups){
  const current=clone(JSON.parse(group.case.text)),before=current.output_prefix;current.output_prefix=I.output_prefix+"/"+current.case_id;
  caseFrames.push({case_id:current.case_id,original_origin:group.case.origin,original_pin:group.case.pin,field:"output_prefix",before,after:current.output_prefix,qualification:"Only transport destination is adapted; all original acceptance and source authority fields are literal."});
  const base="cases/"+current.case_id+"/";files[base+"CASE.json"]=j(current);files[base+"ORIGINAL_SCOPE.json"]=group.inputs.files.scope.text;
  for(let n=0;n<current.providers.length;n++){const provider=current.providers[n],short=provider.module.split(".").pop()+".lean.txt";
   for(const[role,folder]of[["source","sources"],["audit","audits"]]){const text=group.inputs.files[role+"_"+(n+1)].text;if(JSON.stringify(H(text))!==JSON.stringify(provider[role]))throw Error("Selected "+role+" differs");files[base+folder+"/"+short]=text;}
  }
  cases.push(current);
 }
 for(const[p,text]of Object.entries(files))if(p.startsWith("cases/"))pins[p]=H(text);
 const plan=clone(JSON.parse(I.baseline.plan.text));
 Object.assign(plan,{schema:"p196-two-bundle-six-receiver-plan-v1",status:"PREPARED_NOT_AUTHORIZED_TO_RUN",activation_base:null,reviewed_source_commit:null,root_review:null,independent_review:null,prepared_plan_sha256:null,input_pins:pins,cases:cases.map(c=>({case_id:c.case_id,path:"cases/"+c.case_id+"/CASE.json",pin:H(files["cases/"+c.case_id+"/CASE.json"])})),module_order:cases.flatMap(c=>c.providers.map(p=>p.module)),group_count:2,selected_module_count:6,full_endpoint_count:8,selected_member_count:48,original_download_limit:2,output_prefix:I.output_prefix,workflow_path:I.workflow_path,workflow_pin:H(workflow),batch_schema:"p196-verified-two-original-bundle-batch-v1",last_known_inactive_parent:I.last_known_inactive_parent,forbidden_active_workflows:[...new Set([...plan.forbidden_active_workflows,...I.additional_forbidden_workflows])],purpose:"Portable custody of the exact two accepted FIVE95 modules and four accepted FIVE104 modules; both complete historical contexts remain separate."});
 delete plan.future_composition_scope;delete plan.accepted174_scope;
 files["RECEIVE_PLAN.json"]=j(plan);
 const contract=clone(JSON.parse(I.baseline.contract.text));Object.assign(contract,{schema:"p196-two-bundle-six-receiver-review-contract-v1",status:"AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING",reviewed_source_commit:null,baseline_receiver_author:"Incoming / incoming_repair_gate; earlier exact-three receiver lineage by R134 / verification_access",report_schema:"p196-two-bundle-six-receiver-control-review-v1",report_directory:I.prefix+"/control-reviews/",receiver_pin:H(receiver),validator_pin:H(files["validate_originals.py"]),workflow_pin:H(workflow),prepared_plan_pin:H(files["RECEIVE_PLAN.json"]),forbidden_active_workflows:plan.forbidden_active_workflows,required_findings:["Two exact original identities and separate Root-owned UNREQUESTED0 archive latches","Six accepted providers/eight full endpoints/48 original members","Exact per-group ZIP/raw-tar/source/object/audit/stage/context pins","Literal validator and exact SAME-object compile/replay/full-audit receipts","Two one-shot request latches with partial failure custody retained","First verified group published before second original request","Original 95 and104 contexts retained separately, including selected topological imports","Exact measured4572216-byte maximum object admitted without proof-resource change","Only six activation fields mutable and two distinct current nonauthor controls"]});
 files["REVIEW_CONTRACT.json"]=j(contract);
 files["READINESS.json"]=j({schema:"p196-two-bundle-six-receiver-readiness-v1",status:"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING",source_commit:null,activation_base:null,root_review:null,independent_review:null,original_requests:0,native_processes:0,ref_mutations:0,group_count:2,selected_modules:6,full_endpoints:8,selected_members:48,authority:"Root95 alone may freeze and activate after two current controls; no original acquisition has occurred in this author lane."});
 const blocks=text=>{const re=/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[^\n]*\n/gm,ms=[...text.matchAll(re)];return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length)]));};
 const oldBlocks=blocks(I.baseline.receiver.text),newBlocks=blocks(receiver),bindings=Object.keys(oldBlocks).map(name=>({name,status:oldBlocks[name]===newBlocks[name]?"UNCHANGED":"CHANGED",before_pin:H(oldBlocks[name]),after_pin:H(newBlocks[name]),before:oldBlocks[name],after:newBlocks[name]}));
 files["CONTROL_DELTA.json"]=j({schema:"p196-two-original-receiver-exact-delta-v1",baseline_origin:I.baseline.receiver.origin,baseline_pin:I.baseline.receiver.pin,frames,case_frames:caseFrames,validator_literal:true,receiver_before:H(I.baseline.receiver.text),receiver_after:H(receiver),workflow_before:H(I.baseline.workflow.text),workflow_after:H(workflow)});
 files["FUNCTION_BINDINGS.json"]=j({schema:"p196-two-original-receiver-function-bindings-v1",receiver:bindings,validator:{literal:true,before_pin:I.baseline.validator.pin,after_pin:H(files["validate_originals.py"])},qualification:"Only the recorded source/schema/count/destination frames change. Every unlisted complete callable is byte-identical."});
 return{files,plan,contract,cases,frames,caseFrames,bindings};
}
