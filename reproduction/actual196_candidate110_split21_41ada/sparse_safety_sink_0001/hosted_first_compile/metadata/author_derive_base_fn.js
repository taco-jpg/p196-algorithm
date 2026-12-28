function deriveSinkProgramBase(K){
 const H=eval(load("rootHashModuleCode")+";({describe})"), S=load(K+"_data"), C=S.configuration;
 const paths=["require_dependency_FULL.py","compile_new_module.py","restore_inputs.py","install_new_source.py","official/replay_owned_module.py","official/run_same_object.py","run_first_compile.py","transport/emit_owned_directory.py","transport/decode_owned_directory.js","workflow.yml.draft"];
 const out={raws:{},records:{}};
 for(const path of paths){
  let raw=load(K+"_raw:donor/"+path);
  if(typeof raw!=="string")throw Error("Missing donor "+path);
  const before=H.describe(raw),ops=[];
  function edit(from,to,expected){const n=raw.split(from).length-1;if(expected!==undefined&&n!==expected)throw Error(path+" occurrence mismatch "+from.slice(0,80)+" "+n+" != "+expected);if(!n)throw Error(path+" missing text "+from.slice(0,80));if(from===to)return;raw=raw.split(from).join(to);ops.push({before:from,after:to,occurrences:n});}
  const common=[
   ["sparse_certificate_adapter_0001","sparse_safety_sink_0001"],
   ["sparse-certificate-adapter-0001","sparse-safety-sink-0001"],
   ["sparse_certificate0001","sparse_safety_sink0001"],
   ["SparseCertificate0001","SparseSafetySink0001"],
   ["compile-sparse-adapter","compile-sparse-safety-sink"],
   ["P196_SPARSE_","P196_SPARSE_SAFETY_SINK_"],
   ["ROOT_RESERVED_SPARSE_FIRST_COMPILE","ROOT_RESERVED_SPARSE_SAFETY_SINK_FIRST_COMPILE"]
  ];
  for(const [a,b]of common)if(raw.includes(a))edit(a,b);
  if(raw.includes("46e9d91b76947aa525186b46c7fed6618c02c915a2e4736334359723fbeeae89"))edit("46e9d91b76947aa525186b46c7fed6618c02c915a2e4736334359723fbeeae89",C.source.sha256);
  if(raw.includes("76b48a6d5646bb4e40a0cdb7f73f6cbc05e0f848"))edit("76b48a6d5646bb4e40a0cdb7f73f6cbc05e0f848",C.source.git_blob);
  if(raw.includes("10805"))edit("10805",String(C.source.bytes));
  if(path==="require_dependency_FULL.py"){
   edit('gate["required_import_count"] == 22 and gate["required_closure_count"] == 23','gate["required_import_count"] == 23 and gate["required_closure_count"] == 24',1);
   edit('gate["status"] == "BOUND_GENUINE_CURRENT_CONTEXT_FULL"','gate["status"] == "BOUND_GENUINE_ACTUAL196_CONTEXT_AND_SPARSE_FULL"',1);
   edit('SOURCE_API_SHA = "c7cf935f3dc246f17e7c4ec14b6d5d1b456b614e7c620ccda3ee0a19014e3627"','SOURCE_API_SHA = "'+C.Root_source_API.sha256+'"\nPEER_SOURCE_API_SHA = "'+C.peer_source_API.sha256+'"\nEXPECTED_SPARSE_FIELDS = json.loads('+JSON.stringify(JSON.stringify(S.sparse_required_fields))+')',1);
   const anchor='    source_binding = read_exact(package / "source_API_binding.json", SOURCE_BINDING_SHA)\n';
   const add=`    sparse_binding = gate["current_sparse_FULL"]
    need(type(sparse_binding) is dict and sparse_binding["commit"] == "${C.sparse_FULL.commit}" and
         sparse_binding["sha256"] == "${C.sparse_FULL.sha256}" and
         sparse_binding["schema"] == "${C.sparse_FULL.schema}" and
         sparse_binding["status"] == "${C.sparse_FULL.status}",
         "Exact accepted Sparse FULL authority")
    sparse_path = package / "reference/accepted_sparse_FULL.json"
    need(identity(sparse_path) == {k: sparse_binding[k] for k in ("bytes", "sha256", "git_blob")},
         "Whole accepted Sparse FULL receipt")
    sparse_full = json.loads(sparse_path.read_bytes())
    need(sparse_full["schema"] == sparse_binding["schema"] and sparse_full["status"] == sparse_binding["status"],
         "Genuine Sparse FULL schema/status")
    need(gate["required_sparse_fields"] == EXPECTED_SPARSE_FIELDS and
         set(sparse_binding["required_field_bindings"]) == set(EXPECTED_SPARSE_FIELDS),
         "Complete exact Sparse dependency selectors")
    for name, expected in EXPECTED_SPARSE_FIELDS.items():
        need(same_typed(pointer(sparse_full, sparse_binding["required_field_bindings"][name]), expected),
             "Accepted Sparse FULL typed field: " + name)
`;
   edit(anchor,add+anchor,1);
   const ret='    return {"status": "EXACT_GENUINE_CONTEXT_FULL_AND_SPARSE_SOURCE_BOUND",';
   edit(ret,`    peer_api = read_exact(package / "reference/independent_source_API_review.json", PEER_SOURCE_API_SHA)
    for name, expected in source_binding["required_independent_fields"].items():
        need(name in peer_api and same_typed(peer_api[name], expected),
             "Independent current Sink source/API field: " + name)
`+ret,1);
   edit('"context_FULL_sha256": binding["sha256"],','"context_FULL_sha256": binding["sha256"],\n            "sparse_FULL_commit": sparse_binding["commit"],\n            "sparse_FULL_sha256": sparse_binding["sha256"],',1);
  }
  if(path==="compile_new_module.py"){
   edit('data["required_dependency_modules"]!=22 or data["target_closure_modules"]!=23','data["required_dependency_modules"]!=23 or data["target_closure_modules"]!=24',1);
   edit('len(rows)!=44 or len({row["path"] for row in rows})!=44','len(rows)!=46 or len({row["path"] for row in rows})!=46',1);
   edit('extra["dependency_count"]!=22 or extra["complete_closure_count"]!=23','extra["dependency_count"]!=23 or extra["complete_closure_count"]!=24',1);
   edit('len(rows)!=48 or len({row["path"] for row in rows})!=48','len(rows)!=50 or len({row["path"] for row in rows})!=50',1);
  }
  if(path==="restore_inputs.py"){
   edit("len(index['entries']) == 25","len(index['entries']) == 27",1);
   edit("<= 218799","<= 350888",3);
   edit("index['entry_count'] == 25","index['entry_count'] == 27",1);
   edit("index['total_payload_bytes'] == 595531","index['total_payload_bytes'] == 957224",1);
   edit("index['maximum_payload_bytes'] == 218799","index['maximum_payload_bytes'] == 350888",1);
   edit("int('48')","int('50')",3);
   edit("'source_object_import_pairs': 22","'source_object_import_pairs': 23",1);
   edit("'new_target_closure_modules': 23","'new_target_closure_modules': 24",1);
   edit("requirements['required_dependencies'] == 22 and requirements['context_modules'] == 22","requirements['required_dependencies'] == 23 and requirements['context_modules'] == 23",1);
   edit("requirements['target_closure'] == 23","requirements['target_closure'] == 24",1);
   edit("BOUND_EXACT_ACCEPTED_SPARSE_IMPORTS","BOUND_EXACT_ACCEPTED_SPARSE_SAFETY_SINK_IMPORTS",1);
  }
  if(path==="install_new_source.py"){
   edit('== 48, "Exact48 prior protected inputs"','== 50, "Exact50 prior protected inputs"',1);
   edit('"protected_paths": 48','"protected_paths": 50',1);
  }
  if(path==="official/run_same_object.py"){
   edit("five-endpoint","two-endpoint",1);
   edit('len(protected) == 48, "Exact48 restored inputs"','len(protected) == 50, "Exact50 restored inputs"',1);
   edit('len(actual_project) == 48','len(actual_project) == 50',1);
   edit('plan["endpoint_count"] == 5','plan["endpoint_count"] == 2',1);
   edit('len(names) == 5, "Five exact ordered endpoints"','len(names) == 2, "Two exact ordered endpoints"',1);
   edit('len(inventory["modules"]) == 22 and inventory["required_dependency_modules"] == 22 and\n         inventory["target_closure_modules"] == 23, "Exact22 imported source/object pairs"','len(inventory["modules"]) == 23 and inventory["required_dependency_modules"] == 23 and\n         inventory["target_closure_modules"] == 24 and inventory["pending_full_dependency_modules"] == [], "Exact23 imported source/object pairs"',1);
   edit('len(expected_before) == 49, "Independent exact49 compiler-protection map"','len(expected_before) == 51, "Independent exact51 compiler-protection map"',1);
   edit('len(expected_closure) == 23','len(expected_closure) == 24',1);
   edit('Exact complete23','Exact complete24',1);
  }
  if(path==="run_first_compile.py"){
   edit('plan["accepted_imports_at_preparation"] == 22','plan["accepted_imports_at_preparation"] == 23',1);
   edit('"current_context_FULL_sha256": admission["context_FULL_sha256"],','"current_context_FULL_sha256": admission["context_FULL_sha256"],\n                  "current_sparse_FULL_sha256": admission["sparse_FULL_sha256"],',1);
   edit('review["current_context_FULL_commit"] == admission["context_FULL_commit"],','review["current_context_FULL_commit"] == admission["context_FULL_commit"] and\n             review["current_sparse_FULL_sha256"] == admission["sparse_FULL_sha256"] and\n             review["current_sparse_FULL_commit"] == admission["sparse_FULL_commit"],',1);
  }
  if(path==="transport/emit_owned_directory.py"){
   edit('"partial_import_adoption", "current_context_FULL", "dependency_gate")','"partial_import_adoption", "current_context_FULL", "current_sparse_FULL", "dependency_gate")',1);
   edit('inventory["required_dependency_modules"] == 22 and inventory["target_closure_modules"] == 23 and\n            len(inventory["modules"]) == 22, "Exact22 import byte descriptors and23 closure"','inventory["required_dependency_modules"] == 23 and inventory["target_closure_modules"] == 24 and\n            len(inventory["modules"]) == 23 and inventory["pending_full_dependency_modules"] == [], "Exact23 import byte descriptors and24 closure"',1);
   edit('gate["current_context_FULL"]["sha256"] == plan["current_context_FULL"]["sha256"],','gate["current_context_FULL"]["sha256"] == plan["current_context_FULL"]["sha256"] and\n            gate["current_sparse_FULL"]["commit"] == plan["current_sparse_FULL_commit"] and\n            gate["current_sparse_FULL"]["sha256"] == plan["current_sparse_FULL"]["sha256"],',1);
   edit('"current_context_FULL_sha256": plan["current_context_FULL"]["sha256"],','"current_context_FULL_sha256": plan["current_context_FULL"]["sha256"],\n        "current_sparse_FULL_sha256": plan["current_sparse_FULL"]["sha256"],',2);
   edit('"current_context_FULL_commit": plan["current_context_FULL_commit"],','"current_context_FULL_commit": plan["current_context_FULL_commit"],\n        "current_sparse_FULL_commit": plan["current_sparse_FULL_commit"],',1);
   edit('"current_context_FULL_commit": plan["current_context_FULL_commit"]}','"current_context_FULL_commit": plan["current_context_FULL_commit"],\n        "current_sparse_FULL_commit": plan["current_sparse_FULL_commit"]}',1);
   edit('("Root_reservation_commit", "candidate_controls_parent", "current_context_FULL_commit")','("Root_reservation_commit", "candidate_controls_parent", "current_context_FULL_commit", "current_sparse_FULL_commit")',1);
  }
  if(path==="transport/decode_owned_directory.js"){
   edit("'dependency_gate_sha256','current_context_FULL_sha256'","'dependency_gate_sha256','current_context_FULL_sha256','current_sparse_FULL_sha256'",1);
   edit("'source_API_authority_commit','current_context_FULL_commit'","'source_API_authority_commit','current_context_FULL_commit','current_sparse_FULL_commit'",2);
   edit("context.source_API_authority_commit==='835cc788921937feff552ac827011aa9d06fd175'","context.source_API_authority_commit==='"+C.Root_source_API.commit+"'&&\n      context.current_sparse_FULL_commit==='"+C.sparse_FULL.commit+"'",1);
  }
  if(path==="workflow.yml.draft"){
   edit("# INERT SOURCE-ONLY TEMPLATE: the current FULL gate is unsatisfied and this file is not installed as a workflow.","# INERT SOURCE-ONLY TEMPLATE: genuine dependency FULL receipts are bound; separate Root execution reservation remains pending.",1);
   edit("compile only Sparse,","compile only SparseSafetySink0001,",1);
  }
  out.raws[path]=raw;out.records[path]={path,donor_commit:C.donor.commit,donor_path:C.donor.prefix+"/"+path,before,after:H.describe(raw),operations:ops};
 }
 return out;
}
