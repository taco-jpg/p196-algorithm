const EXACT_SOURCE_INPUTS={
  "bootstrap": {
    "bytes": 3449,
    "git_blob": "b03b0954505d30188ad3d37f7e9e1892ea525a77",
    "sha256": "d8ba16babe3e30f7c9c25f187604809f4e569510eae01ebee760db9bc9ccd3e2"
  },
  "canonical": {
    "bytes": 215,
    "git_blob": "037e98dbb83e5a51ca6b262ca633d94c078b907f",
    "sha256": "d09a6f732870cd1aa8503d3cc8b1d42dd1db1299efdaa28e54adf8e3bcb80e4a"
  },
  "core_payload": {
    "bytes": 2544608,
    "git_blob": "d16ee57957a903e0bf32dc307bf1a9389a3a85ce",
    "sha256": "bb51cfbb2dd8b0713b2b384f2aaac17893b51800cee2ca9f6a680b56f3a16c90"
  },
  "core_review": {
    "bytes": 4715,
    "git_blob": "3ab8c224f8e0ef58d8cc95d4e1455df70c175c3c",
    "sha256": "f79f06d55b1a832987fce56986c1ade7857936bc009b423301a9a4f43db60416"
  },
  "hash_adapter": {
    "bytes": 4937,
    "git_blob": "aedeb3027a0a0dde1deaea9f87560e661234fbb8",
    "sha256": "0246524a0fc5de89bfe10ce5e8da2205b2f127d8d34869829a52a9324c37d6c5"
  },
  "monitor": {
    "bytes": 37943,
    "git_blob": "b21d6927321213fa7fae5b5b6f96aef8ba923d70",
    "sha256": "634d65569eca8b3c92197e9f4dd8b0e7e22f30f3de84a2c4aaddd1d4ab67f301"
  },
  "original95_contract": {
    "bytes": 616571,
    "git_blob": "c934550e685730003db2016eab458db4f90165a0",
    "sha256": "652303d284ad57593410f3faf156b72be68fd8ef6e20fc517c2655f551d361c9"
  },
  "runtime_contract": {
    "bytes": 564532,
    "git_blob": "f90d01509cd84346a10732085e0fd54b63eb11b8",
    "sha256": "54dada40574a3bebeb9c86dcd8582eedfee99f1ed32c45da1b1ef53de167179f"
  },
  "validator": {
    "bytes": 226244,
    "git_blob": "8ba48c5380a14bfa0eb5e4f9d0d3e54b579660df",
    "sha256": "93887d190cbd334ef0c452d4ada76afbd8081927dfd0900abddc94194e817d93"
  }
};
const INACTIVE_CANDIDATE_TEMPLATE={
  "bridge_sha256": "57615d9c6fdf9be896c3002f6af80fc6516a4b308c05f2c6f4ac274e57dc74b3",
  "claim_bindings": null,
  "commit_sha": null,
  "control_independent_review_sha256": null,
  "current_scope_event": null,
  "inspected_through_cursor": null,
  "job_name": "recover-data",
  "monitor_independent_review_passed": false,
  "monitor_sha256": "634d65569eca8b3c92197e9f4dd8b0e7e22f30f3de84a2c4aaddd1d4ab67f301",
  "native_allocation_event": 9413,
  "native_fence": 1,
  "native_scope_sha256": "d7d3a235e032cd479daeaa8385d02311228f7a5c0992826fecaf5e423cbedaaf",
  "native_task_id": "p196-c3-reviewed000-history-cut-native-83-1-2-r257",
  "operational_predecessor_handoff_sha256": "ca645cf603680974fcfff1754664168b4f952c292d4353affa80f7525bd1578d",
  "operational_predecessor_release_event": 9378,
  "operational_predecessor_sha256": "83869b9e3e1c0223220a38187086a929b7bac0aaae010a4f796cabfea9dab36f",
  "parent_sha": null,
  "preflight_step_name": "Run prefix83 DATA guards and stage the Boolean-only active copy",
  "priority_order_event": null,
  "queue_amendment_event": 9333,
  "source_review_passed": true,
  "transport_review_passed": false,
  "validator_independent_review_passed": false,
  "validator_sha256": "93887d190cbd334ef0c452d4ada76afbd8081927dfd0900abddc94194e817d93",
  "workflow_sha256": "597adf8f0818d6460f519d0e2604428c4416513438b413ff9ca8cb929c6a957b"
};
function buildExact000Attempt2RootSourceStores(raws,H,canon){
 function need(ok,name){if(!ok)throw Error(name);}
 for(const[name,pin]of Object.entries(EXACT_SOURCE_INPUTS)){
  const raw=raws[name];need(typeof raw==="string"&&H.utf8(raw).length===pin.bytes&&H.sha256(raw)===pin.sha256&&H.gitBlob(raw)===pin.git_blob,"Exact complete initializer source:"+name);
 }
 const core=JSON.parse(raws.core_payload),rows=new Map(core.files.map(x=>[x.path,x])),manifestRaw=rows.get("input-manifest.json")?.content;
 need(rows.size===118&&core.files.length===118&&typeof manifestRaw==="string","Complete118 current CORE packet");
 const m=JSON.parse(manifestRaw),review=JSON.parse(raws.core_review);
 need(m.activation_enabled===false&&m.files.length===117&&canon(m)===manifestRaw,"Exact inactive manifest source");
 need(m.execution_authority.native_task_id==="p196-c3-reviewed000-history-cut-native-83-1-2-r257"&&m.execution_authority.native_fence===1&&m.execution_authority.executor_agent_number===257&&m.execution_authority.native_allocation_event===9413,"Actual9413 source authority identity");
 need(review.failed_checks===0&&review.native_calls===0&&review.executable_guard_checks_completed===false&&review.blockers.length===0&&review.status==="PASS_SOURCE_ONLY_EXACT000_CORE_ALLOCATION9413_EXECUTOR_PENDING","Actual source-only CORE review");
 need(review.manifest_sha256===H.sha256(manifestRaw)&&review.inactive_manifest_sha256===H.sha256(manifestRaw),"Review binds inactive manifest");
 const ic=JSON.parse(raws.original95_contract),rc=JSON.parse(raws.runtime_contract);
 need(H.sha256(canon(ic))==="6e081597498c49f535d18f0e826757505c0476591990648e2ae85f96fcf8240b"&&H.sha256(canon(rc))==="54dada40574a3bebeb9c86dcd8582eedfee99f1ed32c45da1b1ef53de167179f","Original contracts canonical values");
 return {
  manager85_cloud_integrity_library_source:raws.bootstrap,
  manager85_canonical_json_source:raws.canonical,
  manager257_exact000_attempt2_integrity_library_source:raws.hash_adapter,
  manager257_exact000_attempt2_readiness_validator_source:raws.validator,
  manager257_exact000_attempt2_monitor_source:raws.monitor,
  manager257_exact000_attempt2_core_payload:raws.core_payload,
  manager257_exact000_attempt2_manifest:m,
  manager85_original_input_recovery_contract:ic,
  manager85_runtime_materialization_contract_parsed:rc,
  manager257_exact000_attempt2_candidate:JSON.parse(JSON.stringify(INACTIVE_CANDIDATE_TEMPLATE))
 };
}
