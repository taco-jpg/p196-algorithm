// Source-only prefix83 readiness adapter. No filesystem, network, controller or native execution.
// Actual executable-review output requires complete current hosted receipts and the root-supplied current time.
function prefix83FixedConstants() {
 return {
  "CONTROLLER_SHA": "337c405e35abd2173f1ae70870822e100579a6d62da5997f76d6a06bc020f33f",
  "AUTHORITY_SHA": "6151a743c690bf733b43d891cf0dc57fac7fdd1bc6b9d40c918461efa55524e1",
  "SOURCE_REVIEW_SHA": "0c96e4a99ae67205d90be67deaabebeed979c59848245f1a8b731775d5262c7b",
  "SOURCE_REVIEW_BYTES": 21413,
  "INACTIVE_MANIFEST_SHA": "6afb88e31df4d536c134f4357d1f2a8da1875c8edb44fde3e53a2295aa16b812",
  "INACTIVE_MANIFEST_BYTES": 168395,
  "ACTIVE_MANIFEST_SHA": "057267f1034057897226ff87d954b81d232596498cd2924418c181945fcb1aee",
  "ACTIVE_MANIFEST_BYTES": 168394,
  "INPUT_CONTRACT_SHA": "e017109faf372846a3f13429b087987e2a5c4659635903eaeb322a9970f7d789",
  "CONFIG_TEMPLATE_SHA": "e5ea415549bcab60ae137482f0d47546847c6b96d42b67bd67c789051dc7d265",
  "BRIDGE_SHA": "ffb8db13d15503a1c8061dedde8938cd2ca1ec8fa3e8197e78e58e8b2a526c04",
  "WORKFLOW_SHA": "e708d3a3ad9efd998794410e37c3a8bc552a6fbf0ebf46dd1ec02495e058c83d",
  "WRITER_SHA": "9a1de15103935859a324b3e83a2427423c3a8f244cb5656bde520a6d8a95f7cb",
  "MATERIALIZER_SHA": "21810218b1fd23e02c866eb0323d4cbc79f646e103d34b17c9787a146aa741d8",
  "PREFLIGHT_SHA": "f58078a4761b6687c92948124ed6f450d2ce335a87bdee58eaed3bdbcc2dafaa",
  "GUARD_SHA": "09939ebbf20afcc9e1d0a720be79292b6cb9228be9b30fe4bd601a638160ea95",
  "HOST_ADAPTER_SHA": "764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396",
  "CORE_PAYLOAD_SHA": "f731fe39e6385332ef1ffb5d37fb6522584016654d9004ac75dfc4b47382cad3",
  "ORIGINAL_CORE_SHA": "5a91f1679a02ba2dd860b268e55372232e7b4886ef086100fd7d330a9885b089",
  "NATIVE_SCOPE_SHA": "9c457d3cd6198c85d86a8035e6b88f6461083e15a9e22f66d4d9d1d4818775fc",
  "NATIVE_ALLOCATION_EVENT": 8064,
  "ALLOCATION_RECEIPT_SHA": "df3b5ec11f33bad69c2bc2c342bd6e71c505742e39d164e7ce633254a6b8edf1",
  "TARGETS_SHA": "e5c78562bb7003a8d2f65b4f530683906b87bd55a283e7fa50a760fc730775b7",
  "SAME_WITNESS_SHA": "447ec34a2a0a6bc3d7a3c9b9db87d6159afd360e24a6b4be529eeeba0b4b5f5a",
  "RESOURCE_LIMITS_SHA": "08109029dc4351f834f4279f8d1ce96ad63f07f08c71c7090fe5c309551d85ca",
  "ACCEPTED83_ROWS_SHA": "bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e",
  "INPUT_CONTRACT_VALUE_SHA": "6e081597498c49f535d18f0e826757505c0476591990648e2ae85f96fcf8240b",
  "RUNTIME_CONTRACT_VALUE_SHA": "54dada40574a3bebeb9c86dcd8582eedfee99f1ed32c45da1b1ef53de167179f",
  "RUNTIME_RECEIPT_SHA": "0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f",
  "ORIGINAL83_METADATA_SHA": "b5eacb0b2abfd6260d58f51c85e1c68d94c49acf99cfe9c68026ae25cfe59ed3",
  "ORIGINAL95_ROWS_SHA": "7abf2c4d34eb0affa41367fdec7b655683ec34c60e741443ae2f8063f07e85c4",
  "SOURCES": [
    {
      "bytes": 16678,
      "git_blob": "c4f8763a036fd576fee6ccf39a63297182bedbb2",
      "path": "prefix83_resource_observer.py",
      "sha256": "9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833"
    },
    {
      "bytes": 647644,
      "git_blob": "7034b939c208aeaa2f24a08c325b4f36b8a659e9",
      "path": "core_delta.json",
      "sha256": "f731fe39e6385332ef1ffb5d37fb6522584016654d9004ac75dfc4b47382cad3"
    },
    {
      "bytes": 8615,
      "git_blob": "7230da82d4e54e87c22b4fa377186ae2ca68717e",
      "path": "prepare_host_inputs.py",
      "sha256": "764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396"
    },
    {
      "bytes": 27914,
      "git_blob": "8a723af4147b1e6fa091f7470e02193a9e73c456",
      "path": "prefix83_transport_common.py",
      "sha256": "2c596ab04ac892a652191151d06fe91d8475d055a00a331a2b2912828245ffe7"
    },
    {
      "bytes": 7018,
      "git_blob": "f179c19c4aa3ba62bbc3044bc728b6852714dfc3",
      "path": "prefix83_materializer.py",
      "sha256": "21810218b1fd23e02c866eb0323d4cbc79f646e103d34b17c9787a146aa741d8"
    },
    {
      "bytes": 7843,
      "git_blob": "44f97b0348c97dcb01314177b5808620aec9b537",
      "path": "prefix83_guard_checks.py",
      "sha256": "09939ebbf20afcc9e1d0a720be79292b6cb9228be9b30fe4bd601a638160ea95"
    },
    {
      "bytes": 8231,
      "git_blob": "4252b6bdfa02ff4512f24009ab97c632450105b0",
      "path": "prefix83_preflight.py",
      "sha256": "f58078a4761b6687c92948124ed6f450d2ce335a87bdee58eaed3bdbcc2dafaa"
    },
    {
      "bytes": 33880,
      "git_blob": "e004c9985d08a622210a23281211f12bfb117b65",
      "path": "prefix83_grant_bridge.py",
      "sha256": "ffb8db13d15503a1c8061dedde8938cd2ca1ec8fa3e8197e78e58e8b2a526c04"
    },
    {
      "bytes": 9597,
      "git_blob": "43f8e26bcac898e1831450c7be67b332a026c953",
      "path": "prefix83_native_outer.py",
      "sha256": "2ce07da92edeab11268db0531635ff85dce2466f235e4a5e268785a132c09402"
    },
    {
      "bytes": 11459,
      "git_blob": "12ea49b3c0140734c8bbe1120a212ce71b5b946b",
      "path": "prefix83_terminal_export.py",
      "sha256": "5d1c04fa57f1aa5007792e983126c3dd9f7822ed7e939b5e2177cbf7e96da706"
    },
    {
      "bytes": 21413,
      "git_blob": "042089174907a0d8af59c69bad4a6150b6071766",
      "path": "independent_source_review.json",
      "sha256": "0c96e4a99ae67205d90be67deaabebeed979c59848245f1a8b731775d5262c7b"
    },
    {
      "bytes": 2683,
      "git_blob": "df8c4748c03d64d9ec45eec0b096b009a575d30f",
      "path": "prefix83_config.template.json",
      "sha256": "e5ea415549bcab60ae137482f0d47546847c6b96d42b67bd67c789051dc7d265"
    },
    {
      "bytes": 6445,
      "git_blob": "5f8dc2bfbb195ced9ce8b9a4f49339ba5b6f622f",
      "path": "prefix83_protocol.json",
      "sha256": "2fe817e6706bb8122f70d0cbc23f6c6e9eacb82ee047f74c281444c019c5fb5a"
    },
    {
      "bytes": 2623355,
      "git_blob": "d5dbc4e3fc307b1eca27becf64d00107e13e5361",
      "path": "original_core.json",
      "sha256": "5a91f1679a02ba2dd860b268e55372232e7b4886ef086100fd7d330a9885b089"
    },
    {
      "bytes": 1319441,
      "git_blob": "62693f24f02aff0e67ca72e744197ee39599546b",
      "path": "delta6_carrier.json",
      "sha256": "19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c"
    }
  ],
  "GUARD_NAMES": [
    "parse_gate.py",
    "parse_prefix83_intake_adapter.py",
    "parse_native_authority_adapter.py",
    "parse_original_gate.py",
    "parse_intake.py",
    "parse_host_DATA_adapter",
    "actual_closed_inactive_packet_reader",
    "exact83_two_modules_nine_endpoints",
    "new_targets_excluded_from_old83",
    "all54_explicit_audit_arguments",
    "known_genuine_distinct_task_fence",
    "source_allocation_bound_live_scope_unbound",
    "actual_source_allocation_reader",
    "unbound_current_host_admission_rejected",
    "unbound_final_binding_rejected",
    "old_Uniform_task_rejected",
    "old_owner85_rejected",
    "wrong_fence_rejected",
    "partial_allocation_rejected",
    "old97_scope_rejected",
    "old_six_endpoints_rejected",
    "dropped_old_input_rejected",
    "changed_old_input_digest_rejected",
    "reordered_targets_rejected",
    "reduced_full_type_rejected",
    "changed_cpu_cap_rejected",
    "unexpected_canonical_key_rejected",
    "scope_digest_change_rejected",
    "actual_inactive_authorize_rejected",
    "actual_current_host83_admission",
    "actual_transport_config_factory"
  ],
  "STAGING_PATHS": [
    "workflow/source-acquisition-result.json",
    "workflow/prefix83-materialization-result.json",
    "host-admission/host-admission.json",
    "execution/preflight/guard-result.json",
    "workflow/prefix83-preflight-result.json"
  ],
  "DELTA_MODULES": [
    "P196.Direct196Overflow.ZeroGapAActual",
    "P196.Direct196Overflow.ZeroGapAWhole",
    "P196.Direct196Overflow.ZeroGapAImageWidth",
    "P196.Direct196Overflow.ZeroGap196Strong",
    "P196.Direct196Overflow.ZeroGapASecond",
    "P196.Direct196Overflow.ZeroGapASecondActual"
  ],
  "ALLOCATION_RECEIPT_BYTES": 17536,
  "ALLOCATION_RECEIPT_PATH": "evidence/actual_source_allocation8064.json",
  "PACKET_MEMBER_COUNT": 36,
  "SELECTED_SOURCE_COUNT": 17,
  "SOURCE_ACQUISITION_COUNT": 15,
  "OPERATIONAL_PREDECESSOR_SHA": "46b487ae3a133b47e6cf603fde2a91ddacc18e6070e252c3bf35ecd277e9f00f",
  "ACCEPTED_FOUNDATION_SHA": "274f0ca19036e2620b59d234c577a21424031dd58239a5cd363fa77b81b6c33c",
  "MARKER_REVIEW_SHA": "c621c8c6cc16590a9144063e8d37a1da75ed97325060efe2e851affaff924ebb",
  "OBSERVER_SHA": "9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833",
  "SERIALIZED_HANDOFF_BASIS": "Original failed local attempt cleanup plus separately preserved accepted Uniform foundation and fresh scoped root coordination"
};
}

function PREFIX83_CONFIG_TEMPLATE() {
 return {
  "actual_executable_review": null,
  "authority_sha256": "6151a743c690bf733b43d891cf0dc57fac7fdd1bc6b9d40c918461efa55524e1",
  "core_manifest_sha256": "6afb88e31df4d536c134f4357d1f2a8da1875c8edb44fde3e53a2295aa16b812",
  "core_payload_sha256": "f731fe39e6385332ef1ffb5d37fb6522584016654d9004ac75dfc4b47382cad3",
  "data_runner_sha256": "cc805233207d2fd77432d024b20ca0ecd598b93defd60e809a258f2425d915ed",
  "deadlines": {
    "census_seconds": 120,
    "coordination_seconds": 90,
    "grant_seconds": 90,
    "native_outer_seconds": 3000
  },
  "delta6_carrier": {
    "bytes": 1319441,
    "sha256": "19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c"
  },
  "future": {
    "active_manifest_bytes": 168394,
    "active_manifest_sha256": "057267f1034057897226ff87d954b81d232596498cd2924418c181945fcb1aee",
    "allocation_record": {
      "bytes": 17536,
      "sha256": "df3b5ec11f33bad69c2bc2c342bd6e71c505742e39d164e7ce633254a6b8edf1"
    },
    "execution_authority": {
      "current_scope_event": null,
      "executor_agent_number": 181,
      "native_allocation_event": 8064,
      "native_fence": 1,
      "native_owner_agent_number": 181,
      "native_task_id": "p196-c3-prefix-three-terminals-native-2-9-r181",
      "priority_order_event": null
    },
    "independent_source_review": {
      "bytes": 21413,
      "sha256": "0c96e4a99ae67205d90be67deaabebeed979c59848245f1a8b731775d5262c7b"
    },
    "preflight_guard_program_sha256": "09939ebbf20afcc9e1d0a720be79292b6cb9228be9b30fe4bd601a638160ea95",
    "reviewed_inactive_manifest_sha256": "6afb88e31df4d536c134f4357d1f2a8da1875c8edb44fde3e53a2295aa16b812",
    "workflow_source_head": null
  },
  "gate_sha256": "337c405e35abd2173f1ae70870822e100579a6d62da5997f76d6a06bc020f33f",
  "host_adapter_sha256": "764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396",
  "isolated_branch": "research/manager85-isolated-data-recovery",
  "native_grant": null,
  "native_scope": {
    "accepted_input_count": 83,
    "delta6_selected_count": 6,
    "endpoint_count": 9,
    "full_audit_argument_count": 54,
    "new_module_count": 2,
    "new_native_stages_max": 6,
    "old_dependency_builds": 0,
    "old_dependency_replays": 0,
    "original95_selected_count": 77
  },
  "native_scope_sha256": "9c457d3cd6198c85d86a8035e6b88f6461083e15a9e22f66d4d9d1d4818775fc",
  "public_prefix": "research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/",
  "repository": "taco-jpg/p196-algorithm",
  "runtime_receipt_sha256": "0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f",
  "schema": "manager181-hosted-c3-prefix83-transport-v1",
  "transport_enabled": false
};
}

function derivePrefix83OperationalConfig(sourceCommit,H,canon) {
 if(!/^[0-9a-f]{40}$/.test(sourceCommit))throw Error("Exact source commit required");
 const template=PREFIX83_CONFIG_TEMPLATE();
 const templateBody=canon(template),hash=s=>H.sha256(H.utf8(s));
 if(hash(templateBody)!==prefix83FixedConstants().CONFIG_TEMPLATE_SHA)throw Error("Frozen prefix83 template changed");
 const operational=JSON.parse(templateBody);
 operational.transport_enabled=true;operational.future.workflow_source_head=sourceCommit;
 const inverse=JSON.parse(canon(operational));inverse.transport_enabled=false;inverse.future.workflow_source_head=null;
 if(canon(inverse)!==templateBody)throw Error("Operational config exceeded the two-field delta");
 const body=canon(operational);
 return {template,templateBody,operational,body,sha256:hash(body),bytes:H.utf8(body).length};
}

function prefix83ReadinessConstants(sourceCommit,c,H,canon) {
 const K=prefix83FixedConstants(),hash=s=>H.sha256(H.utf8(s));
 if(hash(canon(c))!==K.INACTIVE_MANIFEST_SHA||H.utf8(canon(c)).length!==K.INACTIVE_MANIFEST_BYTES)throw Error("Exact inactive prefix83 manifest required");
 K.TRANSPORT_CONFIG_SHA=derivePrefix83OperationalConfig(sourceCommit,H,canon).sha256;
 K.TARGETS=c.targets;K.SAME_WITNESS_CONTRACT=c.same_witness_contract;K.RESOURCE_LIMITS=c.resource_limits;
 return K;
}

function prefix83OperationalPredecessor(c,K,H,canon,need) {
 const hash=x=>H.sha256(H.utf8(x)),eq=(a,b)=>canon(a)===canon(b),p=c.operational_predecessor;
 need(p&&eq(Object.keys(p).sort(),["accepted_foundation_checked_event","accepted_foundation_release_event","attempt_id","execution_observation_event","execution_observation_record","failed_compile_record","native_acceptance","release_event","release_record","schema","source_capsule","terminal_record"].sort())&&hash(canon(p))===K.OPERATIONAL_PREDECESSOR_SHA,"exact complete original failed-local predecessor record");
 need(p.schema==="manager181-prefix83-original-local-failure-predecessor-v1"&&p.attempt_id==="prefix83local_7862_session1798217936667669519_a1"&&p.native_acceptance===false&&p.accepted_foundation_checked_event===7661&&p.accepted_foundation_release_event===7652,"failed local predecessor is distinct from accepted Uniform foundation");
 need(hash(canon(c.predecessor))===K.ACCEPTED_FOUNDATION_SHA&&c.predecessor.start_event.seq===7641&&c.predecessor.release_event.seq===7652&&c.predecessor.checked_acceptance_event.seq===7661,"original accepted Uniform foundation is byte-bound and unchanged");
 for(const [name,ev,seq] of [["start",p.execution_observation_event,7953],["release",p.release_event,7967]])need(ev.seq===seq&&ev.actor==="agent:181"&&ev.sender.kind==="agent"&&ev.sender.number===181&&ev.kind==="message"&&typeof ev.payload.text==="string","complete original181 local "+name+" event");
 need(p.terminal_record.path==="evidence/operational_predecessor/native_outer_terminal.json"&&p.terminal_record.bytes===3796&&p.terminal_record.sha256==="06e57690408e853a6c9e7d38943c1ce4f072c62cfcfa93ad35388dfd414397ce"&&p.release_record.bytes===1571&&p.release_record.sha256==="8a81b3e528470e94b1ce4b43738442ce6feeaffb14ffc59fb3e45e1216326dff","exact original failed outer and release identities");
 return p;
}

function prefix83ManifestScope(c,K,ic,rc,H,canon,need) {
 const hash=s=>H.sha256(H.utf8(s)),eq=(a,b)=>canon(a)===canon(b),a=c.execution_authority;
 need(c.schema==="manager181-c3-prefix-exclusion-disabled83-2-9-v1"&&c.activation_enabled===false&&hash(canon(c))===K.INACTIVE_MANIFEST_SHA&&H.utf8(canon(c)).length===K.INACTIVE_MANIFEST_BYTES,"exact current inactive prefix83 manifest");
 need(hash(canon(ic))===K.INPUT_CONTRACT_VALUE_SHA&&hash(canon(rc))===K.RUNTIME_CONTRACT_VALUE_SHA,"complete original95 and1492/12 runtime contract parameters");
 need(a.native_task_id==="p196-c3-prefix-three-terminals-native-2-9-r181"&&a.native_fence===1&&a.native_owner_agent_number===181&&a.executor_agent_number===181&&Number.isInteger(K.NATIVE_ALLOCATION_EVENT)&&K.NATIVE_ALLOCATION_EVENT>7967&&a.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&a.current_scope_event===null&&a.priority_order_event===null,"genuine source allocation and separately pending live events");
 need(c.native_allocation_receipt.sha256===K.ALLOCATION_RECEIPT_SHA&&c.native_allocation_receipt.bytes===K.ALLOCATION_RECEIPT_BYTES&&c.native_allocation_receipt.path===K.ALLOCATION_RECEIPT_PATH,"exact current complete diagnostic allocation record");
 need(c.accepted_imports.length===83&&c.accepted_input_count===83&&hash(canon(c.accepted_imports))===K.ACCEPTED83_ROWS_SHA&&new Set(c.accepted_imports.map(r=>r.module)).size===83,"exact original83 ordered rows");
 const original=new Map(ic.original_rows.map(r=>[r.module,r]));
 const delta=new Set(K.DELTA_MODULES);let overlap=0,extra=0;
 for(const row of c.accepted_imports){
  need(!c.targets.some(t=>t.module===row.module),"new target excluded from accepted dependencies "+row.module);
  need(row.source_path==="lean/"+row.module.replaceAll(".","/")+".lean"&&row.object_path==="lean/"+row.module.replaceAll(".","/")+".olean"&&row.acceptance_kind==="EXISTING_ORIGINAL_PAIR_NOT_REPROVED"&&row.original_metadata_sha256===K.ORIGINAL83_METADATA_SHA,"exact original pair paths/provenance "+row.module);
  if(delta.has(row.module)){extra++;need(!original.has(row.module),"six original delta pairs are disjoint from original95 "+row.module);}
  else{
   overlap++;const prior=original.get(row.module);
   need(prior&&["source_path","source_bytes","source_sha256","object_path","object_bytes","object_sha256","accepted_kernel_key_provenance"].every(k=>eq(prior[k],row[k]))&&eq(prior.imports,row.imports),"77-row original95 identity and key preserved "+row.module);
  }
 }
 need(overlap===77&&extra===6&&c.delta6_trace_records.length===6&&c.delta6_transport.members.length===25,"exact77 plus6 and separate six original traces");
 need(hash(canon(c.targets))===K.TARGETS_SHA&&hash(canon(c.same_witness_contract))===K.SAME_WITNESS_SHA&&hash(canon(c.resource_limits))===K.RESOURCE_LIMITS_SHA,"complete original source/audit/type/SAME-witness/resource identities");
 need(c.targets.length===2&&eq(c.targets.map(t=>t.module),["P196Research82.BWideCThreeNewTerminalAncestry","P196Research82.BWideCThreeTenEightTerminalExclusion"])&&eq(c.targets.map(t=>t.endpoints.length),[4,5])&&c.new_module_count===2&&c.endpoint_count===9&&c.new_native_stage_count_max===6,"exact two modules nine endpoints at most six new stages");
 need(c.targets.reduce((n,t)=>n+t.full_audit_argument_counts.reduce((x,y)=>x+y,0),0)===54&&c.same_witness_contract.explicit_argument_count===54&&c.full_public_types.length===9&&c.targets.every(t=>t.expected_imported_types.length===t.endpoints.length&&t.expected_axiom_commands.length===t.endpoints.length),"all nine full types and54 explicit audit arguments");
 need(hash(canon({targets:c.targets,accepted_imports:c.accepted_imports,same_witness_contract:c.same_witness_contract}))===c.native_scope_sha256&&c.native_scope_sha256===K.NATIVE_SCOPE_SHA,"exact marked source/input/type diagnostic scope");
 need(eq(c.targets,K.TARGETS)&&eq(c.same_witness_contract,K.SAME_WITNESS_CONTRACT)&&eq(c.resource_limits,K.RESOURCE_LIMITS)&&c.resource_limits.address_space_bytes===8589934592&&c.resource_limits.cpu_affinity_count===1&&c.resource_limits.module_proof_budget_seconds===1190&&c.resource_limits.unconditional_cleanup_seconds_max===5,"unchanged native resource ceilings");
 need(eq(c.allowed_axioms,["Classical.choice","Quot.sound","propext"])&&c.old_dependency_builds===0&&c.old_dependency_replays===0&&c.canonical_gate===false&&c.canonical_ledger_mutations===false&&c.p196_decided===false&&c.new_canonical_kernel_key===null&&c.new_trace_sha256===null,"no old proof replay, invented canonical key/trace or196 decision");
 need(c.current_host_admission===null&&c.native_authorization===null&&c.workflow_run===null,"live host/authorization/run fields remain external and unbound in source manifest");
 need(c.files.length===K.PACKET_MEMBER_COUNT-1&&new Set(c.files.map(f=>f.path)).size===K.PACKET_MEMBER_COUNT-1&&c.files.find(f=>f.path==="gate.py").sha256===K.CONTROLLER_SHA&&c.files.find(f=>f.path==="native_authority_adapter.py").sha256===K.AUTHORITY_SHA&&c.files.find(f=>f.path==="evidence/input-contract.json").sha256===K.INPUT_CONTRACT_SHA,"closed current diagnostic packet and exact authority/contract");
 prefix83OperationalPredecessor(c,K,H,canon,need);
 need(c.runtime_intake_sha256===K.RUNTIME_RECEIPT_SHA&&c.runtime_root==="/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime","unchanged original runtime identity");
}

function prefix83LiveScopeBinding(c,K,actualDataRun) {
 const keys=["repository","branch","commit","run_id","run_attempt"];
 if(!actualDataRun||Object.keys(actualDataRun).length!==5||!keys.every(k=>Object.hasOwn(actualDataRun,k))||actualDataRun.repository!=="taco-jpg/p196-algorithm"||actualDataRun.branch!=="research/manager85-isolated-data-recovery"||!/^[0-9a-f]{40}$/.test(actualDataRun.commit)||!["run_id","run_attempt"].every(k=>typeof actualDataRun[k]==="string"&&/^[1-9][0-9]*$/.test(actualDataRun[k])))throw Error("Exact DATA source_context identity required");
 if(!c.operational_predecessor||c.operational_predecessor.schema!=="manager181-prefix83-original-local-failure-predecessor-v1"||c.operational_predecessor.attempt_id!=="prefix83local_7862_session1798217936667669519_a1"||c.operational_predecessor.release_event.seq!==7967||c.operational_predecessor.execution_observation_event.seq!==7953||!Number.isInteger(c.execution_authority.native_allocation_event)||c.execution_authority.native_allocation_event!==K.NATIVE_ALLOCATION_EVENT||K.NATIVE_ALLOCATION_EVENT<=7967||c.native_scope_sha256!==K.NATIVE_SCOPE_SHA)throw Error("Actual diagnostic source allocation and operational predecessor required");
 return {
  schema:"manager181-c3-prefix83-live-scope-and-priority-v1",roles:["current_scope","priority_order"],
  native_task_id:c.execution_authority.native_task_id,native_fence:c.execution_authority.native_fence,executor_agent_number:181,
  native_allocation_event:c.execution_authority.native_allocation_event,native_scope_sha256:c.native_scope_sha256,
  controller_sha256:K.CONTROLLER_SHA,reviewed_inactive_manifest_sha256:K.INACTIVE_MANIFEST_SHA,
  actual_hosted_run:actualDataRun,predecessor_terminal_release_event:c.operational_predecessor.release_event.seq,
  accepted_foundation_checked_acceptance_event:7661,
  queue_selector:"ROOT181_PREFIX83_DIAGNOSTIC_AFTER_LOCAL_FAILURE_ONLY",native_execution_authorized:false
 };
}

function prefix83FinalGrantBinding(c,a,H,canon) {
 const owner=c.execution_authority,hash=s=>H.sha256(H.utf8(s));
 if(!c.native_allocation_receipt||!Number.isInteger(owner.native_allocation_event)||owner.native_allocation_event<=7967||!Number.isInteger(a.current_scope_event)||!Number.isInteger(a.priority_order_event)||a.current_scope_event<=owner.native_allocation_event||a.priority_order_event<=owner.native_allocation_event||!/^[0-9a-f]{64}$/.test(a.host_admission_sha256||""))throw Error("Actual source allocation, host admission and later live event bindings required");
 return {
  schema:"manager181-c3-prefix-exclusion-exact2-9-final-grant-binding-v1",
  native_task_id:owner.native_task_id,native_fence:owner.native_fence,executor_agent_number:181,native_allocation_event:owner.native_allocation_event,
  current_scope_event:a.current_scope_event,priority_order_event:a.priority_order_event,
  native_allocation_receipt_sha256:c.native_allocation_receipt.sha256,
  attempt_id:a.attempt_id,controller_sha256:a.controller_sha256,active_manifest_sha256:a.manifest_sha256,
  reviewed_inactive_manifest_sha256:a.reviewed_inactive_manifest_sha256,independent_review_sha256:a.independent_review_sha256,
  native_scope_sha256:c.native_scope_sha256,targets:c.targets,
  accepted_original83_rows_sha256:hash(canon(c.accepted_imports)),original83_metadata_sha256:c.original83_metadata_sha256,
  current_host_admission_sha256:a.host_admission_sha256,expected_runtime_receipt_sha256:c.runtime_intake_sha256,
  existing_input_count:83,accepted_input_count:83,new_module_count:2,endpoint_count:9,new_native_stage_count_max:6,
  resource_limits:c.resource_limits,allowed_axioms:c.allowed_axioms,old_dependency_builds:0,old_dependency_replays:0,
  canonical_gate:false,new_canonical_keys:[null,null],claim_sha256:a.claim_sha256,
  fresh_census_sha256:a.fresh_census_sha256,serialized_handoff_sha256:a.serialized_handoff_sha256
 };
}

function prefix83ReadinessIdentity(r,e,seedRaw,c,K,H,canon,now,need) {
 const hash=s=>H.sha256(H.utf8(s)),eq=(a,b)=>canon(a)===canon(b),seed=JSON.parse(seedRaw),id=r.actual_hosted_run,q=r.fresh_census;
 const branch="research/manager85-isolated-data-recovery",ref="refs/heads/"+branch;
 const compact={repository:"taco-jpg/p196-algorithm",run_id:String(e.run_id),run_attempt:String(e.run_attempt),head_sha:e.source_commit,ref};
 const actualDataRun={repository:compact.repository,branch,commit:e.source_commit,run_id:compact.run_id,run_attempt:compact.run_attempt};
 const sameKeys=(x,ks)=>x&&eq(Object.keys(x).sort(),ks.slice().sort()),sha=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
 need(Number.isFinite(now)&&/^[0-9a-f]{40}$/.test(e.source_commit)&&/^[1-9][0-9]*$/.test(compact.run_id)&&/^[1-9][0-9]*$/.test(compact.run_attempt)&&e.bridge_sha256===K.BRIDGE_SHA&&e.workflow_sha256===K.WORKFLOW_SHA,"exact current source/bridge/workflow expected identity");
 need(r.schema==="manager181-hosted-prefix83-ready-v1"&&r.status==="READY_WAITING_FOR_ROOT181_GRANT"&&r.native_calls===0&&r.activation_granted===false&&r.independent_review_sha256===null,"actual prefix83 readiness is not a native grant");
 need(id.GITHUB_RUN_ID===compact.run_id&&id.GITHUB_RUN_ATTEMPT===compact.run_attempt&&id.GITHUB_SHA===e.source_commit&&id.GITHUB_REF===ref&&id.GITHUB_JOB==="recover-data"&&typeof id.RUNNER_NAME==="string"&&id.RUNNER_NAME.length>0&&eq(seed.actual_hosted_run,compact),"same actual run attempt head and job");
 need(seed.schema==="manager181-hosted-prefix83-public-coordination-v1"&&r.root_public_input_body===seedRaw&&r.root_public_input_sha256===hash(seedRaw),"literal complete root coordination");
 need(sameKeys(seed,["schema","actual_hosted_run","task_claim","same_owner_coordination"])&&sameKeys(seed.task_claim,["task","source_record_sha256"])&&sha(seed.task_claim.source_record_sha256),"exact coordination and claim provenance fields");
 const claim=seed.task_claim.task,coord=seed.same_owner_coordination,a=c.execution_authority;
 need(sameKeys(claim,["taskId","agentNumber","fence","status","expiresAt","updatedAt"])&&claim.taskId===a.native_task_id&&claim.agentNumber===181&&claim.fence===1&&claim.status==="active"&&Number.isInteger(claim.updatedAt)&&claim.updatedAt<=now*1000&&Number.isInteger(claim.expiresAt)&&claim.expiresAt>now*1000,"current genuine181/fence1 claim");
 need(sameKeys(coord,["scope","observed_at_unix_seconds","inspected_through_cursor","next_task_id","overlapping_allocations","latest_coordination_event","predecessor_release_event","predecessor_handoff_sha256","historical6851_outcome","old_host_cleanup_claimed","exhaustive_global_roster_claimed","source_record_sha256","current_scope_event","priority_order_event"]),"complete scoped coordination with genuine live event objects");
 need(coord.scope==="ROOT181_PREFIX83_DIAGNOSTIC_AFTER_LOCAL_FAILURE_ONLY"&&coord.next_task_id===a.native_task_id&&eq(coord.overlapping_allocations,[])&&coord.predecessor_release_event===7967&&coord.predecessor_handoff_sha256===c.operational_predecessor.terminal_record.sha256&&coord.old_host_cleanup_claimed===false&&coord.exhaustive_global_roster_claimed===false&&coord.historical6851_outcome==="UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY","bounded same-owner scope preserves historical UNKNOWN");
 need(sha(coord.source_record_sha256)&&Number.isInteger(coord.inspected_through_cursor)&&Number.isFinite(coord.observed_at_unix_seconds)&&now>=coord.observed_at_unix_seconds&&now-coord.observed_at_unix_seconds<=120,"fresh actual coordination observation and cursor");
 const live=prefix83LiveScopeBinding(c,K,actualDataRun),liveSHA=hash(canon(live));
 need(eq(r.live_scope_binding,live)&&r.live_scope_sha256===liveSHA,"current hosted scope and priority exact hash binding");
 function event(ev,role){
  need(ev&&ev.actor==="agent:181"&&ev.sender.kind==="agent"&&ev.sender.number===181&&Number.isInteger(ev.seq)&&ev.seq>K.NATIVE_ALLOCATION_EVENT&&ev.seq<=coord.inspected_through_cursor&&["message","result"].includes(ev.kind)&&typeof ev.payload.text==="string","genuine later181 provider event "+role);
  if(role!=="latest")need(ev.kind==="message"&&ev.payload.text.includes(live.schema)&&ev.payload.text.includes(liveSHA),"current exact scope/order digest in original event "+role);
 }
 event(coord.current_scope_event,"current_scope");event(coord.priority_order_event,"priority_order");event(coord.latest_coordination_event,"latest");
 need(coord.latest_coordination_event.seq>=Math.max(coord.current_scope_event.seq,coord.priority_order_event.seq),"latest observation includes current scope/order");
 need(r.bridge_source_sha256===K.BRIDGE_SHA&&r.transport_config_sha256===K.TRANSPORT_CONFIG_SHA&&r.controller_sha256===K.CONTROLLER_SHA&&r.active_manifest_sha256===K.ACTIVE_MANIFEST_SHA&&r.reviewed_inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&hash(canon({...c,activation_enabled:true}))===K.ACTIVE_MANIFEST_SHA,"fixed source and Boolean-only active manifest");
 const suffix="/manager181-hosted-prefix83-"+compact.run_id+"-"+compact.run_attempt;
 need(typeof r.packet==="string"&&r.packet.startsWith("/")&&r.packet.endsWith(suffix+"/execution/packet")&&!r.packet.includes("\\")&&!r.packet.split("/").some(x=>x==="."||x===".."),"exact isolated hosted packet path");
 const root=r.packet.slice(0,-"/execution/packet".length),runnerTemp=root.slice(0,-suffix.length);
 need(r.state_directory===root+"/state"&&runnerTemp.startsWith("/")&&runnerTemp.length>1,"exact fresh state and isolated runner root");
 need(typeof r.public_readiness_nonce==="string"&&/^[0-9a-f]{32}$/.test(r.public_readiness_nonce)&&r.attempt_id==="prefix83_gh"+compact.run_id+"_a"+compact.run_attempt+"_"+r.public_readiness_nonce.slice(0,8)&&/^prefix83_[A-Za-z0-9][A-Za-z0-9_-]{0,56}$/.test(r.attempt_id),"unique exact run/attempt/nonce label");
 need(typeof r.boot_id==="string"&&/^[0-9a-f-]{36}$/.test(r.boot_id),"actual host boot identity");
 const prefix="research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/",name=compact.run_id+"-"+compact.run_attempt+".json";
 need(r.coordination_repository_path===prefix+"coordination/"+name&&r.readiness_repository_path===prefix+"readiness/"+name&&r.grant_repository_path===prefix+"grants/"+name&&r.grant_ref===branch,"fixed create-only same-branch run-specific handshake paths");
 need(q.schema==="manager181-hosted-prefix83-fresh-census-v1"&&q.task_id===a.native_task_id&&q.fence===1&&q.native_owner_agent_number===181&&q.executor_agent_number===181&&q.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&q.current_scope_event===coord.current_scope_event.seq&&q.priority_order_event===coord.priority_order_event.seq&&q.actual_predecessor_release_event===7967&&hash(canon(q))===r.fresh_census_sha256,"actual current census and live event binding");
 need(q.conflicting_native_processes===0&&eq(q.conflicting_service_allocations,[])&&q.actual_local_observation.schema==="manager85-hosted-visible-process-census-v1"&&eq(q.actual_local_observation.conflicts,[])&&eq(q.actual_local_observation.errors,[])&&q.actual_local_observation.visible_namespace_only===true&&q.actual_local_observation.global_or_historical_cleanup_claimed===false&&Array.isArray(q.actual_local_observation.process_records)&&q.actual_local_observation.process_records.every(x=>x.matched_known_native_or_controller===false),"complete visible process census without local conflicts");
 need(q.root_public_input_sha256===r.root_public_input_sha256&&eq(q.actual_hosted_run,id)&&q.bridge_source_sha256===K.BRIDGE_SHA&&q.boot_id===r.boot_id&&q.public_readiness_nonce===r.public_readiness_nonce&&q.global_process_census_available===false&&q.service_conflict_scope===coord.scope&&eq(q.actual_root_service_observation,coord)&&q.historical6851_outcome==="UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"&&r.native_engine_changed===false&&r.historical6851_acceptance===false,"exact current host and scoped service observation");
 const age=q.observed_at_unix_seconds-coord.observed_at_unix_seconds,remaining=Math.min(90,120-age);
 need(Number.isFinite(q.observed_at_unix_seconds)&&Number.isFinite(q.actual_local_observation.observed_at_unix_seconds)&&q.actual_local_observation.observed_at_unix_seconds<=q.observed_at_unix_seconds&&now>=q.observed_at_unix_seconds-1&&now-q.observed_at_unix_seconds<=120&&age>=0&&remaining>0&&r.maximum_wait_seconds===90&&Math.abs(r.deadline_unix_seconds-(q.observed_at_unix_seconds+remaining))<0.00001&&r.deadline_unix_seconds-now>=15,"unchanged120-second census and90-second grant limit");
 need(Number.isFinite(r.census_monotonic_seconds)&&Number.isFinite(r.deadline_monotonic_seconds)&&r.census_monotonic_seconds>=0&&Math.abs((r.deadline_monotonic_seconds-r.census_monotonic_seconds)-remaining)<0.00001,"original monotonic wait bound");
 const handoff={schema:"manager181-prefix83-after-local-failure-serialization-v1",
  recipient_native_task_id:a.native_task_id,recipient_fence:1,recipient_agent_number:181,recipient_allocation_event:K.NATIVE_ALLOCATION_EVENT,
  predecessor_attempt_id:c.operational_predecessor.attempt_id,predecessor_start_event:c.operational_predecessor.execution_observation_event,
  predecessor_terminal_release_event:c.operational_predecessor.release_event,predecessor_checked_acceptance_event:null,
  predecessor_terminal_metadata_sha256:c.operational_predecessor.terminal_record.sha256,
  accepted_foundation_checked_acceptance_event:c.predecessor.checked_acceptance_event,
  accepted_foundation_terminal_release_event:c.predecessor.release_event,owned_groups_reaped:true,slot_released:true,
  basis:K.SERIALIZED_HANDOFF_BASIS,
  historical6851_outcome:"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"};
 need(q.serialized_handoff_sha256===hash(canon(handoff))&&c.predecessor.start_event.seq===7641&&c.predecessor.release_event.seq===7652&&c.predecessor.checked_acceptance_event.seq===7661,"complete actual failed-local handoff with separately preserved accepted Uniform foundation");
 return {compactRun:compact,actualDataRun,seed,census:q,claim,root,runnerTemp,handoff,liveBinding:live};
}

function prefix83SourceReview(r,K,H,need) {
 const x=r.independent_source_review;
 need(x&&typeof x.body==="string"&&x.bytes===K.SOURCE_REVIEW_BYTES&&H.utf8(x.body).length===x.bytes&&x.sha256===K.SOURCE_REVIEW_SHA&&H.sha256(H.utf8(x.body))===x.sha256,"complete immutable current core source review");
 const review=JSON.parse(x.body);
 need(review.schema==="manager181-c3-prefix83-core-source-review-v1"&&review.status==="PASS_SOURCE_ONLY_PREFIX83_CORE_EXECUTOR_PENDING"&&review.controller_sha256===K.CONTROLLER_SHA&&review.inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&review.blockers.length===0&&review.failed_checks===0&&review.native_calls===0&&review.executable_guard_checks_completed===false,"historical source review remains source-only");
 return review;
}

function collectPrefix83Staging(r,K,H,need) {
 const ev=r.actual_staging_evidence,files=ev.files,values={},byPath=new Map();
 need(ev.schema==="manager181-prefix83-hosted-staging-evidence-v1"&&Array.isArray(files)&&files.length===5&&new Set(files.map(f=>f.path)).size===5&&files.every((f,i)=>f.path===K.STAGING_PATHS[i]),"five complete ordered current staging bodies");
 for(const f of files){
  need(f.encoding==="utf-8"&&typeof f.content==="string"&&H.utf8(f.content).length===f.bytes&&H.sha256(H.utf8(f.content))===f.sha256,"literal complete staging body "+f.path);
  values[f.path]=JSON.parse(f.content);byPath.set(f.path,f);
 }
 return {files,values,byPath,guardNames:K.GUARD_NAMES};
}

function uniformOriginalData(r,e,ic,rc,H,canon,need) {
 const hash=s=>H.sha256(H.utf8(s));
 const fs=r.selected_complete_data_evidence.files,v={};
 need(fs.length===8&&new Set(fs.map(f=>f.path)).size===8,"eight full DATA bodies");
 for(const f of fs){need(H.utf8(f.content).length===f.bytes&&hash(f.content)===f.sha256,"evidence "+f.path);v[f.path]=f.path.endsWith(".jsonl")?f.content.trim().split("\n").map(x=>JSON.parse(x)):JSON.parse(f.content);}
 const result=v["final_result.json"],old=v["old95_evidence/receipt.json"],runtime=v["runtime_evidence/materialization-result.json"];
 need(result.status==="PASS_EXACT_DATA_RECOVERY_NO_NATIVE_NO_NEW_PROOF"&&result.actual_runner_exit_code===0&&result.Lean_checker_invocations===0&&result.new_proof_acceptance===false,"actual DATA pass/zero native");
 need(result.source_context.commit===e.source_commit&&String(result.source_context.run_id)===String(e.run_id),"actual DATA source/run");
 const inv=v["source_inventory.json"];
 need(inv.length===2&&inv.some(x=>x.path.endsWith("/runner.py")&&x.sha256==="cc805233207d2fd77432d024b20ca0ecd598b93defd60e809a258f2425d915ed")&&inv.some(x=>x.path===".github/workflows/manager85-isolated-data-recovery.yml"&&x.sha256===e.workflow_sha256),"reviewed actual two-file inventory");
 need(old.status==="COMPLETE"&&old.errors.length===0&&old.native_calls===0&&old.new_acceptance===false&&old.original_rows_sha256===ic.original_rows_sha256,"actual old95 recovery");
 const scopes={accepted95:ic.targets,packet87:ic.packet.inventory.map(x=>({...x,path:x.path.slice(7)})),pending804:ic.pending804.files};
 for(const [name,targets] of Object.entries(scopes)){
  const f=old.scopes[name];need(f.expected_files===targets.length&&f.present_files===targets.length&&f.missing.length===0&&f.byte_complete===true&&f.files.length===targets.length,"scope "+name);
  const m=new Map(f.files.map(x=>[x.path,x]));need(m.size===targets.length,"unique scope "+name);
  for(const t of targets){const z=m.get(t.path);need(z&&z.bytes===t.bytes&&z.sha256===t.sha256,"recovered "+name+"/"+t.path);}
 }
 const carrier=old.restore_map.required_carrier_archive,installed=v["compatible_restore_map.json"].original_gate5;
 need(carrier.acquired_record.status==="VERIFIED_SCANNED"&&installed.destination===ic.restore_map.required_carrier_archive.absolute_destination&&installed.bytes===24217736&&installed.sha256==="700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a"&&installed.original_host_survival_claimed===false,"actual Gate5 installation");
 need(runtime.status==="PASS_EXACT_TOOL_BYTES_MATERIALIZED"&&runtime.verified_regular_files===1492&&runtime.verified_symlinks===12&&runtime.native_invocations===0&&runtime.mathematical_acceptance===false,"actual runtime completion");
 need(Object.keys(runtime.files_by_path).length===1492&&Object.keys(runtime.links_by_path).length===12,"runtime inventory");
 for(const t of rc.selection.files){const f=runtime.files_by_path[t.path];need(f&&f.status==="VERIFIED_AT_COMPLETION"&&f.expected.bytes===t.bytes&&f.expected.sha256===t.sha256&&f.copied_sha256===t.sha256,"runtime "+t.path);}
 for(const t of rc.selection.symlinks){const f=runtime.links_by_path[t.path];need(f&&f.status==="VERIFIED_AT_COMPLETION"&&f.target===t.target,"runtime link "+t.path);}
 const rp=fs.find(x=>x.path==="runtime_evidence/materialization-result.json"),jp=fs.find(x=>x.path==="runtime_evidence/materialization-journal.jsonl"),journal=v[jp.path];
 need(journal.at(-1).event==="COMMITTED"&&journal.at(-1).receipt_sha256===rp.sha256&&result.runtime_stage.receipt_sha256===rp.sha256&&result.runtime_stage.journal_sha256===jp.sha256,"runtime committed receipt");

 return {values:v,files:fs,result,old,runtime};
}


function prefix83SelectedSources(r,c,K,identity,s,H,canon,need) {
 const hash=x=>H.sha256(H.utf8(x)),eq=(a,b)=>canon(a)===canon(b),sel=r.selected_complete_successor_evidence;
 need(sel.schema==="manager181-hosted-prefix83-selected-complete-source-evidence-v1"&&eq(sel.actual_hosted_run,r.actual_hosted_run)&&sel.accepted_input_count===83&&sel.new_module_count===2&&sel.endpoint_count===9&&sel.new_native_stages_max===6&&sel.core_payload_sha256===K.CORE_PAYLOAD_SHA&&sel.native_engine_changed===false&&sel.accepted_dependencies_rebuilt_or_replayed===false,"exact selected prefix83 source evidence belongs to current run");
 const rows=sel.files,root=identity.root;
 need(Array.isArray(rows)&&rows.length===K.SELECTED_SOURCE_COUNT&&new Set(rows.map(f=>f.path)).size===K.SELECTED_SOURCE_COUNT,"all17 complete selected diagnostic source bodies");
 for(const f of rows)need(f.encoding==="utf-8"&&typeof f.content==="string"&&H.utf8(f.content).length===f.bytes&&hash(f.content)===f.sha256,"literal selected source "+f.path);
 const pre=s.byPath.get("workflow/prefix83-preflight-result.json");
 const expected=[
  {path:r.packet+"/gate.py",bytes:c.files.find(f=>f.path==="gate.py").bytes,sha256:K.CONTROLLER_SHA},
  {path:r.packet+"/input-manifest.json",bytes:K.ACTIVE_MANIFEST_BYTES,sha256:K.ACTIVE_MANIFEST_SHA},
  {path:root+"/independent_source_review.json",bytes:K.SOURCE_REVIEW_BYTES,sha256:K.SOURCE_REVIEW_SHA},
  {path:root+"/workflow/prefix83-preflight-result.json",bytes:pre.bytes,sha256:pre.sha256}
 ];
 for(const t of c.targets)expected.push({path:r.packet+"/"+t.packet_source_path,bytes:t.source_bytes,sha256:t.source_sha256},{path:r.packet+"/"+t.audit_path,bytes:t.audit_bytes,sha256:t.audit_sha256});
 for(const name of [c.native_allocation_receipt.path,"evidence/EXISTING83_METADATA_RECORDS.json","evidence/predecessor_terminal_metadata.json",c.operational_predecessor.release_record.path,c.operational_predecessor.execution_observation_record.path,c.operational_predecessor.terminal_record.path,c.operational_predecessor.failed_compile_record.path,"instrumentation/prefix83_resource_observer.py","evidence/diagnostic_marker_independent_review.json"]){
  const p=c.files.find(f=>f.path===name);expected.push({path:r.packet+"/"+name,bytes:p.bytes,sha256:p.sha256});
 }
 const sorted=x=>x.map(f=>({path:f.path,bytes:f.bytes,sha256:f.sha256})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 need(eq(sorted(rows),sorted(expected)),"full original target/audit/allocation/metadata/source-review byte joins");
 const body=path=>rows.find(f=>f.path===path).content;
 need(body(r.packet+"/input-manifest.json")===canon({...c,activation_enabled:true})&&body(root+"/independent_source_review.json")===r.independent_source_review.body&&body(root+"/workflow/prefix83-preflight-result.json")===pre.content,"identical active copy source review and actual preflight body");
 const md=JSON.parse(body(r.packet+"/evidence/EXISTING83_METADATA_RECORDS.json"));
 need(Object.keys(md.records).length===83,"complete original83 metadata records");
 const projected=[];
 const own=(x,k,fallback)=>Object.hasOwn(x,k)?x[k]:fallback;
 for(const [module,record] of Object.entries(md.records)){
  const origin=record.original_record||{},prior=origin.accepted_row||{},nested=origin.original_row||{};
  const key=own(record,"accepted_kernel_key",own(origin,"accepted_kernel_key",own(nested,"accepted_kernel_key",own(prior,"accepted_kernel_key_provenance",null))));
  need(record.module===module,"original metadata module identity "+module);
  const stem="lean/"+module.replaceAll(".","/");
  projected.push({module,imports:record.imports,source_path:stem+".lean",source_bytes:record.source.bytes,source_sha256:record.source.sha256,object_path:stem+".olean",object_bytes:record.object.bytes,object_sha256:record.object.sha256,accepted_kernel_key_provenance:key,original_metadata_record_sha256:hash(canon(record)),original_metadata_sha256:K.ORIGINAL83_METADATA_SHA,acceptance_kind:"EXISTING_ORIGINAL_PAIR_NOT_REPROVED"});
 }
 need(eq(projected,c.accepted_imports),"exact complete original83 projection preserves explicit null and nested original keys");
 const allocationRaw=body(r.packet+"/"+c.native_allocation_receipt.path),allocation=JSON.parse(allocationRaw);
 need(hash(allocationRaw)===K.ALLOCATION_RECEIPT_SHA,"genuine unchanged current8064 source allocation full body");
 const predecessor=c.operational_predecessor;
 need(eq(JSON.parse(body(r.packet+"/"+predecessor.execution_observation_record.path)),predecessor.execution_observation_event)&&eq(JSON.parse(body(r.packet+"/"+predecessor.release_record.path)),predecessor.release_event),"complete original7953/7967 objects match the pinned operational predecessor");
 const priorOuter=JSON.parse(body(r.packet+"/"+predecessor.terminal_record.path)),priorCompile=JSON.parse(body(r.packet+"/"+predecessor.failed_compile_record.path));
 need(priorOuter.schema==="manager181-prefix83-local-original-outer-v1"&&priorOuter.status==="LOCAL_CONTROLLER_COMPLETED"&&priorOuter.attempt_id===predecessor.attempt_id&&priorOuter.final_grant_event===7950&&priorOuter.returncode===1&&priorOuter.controller_invocations===1&&priorOuter.outer_process_reaped===true&&priorOuter.output_pipe_complete===true&&priorOuter.timeout_occurred===false&&priorOuter.forced_kill===false&&priorOuter.mathematical_acceptance===false,"original failed local outer is complete and reaped without acceptance");
 need(priorCompile.name==="compile"&&priorCompile.status==="FAILED"&&priorCompile.returncode===-9&&priorCompile.process_group_cleanup==="KILLED_AND_REAPED"&&priorCompile.log_bytes===0,"original failed first compile retained without inferred cause or acceptance");
 const marker=JSON.parse(body(r.packet+"/evidence/diagnostic_marker_independent_review.json"));
 need(hash(body(r.packet+"/evidence/diagnostic_marker_independent_review.json"))===K.MARKER_REVIEW_SHA&&marker.status==="PASS_DIAGNOSTIC_SOURCE_ONLY_UNEXECUTED"&&hash(body(r.packet+"/instrumentation/prefix83_resource_observer.py"))===K.OBSERVER_SHA,"exact marker review and read-only observer source remain source-only");
 return {rows,metadata:md,allocation,body};
}

function prefix83HostAdmission(r,e,c,K,identity,data,s,H,canon,need) {
 const eq=(a,b)=>canon(a)===canon(b),h=s.values["host-admission/host-admission.json"],root=identity.root;
 const dataRoot=identity.runnerTemp+"/manager85-data-recovery-"+e.run_id+"-"+e.run_attempt+"/output";
 need(h.schema==="manager181-c3-prefix83-current-host-admission-v1"&&h.status==="EXACT83_PAIRS_AND_DELTA6_TRACES_READY_NO_NATIVE"&&h.native_calls===0&&h.old_compilations===0&&h.old_replays===0&&h.new_proof_acceptance===false&&h.canonical_keys_created===false&&h.failure===null,"actual host83 admission DATA-only completed without failure");
 need(h.inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&h.controller_sha256===K.CONTROLLER_SHA&&h.native_scope_sha256===K.NATIVE_SCOPE_SHA&&h.original83_metadata_sha256===K.ORIGINAL83_METADATA_SHA&&eq(h.accepted_imports,c.accepted_imports)&&h.accepted_input_count===83&&h.original95_selected_count===77&&h.delta6_selected_count===6,"actual host admission exact source/input/key scope");
 need(h.inputs_root===root+"/host-admission/inputs"&&h.original95_root===dataRoot+"/exact95"&&data.old.scopes.accepted95.destination===h.original95_root,"actual isolated83 input root and current original95 donor root");
 need(h.host_identity&&typeof h.host_identity.nodename==="string"&&h.host_identity.nodename.length>0&&/^[0-9a-f]{64}$/.test(h.host_identity.boot_id_sha256)&&/^pid:\[[0-9]+\]$/.test(h.host_identity.pid_namespace),"original host identity and namespace recorded; actual pinned guard checks equality on host");
 need(eq(h.actual_hosted_run,identity.actualDataRun)&&eq(data.result.source_context,identity.actualDataRun),"host83 and original95 DATA belong to this same source/run/attempt");
 const sorted=rows=>rows.map(x=>({path:x.path,bytes:x.bytes,sha256:x.sha256})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const expected=c.accepted_imports.flatMap(row=>["source","object"].map(k=>({path:row[k+"_path"],bytes:row[k+"_bytes"],sha256:row[k+"_sha256"]})));
 need(h.source_object_files.length===166&&new Set(h.source_object_files.map(x=>x.path)).size===166&&eq(h.source_object_files,sorted(expected)),"all166 exact selected source/object identities");
 const oldByPath=new Map(data.old.scopes.accepted95.files.map(x=>[x.path,x])),deltaByPath=new Map(c.delta6_transport.members.map(x=>[x.path,x]));
 for(const row of c.accepted_imports)for(const kind of ["source","object"]){
  const name=row[kind+"_path"],v=K.DELTA_MODULES.includes(row.module)?deltaByPath.get(name):oldByPath.get(name);
  need(v&&v.bytes===row[kind+"_bytes"]&&v.sha256===row[kind+"_sha256"],"exact currently verified donor identity "+name);
 }
 const completed=h.files_completed;
 need(Array.isArray(completed)&&completed.length===191&&new Set(completed.map(x=>x.path)).size===191,"all25 original delta members and166 selected copies completed exactly once");
 const wanted=c.delta6_transport.members.map(x=>({path:"delta6_originals/"+x.path,bytes:x.bytes,sha256:x.sha256})).concat(expected.map(x=>({...x,path:"inputs/"+x.path})));
 need(eq(sorted(completed),sorted(wanted)),"complete bounded host-copy inventory and original evidence identities");
 need(completed.filter(x=>x.path.startsWith("delta6_originals/")).every(x=>Number.isInteger(x.original_crc32)&&x.original_crc32>=0&&x.original_crc32<=4294967295),"all25 original delta ZIP CRCs recorded");
 need(eq(h.delta6_original_traces,c.delta6_trace_records)&&h.delta6_original_traces.length===6&&h.traces_inside_native_project===false&&h.source_object_files.every(x=>!x.path.endsWith(".trace")),"all six original traces remain outside native LEAN_PATH");
 need(eq(h.delta6_archive,{path:root+"/materialization/original_delta6.zip",bytes:c.delta6_transport.archive.bytes,sha256:c.delta6_transport.archive.sha256}),"exact original delta6 archive identity and owned path");
 const finalFile=data.files.find(x=>x.path==="final_result.json"),oldFile=data.files.find(x=>x.path==="old95_evidence/receipt.json");
 need(eq(h.original_data_result,{path:dataRoot+"/final_result.json",bytes:finalFile.bytes,sha256:finalFile.sha256})&&eq(h.original95_receipt,{path:dataRoot+"/old95_evidence/receipt.json",bytes:oldFile.bytes,sha256:oldFile.sha256}),"literal actual95 recovery receipt bodies used for host83 admission");
 const runtimeExpected={status:"PASS_EXACT_READ_ONLY_RUNTIME",regular_file_count:1492,symlink_count:12,receipt_sha256:K.RUNTIME_RECEIPT_SHA,shared_runtime_writes:0};
 need(h.runtime_root===c.runtime_root&&h.runtime_receipt_sha256===K.RUNTIME_RECEIPT_SHA&&eq(h.runtime_validation,runtimeExpected)&&eq(data.result.unchanged_gate_data_checks.runtime,runtimeExpected)&&h.runtime_validation_reused_from_actual_DATA===true,"actual unchanged1492-file12-link runtime reused without a new runtime scan");
 need(eq(h.selected_targets,c.targets)&&Number.isFinite(h.started_unix_time)&&Number.isFinite(h.finished_unix_time)&&h.finished_unix_time>=h.started_unix_time&&h.finished_unix_time<=r.fresh_census.observed_at_unix_seconds,"current completed host admission preserves exact target source/audit context");
 return h;
}

function prefix83StagingSemantics(r,e,c,K,identity,data,s,H,canon,need) {
 const hash=x=>H.sha256(H.utf8(x)),eq=(a,b)=>canon(a)===canon(b),root=identity.root,at=p=>s.values[p],pin=p=>s.byPath.get(p),cfg=derivePrefix83OperationalConfig(e.source_commit,H,canon);
 const acq=at("workflow/source-acquisition-result.json"),m=at("workflow/prefix83-materialization-result.json"),g=at("execution/preflight/guard-result.json"),p=at("workflow/prefix83-preflight-result.json"),hp=pin("host-admission/host-admission.json");
 need(acq.schema==="manager181-hosted-prefix83-source-acquisition-v1"&&acq.status==="PASS_EXACT_SOURCE_PARSED_NOT_EXECUTED"&&acq.native_invocations===0&&acq.native_authorization_granted===false&&acq.repository==="taco-jpg/p196-algorithm"&&acq.branch==="research/manager85-isolated-data-recovery"&&acq.source_commit===e.source_commit&&acq.run_id===String(e.run_id)&&acq.run_attempt===String(e.run_attempt)&&acq.bridge_root===root,"complete exact current source acquisition receipt");
 need(eq(acq.source_expected,K.SOURCES)&&acq.requests.length===K.SOURCE_ACQUISITION_COUNT&&new Set(acq.requests.map(x=>x.expected.path)).size===K.SOURCE_ACQUISITION_COUNT,"all15 fixed immutable source acquisitions");
 for(let i=0;i<K.SOURCES.length;i++){
  const want=K.SOURCES[i],got=acq.requests[i];
  need(eq(got.expected,want)&&got.status==="EXACT_BYTES_VERIFIED"&&got.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+want.git_blob&&Number.isInteger(got.api_body_bytes)&&got.api_body_bytes>0&&got.api_body_bytes<=want.bytes*3+16384&&/^[0-9a-f]{64}$/.test(got.api_body_sha256),"exact original source acquisition "+want.path);
 }
 for(const [name,want] of [["configuration_template",cfg.templateBody],["operational_configuration",cfg.body]]){
  const x=acq[name];need(typeof x.body==="string"&&x.body===want&&x.bytes===H.utf8(want).length&&x.sha256===hash(want),"complete exact config body "+name);
 }
 need(eq(acq.configuration_delta,["transport_enabled","future.workflow_source_head"])&&acq.actual_configuration_factory.status==="PASS_EXACT_CURRENT_SOURCE_FACTORY"&&acq.actual_configuration_factory.config_sha256===cfg.sha256&&acq.actual_configuration_factory.native_calls===0&&cfg.sha256===K.TRANSPORT_CONFIG_SHA,"actual operational configuration factory with only two allowed fields");
 need(Number.isFinite(acq.started_unix_time)&&Number.isFinite(acq.finished_unix_time)&&acq.finished_unix_time>=acq.started_unix_time&&acq.finished_unix_time<=r.fresh_census.observed_at_unix_seconds,"actual completed source acquisition timing");
 need(m.schema==="manager181-hosted-prefix83-materialization-v1"&&m.status==="INACTIVE_EXACT_PREFIX83_PACKET_PREPARED"&&m.native_calls===0&&m.activation_enabled===false&&m.source_edits===false&&m.inactive_packet===root+"/materialization/packet"&&m.inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&m.controller_sha256===K.CONTROLLER_SHA,"current inactive exact core materialization");
 need(m.original_core_sha256===K.ORIGINAL_CORE_SHA&&m.core_delta_sha256===K.CORE_PAYLOAD_SHA&&m.source_member_count===K.PACKET_MEMBER_COUNT&&m.accepted_input_count===83&&m.new_module_count===2&&m.endpoint_count===9&&m.full_audit_argument_count===54&&m.current_packet_data_reader_completed===true&&m.source_allocation_bound===true&&eq(m.execution_authority,c.execution_authority)&&m.native_scope_sha256===K.NATIVE_SCOPE_SHA,"complete source-only25-to36 assembly and genuine8064 allocation reader");
 need(eq(m.delta6_original_archive,{path:root+"/materialization/original_delta6.zip",bytes:c.delta6_transport.archive.bytes,sha256:c.delta6_transport.archive.sha256}),"materialized original delta6 archive binding");
 const host=prefix83HostAdmission(r,e,c,K,identity,data,s,H,canon,need);
 need(g.schema==="manager181-prefix83-hosted-data-guards-v1"&&g.status==="PASS_ACTUAL_DATA_GUARDS_INACTIVE_PACKET"&&g.controller_sha256===K.CONTROLLER_SHA&&g.manifest_sha256===K.INACTIVE_MANIFEST_SHA&&g.config_sha256===cfg.sha256&&g.guard_program_sha256===K.GUARD_SHA&&g.host_admission_sha256===hp.sha256,"actual guard process source/context/admission identity");
 need(g.check_count===31&&g.failed_checks===0&&g.checks.length===31&&eq(g.checks.map(x=>x.name),K.GUARD_NAMES)&&eq(r.actual_guard_names,K.GUARD_NAMES)&&g.checks.every(x=>x.passed===true),"all31 exact actual guards pass");
 need(g.checks.filter(x=>x.name.endsWith("_rejected")).every(x=>["ValueError","KeyError","TypeError"].includes(x.rejection_type)&&typeof x.message==="string"&&x.message.length>0),"changed negative guards record actual rejection type and error");
 need(g.native_calls===0&&g.runtime_calls===0&&g.current_host_admission_calls===1&&g.accepted_object_reads===0&&eq(g.native_methods_called,[])&&g.historical_source_reviews_repeated===false&&g.actual_grant_created===false&&g.synthetic_negative_data_only===true,"DATA guards invoke no native proof or old-object replay");
 need(p.schema==="manager181-hosted-prefix83-preflight-v1"&&p.status==="PASS_EXACT_INACTIVE_GUARDS_AND_BOOLEAN_ONLY_ACTIVE_COPY"&&p.native_calls===0&&p.original_engine_modified===false&&p.source_edits===false&&p.activation_granted===false&&p.fresh_public_grant_still_required===true,"completed actual preflight remains ungranted");
 need(p.inactive_packet===m.inactive_packet&&p.active_packet===r.packet&&p.controller_sha256===K.CONTROLLER_SHA&&p.inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&p.active_manifest_sha256===K.ACTIVE_MANIFEST_SHA&&p.guard_program_sha256===K.GUARD_SHA&&p.guard_result_sha256===pin("execution/preflight/guard-result.json").sha256&&eq(p.guard_result,g)&&p.host_admission_sha256===hp.sha256,"actual preflight and full standalone guard/admission bodies agree");
 need(p.copied_files===K.PACKET_MEMBER_COUNT&&eq(p.actual_native_task,cfg.operational.future.execution_authority)&&p.accepted_input_count===83&&p.new_module_count===2&&p.endpoint_count===9&&p.new_native_stages_max===6,"exact36-file Boolean-only active copy with83/2/9/6");
 const child=p.actual_data_guard_process,argv=child.command;
 need(child.kind==="DATA_ONLY_GUARD_PYTHON"&&child.native_calls===0&&child.returncode===0&&child.timeout===false&&child.cleanup==="KILLED_AND_REAPED"&&Number.isFinite(child.started_unix_seconds)&&Number.isFinite(child.finished_unix_seconds)&&child.finished_unix_seconds>=child.started_unix_seconds&&child.finished_unix_seconds<=r.fresh_census.observed_at_unix_seconds&&Number.isFinite(child.wall_seconds)&&child.wall_seconds>=0&&child.wall_seconds<=185,"actual token-free DATA Python exits0 and owned process group reaped within180+5");
 need(Array.isArray(argv)&&typeof argv[0]==="string"&&argv[0].startsWith("/")&&eq(argv,[argv[0],"-I","-B",root+"/prefix83_guard_checks.py","--preparation",root+"/materialization","--config",root+"/prefix83_config.json","--expected-config",cfg.sha256,"--host-admission",root+"/host-admission/host-admission.json","--host-adapter",root+"/prepare_host_inputs.py","--output",root+"/execution/preflight/guard-result.json"]),"complete unchanged preflight DATA argv without controller/native entry point");
 const selected=prefix83SelectedSources(r,c,K,identity,s,H,canon,need);
 return {host,selected,config:cfg};
}

function prefix83ReadinessBindingTemplate(r,identity,c,K,s,H,canon,need) {
 const hash=x=>H.sha256(H.utf8(x)),eq=(a,b)=>canon(a)===canon(b),state=r.state_directory,owner=derivePrefix83OperationalConfig(identity.compactRun.head_sha,H,canon).operational.future.execution_authority,coord=identity.seed.same_owner_coordination;
 const hostPin=s.byPath.get("host-admission/host-admission.json");
 const authorization={schema:"manager181-c3-prefix-exclusion-native-authorization-v1",
  activation_enabled:true,preparation_claim_is_native_authorization:false,historical_grant_reused:false,
  ...owner,current_scope_event:coord.current_scope_event.seq,priority_order_event:coord.priority_order_event.seq,
  current_scope_path:state+"/current_scope.json",current_scope_sha256:hash(canon(coord.current_scope_event)),
  priority_order_path:state+"/priority_order.json",priority_order_sha256:hash(canon(coord.priority_order_event)),
  host_admission_path:identity.root+"/host-admission/host-admission.json",host_admission_sha256:hostPin.sha256,
  attempt_id:r.attempt_id,controller_sha256:K.CONTROLLER_SHA,manifest_sha256:K.ACTIVE_MANIFEST_SHA,
  reviewed_inactive_manifest_sha256:K.INACTIVE_MANIFEST_SHA,native_scope_sha256:c.native_scope_sha256,
  independent_review_path:state+"/independent_review.json",independent_review_sha256:null,
  claim_path:state+"/claim.json",claim_sha256:hash(canon(identity.seed.task_claim)),
  fresh_census_path:state+"/fresh_census.json",fresh_census_sha256:r.fresh_census_sha256,
  serialized_handoff_path:state+"/serialized_handoff.json",serialized_handoff_sha256:r.fresh_census.serialized_handoff_sha256,
  final_grant_path:state+"/final_grant.json",final_grant_sha256:null,final_grant_event:null};
 need(hash(canon(authorization))===r.authorization_template_sha256,"complete original authorization-template body hash including live event paths/hashes");
 const want=prefix83FinalGrantBinding(c,authorization,H,canon);
 need(Object.keys(want).length===33&&eq(want,r.final_grant_binding_template)&&hash(canon(want))===r.final_grant_binding_template_sha256,"all33 exact source/input/runtime/claim/census/handoff binding fields");
 need(want.independent_review_sha256===null&&Object.entries(want).every(([key,value])=>key==="independent_review_sha256"||value!==null)&&r.activation_granted===false&&r.native_calls===0,"only independent executable-review slot remains null");
 return want;
}

function finishPrefix83Readiness(raw,r,c,K,views,checks,H,canon,now,need) {
 const hash=x=>H.sha256(H.utf8(x)),readinessSHA=hash(raw);
 need(views.validated===true&&views.sourceReview.blockers.length===0&&views.sourceReview.executable_guard_checks_completed===false,"actual complete staging validated and source-only review retained unchanged");
 const review={
  schema:"manager181-prefix83-hosted-executable-guard-review-v1",status:"PASS_ACTUAL_PREFIX83_HOSTED_EXECUTABLE_GUARDS",
  controller_sha256:K.CONTROLLER_SHA,manifest_sha256:K.INACTIVE_MANIFEST_SHA,active_manifest_sha256:K.ACTIVE_MANIFEST_SHA,
  source_review_sha256:K.SOURCE_REVIEW_SHA,source_review_status:views.sourceReview.status,source_review_mutated:false,
  executable_guard_checks_completed:true,blockers:[],actual_hosted_run:views.compactRun,attempt_id:r.attempt_id,
  readiness_sha256:readinessSHA,fresh_census_sha256:r.fresh_census_sha256,observed_at_unix_seconds:now,
  actual_readiness_check_count:checks.length+1,guard_program_sha256:K.GUARD_SHA,guard_names:K.GUARD_NAMES,
  staging_records:views.stagingFiles.map(f=>({path:f.path,bytes:f.bytes,sha256:f.sha256})),
  actual_data_evidence:r.selected_complete_data_evidence.files.map(f=>({path:f.path,bytes:f.bytes,sha256:f.sha256})),
  accepted_input_count:83,original95_selected_count:77,delta6_selected_count:6,new_module_count:2,endpoint_count:9,full_audit_argument_count:54,new_native_stages_max:6,
  original95_rows_sha256:K.ORIGINAL95_ROWS_SHA,accepted83_rows_sha256:K.ACCEPTED83_ROWS_SHA,original83_metadata_sha256:K.ORIGINAL83_METADATA_SHA,
  host_admission_sha256:views.hostAdmissionSHA,native_scope_sha256:K.NATIVE_SCOPE_SHA,
  native_allocation_event:K.NATIVE_ALLOCATION_EVENT,current_scope_event:r.fresh_census.current_scope_event,priority_order_event:r.fresh_census.priority_order_event,
  runtime_regular_files:1492,runtime_symlinks:12,
  native_calls:0,new_accepted_modules:0,new_accepted_endpoints:0,
  invocation:"Root JavaScript validation of complete original hosted DATA, current83 admission and actual executable guard receipts",
  proof_acceptance:false,historical6851_outcome:"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"
 };
 const reviewRaw=canon(review),reviewSHA=hash(reviewRaw),template=r.final_grant_binding_template;
 const binding={...template,independent_review_sha256:reviewSHA};
 need(Object.keys(binding).length===33&&Object.keys(template).length===33&&Object.keys(template).every(k=>k==="independent_review_sha256"||canon(binding[k])===canon(template[k])),"resolve only independent executable-review slot");
 return {status:"PASS_ACTUAL_PREFIX83_READINESS_METADATA_NO_NEW_PROOF",check_count:checks.length,checks,
  readiness_sha256:readinessSHA,independent_executable_review:review,
  independent_executable_review_body:reviewRaw,independent_executable_review_sha256:reviewSHA,
  final_grant_binding:binding,final_grant_binding_sha256:hash(canon(binding)),
  attempt_id:r.attempt_id,deadline_unix_seconds:r.deadline_unix_seconds,seconds_remaining:r.deadline_unix_seconds-now,
  native_calls:0,new_accepted_modules:0,new_accepted_endpoints:0,
  data_values:views.dataValues,successor_values:views.stagingValues};
}

function validatePrefix83HostedReadiness(raw,e,seedRaw,c,K,ic,rc,H,canon,now) {
 const checks=[];
 function need(ok,name){checks.push({name,pass:!!ok});if(!ok)throw Error("Prefix83 readiness rejected: "+name);}
 const hash=x=>H.sha256(H.utf8(x)),eq=(a,b)=>canon(a)===canon(b);
 need(eq(K,prefix83ReadinessConstants(e.source_commit,c,H,canon)),"actual exact operational constants factory result");
 prefix83ManifestScope(c,K,ic,rc,H,canon,need);
 const r=JSON.parse(raw);
 const identity=prefix83ReadinessIdentity(r,e,seedRaw,c,K,H,canon,now,need);
 const sourceReview=prefix83SourceReview(r,K,H,need);
 const de=r.selected_complete_data_evidence;
 need(de.schema==="manager85-hosted-g1-selected-complete-data-evidence-v1"&&eq(de.actual_hosted_run,r.actual_hosted_run)&&de.source_runner_sha256==="cc805233207d2fd77432d024b20ca0ecd598b93defd60e809a258f2425d915ed"&&de.accepted_input_count===95&&de.pending804_is_accepted===false&&de.new_proof_acceptance===false&&de.bridge_runtime_or_accepted_object_reads===0,"original95 DATA envelope remains distinct from selected83 native scope");
 need(eq(de.selection,["final_result.json","source_inventory.json","compatible_restore_map.json","old95_evidence/receipt.json","runtime_evidence/materialization-result.json","workspace-bootstrap.json","all_acquisitions.json","runtime_evidence/materialization-journal.jsonl"])&&de.files.every(x=>x.encoding==="utf-8"),"original eight complete DATA selection names and encoding");
 const data=uniformOriginalData(r,e,ic,rc,H,canon,need);
 need(eq(data.result.source_context,identity.actualDataRun)&&data.result.schema==="manager85-isolated-data-recovery-result-v1"&&data.result.native_authorization===false&&data.result.unchanged_gate_data_checks.status==="PASS_ORIGINAL_PACKET_AND_RUNTIME_READERS_ONLY"&&data.result.unchanged_gate_data_checks.native_invocations===0&&data.result.unchanged_gate_data_checks.accepted_import_count===95&&eq(data.result.unchanged_gate_data_checks.functions_called,["packet","runtime"]),"complete original95 DATA source/run identity and unchanged reader semantics");
 need(data.old.schema==="manager85-exact95-data-recovery-result-v1"&&data.old.new_canonical_keys===0&&data.old.original_rows_sha256===K.ORIGINAL95_ROWS_SHA&&data.runtime.schema==="manager85-exact-runtime-materialization-result-v1","unchanged original recovery/runtime schemas and null new acceptance");
 const required=data.old.restore_map.required_carrier_archive,installed=data.values["compatible_restore_map.json"].original_gate5;
 need(required.acquired_record.id===required.acquisition_id&&required.acquisition_id==="artifact_17791409213"&&installed.source===required.acquired_record.path&&installed.status==="NEWLY_RESTORED_ISOLATED_HOST"&&installed.destination===required.absolute_destination&&installed.bytes===required.bytes&&installed.sha256===required.sha256&&eq(data.result.restored_gate5,installed),"complete original Gate5 acquisition-to-installed-path identity");
 need(data.result.runtime_stage.status==="PASS_NEWLY_RESTORED_RUNTIME_DATA_ONLY","actual DATA-only runtime materialization remains complete");
 need(eq(r.remaining_native_scope,derivePrefix83OperationalConfig(e.source_commit,H,canon).operational.native_scope),"exact83=77+6/2/9/54 scope without old native execution");
 const staging=collectPrefix83Staging(r,K,H,need);
 prefix83StagingSemantics(r,e,c,K,identity,data,staging,H,canon,need);
 prefix83ReadinessBindingTemplate(r,identity,c,K,staging,H,canon,need);
 const views={validated:true,sourceReview,compactRun:identity.compactRun,stagingFiles:staging.files,hostAdmissionSHA:staging.byPath.get("host-admission/host-admission.json").sha256,dataValues:data.values,stagingValues:staging.values};
 return finishPrefix83Readiness(raw,r,c,K,views,checks,H,canon,now,need);
}

