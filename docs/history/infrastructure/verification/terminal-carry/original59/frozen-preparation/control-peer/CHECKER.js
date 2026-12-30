{
  "schema": "P196_NATIVE59_INDEPENDENT_FINAL_METADATA_CHECKER_V1",
  "reviewer": "semantic_review",
  "execution_boundary": "Static JavaScript comparison of immutable text/JSON only; no reviewed controller, helper, guard, Lean, source, provider, workflow or native execution.",
  "source": "function reviewNative59FinalMetadata(C,H){\n const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});\n const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const identity=x=>({git_blob:x.identity.git_blob,bytes:H.utf8ByteLength(x.raw),sha256:H.sha256Text(x.raw)});\n for(const [name,x] of Object.entries(C.inputs))add(\"exact_\"+name,eq(identity(x),x.identity));\n const B=C.inputs.binding.parsed,M=C.inputs.manifest.parsed,OM=C.inputs.old_manifest.parsed;\n const O=C.inputs.observation.parsed,OO=C.inputs.old_observation.parsed;\n const A=C.inputs.ancestry.parsed,P=C.inputs.prior_ancestry.parsed;\n const I=C.inputs.interface.parsed,F=C.inputs.freeze.parsed;\n const base=C.inputs.baseline.parsed;\n add(\"preserved_code_review_count\",base.counts.checks===2646&&base.counts.findings===0);\n add(\"preserved_six_review_parts\",base.parts.length===6&&base.parts.every(x=>x.result.counts.findings===0));\n add(\"preserved_part_count_sum\",base.parts.reduce((s,x)=>s+x.result.counts.checks,0)===2646);\n for(const [field,key]of Object.entries({controller:\"controller\",four_assignment_freeze:\"freeze\",manifest:\"manifest\",observation:\"observation\",history:\"history\",confirmation:\"confirmation\",ancestry:\"ancestry\"}))\n   add(\"final_binding_\"+field,eq(B[field],C.inputs[key].identity));\n add(\"four_assignments_preserved\",F.replacements.length===4&&eq(F.result,B.controller));\n add(\"frozen_controller_no_execution\",B.stage_created===false&&B.activation_created===false&&F.new_source_invocations===0);\n add(\"final_scope\",B.source_count===74&&B.audit_count===414&&B.provider_count===1022&&B.consumed_frozen_baseline===683);\n add(\"stock3_separate\",B.stock3_consumption_overlay.count===684&&B.stock3_consumption_overlay.mutates_frozen_baseline===false);\n const expectedM=JSON.parse(C.inputs.old_manifest.raw);expectedM.inspected_head=B.head;\n add(\"manifest_only_inspected_head\",eq(expectedM,M));\n add(\"manifest_exact_render\",JSON.stringify(expectedM,null,2)+\"\\n\"===C.inputs.manifest.raw);\n add(\"manifest_source_count\",M.subjects.length===74);\n add(\"manifest_provider_count\",M.provider_count===1022&&M.providers.length===1022);\n add(\"manifest_all_old_subjects\",eq(M.subjects,OM.subjects));\n add(\"manifest_all_old_providers\",eq(M.providers,OM.providers));\n add(\"manifest_runtime_limits_unchanged\",eq(M.runtime,OM.runtime)&&eq(M.limits,OM.limits));\n const changes={controller:B.controller,\"preparation.controller\":B.controller,manifest_sha256:B.manifest.sha256,\"preparation.manifest\":B.manifest,authenticated_history_snapshot:B.history,history_commit_confirmation:B.confirmation,evidence_ancestry_pin:B.ancestry,capture_retrieval_qualification:O.capture_retrieval_qualification,ancestry_metadata_retry_performed:true,api_retry_performed:true,root_freeze_required:false,preparation_status:\"ROOT_FROZEN_SOURCE_ONLY_AWAITING_ACTIVATION\"};\n add(\"observation_allowed_interface_paths\",eq(Object.keys(changes).sort(),I.root_final_data.observation_changes.slice().sort()));\n const expectedO=JSON.parse(C.inputs.old_observation.raw);\n for(const [path,value]of Object.entries(changes)){const xs=path.split(\".\");let p=expectedO;for(const k of xs.slice(0,-1))p=p[k];p[xs.at(-1)]=value;}\n add(\"observation_exact_allowed_changes\",eq(expectedO,O));\n add(\"observation_exact_render\",JSON.stringify(expectedO,null,2)+\"\\n\"===C.inputs.observation.raw);\n for(const field of [\"selection_pin\",\"continuation_pin\",\"accepted_registry\",\"cumulative_consumption\",\"current_execution_authority\",\"target_git_blobs\",\"historical_input_custody\",\"native58_input_custody\",\"separate_std_consumption\"])\n   add(\"observation_unchanged_\"+field,eq(O[field],OO[field]));\n add(\"observation_selection\",eq(O.selection_pin,B.source_selection));\n add(\"observation_authority\",eq(O.current_execution_authority,B.authority));\n add(\"observation_current_registry\",O.accepted_registry.git_blob===\"99173543c6676289db54627fb5d4855080eac5d1\");\n add(\"observation_current_consumption\",O.cumulative_consumption.git_blob===\"f305eeba11a12297809ff4a1d1b9c3bfadbe8acf\");\n add(\"history_retry_false\",O.history_api_retry_performed===false);\n add(\"ancestry_retry_true\",O.ancestry_metadata_retry_performed===true&&O.api_retry_performed===true);\n add(\"retry_disjunction_exact\",O.api_retry_performed===(O.history_api_retry_performed||O.ancestry_metadata_retry_performed));\n add(\"history_collection_zero\",O.history_collection_attempted===false&&O.history_collection_attempt_count===0&&O.history_collection_retry_count===0&&O.history_collection_succeeded===false&&O.history_collection_failure===null);\n add(\"no_live_equivalence\",O.live_history_claimed===false&&O.status===\"ROOT_AUTHENTICATED_IMMUTABLE_SNAPSHOT_NOT_LIVE\");\n add(\"next_run_59\",O.expected_next_run_number===59);\n add(\"retry_qualification\",/re-reading16/.test(O.capture_retrieval_qualification)&&/metadata retry/.test(O.capture_retrieval_qualification));\n const HN=C.inputs.history.parsed,HP=C.inputs.previous_history.parsed;\n add(\"history_exact_counts\",HN.total_count===58&&HN.workflow_runs.length===58&&HP.workflow_runs.length===57);\n add(\"history_exact_preserved57\",eq(HN.workflow_runs.slice(0,57),HP.workflow_runs));\n add(\"history_last_raw58\",eq(HN.workflow_runs[57],C.inputs.run58.parsed));\n const R=HN.workflow_runs[57];\n add(\"history_original58_identity\",R.id===52810526673&&R.run_number===58&&R.workflow_id===472486473&&R.head_sha===\"19c1bd28a148c2634ac955411ffa39fc975f2010\"&&R.status===\"completed\"&&R.conclusion===\"failure\");\n const CF=C.inputs.confirmation.parsed,matched=CF.response.workflow_runs.filter(x=>x.workflow_id===472486473);\n add(\"commit_confirmation_scope\",CF.schema===\"P196_NATIVE59_COMMIT_FILTERED_ORIGINAL58_TERMINAL_CONFIRMATION_V1\"&&CF.commit===R.head_sha&&CF.repository===\"taco-jpg/p196-algorithm\");\n add(\"commit_confirmation_unique_original58\",matched.length===1&&matched[0].id===R.id&&matched[0].run_number===58&&matched[0].status===\"completed\"&&matched[0].conclusion===\"failure\");\n add(\"captured_head\",A.checkpoint_parent===B.head&&A.records[0].commit===B.head&&M.inspected_head===B.head);\n add(\"new_ancestry_counts\",A.prefix_record_count===423&&A.records.length===423&&A.suffix_record_count===119&&A.full_record_count===542);\n add(\"prior_ancestry_counts\",P.prefix_record_count===406&&P.records.length===406&&P.suffix_record_count===119&&P.full_record_count===525);\n add(\"all406_records_preserved\",eq(A.records.slice(17),P.records));\n add(\"prior_ancestry_pin\",eq(A.prior_native59_delegated_ancestry,C.inputs.prior_ancestry.identity));\n add(\"immutable_suffix_pin\",eq(A.original47_ancestry,P.original47_ancestry)&&eq(A.original47_ancestry,C.inputs.suffix.identity));\n add(\"immutable_suffix119\",C.inputs.suffix.parsed.records.length===119);\n add(\"suffix_boundary\",A.records.at(-1).parents[0]===C.inputs.suffix.parsed.records[0].commit&&A.suffix_join_commit===C.inputs.suffix.parsed.records[0].commit);\n add(\"within_unchanged_capacity\",A.prefix_record_count<=I.root_final_data.prefix_limit&&A.suffix_record_count<=I.root_final_data.suffix_limit&&A.full_record_count<=I.root_final_data.total_limit);\n add(\"capacity_values\",I.root_final_data.prefix_limit===512&&I.root_final_data.suffix_limit===128&&I.root_final_data.total_limit===640);\n const ext=A.root_extension;\n add(\"extension_counts\",ext.new_record_count===17&&ext.preserved_delegated_prefix_count===406&&ext.preserved_native58_prefix_count===359&&ext.immutable_suffix_count===119);\n add(\"extension_reread_disclosure\",ext.metadata_recovery_reread_count===16&&ext.metadata_transport_retry_count===0&&B.recovery.ancestry_metadata_rereads===16);\n add(\"old_root_extension_retained\",eq(A.inherited_root_extension,P.root_extension));\n const allowedA=[\"checkpoint_parent\",\"records\",\"prefix_record_count\",\"full_record_count\",\"captured_main_ref\",\"capture_retrieval_qualification\",\"root_extension\",\"native59_capture_qualification\",\"prior_native59_delegated_ancestry\",\"inherited_root_extension\"];\n const ao={...A},po={...P};for(const key of allowedA){delete ao[key];delete po[key];}\n add(\"other_ancestry_fields_exact\",eq(ao,po));\n for(let j=0;j<17;j++){\n   const row=A.records[j],meta=C.metadata[j],obj=meta.parsed;\n   add(\"metadata_\"+j+\"_identity\",eq(identity(meta),row.metadata_pin));\n   add(\"metadata_\"+j+\"_listed_pin\",eq(row.metadata_pin,ext.metadata_pins[j]));\n   add(\"metadata_\"+j+\"_commit\",obj.sha===row.commit);\n   add(\"metadata_\"+j+\"_tree\",obj.tree.sha===row.tree);\n   add(\"metadata_\"+j+\"_parents\",eq(obj.parents.map(x=>x.sha),row.parents));\n   add(\"metadata_\"+j+\"_authenticated_url\",obj.url===row.authenticated_url&&obj.url===\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/\"+row.commit);\n   add(\"metadata_\"+j+\"_first_parent_link\",row.parents[0]===A.records[j+1].commit);\n }\n add(\"seventeenth_joins_prior\",A.records[16].parents[0]===P.records[0].commit);\n add(\"captured_ref_pin\",eq(A.captured_main_ref,C.inputs.main_ref.identity));\n add(\"captured_ref_target\",C.inputs.main_ref.parsed.ref===\"refs/heads/main\"&&C.inputs.main_ref.parsed.object.type===\"commit\"&&C.inputs.main_ref.parsed.object.sha===B.head);\n const text=C.inputs.controller.raw;\n add(\"code_accepts_disclosed_metadata_retry\",text.includes('type(observation[\"ancestry_metadata_retry_performed\"]) is bool')&&text.includes('(observation[\"history_api_retry_performed\"] or observation[\"ancestry_metadata_retry_performed\"])'));\n add(\"source_and_control_scope_zero\",B.recovery.source_reentry===false&&B.recovery.mathematical_source_loss===false);\n return {schema:\"P196_NATIVE59_INDEPENDENT_FINAL_METADATA_CHECKS_V1\",qualification:\"Independent static text, identity, JSON and authenticated-record comparison only. No reviewed code execution.\",checks,counts:{checks:checks.length,findings:checks.filter(x=>!x.ok).length},findings:checks.filter(x=>!x.ok),allowed_observation_change_count:Object.keys(changes).length,metadata_record_count:17};\n}",
  "utility": {
    "git_blob": "788651552fa0727dd57cb5eec32d777925fcfb15",
    "bytes": 2534,
    "sha256": "1898068eaac9f119fef6274ec589c917c762f6ad07180963ac056a1ae3e1deab"
  },
  "inputs": {
    "binding": {
      "git_blob": "80ebd62f143ae40367bcd2f68fb76d2805f77804",
      "bytes": 2317,
      "sha256": "3824b6a4b0b87fe1e5d4c37c5e32f8e363e3a2fd1584dbefd7167b3a2ded9605"
    },
    "manifest": {
      "git_blob": "a45389daf980aa56cd298aeabd69f09c27e45ee2",
      "bytes": 2801596,
      "sha256": "79b90f8d0188f903d03813b6f7092a1457a250d6c3eeca2f936536869e96d7a9"
    },
    "old_manifest": {
      "git_blob": "855d1d138ffd1a6262d28ad3f1638ad256080f95",
      "bytes": 2801558,
      "sha256": "dad62b38896b9c25e8fdfe0e009afd1909a9667c66b818cc542642d4f37c4f02"
    },
    "observation": {
      "git_blob": "d82de7a1d829268b6d53f2a0d59d0a8f53359614",
      "bytes": 466495,
      "sha256": "189215526a467fdfa85c98809f03ef429fb02b8cb5d14aecc7bf42d7b92637d3"
    },
    "old_observation": {
      "git_blob": "1b3e37c9ea1b8610f5c41524474519a67b554abe",
      "bytes": 465799,
      "sha256": "939a7d50a17e874034696f5e319a39a08b2dee930ae00c57b5e8e4fb77348e94"
    },
    "ancestry": {
      "git_blob": "17b7cd8836d710cc5aa1bba01312c22c81200c70",
      "bytes": 249767,
      "sha256": "acf68c8e1cbfd23cc9508bcfb3093e4cfd13d2e4f4198bd507eaa79a845d8191"
    },
    "prior_ancestry": {
      "git_blob": "253462891ff288bba0e610a4862fa174918cf27b",
      "bytes": 236564,
      "sha256": "681dd6bdab1c71401fcda65baaf12e21c9d4454bff07d8ec74776fe7df4b8db7"
    },
    "interface": {
      "git_blob": "b25fd98418932ea06f8d4e7e36fdcd3c70b8224e",
      "bytes": 97293,
      "sha256": "fa7079c17c2743d33b127b784786194a948239679a0807982ec25ea25ed041f0"
    },
    "freeze": {
      "git_blob": "e9525616864f6fb84106b691cb5045e7cbf38ecb",
      "bytes": 2384,
      "sha256": "6be5404e271b970a38df26e33e400d85806f2598e8b2565cdd7f5a984a8b1466"
    },
    "controller": {
      "git_blob": "cc8bb3fdb1baf18b5c17e32ecb7f0095c96581f5",
      "bytes": 2427715,
      "sha256": "abff8746c058e1ede4f66779ffd1c5f37c10e073114114ffd99731fa44631e0a"
    },
    "baseline": {
      "git_blob": "fd1f74fec19e6353606ebe0f444559160dcf57c1",
      "bytes": 4315956,
      "sha256": "6e593e6ebb177e31b64d7f293e68e2adaee1dcdb71f85ba592445ae39b03cf6a"
    },
    "history": {
      "git_blob": "ce8bc081cb67ee504d156fc739177a783a0f2ef3",
      "bytes": 857338,
      "sha256": "f66783505f5bd6cdd8e44bef6892799965b8d77d56a72d1b529b103d9fe23165"
    },
    "previous_history": {
      "git_blob": "c0b691f7150d677693f5aac5de4de366d79875ee",
      "bytes": 848392,
      "sha256": "349967e558c01d7d2029b5295293263a2cc40350770c0961085c76cc4227e64a"
    },
    "confirmation": {
      "git_blob": "c96192248627802235e21761a4ab63f6b2eb176e",
      "bytes": 1567,
      "sha256": "c387940573e5f23be82972230b08963b458dcbbab13aad346c9db9d3a9b5f3c7"
    },
    "run58": {
      "git_blob": "0cb2e283987abde9205f154bf17852f327f5189f",
      "bytes": 12524,
      "sha256": "96836b95b5040a3bd295e6c32b71dc5ece5e6bd52701575cd42c24c8e5998e79"
    },
    "suffix": {
      "git_blob": "946f9278d41cd0750a1b6c89d0c0a6d5e3aadeab",
      "bytes": 67647,
      "sha256": "e8778c4f99c2a61420c807bd23136456700dc2212ed6100e180a42ae47a5a872"
    },
    "main_ref": {
      "git_blob": "7cb4657f7060e10a5e0688309afbd117f45e19e5",
      "bytes": 344,
      "sha256": "a48a71327dadc7ceaa6a1331e27c2609ed98e5af02556c91579d210e1068c3b4"
    }
  },
  "metadata": [
    {
      "git_blob": "b3bcb86861daf736fa7a90f587e40dbb9e5927cb",
      "bytes": 1232,
      "sha256": "58583963499fd2c9fbed8c8d93d5aaac12d5edaaa69a924516a6aa1986b7309a"
    },
    {
      "git_blob": "92bd8ecda95c300cab41362545bc6e6794a5f715",
      "bytes": 1266,
      "sha256": "3a5e3914039149d6add95270de60325a84a6a6dde43e2920ac9463e9c6ee01a6"
    },
    {
      "git_blob": "bc1532c537ae1515c24499989061b34fe2191b0a",
      "bytes": 1226,
      "sha256": "c1ec912e9877324ca0b6745d39d1c9887b40bb44e7644c87e2ba1bf1b262ef8d"
    },
    {
      "git_blob": "34a0f476c6329429817af47ce5ad14006b191fab",
      "bytes": 1253,
      "sha256": "36ebda84d570f5cda0ca90a2c9cb55cc5f7e4322daac16d933ca7134c2dc2d45"
    },
    {
      "git_blob": "1f81bd7de614eca32d5f5eb95abce424ad7ce78b",
      "bytes": 1225,
      "sha256": "dba9a286c9625c070f41957fa631e9b49af727cee569a1ca51939deaa1d29e75"
    },
    {
      "git_blob": "69697511501c93cac24645c34131772de03fdd8e",
      "bytes": 1256,
      "sha256": "fdff96f88edf3602ddb1fc1bec311480480a468445ecd87adc3ce7f180d79ca1"
    },
    {
      "git_blob": "e9b952410b8d66700e5c3424a3d8bae0e9f6b477",
      "bytes": 1237,
      "sha256": "985cb18080f6bf32a7c6fb30462855c90ba3794027cbd922e72f9a9f2320b311"
    },
    {
      "git_blob": "7cba6f4e42beb3f70d346d3e7ed8df766ef0d523",
      "bytes": 1231,
      "sha256": "ec37f0689dde3f03ac1190616ffe747457f52ee817881b8968ac457b1f108f8b"
    },
    {
      "git_blob": "8ebd6f5debe05a824934d733ffc2441a4b5364f3",
      "bytes": 1247,
      "sha256": "6986e2b86d000a35b5e27415b273031fdef5d63df557a46cabd28492a1976aff"
    },
    {
      "git_blob": "fb80c170021858287c87373bb5237aa4706f4065",
      "bytes": 1256,
      "sha256": "dd6a7c58c8e50a9d8a5b07e3d3faf5f728ad8ab7c7e00b75837f6c3d225b901c"
    },
    {
      "git_blob": "0995c7a7d9b37e7b3129fbf10f61a13b1e1cd007",
      "bytes": 1228,
      "sha256": "a6578719d0bf3e5bb81ba8baa3cdc92a33425d356a38ce107913291507af44cd"
    },
    {
      "git_blob": "43cad60b527a81d49bbe0b320444d0408f02c009",
      "bytes": 1268,
      "sha256": "7319bf7b3c2397e2feebfa8651cef6f8aaf35e0609970ae724184b8c0f0c2299"
    },
    {
      "git_blob": "04d0376aab47544dba8e3f6e70afa2c29b75eb21",
      "bytes": 1236,
      "sha256": "e8021e6e7f9dd10737c5578d5d4de9d2e94c70ac4992eac18fcf2e413919070f"
    },
    {
      "git_blob": "f6df3c39bb6e159835ca28a71d24c4ef1edc557c",
      "bytes": 1223,
      "sha256": "13babd469500499d6342da3bc6b162a11c59f08bf1747807bbe0fc00b93fbd59"
    },
    {
      "git_blob": "608256fdf0b27d3bdd90b96387ba1bed975f74b7",
      "bytes": 1234,
      "sha256": "9ce42b49e6951bbd8a0ee75c5eea95b0ffc7360341626d74d39e52cb1f246924"
    },
    {
      "git_blob": "b0e4bbc17c002d3aa5a6e4f565c4012ed9a40ff0",
      "bytes": 1259,
      "sha256": "810fb59c253cc610046e841616bbc446459a446797ff58165f8ca4f4e404ba83"
    },
    {
      "git_blob": "1b04c82786900ffc0b3fc6cb943a4c49ab693685",
      "bytes": 1265,
      "sha256": "ad686632800938b30f66f80857dfc3020556334b40435e86c1ea29ac52258832"
    }
  ],
  "baseline_checker": {
    "git_blob": "bbd9ca0cb6cc154bb8b5c3c8b2e938e3e39fed40",
    "bytes": 47174,
    "sha256": "0d3ececd61277850b258588112013c1562d41b81745fb1047393af194796714c"
  }
}
