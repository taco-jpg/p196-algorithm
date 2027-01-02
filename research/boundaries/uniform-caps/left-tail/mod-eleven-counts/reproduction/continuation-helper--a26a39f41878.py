def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES

    def same(left, right):
        return json.dumps(left, sort_keys=True, separators=(",", ":")) == json.dumps(right, sort_keys=True, separators=(",", ":"))

    def require(condition, label):
        if not condition:
            raise RuntimeError("Original9a continuation: " + label)

    def captured_text(response, label):
        require(isinstance(response, dict) and response.get("isError") is False
                and isinstance(response.get("structuredContent"), dict)
                and isinstance(response["structuredContent"].get("content"), str),
                label + " complete connector capture")
        return response["structuredContent"]["content"]

    policy = ZERO_ENTRY_POLICY
    expected_policy = json.loads(r'''{"schema":"ORIGINAL196_HISTORY_DOMAIN_BLOCKED_FIRST_ENTRY_POLICY_V1","status":"PREPARED_UNCHANGED_HELD_HISTORY_WITH_ACCEPTED_COPIED_PARENT","original_run_id":"53149039245","original_job_id":164583796173,"original_head":"68b70101e1443aa990f4b009931bf92514a16f45","original_workflow_id":476758253,"original_workflow_path":".github/workflows/root361-original196-count-four-history-three-source-minimal2-artifact-only.yml","original_job_name":"Original196 count-four history three-source minimal2 artifact-only","original_owner_anchor":8211901373,"original_claim_marker":"ORIGINAL196_COUNT_FOUR_HISTORY_THREE_SOURCE_MINIMAL2_ARTIFACT_ONLY_HOSTED_RESERVED","original_binding_schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2","original_admission_schema":"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1","original_admission_begin":"<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->","original_admission_end":"<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->","current_binding_schema":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1","current_admission_schema":"FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1","continuation_entry_schema":"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1","continuation_receipt_schema":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1","pins":{"original_manifest":{"bytes":50145,"sha256":"1c32a06a3ab0f790e7e3d630cdfce54e535625d5d6ae2bd4e2b027c0a20dcdfc","git_blob":"52b6adfd807ac0832eb08269ca278d64f6f9b499"},"original_controller":{"bytes":112958,"sha256":"c6871f862231aca7b4c6b4c2a53d0fa410ab32be090544309007359c84c1055e","git_blob":"7e84cd0eb3d0b96d394464cfe5a2f1e9184aac06"},"original_source_catalog":{"bytes":57811,"sha256":"42612a0bd5c7f6deb9ac78a43a0b3c7026af009cd62cedde50fd5f13bfe40563","git_blob":"416220f9d71fdf985bafa8c4bba43e99a74ff9ac"},"original_provider_catalog":{"bytes":4229,"sha256":"55eae3d94b03a577d7a4c5f621db943a634d4dbb9580e87453d28f70099f3f90","git_blob":"8f1985034f0615e28fb1d80365e8d227e322d53f"},"terminal_summary":{"bytes":43626,"sha256":"1c64154e81bb7c6586894268a2d8fa27212ad961fae8b4d3ed1ed58a3c1ccc81","git_blob":"376de43f269a9b4c1a0fea1d35a324baad74bede"},"adoption":{"bytes":5258,"sha256":"f0854e5deb6d989c59f4116c7c09cb47c96b01bd822b15792d456e4a60bdc119","git_blob":"a3e6efedd61d78cfd70ad62f94b58f90164c71ec"},"terminal_metadata":{"bytes":74121,"sha256":"ae5d3781ed7aab882eec6f11ee7a7a9ab07fe4e9740703fe21f05161c6be21dc","git_blob":"7fc578febd7e94e33d960cf5c161fe1e7c0b0fee"},"original_admission_custody":{"bytes":653944,"sha256":"9c639b2ab335792cf18232ca38872bf69280fe65aebe55ad0a0b00dbbf47b71f","git_blob":"75da55f8015655da2ff8b0bbbc8c47855331d2f2"},"original_other_custody":{"bytes":68604,"sha256":"add57eb8355cac5875b09a352fc57e48de45425227d0ff02696153c4e5f063c2","git_blob":"8f4bcaef7209c7fa6f20cc32919fe7afcab39383"},"original_parent_custody":{"bytes":69162,"sha256":"ba1c6bbb3e5edc1b775610e0c5d97d1c6ce48ef09e4be5318425f3e17b423f6a","git_blob":"828eeb4c3b0d0cd5836c42730a8808dda2100a07"},"original_child_custody":{"bytes":71085,"sha256":"a315c05133910f994b9562fa587edd098ad43fb737d85c929128d4749235068a","git_blob":"f79663f5d22a8a8eebf30efbbcb77d13df191e3a"},"frame_index":{"bytes":11069,"sha256":"564a2cb4634a4b3e630d67598d96bbaef6420bb633e3702e5bd142c4f28c779f","git_blob":"c1c2744e096d93c05624cd7fb3a136d3786e2801"},"original_binding":{"bytes":9610,"sha256":"001f9e359efc7943ac2d2e3e1e7328cd540f0f6a2f1ab58974c5d9de93377811","git_blob":"4b0c138989a6895fca07803e42d473dc3b4c2a3f"},"accepted_parent_receipt":{"bytes":44499,"sha256":"634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7","git_blob":"48ecd45487fb9ac6e7d98e9e64367f704e64fe35"}},"original_log":{"bytes":684992,"sha256":"500403a7d0c51d68bd9af9a2d106dac2e89006570a2853b2b96ca0fe23c83f01","git_blob":"52ac44ee13489afe97b80275e6237ae41368f1c3"},"original_frame_count":37,"original_unique_frames":28,"original_terminal_disposition":{"selected_sources":["a4931074a18c17680e1f7e5f7ffc569292c3e70c","b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f","9a24550d2de2a7721d012966a395d3d244a88d6b"],"statuses":["COMPILE_OR_INLINE_AUDIT_REJECTED","COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED"],"invocations":[1,1,0],"usable_provider_count":2,"no_selected_source_pass":true,"old_original_endpoint_read_count":1},"original_entry_invariant_functions":{"run_cohort":{"identity":{"bytes":797,"sha256":"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866","git_blob":"2015e9d3f24a379edb6ccc87081b0f9ec7931538"},"start_utf8":81280,"end_utf8":82077,"qualification":"Complete original function and retained delimiter bytes."},"record_unentered":{"identity":{"bytes":1323,"sha256":"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948","git_blob":"dbcba05f4ca36efc9955988a46ad30e3947e9929"},"start_utf8":79523,"end_utf8":80846,"qualification":"Complete original function and retained delimiter bytes."},"finish_unentered":{"identity":{"bytes":434,"sha256":"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b","git_blob":"38b5e14681b1760926633283d3ded66beb532ca1"},"start_utf8":80846,"end_utf8":81280,"qualification":"Complete original function and retained delimiter bytes."},"check_target":{"identity":{"bytes":7370,"sha256":"3833ac043bb0f03b3926351dd18e493582930d74e4f2a906d7429eda376c0461","git_blob":"94ee712fe1f0215bfe0ec85a88837e5d5a4575e4"},"start_utf8":72153,"end_utf8":79523,"qualification":"Complete original function and retained delimiter bytes."},"reserve_original":{"identity":{"bytes":978,"sha256":"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480","git_blob":"02138a52d3b0fe3939e14974d9f50235f305dc5d"},"start_utf8":108281,"end_utf8":109259,"qualification":"Complete original function and retained delimiter bytes."},"main":{"identity":{"bytes":3699,"sha256":"8efd6b3c8e40e797d513dabe15eca3b16a03b986b79545d46ed89281756400a4","git_blob":"4a3647a8bd0fb788fb1c856b27073a182946b470"},"start_utf8":109259,"end_utf8":112958,"qualification":"Complete main function and original module-entry guard, including retained delimiter bytes."}},"source_contracts":[{"source":{"bytes":3436,"sha256":"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2","git_blob":"9a24550d2de2a7721d012966a395d3d244a88d6b"},"module":"P196.Original196ModElevenHistoryDomain","imports":["P196.Original196FirstCountFourModEleven"],"ordered_audits":["Agent107.FoldedTransducer.ModElevenHistoryDomain.canonical_after_six","Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_after_six","Agent107.FoldedTransducer.ModElevenHistoryDomain.startup_checked","Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_all_times"],"verification_scope":"PUBLIC_THEOREM_AUDITS","proof_claim":"EXACT_ORDERED_AUDITED_THEOREMS_ONLY","original_target_index":3,"current_target_index":1,"original_summary_row":{"module":"P196.Original196ModElevenHistoryDomain","source":{"bytes":3436,"sha256":"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2","git_blob":"9a24550d2de2a7721d012966a395d3d244a88d6b"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"PUBLIC_THEOREM_AUDITS","proof_claim":"EXACT_ORDERED_AUDITED_THEOREMS_ONLY","expected_public_theorem_audits":4,"expected_imported_axiom_reports":4,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target003.json","blocked_by":["P196.Original196FirstCountFourModEleven"],"original_entry":null},"original_summary_record":{"container":{"bytes":43626,"sha256":"1c64154e81bb7c6586894268a2d8fa27212ad961fae8b4d3ed1ed58a3c1ccc81","git_blob":"376de43f269a9b4c1a0fea1d35a324baad74bede"},"json_pointer":"/targets/2","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_binding_identity":{"bytes":9610,"sha256":"001f9e359efc7943ac2d2e3e1e7328cd540f0f6a2f1ab58974c5d9de93377811","git_blob":"4b0c138989a6895fca07803e42d473dc3b4c2a3f"},"original_binding_commit":"5433242fb722ff6ca554ea5e8c4e26dda6ee2283","original_binding_parent":"184a0fb4a98103b04eb5b88fafa90b0c98f215b1","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/9a24550d2de2a7721d012966a395d3d244a88d6b.json","original_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.Original196FirstCountFourModEleven","source":{"bytes":12127,"sha256":"408f43a9a9a4c91a30944c4272482a9f823568ee5b540e86988c0d3920dd75ba","git_blob":"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f"},"target_index":2,"ordered_audits":["Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_original_predecessor","Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_not_from_mod11_valid_source","Agent107.FoldedTransducer.FirstCountFourModEleven.original196_source_mod11_after_five","Agent107.FoldedTransducer.FirstCountFourModEleven.original196_first_alias_ne_after_six","Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_after_six","Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_all_times"],"verification_scope":"PUBLIC_THEOREM_AUDITS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}],"original_native_entries":0,"maximum_total_source_native_entries":1,"recursive_continuation":false,"proposed_once_only_continuation_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/9a24550d2de2a7721d012966a395d3d244a88d6b.json","current_dependency_plan":[{"kind":"COPIED_EXACT_PROVIDER","module":"P196.Original196FirstCountFourModEleven","source":{"bytes":12310,"sha256":"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2","git_blob":"1da8e621ef4539a14761c2170cda665835745d38"},"object":{"bytes":1004760,"sha256":"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534","git_blob":"9672bd7fb1205247c3f5209e6890eb5907fd76b8"}}],"original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53149039245\",\n  \"run_attempt\": 1,\n  \"head\": \"68b70101e1443aa990f4b009931bf92514a16f45\",\n  \"workflow_id\": 476758253,\n  \"workflow_path\": \".github/workflows/root361-original196-count-four-history-three-source-minimal2-artifact-only.yml\",\n  \"job_id\": 164583796173,\n  \"job_name\": \"Original196 count-four history three-source minimal2 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_COUNT_FOUR_HISTORY_THREE_SOURCE_MINIMAL2_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 50145,\n    \"sha256\": \"1c32a06a3ab0f790e7e3d630cdfce54e535625d5d6ae2bd4e2b027c0a20dcdfc\",\n    \"git_blob\": \"52b6adfd807ac0832eb08269ca278d64f6f9b499\"\n  },\n  \"controller\": {\n    \"bytes\": 112958,\n    \"sha256\": \"c6871f862231aca7b4c6b4c2a53d0fa410ab32be090544309007359c84c1055e\",\n    \"git_blob\": \"7e84cd0eb3d0b96d394464cfe5a2f1e9184aac06\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 57811,\n    \"sha256\": \"42612a0bd5c7f6deb9ac78a43a0b3c7026af009cd62cedde50fd5f13bfe40563\",\n    \"git_blob\": \"416220f9d71fdf985bafa8c4bba43e99a74ff9ac\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 4229,\n    \"sha256\": \"55eae3d94b03a577d7a4c5f621db943a634d4dbb9580e87453d28f70099f3f90\",\n    \"git_blob\": \"8f1985034f0615e28fb1d80365e8d227e322d53f\"\n  },\n  \"module\": \"P196.Original196ModElevenHistoryDomain\",\n  \"source\": {\n    \"bytes\": 3436,\n    \"sha256\": \"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2\",\n    \"git_blob\": \"9a24550d2de2a7721d012966a395d3d244a88d6b\"\n  },\n  \"ordered_audits\": [\n    \"Agent107.FoldedTransducer.ModElevenHistoryDomain.canonical_after_six\",\n    \"Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_after_six\",\n    \"Agent107.FoldedTransducer.ModElevenHistoryDomain.startup_checked\",\n    \"Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_all_times\"\n  ],\n  \"verification_scope\": \"PUBLIC_THEOREM_AUDITS\",\n  \"proof_claim\": \"EXACT_ORDERED_AUDITED_THEOREMS_ONLY\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18405606255,\n  \"initial_context_artifact\": 18406075699,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.Original196FirstCountFourModEleven\",\n      \"source\": {\n        \"bytes\": 12127,\n        \"sha256\": \"408f43a9a9a4c91a30944c4272482a9f823568ee5b540e86988c0d3920dd75ba\",\n        \"git_blob\": \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\"\n      },\n      \"target_index\": 2,\n      \"ordered_audits\": [\n        \"Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_original_predecessor\",\n        \"Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_not_from_mod11_valid_source\",\n        \"Agent107.FoldedTransducer.FirstCountFourModEleven.original196_source_mod11_after_five\",\n        \"Agent107.FoldedTransducer.FirstCountFourModEleven.original196_first_alias_ne_after_six\",\n        \"Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_after_six\",\n        \"Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_all_times\"\n      ],\n      \"verification_scope\": \"PUBLIC_THEOREM_AUDITS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/9a24550d2de2a7721d012966a395d3d244a88d6b.json\"\n}\n","original_admission_entry":{"source_git_blob":"9a24550d2de2a7721d012966a395d3d244a88d6b","tool":"mcp__codex_apps__github_create_file","request":{"repository_full_name":"taco-jpg/p196-algorithm","branch":"main","path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/9a24550d2de2a7721d012966a395d3d244a88d6b.json","content_identity":{"bytes":9610,"sha256":"001f9e359efc7943ac2d2e3e1e7328cd540f0f6a2f1ab58974c5d9de93377811","git_blob":"4b0c138989a6895fca07803e42d473dc3b4c2a3f"},"sha_argument_supplied":false},"response_disposition":"ORIGINAL_SUCCESS_RESULT_COLLECTED","response":{"commit_sha":"5433242fb722ff6ca554ea5e8c4e26dda6ee2283"}},"Root_adoption_outcome":{"source":{"bytes":3436,"sha256":"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2","git_blob":"9a24550d2de2a7721d012966a395d3d244a88d6b"},"module":"P196.Original196ModElevenHistoryDomain","status":"UNENTERED_BLOCKED","invocations":0,"blocked_by":["P196.Original196FirstCountFourModEleven"],"verification_status":null}}],"continued_target_indices":[1],"fresh_target_indices":[2],"current_copy_base":{"bytes":6742,"sha256":"60a67904c3630ef79f877347d99fb1896fcbd2ec857b452d661c8a2f2ce20998","git_blob":"4f4f0b6f84fc51910c789e933584f04ac27e139b"},"current_context_count":3,"current_donor_count":0,"current_required_count":3,"current_unused_count":0,"current_source_catalog":{"bytes":29870,"sha256":"c7d9479f1122b6607deda8b700cfdcee22a1a658e3c1089d61e5bd1f2fd0ffd6","git_blob":"0cc6fc5d29a3b91859ec91d68a1153ceec656f21"},"selected_parent_overlay":{"kind":"ACCEPTED_ORIGINAL_FULL_PASS_SAME_MODULE_COPY","original_source":{"bytes":12127,"sha256":"408f43a9a9a4c91a30944c4272482a9f823568ee5b540e86988c0d3920dd75ba","git_blob":"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f"},"selected_source":{"bytes":12310,"sha256":"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2","git_blob":"1da8e621ef4539a14761c2170cda665835745d38"},"selected_object":{"bytes":1004760,"sha256":"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534","git_blob":"9672bd7fb1205247c3f5209e6890eb5907fd76b8"},"module":"P196.Original196FirstCountFourModEleven","original_target_index":2,"current_target_index":null,"proof_provider_policy":{"bytes":11485,"sha256":"747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b","git_blob":"e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34"},"original_receipt":{"bytes":44499,"sha256":"634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7","git_blob":"48ecd45487fb9ac6e7d98e9e64367f704e64fe35"},"Root_adoption":{"bytes":26023,"sha256":"40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e","git_blob":"851494979059adae0eb3180c4572c0d0113328e4"},"physical_readback":{"bytes":1527,"sha256":"52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857","git_blob":"2d17ad67101704341a2825fb4587bcf3be7bc5df"},"all_public_statements_imports_and_audits_literal":true,"original_source_reentry":false,"current_parent_already_passed":true,"copied_parent_assumption":false,"current_dependency_plan":[{"kind":"COPIED_EXACT_PROVIDER","module":"P196.Original196FirstCountFourModEleven","source":{"bytes":12310,"sha256":"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2","git_blob":"1da8e621ef4539a14761c2170cda665835745d38"},"object":{"bytes":1004760,"sha256":"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534","git_blob":"9672bd7fb1205247c3f5209e6890eb5907fd76b8"}}]},"maximum_continuation_claims_per_source":1,"maximum_total_compiler_entries_per_source":1,"recursive_continuation":false,"old_run_retry":false,"old_global_file_overwrites":0,"global_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entries","continuation_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","per_native_guard_metadata_seconds":60,"current_paths_absence":"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION","no_new_native_authority":"Requires separate assembled CONTROL, Root freeze, exact unique ACTIVATE and supported original continuation create_file success. Accepted parent source/object provenance is checked from complete original receipt, custody and physical readback before copy. Fresh52ce requires current9a FULL PASS before its local reservation or Popen.","original_creation_parents":{"a4931074a18c17680e1f7e5f7ffc569292c3e70c":"ce0fb4f2672fe3a3ff79c4a407f666893d8daa21","b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f":"3cd2350d51f2eec72ecfa17f69939945c81366ac","9a24550d2de2a7721d012966a395d3d244a88d6b":"184a0fb4a98103b04eb5b88fafa90b0c98f215b1"},"original_absence_heads":{"a4931074a18c17680e1f7e5f7ffc569292c3e70c":"ce0fb4f2672fe3a3ff79c4a407f666893d8daa21","b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f":"3cd2350d51f2eec72ecfa17f69939945c81366ac","9a24550d2de2a7721d012966a395d3d244a88d6b":"184a0fb4a98103b04eb5b88fafa90b0c98f215b1"},"original_absence_parent_qualification":"All three complete original create_file responses, sole-added commits and exact content readbacks remain literal. Their original absence parents are retained. The original9a global file is preserved; only the separately scoped continuation path may be newly created."}''')
    require(same(policy, expected_policy) and same(M["zero_entry_continuation_policy"], policy),
            "the complete reviewed policy or frozen policy differs")
    pins = policy["pins"]
    require(len(pins) == 14, "the fourteen original text inputs differ")
    values = {}
    raw_values = {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, "Original9a controller")
        else:
            value, raw = pinned_json(pin, "Original9a zero-entry " + name)
            values[name] = json.loads(raw)
        raw_values[name] = raw
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    custody, terminal = values["original_admission_custody"], values["terminal_metadata"]
    adoption, frames = values["adoption"], values["frame_index"]
    parent_receipt = values["accepted_parent_receipt"]
    old_run, old_job, old_head = "53149039245", 164583796173, "68b70101e1443aa990f4b009931bf92514a16f45"
    source_ids = [
        "a4931074a18c17680e1f7e5f7ffc569292c3e70c",
        "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f",
        "9a24550d2de2a7721d012966a395d3d244a88d6b",
    ]
    selected_ids = [source_ids[2], "52ceed2ef7176544137f200dccd9fd65c4dbc6e2"]
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and len(TARGETS) == 2 and len(TARGET_SPECS) == 2
            and list(TARGET_SOURCES) == selected_ids
            and tuple(CONTINUED_SOURCES) == (source_ids[2],)
            and policy["continued_target_indices"] == [1] and policy["fresh_target_indices"] == [2]
            and policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0,
            "only unchanged original9a target3/current1 and fresh52ce target2 are permitted")
    require(policy["original_binding_schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            and policy["current_binding_schema"] == "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"
            and policy["current_admission_schema"] == "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            and policy["continuation_entry_schema"] == "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
            and policy["continuation_receipt_schema"] == "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "the existing first-entry schemas changed")
    contracts = policy["source_contracts"]
    require(len(contracts) == 1 and contracts[0]["source"]["git_blob"] == source_ids[2]
            and type(contracts[0]["original_target_index"]) is int and contracts[0]["original_target_index"] == 3
            and type(contracts[0]["current_target_index"]) is int and contracts[0]["current_target_index"] == 1,
            "the sole continuation source or either index differs")
    contract = contracts[0]
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and same(original["controller_identity"], pins["original_controller"])
            and same(original["source_catalog"], pins["original_source_catalog"])
            and same(original["provider_catalog"], pins["original_provider_catalog"])
            and same(original["runtime"], PINNED_RUNTIME)
            and same(original["checker"], PINNED_CHECKER)
            and same(original["limits"], PINNED_LIMITS)
            and same(original["standard_object_catalog"], M["standard_object_catalog"])
            and original["workflow_path"] == policy["original_workflow_path"]
            and original["workflow_job_name"] == policy["original_job_name"]
            and original["owner_anchor"] == policy["original_owner_anchor"]
            and original["claim_marker"] == policy["original_claim_marker"]
            and original["source_selection"]["source_count"] == 3
            and len(old_catalog["sources"]) == 3
            and [t["source_identity"]["git_blob"] for t in old_catalog["sources"]] == source_ids
            and original["provider_policy"]["count"] == 2,
            "the original frozen runtime, source order or copied context differs")
    require(old_providers["count"] == 2 and len(old_providers["accepted_pairs"]) == 2
            and old_providers["compiled_proof_providers"] == [] and old_providers["donors"] == []
            and PROVIDERS["count"] == 3 and len(PROVIDERS["accepted_pairs"]) == 2
            and same(PROVIDERS["accepted_pairs"], old_providers["accepted_pairs"])
            and len(PROVIDERS["compiled_proof_providers"]) == 1
            and PROVIDERS["native_inline_providers"] == [] and PROVIDERS["donors"] == []
            and same(PROVIDERS["legacy_provider_catalog"], pins["original_provider_catalog"])
            and same(M["provider_catalog"], policy["current_copy_base"])
            and same(M["source_catalog"], policy["current_source_catalog"])
            and policy["current_context_count"] == 3 and policy["current_donor_count"] == 0
            and policy["current_required_count"] == 3 and policy["current_unused_count"] == 0,
            "the literal two legacy copies plus one accepted copy or zero-donor boundary differs")
    require(MOD11_COPY_VALIDATED is True,
            "the exact original FULL PASS mod11 copy must be validated first")
    overlay = policy["selected_parent_overlay"]
    parent, old_parent = PROVIDERS["compiled_proof_providers"][0], old_catalog["sources"][1]
    expected_parent = json.loads(r'''{"module":"P196.Original196FirstCountFourModEleven","source":{"bytes":12310,"sha256":"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2","git_blob":"1da8e621ef4539a14761c2170cda665835745d38"},"object":{"bytes":1004760,"sha256":"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534","git_blob":"9672bd7fb1205247c3f5209e6890eb5907fd76b8"},"imports":["P196.Agent107FoldedTransducer.Agent107TransducerDefs"],"transport":{"kind":"RAW_GIT","payload":{"bytes":1004760,"sha256":"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534","git_blob":"9672bd7fb1205247c3f5209e6890eb5907fd76b8"}},"qualification":{"kind":"ORIGINAL_FULL_PASS_EXACT_COPY","policy":{"bytes":11485,"sha256":"747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b","git_blob":"e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34"},"original_receipt":{"bytes":44499,"sha256":"634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7","git_blob":"48ecd45487fb9ac6e7d98e9e64367f704e64fe35"},"Root_adoption":{"bytes":26023,"sha256":"40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e","git_blob":"851494979059adae0eb3180c4572c0d0113328e4"},"physical_readback":{"bytes":1527,"sha256":"52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857","git_blob":"2d17ad67101704341a2825fb4587bcf3be7bc5df"},"compiler_invocations_in_current_context":0,"checker_replays_in_current_context":0}}''')
    require(same(parent, expected_parent)
            and overlay["kind"] == "ACCEPTED_ORIGINAL_FULL_PASS_SAME_MODULE_COPY"
            and overlay["original_target_index"] == 2 and overlay["current_target_index"] is None
            and overlay["original_source_reentry"] is False
            and overlay["current_parent_already_passed"] is True
            and same(overlay["original_source"], old_parent["source_identity"])
            and same(overlay["selected_source"], parent["source"])
            and same(overlay["selected_object"], parent["object"])
            and parent["module"] == old_parent["module"] == overlay["module"]
            and parent["imports"] == old_parent["imports"]
            and parent["module"] not in {v["module"] for v in old_providers["accepted_pairs"]}
            and parent["module"] not in {t["module"] for t in TARGETS}
            and source_ids[0] in EXCLUDED_PRIOR_SOURCES and source_ids[1] in EXCLUDED_PRIOR_SOURCES,
            "the original b25 parent and current exact accepted1da8 copy differ")
    qualification = parent["qualification"]
    require(same(PROVIDERS["original_FULL_PASS_authority"], overlay["proof_provider_policy"])
            and same(qualification["policy"], overlay["proof_provider_policy"])
            and same(qualification["original_receipt"], overlay["original_receipt"])
            and same(overlay["original_receipt"], pins["accepted_parent_receipt"])
            and same(qualification["Root_adoption"], overlay["Root_adoption"])
            and same(qualification["physical_readback"], overlay["physical_readback"])
            and same(parent_receipt["source"], parent["source"])
            and same(parent_receipt["object"], parent["object"])
            and parent_receipt["module"] == parent["module"]
            and parent_receipt["status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
            and parent_receipt["verification_status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
            and type(parent_receipt["invocations"]) is int and parent_receipt["invocations"] == 1
            and set(parent_receipt["stages"]) == {"compile", "official_checker", "imported_axiom_audit"}
            and all(v["status"] == "COLLECTED" and v["process_created"] is True
                    and type(v["exit_code"]) is int and v["exit_code"] == 0
                    and v["wall_timeout"] is False for v in parent_receipt["stages"].values())
            and parent_receipt["inline_axiom_audit"]["passed"] is True
            and parent_receipt["imported_axiom_audit"]["passed"] is True
            and parent_receipt["inline_axiom_audit"]["expected"] == old_parent["exact_ordered_audit_names"]
            and parent_receipt["imported_axiom_audit"]["expected"] == old_parent["exact_ordered_imported_audit_names"],
            "the already-validated copied parent receipt or exact original authority differs")
    current_plan = direct_dependency_plan(TARGETS[0])
    expected_plan = [{"kind": "COPIED_EXACT_PROVIDER", "module": parent["module"],
                      "source": parent["source"], "object": parent["object"]}]
    require(same(current_plan, expected_plan)
            and same(contract["current_dependency_plan"], expected_plan)
            and same(overlay["current_dependency_plan"], expected_plan),
            "held9a must consume the exact accepted copied1da8 parent")
    fresh_plan = direct_dependency_plan(TARGETS[1])
    require(same(fresh_plan, [{
                "kind": "PLANNED_EARLIER_FRESH_TARGET", "module": TARGETS[0]["module"],
                "source": TARGETS[0]["source"], "target_index": 1,
                "ordered_audits": TARGETS[0]["audits"],
                "verification_scope": TARGETS[0]["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
                "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}])
            and TARGETS[1]["imports"] == [TARGETS[0]["module"]],
            "fresh52ce must retain the same-run9a FULL PASS dependency")
    # The existing copy validator validates original1da8 custody and transport
    # before setting MOD11_COPY_VALIDATED. The unchanged entry/process helpers
    # revalidate exact copied objects and same-run dependencies.

    raw_controller = ZERO_ENTRY_CONTROLLER_BYTES
    for name, span in policy["original_entry_invariant_functions"].items():
        start, end = span["start_utf8"], span["end_utf8"]
        require(type(start) is int and type(end) is int and 0 <= start < end <= len(raw_controller),
                "an original control-flow byte span is invalid")
        fragment = raw_controller[start:end]
        checked(fragment, span["identity"], "Original9a entry invariant " + name)
        require(fragment.startswith(("def " + name + "(").encode()),
                "an original control-flow span does not begin at its named definition")
    text = raw_controller.decode("utf-8")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
            and text.count("        run_cohort(lean, checker, env)\n") == 1
            and text.count("        await_root_bindings()\n") == 1,
            "the original synchronous sole-entry path differs")

    run, jobs, artifacts = terminal["run"]["data"], terminal["jobs"]["data"], terminal["artifacts"]["data"]
    for key in ("run", "jobs", "artifacts"):
        require(same(json.loads(captured_text(terminal[key]["response"], "terminal " + key)), terminal[key]["data"]),
                "the complete original terminal " + key + " response differs")
    require(type(run["id"]) is int and run["id"] == int(old_run)
            and type(run["run_attempt"]) is int and run["run_attempt"] == 1
            and run["head_sha"] == old_head and run["head_branch"] == BRANCH
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["workflow_id"] == policy["original_workflow_id"] and run["path"] == policy["original_workflow_path"]
            and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1
            and type(jobs["jobs"][0]["id"]) is int and jobs["jobs"][0]["id"] == old_job
            and type(jobs["jobs"][0]["run_id"]) is int and jobs["jobs"][0]["run_id"] == int(old_run)
            and jobs["jobs"][0]["head_sha"] == old_head
            and jobs["jobs"][0]["name"] == policy["original_job_name"]
            and jobs["jobs"][0]["status"] == "completed" and jobs["jobs"][0]["conclusion"] == "failure"
            and artifacts["total_count"] == 8 and len(artifacts["artifacts"]) == 8,
            "the original terminal run, sole job or eight artifacts differ")
    original_input, rendered = custody["input"], custody["rendered"]
    require(same(original_input["manifest"], original)
            and same(original_input["manifest_identity"], pins["original_manifest"])
            and same(original_input["catalog"], old_catalog)
            and same(original_input["providers"], old_providers)
            and type(original_input["run"]["id"]) is int
            and original_input["run"]["id"] == int(old_run)
            and original_input["run"]["head_sha"] == old_head
            and original_input["run"]["run_attempt"] == 1
            and len(original_input["jobs"]["jobs"]) == 1
            and original_input["jobs"]["jobs"][0]["id"] == old_job
            and rendered["repository_mutations_performed"] == 0
            and rendered["native_processes_performed"] == 0
            and len(rendered["files"]) == 3
            and len(original_input["original_successes"]) == 3
            and custody["original_response"].get("isError") is False
            and same(custody["original_response"]["structuredContent"], {"id": policy["original_owner_anchor"]}),
            "the complete original renderer/admission custody differs")
    for key, pin in (("manifest_utf8", pins["original_manifest"]),
                     ("catalog_utf8", pins["original_source_catalog"]),
                     ("provider_catalog_utf8", pins["original_provider_catalog"])):
        checked(original_input[key].encode(), pin, "Original9a rendered input " + key)
    owner = json.loads(captured_text(custody["readback"]["response"], "original owner"))
    require(same(owner, custody["readback"]["data"])
            and type(owner["id"]) is int and owner["id"] == policy["original_owner_anchor"]
            and set(custody["arguments"]) == {"repo_full_name", "comment_id", "comment"}
            and custody["arguments"]["repo_full_name"] == REPO
            and custody["arguments"]["comment_id"] == policy["original_owner_anchor"]
            and owner["body"] == custody["arguments"]["comment"],
            "the original full owner response and update arguments differ")
    admission = rendered["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and admission["schema"] == policy["original_admission_schema"]
            and admission["repository"] == REPO and type(admission["run_id"]) is str
            and admission["run_id"] == old_run and type(admission["run_attempt"]) is int
            and admission["run_attempt"] == 1 and admission["head"] == old_head
            and same(admission["manifest"], pins["original_manifest"])
            and len(admission["entries"]) == 3,
            "the exact original seven-field admission differs")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    raw_admission = rendered["raw_admission"]
    require(begin == "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
            and end == "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
            and raw_admission.startswith(begin + "\n") and raw_admission.endswith("\n" + end)
            and raw_admission.count(begin) == 1 and raw_admission.count(end) == 1
            and same(json.loads(raw_admission[len(begin):-len(end)]), admission)
            and owner["body"].count(raw_admission) == 1,
            "the full original admission is not the same object in the actual owner response")

    require(summary["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"
            and type(summary["run_id"]) is str and summary["run_id"] == old_run
            and summary["head"] == old_head and summary["branch"] == BRANCH
            and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            and len(summary["targets"]) == 3
            and [r["status"] for r in summary["targets"]] == [
                "COMPILE_OR_INLINE_AUDIT_REJECTED", "COMPILE_OR_INLINE_AUDIT_REJECTED", "UNENTERED_BLOCKED"]
            and all(type(r["invocations"]) is int for r in summary["targets"])
            and [r["invocations"] for r in summary["targets"]] == [1, 1, 0]
            and summary["usable_provider_count"] == 2 and summary["artifact_count"] == 7
            and summary["verified_public_theorem_audits"] == 0
            and summary["accepted_provider_compiles"] == 0 and summary["accepted_provider_replays"] == 0
            and summary["repository_api_mutations"] == 0 and summary["repository_checkpoint_operations"] == 0
            and summary["source_entry_claims_for_blocked_targets"] == 0
            and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
            and summary["audit_probe"]["project_source_entries"] == 0,
            "the original rejection and zero-entry partition differs")
    require(adoption["schema"] == "ROOT361_ORIGINAL_THREE_MINIMAL2_TERMINAL_ADOPTION"
            and adoption["repository"] == REPO
            and type(adoption["run_id"]) is int and adoption["run_id"] == int(old_run)
            and type(adoption["job_id"]) is int and adoption["job_id"] == old_job
            and adoption["run_attempt"] == 1 and adoption["head"] == old_head
            and adoption["status"] == "COMPLETE_TWO_REJECTED_ONE_UNENTERED"
            and adoption["original_log_reads"] == 1
            and same(adoption["raw_original_log"], policy["original_log"])
            and same(adoption["final_summary"], pins["terminal_summary"])
            and same(adoption["terminal_metadata"], pins["terminal_metadata"])
            and same(adoption["frames"], pins["frame_index"])
            and same(adoption["admission_custody"], pins["original_admission_custody"])
            and same(adoption["original_creations"], [
                pins["original_other_custody"], pins["original_parent_custody"], pins["original_child_custody"]])
            and len(adoption["targets"]) == 3
            and same(adoption["targets"], [
                {key: row[key] for key in ("source", "module", "status", "invocations", "blocked_by", "verification_status")}
                for row in summary["targets"]])
            and same(adoption["targets"][2], contract["Root_adoption_outcome"])
            and adoption["unchanged_unentered_source"]["source"] == source_ids[2]
            and adoption["unchanged_unentered_source"]["global_binding_held"] is True
            and adoption["unchanged_unentered_source"]["global_creation_commit"] == contract["original_binding_commit"]
            and adoption["unchanged_unentered_source"]["local_entry"] is None
            and type(adoption["unchanged_unentered_source"]["compiler_invocations"]) is int
            and adoption["unchanged_unentered_source"]["compiler_invocations"] == 0
            and adoption["unchanged_unentered_source"]["sole_continuation_reserved"] is False
            and adoption["accepted_provider_compiles"] == 0
            and adoption["accepted_provider_replays"] == 0 and adoption["accepted_math_credit"] == 0,
            "the full Root original rejection/held9a adoption differs")
    require(frames["schema"] == "ROOT361_ORIGINAL_THREE_NATIVE_FRAMES"
            and type(frames["run"]) is int and frames["run"] == int(old_run)
            and type(frames["job"]) is int and frames["job"] == old_job
            and same(frames["raw_log"], policy["original_log"])
            and frames["frame_count"] == len(frames["frames"]) == policy["original_frame_count"] == 37
            and frames["unique_count"] == policy["original_unique_frames"] == 28
            and len({f["identity"]["git_blob"] for f in frames["frames"]}) == 28,
            "the complete original frame inventory differs")
    for frame in frames["frames"]:
        require(set(frame) == {"label", "identity", "chunks"}
                and isinstance(frame["label"], str)
                and type(frame["chunks"]) is int and frame["chunks"] >= 0
                and type(frame["identity"]["bytes"]) is int and frame["identity"]["bytes"] >= 0
                and len(frame["identity"]["sha256"]) == 64 and len(frame["identity"]["git_blob"]) == 40,
                "an original saved frame descriptor differs")
    require([f["label"] for f in frames["frames"] if f["label"].startswith("source-entry/")]
            == ["source-entry/" + source_ids[0] + ".json", "source-entry/" + source_ids[1] + ".json"],
            "the original source-entry inventory contains held9a or omits an entered source")
    final_frames = [f for f in frames["frames"] if f["label"] == "cohort/final-summary.json"]
    require(len(final_frames) == 1 and same(final_frames[0]["identity"], pins["terminal_summary"]),
            "the original final-summary frame differs")

    initial = {v["module"]: v for v in old_providers["accepted_pairs"]}
    selected = {v["module"]: (i + 1, v) for i, v in enumerate(old_catalog["sources"])}
    original_bindings = []
    original_creates = [values["original_other_custody"], values["original_parent_custody"], values["original_child_custody"]]
    require(same(original_input["original_successes"], original_creates),
            "the nested three original successes differ from their full separately pinned captures")
    for offset in range(3):
        old_target, created = old_catalog["sources"][offset], original_creates[offset]
        source, module = old_target["source_identity"], old_target["module"]
        checked(old_target["full_source_utf8"].encode(), source, "Literal original source " + str(offset + 1))
        args, response_capture = created["arguments"], created["original_response"]
        path = GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
        require(created["tool"] == "mcp__codex_apps__github_create_file"
                and created["source_git_blob"] == source_ids[offset]
                and response_capture.get("isError") is False
                and set(response_capture["structuredContent"]) == {"commit_sha"}
                and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
                and args["repository_full_name"] == REPO and args["branch"] == BRANCH
                and args["path"] == path and isinstance(args["message"], str) and isinstance(args["content"], str),
                "the original exact create_file arguments or successful result differ")
        response = response_capture["structuredContent"]
        binding_identity, binding = ident(args["content"].encode()), json.loads(args["content"])
        readback = created["file_readback"]
        require(readback.get("isError") is False
                and readback["structuredContent"]["encoding"] == "utf-8"
                and readback["structuredContent"]["sha"] == binding_identity["git_blob"]
                and readback["structuredContent"]["content"] == args["content"],
                "the complete original source-binding readback differs")
        commit = json.loads(captured_text(created["full_creation_commit_response"], "original creation commit"))
        require(same(commit, created["full_creation_commit"]) and commit["sha"] == response["commit_sha"]
                and len(commit["parents"]) == 1
                and commit["parents"][0]["sha"] == policy["original_creation_parents"][source["git_blob"]]
                and created["absence_head"] == policy["original_absence_heads"][source["git_blob"]]
                and created["absence_head"] == commit["parents"][0]["sha"]
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == path
                and commit["files"][0]["status"] == "added"
                and commit["files"][0]["sha"] == binding_identity["git_blob"],
                "the original supported success is not the exact sole-added commit")
        old_plan = []
        for imported in old_target["imports"]:
            if not imported.startswith("P196."):
                continue
            if imported in initial:
                provider = initial[imported]
                old_plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": imported,
                                 "source": provider["source"], "object": provider["object"]})
            else:
                require(imported in selected and selected[imported][0] < offset + 1,
                        "an old planned parent is not earlier in the original source order")
                parent_index, parent_target = selected[imported]
                old_plan.append({
                    "kind": "PLANNED_EARLIER_FRESH_TARGET", "module": imported,
                    "source": parent_target["source_identity"], "target_index": parent_index,
                    "ordered_audits": parent_target["exact_ordered_audit_names"],
                    "verification_scope": parent_target["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
                    "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
                })
        expected_binding = {
            "schema": policy["original_binding_schema"], "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": BRANCH, "run_id": old_run, "run_attempt": 1, "head": old_head,
            "workflow_id": policy["original_workflow_id"], "workflow_path": policy["original_workflow_path"],
            "job_id": old_job, "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
            "claim_marker": policy["original_claim_marker"], "manifest": pins["original_manifest"],
            "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
            "provider_catalog": pins["original_provider_catalog"], "module": module, "source": source,
            "ordered_audits": old_target["exact_ordered_audit_names"],
            "verification_scope": old_target["verification_scope"], "proof_claim": old_target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": 18405606255,
            "initial_context_artifact": 18406075699, "direct_project_dependency_plan": old_plan,
            "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
            "excluded_prior_sources": original["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path,
        }
        require(len(binding) == 31 and type(binding["run_id"]) is str and same(binding, expected_binding)
                and same(rendered["files"][offset], {
                    "target_index": offset + 1, "path": path, "binding": binding,
                    "content_utf8": args["content"], "content_identity": binding_identity}),
                "the complete original31-field typed binding or rendered file differs")
        admitted = {
            "source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
            "request": {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": binding_identity, "sha_argument_supplied": False},
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": response,
        }
        require(same(admission["entries"][offset], admitted)
                and summary["root_bindings"][source["git_blob"]] == commit["sha"],
                "the original owner admission does not match its actual success")
        original_bindings.append({
            "source": source, "module": module, "path": path, "binding": binding,
            "binding_identity": binding_identity, "args": args, "response_capture": response_capture,
            "commit": commit, "admission_entry": admitted,
        })
    require(same(summary["root_bindings"], {
        v["source"]["git_blob"]: v["commit"]["sha"] for v in original_bindings}),
        "the original complete binding-commit inventory differs")

    for offset in range(2):
        entered_row, entered_origin = summary["targets"][offset], original_bindings[offset]
        entered_source = old_catalog["sources"][offset]["source_identity"]
        entry = entered_row["original_entry"]
        require(same(entered_row["source"], entered_source)
                and entered_row["module"] == old_catalog["sources"][offset]["module"]
                and entered_row["status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
                and entered_row["verification_status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
                and type(entered_row["invocations"]) is int and entered_row["invocations"] == 1
                and entered_row["blocked_by"] == []
                and entry["commit"] == entered_origin["commit"]["sha"]
                and same(entry["binding"], entered_origin["binding"])
                and entry["binding_path"] == entered_origin["path"]
                and same(entry["binding_identity"], entered_origin["binding_identity"])
                and entry["created_by_this_controller"] is False
                and entry["readback_complete"] is True
                and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
                and source_ids[offset] in EXCLUDED_PRIOR_SOURCES,
                "an entered original source or its retained original authority differs")
        entered_frames = [f for f in frames["frames"] if f["label"] == "source-entry/" + source_ids[offset] + ".json"]
        require(len(entered_frames) == 1, "an original entered source frame differs")
        checked((json.dumps(entry, ensure_ascii=False, indent=2) + "\n").encode(),
                entered_frames[0]["identity"], "Original entered source local frame")

    expected_artifacts = json.loads(r'''[{"id":18406475159,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-target002-result","size_in_bytes":12626,"digest":"sha256:8fd006e7bf2c75fe2662e67bf5db5b6fab68ea9efc9f53e803d28243c62bde1f","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}},{"id":18406320296,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-target001-compile","size_in_bytes":13154,"digest":"sha256:7a84bf02f96530ed83d82c49db82dcb4a6b25ef447044a5eb08db451a670de0c","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}},{"id":18406295414,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-cohort-final","size_in_bytes":100552,"digest":"sha256:eab725011c0c315edae6b677d58a057fc8c6c90ff2d55940cee918d36bdbebe1","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}},{"id":18406275977,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-target001-result","size_in_bytes":12108,"digest":"sha256:9b19cb2b60b245027d05b0bce94fffeb238f78fbc3ed7cdab236bad8b7c84629","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}},{"id":18406220499,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-1-fallback","size_in_bytes":723153,"digest":"sha256:cdb5ca633af0f6195f177ea44f8de3463c511ad6d5f41e1fcea84ea5013913a3","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}},{"id":18406075699,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-initial-context-metadata","size_in_bytes":7102,"digest":"sha256:77c9db75e0140b9f375ad0b02f0b3b41c201eb7f1c67bd9fcb5100068e5d301a","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}},{"id":18405606255,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-audit-probe","size_in_bytes":7977,"digest":"sha256:0e09db923cac9a5e1491a8ff481399eb2134b29de5710a2d28ae94f205d2c7ff","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}},{"id":18405339626,"name":"original196-count-four-history-three-source-minimal2-artifact-only-53149039245-target002-compile","size_in_bytes":13248,"digest":"sha256:ba7e14a1623738541fe8abcb091d9ff71aa749eb91cf79d6f2c7a9ddf5ae393c","workflow_run":{"id":53149039245,"repository_id":1417407400,"head_repository_id":1417407400,"head_branch":"main","head_sha":"68b70101e1443aa990f4b009931bf92514a16f45"}}]''')
    actual_artifacts = [{key: a[key] for key in ("id", "name", "size_in_bytes", "digest", "workflow_run")}
                        for a in artifacts["artifacts"]]
    require(same(actual_artifacts, expected_artifacts),
            "the exact eight original artifact metadata rows differ")
    for artifact in artifacts["artifacts"]:
        require(type(artifact["workflow_run"]["id"]) is int
                and artifact["workflow_run"]["id"] == int(old_run)
                and artifact["workflow_run"]["head_sha"] == old_head
                and artifact["workflow_run"]["head_branch"] == BRANCH,
                "an original artifact is attached to another run or head")
    carriers = [summary["audit_probe"]["carrier"], summary["initial_context_carrier"],
                summary["final_evidence_carrier"]]
    require(len({c["artifact_id"] for c in carriers}) == 3
            and carriers[0]["artifact_id"] == 18405606255
            and carriers[1]["artifact_id"] == 18406075699
            and carriers[2]["artifact_id"] == 18406295414,
            "the original probe/context/final carriers differ")
    for carrier in carriers:
        observed = [a for a in artifacts["artifacts"] if a["id"] == carrier["artifact_id"]]
        require(len(observed) == 1, "an original carrier is absent or ambiguous")
        artifact = observed[0]
        require(type(carrier["run"]) is str and carrier["run"] == old_run and carrier["head"] == old_head
                and carrier["immutable_overwrite"] is False
                and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
                and artifact["name"] == carrier["artifact_name"]
                and artifact["size_in_bytes"] == carrier["outer_archive"]["bytes"]
                and artifact["digest"] == "sha256:" + carrier["outer_archive"]["sha256"],
                "an original carrier metadata tuple differs")
    require(same(original_input["probe"], next(a for a in artifacts["artifacts"] if a["id"] == 18405606255))
            and same(original_input["context"], next(a for a in artifacts["artifacts"] if a["id"] == 18406075699)),
            "the actual original admission did not use the same probe/context")

    row, origin = summary["targets"][2], original_bindings[2]
    target, spec, old_target = TARGETS[0], TARGET_SPECS[0], old_catalog["sources"][2]
    source, module = contract["source"], contract["module"]
    require(same(row, contract["original_summary_row"])
            and type(row["invocations"]) is int and row["invocations"] == 0
            and row["status"] == "UNENTERED_BLOCKED" and row["verification_status"] is None
            and row["original_entry"] is None
            and not any(k in row for k in ("stages", "object", "object_versions", "compile_carrier", "final_carrier"))
            and row["blocked_by"] == [old_parent["module"]]
            and same(row["source"], source) and row["module"] == module
            and contract["original_native_entries"] == 0 and contract["maximum_total_source_native_entries"] == 1
            and contract["recursive_continuation"] is False,
            "9a is not the exact unique unentered original row")
    require(same(target["source"], source) and same(spec["source"], source)
            and same(old_target["source_identity"], source)
            and target["module"] == module == old_target["module"]
            and target["imports"] == contract["imports"] == old_target["imports"]
            and target["source_utf8"] == old_target["full_source_utf8"]
            and target["audits"] == contract["ordered_audits"] == old_target["exact_ordered_audit_names"]
            and target["imported_audits"] == old_target["exact_ordered_imported_audit_names"]
            and target["verification_scope"] == contract["verification_scope"] == old_target["verification_scope"]
            and target["proof_claim"] == contract["proof_claim"] == old_target["proof_claim"]
            and row["expected_public_theorem_audits"] == len(target["audits"])
            and row["expected_imported_axiom_reports"] == len(target["imported_audits"]),
            "the current continued Lean source, imports or ordered audits changed")
    checked(target["source_utf8"].encode(), source, "Unchanged9a continuation source")
    require(contract["original_global_path"] == GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
            and contract["proposed_once_only_continuation_path"] == CONTINUATION_PREFIX + "/" + source["git_blob"] + ".json"
            and same(contract["original_summary_record"], {
                "container": pins["terminal_summary"], "json_pointer": "/targets/2",
                "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"})
            and same(origin["binding_identity"], contract["original_binding_identity"])
            and same(origin["binding_identity"], pins["original_binding"])
            and origin["binding_identity"]["git_blob"] == "4b0c138989a6895fca07803e42d473dc3b4c2a3f"
            and origin["commit"]["sha"] == contract["original_binding_commit"] == "5433242fb722ff6ca554ea5e8c4e26dda6ee2283"
            and origin["commit"]["parents"][0]["sha"] == contract["original_binding_parent"] == "184a0fb4a98103b04eb5b88fafa90b0c98f215b1"
            and origin["path"] == contract["original_global_path"]
            and origin["args"]["content"] == contract["original_binding_full_utf8"]
            and raw_values["original_binding"].decode("utf-8") == origin["args"]["content"]
            and same(values["original_binding"], origin["binding"])
            and same(origin["binding"]["direct_project_dependency_plan"], contract["original_dependency_plan"])
            and same(origin["admission_entry"], contract["original_admission_entry"]),
            "the original child file, exact contents, creation or summary provenance differs")
    old_plan = contract["original_dependency_plan"]
    require(len(old_plan) == 1 and old_plan[0]["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
            and old_plan[0]["module"] == parent["module"] and old_plan[0]["target_index"] == 2
            and same(old_plan[0]["source"], overlay["original_source"])
            and old_plan[0]["ordered_audits"] == old_parent["exact_ordered_audit_names"]
            and old_plan[0]["verification_scope"] == old_parent["verification_scope"]
            and old_plan[0]["required_status"] == "REQUIRE_FULL_PASS"
            and old_plan[0]["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
            "the historical plannedb25 descriptor was changed instead of preserved")

    commit, files = origin["commit"], origin["commit"]["files"]
    validated = {source["git_blob"]: {
        "schema": "FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",
        "source": source, "module": module, "ordered_audits": target["audits"],
        "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
        "original_binding_path": contract["original_global_path"],
        "original_binding_identity": contract["original_binding_identity"],
        "original_binding_commit": contract["original_binding_commit"], "original_binding": origin["binding"],
        "original_create_file_arguments": origin["args"], "original_create_file_response": origin["response_capture"],
        "original_single_added_file_commit": {
            "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
            "file": {"filename": files[0]["filename"], "status": files[0]["status"], "sha": files[0]["sha"]}},
        "original_commit_verification_provenance": {
            "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE",
            "container": pins["original_child_custody"],
            "original_create_file_success_container": pins["original_child_custody"]},
        "original_owner_admission": admission,
        "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
        "original_native_entries": 0, "zero_entry_evidence": pins,
        "zero_entry_control_flow": "EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
        "original_binding_run_id_preserved_as_string": True,
        "original_failure_status_preserved": True, "current_dependency_plan": current_plan,
        "recursive_continuation": False,
    }}
    require(set(validated) == set(CONTINUED_SOURCES) and len(validated[source["git_blob"]]) == 25,
            "the established continuation source set or25-field authority shape differs")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated


