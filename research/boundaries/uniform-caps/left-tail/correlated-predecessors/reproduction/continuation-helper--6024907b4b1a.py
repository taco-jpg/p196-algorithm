def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES

    def same(left, right):
        return json.dumps(left, sort_keys=True, separators=(",", ":")) == json.dumps(right, sort_keys=True, separators=(",", ":"))

    def require(condition, label):
        if not condition:
            raise RuntimeError("Original4574 continuation: " + label)

    def captured_text(response, label):
        require(isinstance(response, dict) and response.get("isError") is False
                and isinstance(response.get("structuredContent"), dict)
                and isinstance(response["structuredContent"].get("content"), str),
                label + " complete connector capture")
        return response["structuredContent"]["content"]

    policy = ZERO_ENTRY_POLICY
    expected_policy = json.loads(r'''{"schema":"ORIGINAL196_WEIGHTED_EQUALITY_BLOCKED_FIRST_ENTRY_POLICY_V1","status":"PREPARED_UNCHANGED_HELD_CHILD_WITH_REVIEWED_SAME_RUN_FRESH_PARENT","original_run_id":"53160735309","original_job_id":164620486901,"original_head":"e218b90ab69c51bb6c71b3feb2716908f6959c33","original_workflow_id":476843155,"original_workflow_path":".github/workflows/original196-correlated-predecessors-equality-two-source-current12-artifact-only.yml","original_job_name":"Original196 correlated observers two-source current12 artifact-only","original_owner_anchor":8211901373,"original_claim_marker":"ORIGINAL196_CORRELATED_PREDECESSORS_EQUALITY_TWO_SOURCE_CURRENT12_ARTIFACT_ONLY_HOSTED_RESERVED","original_binding_schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2","original_admission_schema":"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1","original_admission_begin":"<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->","original_admission_end":"<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->","current_binding_schema":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1","current_admission_schema":"FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1","continuation_entry_schema":"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1","continuation_receipt_schema":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1","pins":{"original_manifest":{"bytes":49831,"sha256":"e424ee36dbf02b19748c51ade075460e6e4201fd5dab476bd0bb6a165a43c863","git_blob":"ef6ce31b03d72fa6e8d565e84f669beec294c1ba"},"original_controller":{"bytes":137719,"sha256":"eccd5bd7ddc8b76501a67a28b4238dbf313eb4d43b32654b9ebce32fed2bb494","git_blob":"35322ff0787a9a20c2c52b0f6f2dbe4233f51163"},"original_source_catalog":{"bytes":61898,"sha256":"47a4bfe8f577747dac09bc1906bef2cb4fa0c722b200182ba181353391173e3f","git_blob":"fb509af52dcf6ce6f792265fb2c24e1b9ba9192e"},"original_provider_catalog":{"bytes":163524,"sha256":"663262d0a35093ed6583378ff1cae18e4c67e55d4621606a49ae1f93568bf5e1","git_blob":"e2517575c90840867691a02be380547a4b147d83"},"terminal_summary":{"bytes":30910,"sha256":"a9d7a421af18e2ed5b9577f60d236661f3a7ff162cb2f477d32013df0897b74d","git_blob":"be37e00e19f54ae5c977bc3758fc3d3ba1f1f497"},"adoption":{"bytes":5116,"sha256":"0fbee8aa48fe31ed516116579eb887b14565ce17c8d8a0c0b8af246b70bd5d2b","git_blob":"8b79ae6b5f812c7c529e2172da5e01f8d90091df"},"terminal_metadata":{"bytes":68933,"sha256":"7ea7a85a9e675ae6e9d0d8510eb627283386976ac4aa99b383dc960741566eb8","git_blob":"06f0a19b16f7046cd26d66ae635dcf0b586297b3"},"original_admission_custody":{"bytes":42641,"sha256":"883dee457f180a461fbbfe1ab06046658a5ec75e60d10e9eabdec6b6e0f298db","git_blob":"ebaa2112154894300e45f985d743dba0f93ca15c"},"original_parent_custody":{"bytes":73454,"sha256":"5358cc2396fffbce22ac975f8b29e4d9405891413c0ef4bdb04b7eeca343141a","git_blob":"f82c35173e2c1afa95e5bd6d94a50da872292e47"},"original_child_custody":{"bytes":77213,"sha256":"d1336c455ca1055878b09fa9a1d90d1ae2810979aed31cfb9359ddd49a3f9fd0","git_blob":"9823c8ed373cbf86eb49fe645597615bedcf2aa7"},"frame_index":{"bytes":28634,"sha256":"e45b44cd3185f3db460720996096314db4890deb7a771199e46d172160fe1945","git_blob":"456a9ff5e98c800f7d2471571909bb3a68c4f628"},"original_entered_parent_receipt":{"bytes":55439,"sha256":"68bc1672008e8287868e1b74047e6b0ba9304c61860519b57ad20b18252c4e74","git_blob":"5015d0f94d8723d2111a889f8c32510b2128658e"},"original_binding":{"bytes":10746,"sha256":"15e9de436216e5f2ad27f1f1959b1d287cc26cab9435e6030763302b4af224b1","git_blob":"58dfaea9783e0cfb9c58c7ba429de1812e7b2bec"},"selected_parent_delta":{"bytes":1580,"sha256":"7332dea7c5779224f778196cf158f06a9486eb7354a116ac10139155ce57ebe4","git_blob":"ee9fad301cdb524f1f95a153982fbc3b09ec4f79"}},"original_log":{"bytes":445974,"sha256":"87b080cb0613fc78142cadd3a6011e2f7635bcd3c4859f93a8d2958ad3b66f6c","git_blob":"1304f5f0377dee72b1f8ea7771d01f914de80783"},"original_frame_count":23,"original_unique_frames":19,"original_terminal_disposition":{"selected_sources":["358afe43829f10bb0a64179c2eb3875e44a39f61","4574ec3d8d3a86efc5210b19c3714c761f57d780"],"statuses":["COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED"],"invocations":[1,0],"usable_provider_count":12,"no_selected_source_pass":true,"old_original_endpoint_read_count":1},"original_entry_invariant_functions":{"run_cohort":{"identity":{"bytes":797,"sha256":"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866","git_blob":"2015e9d3f24a379edb6ccc87081b0f9ec7931538"},"start_utf8":106026,"end_utf8":106823,"qualification":"Complete original function and retained delimiter bytes."},"record_unentered":{"identity":{"bytes":1323,"sha256":"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948","git_blob":"dbcba05f4ca36efc9955988a46ad30e3947e9929"},"start_utf8":104269,"end_utf8":105592,"qualification":"Complete original function and retained delimiter bytes."},"finish_unentered":{"identity":{"bytes":434,"sha256":"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b","git_blob":"38b5e14681b1760926633283d3ded66beb532ca1"},"start_utf8":105592,"end_utf8":106026,"qualification":"Complete original function and retained delimiter bytes."},"check_target":{"identity":{"bytes":7370,"sha256":"3833ac043bb0f03b3926351dd18e493582930d74e4f2a906d7429eda376c0461","git_blob":"94ee712fe1f0215bfe0ec85a88837e5d5a4575e4"},"start_utf8":96899,"end_utf8":104269,"qualification":"Complete original function and retained delimiter bytes."},"reserve_original":{"identity":{"bytes":978,"sha256":"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480","git_blob":"02138a52d3b0fe3939e14974d9f50235f305dc5d"},"start_utf8":133028,"end_utf8":134006,"qualification":"Complete original function and retained delimiter bytes."},"main":{"identity":{"bytes":3713,"sha256":"18d86d32d993ed38a41e757323d02721a0331597454bcdfb59d053d95542fe02","git_blob":"4192c3257c369a58522e8ac8290eb48b0ed0fecc"},"start_utf8":134006,"end_utf8":137719,"qualification":"Complete main function and original module-entry guard, including retained delimiter bytes."}},"source_contracts":[{"source":{"bytes":10648,"sha256":"23ca2de86cf0166c221cb43b074c5696c97105590d24c4f32296a05420b4fcb3","git_blob":"4574ec3d8d3a86efc5210b19c3714c761f57d780"},"module":"P196.OriginalCountObserver.CorrelatedPredecessorEquality","imports":["P196.OriginalCountObserver.CorrelatedPredecessors"],"ordered_audits":["P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq","P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path","P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates","P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates","P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates","P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact same-count correlated observation and predicate equality from complete finite-prefix certificates; no sparse global closure or concrete certificate witness is assumed.","original_target_index":2,"current_target_index":2,"original_summary_row":{"module":"P196.OriginalCountObserver.CorrelatedPredecessorEquality","source":{"bytes":10648,"sha256":"23ca2de86cf0166c221cb43b074c5696c97105590d24c4f32296a05420b4fcb3","git_blob":"4574ec3d8d3a86efc5210b19c3714c761f57d780"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact same-count correlated observation and predicate equality from complete finite-prefix certificates; no sparse global closure or concrete certificate witness is assumed.","expected_public_theorem_audits":6,"expected_imported_axiom_reports":6,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target002.json","blocked_by":["P196.OriginalCountObserver.CorrelatedPredecessors"],"original_entry":null},"original_summary_record":{"container":{"bytes":30910,"sha256":"a9d7a421af18e2ed5b9577f60d236661f3a7ff162cb2f477d32013df0897b74d","git_blob":"be37e00e19f54ae5c977bc3758fc3d3ba1f1f497"},"json_pointer":"/targets/1","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_binding_identity":{"bytes":10746,"sha256":"15e9de436216e5f2ad27f1f1959b1d287cc26cab9435e6030763302b4af224b1","git_blob":"58dfaea9783e0cfb9c58c7ba429de1812e7b2bec"},"original_binding_commit":"977df88f0f5a67a496edcbba0813cd36a4fa1269","original_binding_parent":"17ce7929d52f262de2c376b757c66fd426af59e1","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/4574ec3d8d3a86efc5210b19c3714c761f57d780.json","original_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.CorrelatedPredecessors","source":{"bytes":26783,"sha256":"b122bbce7330af8dafc8b3f77165a65349b09d78c43390bbc8dfbe55d18890d5","git_blob":"358afe43829f10bb0a64179c2eb3875e44a39f61"},"target_index":1,"ordered_audits":["P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff","P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one","P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base","P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor","P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read","P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor","P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff","P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor","P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer","P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}],"original_native_entries":0,"maximum_total_source_native_entries":1,"recursive_continuation":false,"proposed_once_only_continuation_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4574ec3d8d3a86efc5210b19c3714c761f57d780.json","current_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.CorrelatedPredecessors","source":{"bytes":26819,"sha256":"f21347feef6db387e813c157d4cfe819e4a726f7eeec7de28337eb44d77a24b0","git_blob":"d27f9d79fb4526557efda01c6de45736e71461f2"},"target_index":1,"ordered_audits":["P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff","P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one","P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base","P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor","P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read","P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor","P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff","P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor","P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer","P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}],"original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53160735309\",\n  \"run_attempt\": 1,\n  \"head\": \"e218b90ab69c51bb6c71b3feb2716908f6959c33\",\n  \"workflow_id\": 476843155,\n  \"workflow_path\": \".github/workflows/original196-correlated-predecessors-equality-two-source-current12-artifact-only.yml\",\n  \"job_id\": 164620486901,\n  \"job_name\": \"Original196 correlated observers two-source current12 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_CORRELATED_PREDECESSORS_EQUALITY_TWO_SOURCE_CURRENT12_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 49831,\n    \"sha256\": \"e424ee36dbf02b19748c51ade075460e6e4201fd5dab476bd0bb6a165a43c863\",\n    \"git_blob\": \"ef6ce31b03d72fa6e8d565e84f669beec294c1ba\"\n  },\n  \"controller\": {\n    \"bytes\": 137719,\n    \"sha256\": \"eccd5bd7ddc8b76501a67a28b4238dbf313eb4d43b32654b9ebce32fed2bb494\",\n    \"git_blob\": \"35322ff0787a9a20c2c52b0f6f2dbe4233f51163\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 61898,\n    \"sha256\": \"47a4bfe8f577747dac09bc1906bef2cb4fa0c722b200182ba181353391173e3f\",\n    \"git_blob\": \"fb509af52dcf6ce6f792265fb2c24e1b9ba9192e\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 163524,\n    \"sha256\": \"663262d0a35093ed6583378ff1cae18e4c67e55d4621606a49ae1f93568bf5e1\",\n    \"git_blob\": \"e2517575c90840867691a02be380547a4b147d83\"\n  },\n  \"module\": \"P196.OriginalCountObserver.CorrelatedPredecessorEquality\",\n  \"source\": {\n    \"bytes\": 10648,\n    \"sha256\": \"23ca2de86cf0166c221cb43b074c5696c97105590d24c4f32296a05420b4fcb3\",\n    \"git_blob\": \"4574ec3d8d3a86efc5210b19c3714c761f57d780\"\n  },\n  \"ordered_audits\": [\n    \"P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq\",\n    \"P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path\",\n    \"P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates\",\n    \"P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates\",\n    \"P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates\",\n    \"P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact same-count correlated observation and predicate equality from complete finite-prefix certificates; no sparse global closure or concrete certificate witness is assumed.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18410586355,\n  \"initial_context_artifact\": 18409634986,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.CorrelatedPredecessors\",\n      \"source\": {\n        \"bytes\": 26783,\n        \"sha256\": \"b122bbce7330af8dafc8b3f77165a65349b09d78c43390bbc8dfbe55d18890d5\",\n        \"git_blob\": \"358afe43829f10bb0a64179c2eb3875e44a39f61\"\n      },\n      \"target_index\": 1,\n      \"ordered_audits\": [\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer\",\n        \"P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/4574ec3d8d3a86efc5210b19c3714c761f57d780.json\"\n}\n","original_admission_entry":{"source_git_blob":"4574ec3d8d3a86efc5210b19c3714c761f57d780","tool":"mcp__codex_apps__github_create_file","request":{"repository_full_name":"taco-jpg/p196-algorithm","branch":"main","path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/4574ec3d8d3a86efc5210b19c3714c761f57d780.json","content_identity":{"bytes":10746,"sha256":"15e9de436216e5f2ad27f1f1959b1d287cc26cab9435e6030763302b4af224b1","git_blob":"58dfaea9783e0cfb9c58c7ba429de1812e7b2bec"},"sha_argument_supplied":false},"response_disposition":"ORIGINAL_SUCCESS_RESULT_COLLECTED","response":{"commit_sha":"977df88f0f5a67a496edcbba0813cd36a4fa1269"}},"Root_adoption_outcome":{"module":"P196.OriginalCountObserver.CorrelatedPredecessorEquality","source":{"bytes":10648,"sha256":"23ca2de86cf0166c221cb43b074c5696c97105590d24c4f32296a05420b4fcb3","git_blob":"4574ec3d8d3a86efc5210b19c3714c761f57d780"},"status":"UNENTERED_BLOCKED","invocations":0,"blocked_by":["P196.OriginalCountObserver.CorrelatedPredecessors"]}}],"continued_target_indices":[2],"fresh_target_indices":[1],"current_copy_base":{"bytes":163524,"sha256":"663262d0a35093ed6583378ff1cae18e4c67e55d4621606a49ae1f93568bf5e1","git_blob":"e2517575c90840867691a02be380547a4b147d83"},"current_context_count":12,"current_donor_count":0,"current_required_count":12,"current_unused_count":0,"current_source_catalog":{"bytes":68146,"sha256":"e8d081468c4d4978abb661d515ab7a1877a1eefb756ccbc36a6ba30d18e1eaa0","git_blob":"0e461c8bf4910bb674e12876e0570bc1e53500fe"},"selected_parent_overlay":{"kind":"FRESH_REVIEWED_SAME_MODULE_SOURCE_REPAIR_REQUIRES_SAME_RUN_FULL_PASS","original_source":{"bytes":26783,"sha256":"b122bbce7330af8dafc8b3f77165a65349b09d78c43390bbc8dfbe55d18890d5","git_blob":"358afe43829f10bb0a64179c2eb3875e44a39f61"},"selected_source":{"bytes":26819,"sha256":"f21347feef6db387e813c157d4cfe819e4a726f7eeec7de28337eb44d77a24b0","git_blob":"d27f9d79fb4526557efda01c6de45736e71461f2"},"module":"P196.OriginalCountObserver.CorrelatedPredecessors","original_target_index":1,"current_target_index":1,"delta":{"bytes":1580,"sha256":"7332dea7c5779224f778196cf158f06a9486eb7354a116ac10139155ce57ebe4","git_blob":"ee9fad301cdb524f1f95a153982fbc3b09ec4f79"},"current_source_peer":{"bytes":6008,"sha256":"ed883caa62edfd59b803d51f09d46444dfedfaf792f976aa45309cdff4e2fc23","git_blob":"a65aeee16bd26e7004c49bf181c3cf1988a21e1f"},"current_complete_peer_api":{"bytes":314783,"sha256":"d561f0c82645220a25a9a047a02361d09d4494a68a58fad4427835aa5dbf7035","git_blob":"698bb92ede100ae18d99d8fff9dfcde4ea59413d"},"current_peer_index":{"bytes":2646,"sha256":"9c816231fab630da4d55aaf445ece7f72757d2a044d5c32c00714db2fa58fc32","git_blob":"0561d47fbeaa72223de9509929cc9319e0d156d0"},"all_public_statements_imports_and_audits_literal":true,"original_source_reentry":false,"current_parent_must_pass_before_child_entry":true,"copied_parent_assumption":false,"current_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.CorrelatedPredecessors","source":{"bytes":26819,"sha256":"f21347feef6db387e813c157d4cfe819e4a726f7eeec7de28337eb44d77a24b0","git_blob":"d27f9d79fb4526557efda01c6de45736e71461f2"},"target_index":1,"ordered_audits":["P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff","P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one","P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base","P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor","P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read","P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor","P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff","P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor","P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer","P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]},"maximum_continuation_claims_per_source":1,"maximum_total_compiler_entries_per_source":1,"recursive_continuation":false,"old_run_retry":false,"old_global_file_overwrites":0,"global_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entries","continuation_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","per_native_guard_metadata_seconds":60,"current_paths_absence":"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION","no_new_native_authority":"Requires separate assembled CONTROL, Root freeze, exact unique ACTIVATE, supported original continuation create_file success, and current parent all-gates PASS before child local reservation or any Popen.","original_creation_parents":{"358afe43829f10bb0a64179c2eb3875e44a39f61":"e1029d20a0014201b9676385b5000d464f17b9d5","4574ec3d8d3a86efc5210b19c3714c761f57d780":"17ce7929d52f262de2c376b757c66fd426af59e1"},"original_absence_heads":{"358afe43829f10bb0a64179c2eb3875e44a39f61":"e1029d20a0014201b9676385b5000d464f17b9d5","4574ec3d8d3a86efc5210b19c3714c761f57d780":"17ce7929d52f262de2c376b757c66fd426af59e1"},"original_absence_parent_qualification":"Both original absence observations match their actual creation parents. Every original complete create_file response, sole-added commit and content readback remains literal. The old child global file is preserved; only its separately scoped continuation path may be newly created."}''')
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
            checked(raw, pin, "Original4574 controller")
        else:
            value, raw = pinned_json(pin, "Original4574 zero-entry " + name)
            values[name] = json.loads(raw)
        raw_values[name] = raw
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    custody, terminal = values["original_admission_custody"], values["terminal_metadata"]
    adoption, frames = values["adoption"], values["frame_index"]
    parent_receipt = values["original_entered_parent_receipt"]
    old_run, old_job, old_head = "53160735309", 164620486901, "e218b90ab69c51bb6c71b3feb2716908f6959c33"
    source_ids = [
        "358afe43829f10bb0a64179c2eb3875e44a39f61",
        "4574ec3d8d3a86efc5210b19c3714c761f57d780",
    ]
    selected_ids = ["d27f9d79fb4526557efda01c6de45736e71461f2", source_ids[1]]
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and len(TARGETS) == 2 and len(TARGET_SPECS) == 2
            and list(TARGET_SOURCES) == selected_ids
            and tuple(CONTINUED_SOURCES) == (source_ids[1],)
            and policy["continued_target_indices"] == [2] and policy["fresh_target_indices"] == [1]
            and policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0,
            "only the reviewed fresh d27 and unchanged original target2/current target2 are permitted")
    require(policy["original_binding_schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            and policy["current_binding_schema"] == "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"
            and policy["current_admission_schema"] == "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            and policy["continuation_entry_schema"] == "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
            and policy["continuation_receipt_schema"] == "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "the existing first-entry schemas changed")
    contracts = policy["source_contracts"]
    require(len(contracts) == 1 and contracts[0]["source"]["git_blob"] == source_ids[1]
            and type(contracts[0]["original_target_index"]) is int and contracts[0]["original_target_index"] == 2
            and type(contracts[0]["current_target_index"]) is int and contracts[0]["current_target_index"] == 2,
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
            and original["source_selection"]["source_count"] == 2
            and len(old_catalog["sources"]) == 2
            and [t["source_identity"]["git_blob"] for t in old_catalog["sources"]] == source_ids
            and original["provider_policy"]["count"] == 12,
            "the original frozen runtime, source order or copied context differs")
    require(old_providers["count"] == 12 and len(old_providers["accepted_pairs"]) == 12
            and old_providers["compiled_proof_providers"] == [] and old_providers["donors"] == []
            and same(PROVIDERS, old_providers)
            and same(M["provider_catalog"], pins["original_provider_catalog"])
            and same(policy["current_copy_base"], pins["original_provider_catalog"])
            and same(M["source_catalog"], policy["current_source_catalog"])
            and policy["current_context_count"] == 12 and policy["current_donor_count"] == 0
            and policy["current_required_count"] == 12 and policy["current_unused_count"] == 0,
            "the literal twelve copied providers or zero-donor boundary differs")

    overlay = policy["selected_parent_overlay"]
    parent, old_parent = TARGETS[0], old_catalog["sources"][0]
    require(overlay["kind"] == "FRESH_REVIEWED_SAME_MODULE_SOURCE_REPAIR_REQUIRES_SAME_RUN_FULL_PASS"
            and overlay["original_target_index"] == 1 and overlay["current_target_index"] == 1
            and overlay["all_public_statements_imports_and_audits_literal"] is True
            and overlay["original_source_reentry"] is False
            and overlay["current_parent_must_pass_before_child_entry"] is True
            and overlay["copied_parent_assumption"] is False
            and same(overlay["original_source"], old_parent["source_identity"])
            and same(overlay["selected_source"], parent["source"])
            and same(TARGET_SPECS[0]["source"], parent["source"])
            and parent["source"]["git_blob"] == selected_ids[0]
            and parent["module"] == old_parent["module"] == overlay["module"]
            and parent["imports"] == old_parent["imports"]
            and parent["audits"] == old_parent["exact_ordered_audit_names"]
            and parent["imported_audits"] == old_parent["exact_ordered_imported_audit_names"]
            and parent["verification_scope"] == old_parent["verification_scope"]
            and parent["proof_claim"] == old_parent["proof_claim"]
            and parent["module"] not in {v["module"] for v in old_providers["accepted_pairs"]}
            and source_ids[0] in EXCLUDED_PRIOR_SOURCES and selected_ids[0] not in EXCLUDED_PRIOR_SOURCES,
            "d27 is not the exact fresh reviewed replacement of the consumed parent")
    checked(parent["source_utf8"].encode(), overlay["selected_source"], "Selected fresh d27 source")
    delta = values["selected_parent_delta"]
    require(same(delta["original"], overlay["original_source"])
            and same(delta["selected"], overlay["selected_source"])
            and same(overlay["delta"], pins["selected_parent_delta"])
            and delta["module"] == parent["module"]
            and delta["public_statements_unchanged"] is True and delta["audit_names_unchanged"] is True
            and type(delta["original_run"]) is int and delta["original_run"] == int(old_run)
            and type(delta["original_job"]) is int and delta["original_job"] == old_job
            and delta["original_head"] == old_head and delta["original_invocations"] == 1
            and delta["selected_invocations"] == 0
            and same(delta["original_receipt"], pins["original_entered_parent_receipt"])
            and old_parent["full_source_utf8"].count(delta["before"]) == 1
            and parent["source_utf8"].count(delta["after"]) == 1
            and old_parent["full_source_utf8"].replace(delta["before"], delta["after"], 1) == parent["source_utf8"]
            and parent["source_utf8"].replace(delta["after"], delta["before"], 1) == old_parent["full_source_utf8"],
            "the exact one-span measured proof repair is not reversible")
    current_plan = direct_dependency_plan(TARGETS[1])
    expected_plan = [{
        "kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
        "source": parent["source"], "target_index": 1, "ordered_audits": parent["audits"],
        "verification_scope": parent["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
        "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
    }]
    require(same(current_plan, expected_plan)
            and same(contract["current_dependency_plan"], expected_plan)
            and same(overlay["current_dependency_plan"], expected_plan),
            "the child must retain the same-run fresh-parent FULL PASS plan without a pre-existing object")
    # This validator runs during preflight as well as pre-process revalidation.
    # It binds the plan only. The unchanged reserve_original resolves the plan
    # before local intent; unchanged revalidate_continuation_before_process
    # resolves it again before each child native process.

    raw_controller = ZERO_ENTRY_CONTROLLER_BYTES
    for name, span in policy["original_entry_invariant_functions"].items():
        start, end = span["start_utf8"], span["end_utf8"]
        require(type(start) is int and type(end) is int and 0 <= start < end <= len(raw_controller),
                "an original control-flow byte span is invalid")
        fragment = raw_controller[start:end]
        checked(fragment, span["identity"], "Original4574 entry invariant " + name)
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
    require(terminal["activation"] == old_head
            and type(run["id"]) is int and run["id"] == int(old_run)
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
            and artifacts["total_count"] == 6 and len(artifacts["artifacts"]) == 6,
            "the original terminal run, sole job or six artifacts differ")
    require(custody["schema"] == "ffba-root361-weighted2-admission-custody/v1"
            and type(custody["run"]) is int and custody["run"] == int(old_run)
            and type(custody["job"]) is int and custody["job"] == old_job
            and custody["head"] == old_head
            and same(custody["creation_custodies"], [
                pins["original_parent_custody"], pins["original_child_custody"]])
            and custody["original_update"].get("isError") is False
            and same(custody["original_update"]["structuredContent"], {"id": policy["original_owner_anchor"]}),
            "the complete original admission custody differs")
    owner = json.loads(captured_text(custody["readback"], "original owner"))
    require(type(owner["id"]) is int and owner["id"] == policy["original_owner_anchor"]
            and owner["body"] == custody["body"],
            "the original full owner readback differs")
    admission = custody["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and admission["schema"] == policy["original_admission_schema"]
            and admission["repository"] == REPO and type(admission["run_id"]) is str
            and admission["run_id"] == old_run and type(admission["run_attempt"]) is int
            and admission["run_attempt"] == 1 and admission["head"] == old_head
            and same(admission["manifest"], pins["original_manifest"])
            and len(admission["entries"]) == 2,
            "the exact original seven-field admission differs")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    raw_admission = custody["raw_admission"]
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
            and len(summary["targets"]) == 2
            and [r["status"] for r in summary["targets"]] == [
                "COMPILE_OR_INLINE_AUDIT_REJECTED", "UNENTERED_BLOCKED"]
            and all(type(r["invocations"]) is int for r in summary["targets"])
            and [r["invocations"] for r in summary["targets"]] == [1, 0]
            and summary["usable_provider_count"] == 12 and summary["artifact_count"] == 5
            and summary["verified_public_theorem_audits"] == 0
            and summary["accepted_provider_compiles"] == 0 and summary["accepted_provider_replays"] == 0
            and summary["repository_api_mutations"] == 0 and summary["repository_checkpoint_operations"] == 0
            and summary["source_entry_claims_for_blocked_targets"] == 0
            and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
            and summary["audit_probe"]["project_source_entries"] == 0,
            "the original rejection and zero-entry partition differs")
    require(adoption["schema"] == "ffba-root361-weighted2-original-rejection-adoption/v1"
            and adoption["repository"] == REPO
            and type(adoption["run_id"]) is int and adoption["run_id"] == int(old_run)
            and type(adoption["job_id"]) is int and adoption["job_id"] == old_job
            and adoption["attempt"] == 1 and adoption["head"] == old_head
            and adoption["original_log_reads"] == 1
            and same(adoption["original_log"], policy["original_log"])
            and same(adoption["summary"], pins["terminal_summary"])
            and same(adoption["terminal"], pins["terminal_metadata"])
            and same(adoption["frames"], pins["frame_index"])
            and same(adoption["receipt"], pins["original_entered_parent_receipt"])
            and len(adoption["assertions"]) == 12 and all(c["passed"] is True for c in adoption["assertions"])
            and len(adoption["results"]) == 2
            and same(adoption["results"][1], contract["Root_adoption_outcome"])
            and same(adoption["held_consumer"]["source"], contract["source"])
            and same(adoption["held_consumer"]["original_binding"], pins["original_binding"])
            and same(adoption["held_consumer"]["original_custody"], pins["original_child_custody"])
            and adoption["held_consumer"]["original_creation_commit"] == contract["original_binding_commit"]
            and type(adoption["held_consumer"]["invocations"]) is int
            and adoption["held_consumer"]["invocations"] == 0
            and adoption["held_consumer"]["recreate_original"] is False
            and adoption["held_consumer"]["sole_continuation"] == "NOT_YET_GRANTED"
            and same(adoption["repair"]["source"], overlay["selected_source"])
            and same(adoption["repair"]["delta"], pins["selected_parent_delta"]),
            "the full Root original rejection/held-child adoption differs")
    require(frames["schema"] == "ffba-root361-weighted2-original-framed-output/v1"
            and type(frames["run"]) is int and frames["run"] == int(old_run)
            and type(frames["job"]) is int and frames["job"] == old_job
            and frames["attempt"] == 1 and frames["head"] == old_head
            and same(frames["original_log"], policy["original_log"])
            and frames["original_endpoint_reads"] == 1
            and len(frames["frames"]) == policy["original_frame_count"] == 23
            and frames["unique_texts"] == policy["original_unique_frames"] == 19
            and len({f["identity"]["git_blob"] for f in frames["frames"]}) == 19,
            "the complete original frame inventory differs")
    for frame in frames["frames"]:
        require(frame["header"]["label"] == frame["end"]["label"] == frame["label"]
                and frame["header"]["exact"] is True and frame["header"]["redactions"] == 0
                and same(frame["header"]["original"], frame["identity"])
                and same(frame["header"]["published"], frame["identity"])
                and same(frame["end"]["published"], frame["identity"]),
                "an original exact frame descriptor differs")
    require([f["label"] for f in frames["frames"] if f["label"].startswith("source-entry/")]
            == ["source-entry/" + source_ids[0] + ".json"],
            "the original source-entry inventory contains the blocked child")
    for label, pin in (("cohort/final-summary.json", pins["terminal_summary"]),
                       ("target001-complete/receipt.json", pins["original_entered_parent_receipt"])):
        found = [f for f in frames["frames"] if f["label"] == label]
        require(len(found) == 1 and same(found[0]["identity"], pin),
                "the original final frame " + label + " differs")

    initial = {v["module"]: v for v in old_providers["accepted_pairs"]}
    selected = {v["module"]: (i + 1, v) for i, v in enumerate(old_catalog["sources"])}
    original_bindings = []
    original_creates = [values["original_parent_custody"], values["original_child_custody"]]
    for offset in range(2):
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
            "max_original_compiler_entries": 1, "probe_artifact": 18410586355,
            "initial_context_artifact": 18409634986, "direct_project_dependency_plan": old_plan,
            "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
            "excluded_prior_sources": original["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path,
        }
        require(len(binding) == 31 and type(binding["run_id"]) is str and same(binding, expected_binding),
                "the complete original31-field typed binding differs")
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

    receipt, parent_row, parent_origin = parent_receipt, summary["targets"][0], original_bindings[0]
    require(same(receipt["source"], old_parent["source_identity"]) and receipt["module"] == old_parent["module"]
            and receipt["exact_source_utf8"] == old_parent["full_source_utf8"]
            and receipt["source_catalog_index"] == 0 and receipt["source_commit"] == old_head
            and same(receipt["input_manifest"], pins["original_manifest"])
            and same(receipt["source_catalog"], pins["original_source_catalog"])
            and type(receipt["invocations"]) is int and receipt["invocations"] == 1
            and receipt["status"] == parent_row["status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
            and receipt["verification_status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
            and same(receipt["original_entry"], parent_row["original_entry"])
            and receipt["original_entry"]["commit"] == parent_origin["commit"]["sha"]
            and same(receipt["original_entry"]["binding"], parent_origin["binding"])
            and set(receipt["stages"]) == {"compile"}
            and receipt["stages"]["compile"]["status"] == "COLLECTED"
            and receipt["stages"]["compile"]["process_created"] is True
            and receipt["stages"]["compile"]["exit_code"] == 1
            and receipt["stages"]["compile"]["wall_timeout"] is False
            and receipt["inline_axiom_audit"]["passed"] is False
            and receipt.get("object") is None
            and same(receipt["source_after"], old_parent["source_identity"])
            and source_ids[0] in EXCLUDED_PRIOR_SOURCES,
            "the consumed original parent is not the exact single strict compilation rejection")
    entered_frames = [f for f in frames["frames"] if f["label"] == "source-entry/" + source_ids[0] + ".json"]
    require(len(entered_frames) == 1,
            "the original parent source-entry frame differs")
    checked((json.dumps(receipt["original_entry"], ensure_ascii=False, indent=2) + "\n").encode(),
            entered_frames[0]["identity"], "Original parent local entry frame")
    carriers = [summary["audit_probe"]["carrier"], summary["initial_context_carrier"],
                receipt["compile_carrier"], receipt["final_carrier"], summary["final_evidence_carrier"]]
    require(len({c["artifact_id"] for c in carriers}) == 5
            and carriers[0]["artifact_id"] == 18410586355
            and carriers[1]["artifact_id"] == 18409634986,
            "the original five carrier identities differ")
    for carrier in carriers:
        observed = [a for a in artifacts["artifacts"] if a["id"] == carrier["artifact_id"]]
        require(len(observed) == 1, "an original carrier is absent or ambiguous")
        artifact = observed[0]
        require(type(carrier["run"]) is str and carrier["run"] == old_run and carrier["head"] == old_head
                and carrier["immutable_overwrite"] is False
                and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
                and artifact["name"] == carrier["artifact_name"]
                and type(artifact["workflow_run"]["id"]) is int and artifact["workflow_run"]["id"] == int(old_run)
                and artifact["workflow_run"]["head_sha"] == old_head
                and artifact["size_in_bytes"] == carrier["outer_archive"]["bytes"]
                and artifact["digest"] == "sha256:" + carrier["outer_archive"]["sha256"],
                "the complete original carrier metadata differs")
    fallback = [a for a in artifacts["artifacts"] if a["id"] not in {c["artifact_id"] for c in carriers}]
    require(len(fallback) == 1 and fallback[0]["id"] == 18410516813
            and fallback[0]["name"] == "original196-correlated-predecessors-equality-two-source-current12-artifact-only-53160735309-1-fallback"
            and type(fallback[0]["workflow_run"]["id"]) is int
            and fallback[0]["workflow_run"]["id"] == int(old_run)
            and fallback[0]["workflow_run"]["head_sha"] == old_head,
            "the sole original fallback metadata differs")

    row, origin = summary["targets"][1], original_bindings[1]
    target, spec, old_target = TARGETS[1], TARGET_SPECS[1], old_catalog["sources"][1]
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
            "4574 is not the exact unique unentered original row")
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
    checked(target["source_utf8"].encode(), source, "Unchanged4574 continuation source")
    require(contract["original_global_path"] == GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
            and contract["proposed_once_only_continuation_path"] == CONTINUATION_PREFIX + "/" + source["git_blob"] + ".json"
            and same(contract["original_summary_record"], {
                "container": pins["terminal_summary"], "json_pointer": "/targets/1",
                "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"})
            and same(origin["binding_identity"], contract["original_binding_identity"])
            and same(origin["binding_identity"], pins["original_binding"])
            and origin["binding_identity"]["git_blob"] == "58dfaea9783e0cfb9c58c7ba429de1812e7b2bec"
            and origin["commit"]["sha"] == contract["original_binding_commit"] == "977df88f0f5a67a496edcbba0813cd36a4fa1269"
            and origin["commit"]["parents"][0]["sha"] == contract["original_binding_parent"] == "17ce7929d52f262de2c376b757c66fd426af59e1"
            and origin["path"] == contract["original_global_path"]
            and origin["args"]["content"] == contract["original_binding_full_utf8"]
            and raw_values["original_binding"].decode("utf-8") == origin["args"]["content"]
            and same(values["original_binding"], origin["binding"])
            and same(origin["binding"]["direct_project_dependency_plan"], contract["original_dependency_plan"])
            and same(origin["admission_entry"], contract["original_admission_entry"]),
            "the original child file, exact contents, creation or summary provenance differs")
    old_plan = contract["original_dependency_plan"]
    require(len(old_plan) == 1 and old_plan[0]["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
            and old_plan[0]["module"] == parent["module"] and old_plan[0]["target_index"] == 1
            and same(old_plan[0]["source"], overlay["original_source"])
            and old_plan[0]["ordered_audits"] == old_parent["exact_ordered_audit_names"]
            and old_plan[0]["verification_scope"] == old_parent["verification_scope"]
            and old_plan[0]["required_status"] == "REQUIRE_FULL_PASS"
            and old_plan[0]["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
            "the historical planned358 descriptor was changed instead of preserved")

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


