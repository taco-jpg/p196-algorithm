def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES

    def same(left, right):
        return json.dumps(left, sort_keys=True, separators=(",", ":")) == json.dumps(right, sort_keys=True, separators=(",", ":"))

    def require(condition, label):
        if not condition:
            raise RuntimeError("Original SIX two-held continuation: " + label)

    def captured_text(response, label):
        require(isinstance(response, dict) and response.get("isError") is False
                and isinstance(response.get("structuredContent"), dict)
                and isinstance(response["structuredContent"].get("content"), str),
                label + " complete connector capture")
        return response["structuredContent"]["content"]

    def identity_fields(value):
        return {key: value[key] for key in ("bytes", "sha256", "git_blob")}

    policy = ZERO_ENTRY_POLICY
    expected_policy = json.loads(r'''{"original_binding_schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2","original_admission_schema":"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1","original_admission_begin":"<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->","original_admission_end":"<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->","current_binding_schema":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1","current_admission_schema":"FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1","continuation_entry_schema":"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1","continuation_receipt_schema":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1","maximum_continuation_claims_per_source":1,"maximum_total_compiler_entries_per_source":1,"recursive_continuation":false,"old_run_retry":false,"old_global_file_overwrites":0,"global_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entries","continuation_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","per_native_guard_metadata_seconds":60,"current_paths_absence":"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION","no_new_native_authority":"Requires separate assembled CONTROL, Root freeze, exact unique ACTIVATE, supported original continuation create_file success, and current parent all-gates PASS before child local reservation or any Popen.","schema":"ORIGINAL196_FOUR_REPAIR_TWO_HELD_ZERO_ENTRY_POLICY_V1","status":"PREPARED_EXACT_ORIGINAL_ZERO_ENTRY_POLICY_NO_CURRENT_ENTRY_AUTHORITY","original_run_id":"53192185183","original_job_id":164719864448,"original_head":"63bde8be6331babdc23a702813b3567f464e534c","original_workflow_id":477074464,"original_workflow_path":".github/workflows/original196-full-depth-two-collision-six-source-current15-artifact-only.yml","original_job_name":"Original196 full depth two collision six-source current15 artifact-only","original_owner_anchor":8211901373,"original_claim_marker":"ORIGINAL196_FULL_DEPTH_TWO_COLLISION_SIX_SOURCE_CURRENT15_ARTIFACT_ONLY_HOSTED_RESERVED","pins":{"original_manifest":{"bytes":81150,"sha256":"927f2047b3964da0c13e4b88badda0e76b1acde8e325d8b5a557a6c1e0fd81a4","git_blob":"fa5a91ea59feab0254c427f200eab2c1a71c7bfa"},"original_controller":{"bytes":194848,"sha256":"6d7666ab9df5d86e9b725842dfc51d433d4ba23d9d85c94ee59ed57a0a59f741","git_blob":"64f691e888977ee038a6db8becdbe14b49e26dac"},"original_source_catalog":{"bytes":359129,"sha256":"f7916e489cf9169b6041b8cd64f263600bca0f24889a65bcbf51de43c909023e","git_blob":"3fead928ce23a2031233c5222e468dbba4a94551"},"original_provider_catalog":{"bytes":442246,"sha256":"27cc717a22580bb94da4596eef60910abdf270c055cbbc1cb842d30ce4c35874","git_blob":"69052cf61af3ccf5f7b2190c52276b410b74c92d"},"terminal_summary":{"bytes":76667,"sha256":"0b1a179eb3ada8650b3c8517b168dbfa510f1599e1cd1cc18deeb02ba77f3fdc","git_blob":"e9fb970ffaa64fd0d04c734152e03fb0b0ce20a9"},"terminal_metadata":{"bytes":110968,"sha256":"9317005aa55b02a257ea862a58228d91fa17f99764e1c44bcad084d1e1d9a677","git_blob":"46d9a038c9522f117af111cbc7945f92891c7500"},"adoption":{"bytes":21275,"sha256":"d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e","git_blob":"cfdf42434a16571024baa7395ce68ef7ea2ff844"},"frame_index":{"bytes":16588,"sha256":"7485b35116bca2de58eb21cd50ac70a9efad8ac52c2b6bb8173aa3aa47e45f26","git_blob":"57325f58ea93177f27a50268d39382a254e6ffd1"},"original_admission":{"bytes":5213,"sha256":"d85e918b5e27d5f1a06b5e6f2b03775685b026a2fde56887571c86e3e308255a","git_blob":"056c4d70b08deab304227bafd4fc9edb9f75d8f9"},"original_admission_custody":{"bytes":32526,"sha256":"59749df7c28954ef33c6542330cd10d533fa663e86c5f2e87b770ca433459c75","git_blob":"8e3a292169ca4ba1dce5a45f9d61fd37d3911246"},"original_preentry":{"bytes":76389,"sha256":"7921f2044eefd7028b512d532de2d154765c17eac0b85fc762fbd9083d36442d","git_blob":"86a94f86e7aaf4fae4d8d9af57d028e3bc19c5ee"},"original_failed_weighted_receipt":{"bytes":41873,"sha256":"6883c620fb97f751c132ecd012d57a70bb364433cc31fc410e88899910358da2","git_blob":"6e64152dfe00aee890082d5d07a070055768fb26"},"original_base_receipt":{"bytes":108479,"sha256":"66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7","git_blob":"85c58868786132c25f2b0c821902bd7820fd2c9b"},"original_failed_projection_receipt":{"bytes":40692,"sha256":"7f067243338647d144b8f60b2ae9c5d027f65ff28cc6f4ce7f1f739323a8fc26","git_blob":"1329b54e9675e011c3082bbe23bc505fd0c04445"},"original_physical_receipt":{"bytes":40354,"sha256":"af6b87e3410b13625343524b4ad5797fd0f9eb6416c38625488e1f6d6d236155","git_blob":"816f76d34d6667324c2bd916462c8c51f78bfec9"},"selected_weighted_delta":{"bytes":5552,"sha256":"83f2d64ea05a9bd3addb34bc111decf34de70c30b255d335ef02d465aa2fba8b","git_blob":"9b44ca1f03efa3273fc59d47ac40dad7eb65258a"},"selected_projection_delta":{"bytes":2766,"sha256":"2b130affa143345baba4a0dc552ddc90b01ff3364ef1de624dc7b4778407a1dd","git_blob":"5002114f5e4a0665c187d2153cd333d1de0766ae"},"original_fffd_binding":{"bytes":11544,"sha256":"e7926ebb6d2be7e8a9b54ccce76be78b5b6a53fcd511ad8aef7d89b75a5ba53a","git_blob":"df9bec1cfd45cf91b184a3ad0309493dfd62b00b"},"original_bb74_binding":{"bytes":12410,"sha256":"1661c06cd5c8620a327a07a15695aa223a98d15c43d7d35324dc5c4012b288a6","git_blob":"3dbc1d77605110a4ebcd89426931d77bbbe50dc1"},"original_target_1_custody":{"bytes":81984,"sha256":"b6cb2273fdc6553c958bb2ad858b859b23926e91edac206f895dae970a51c3aa","git_blob":"a9a614b29a61f993f428f289d99baa98972d3368"},"original_target_2_custody":{"bytes":79734,"sha256":"efa64e29e1965f0b406d22e9c78c586053ce743678caf6ddf20003adf6203c16","git_blob":"251295f0c0f2994709d7805fb74d5321a64d9b6b"},"original_target_3_custody":{"bytes":81372,"sha256":"f61e0145488f7e4f3eafc2411578038cacf3ee7a3de660a1a650301a69d5e574","git_blob":"e3613fd2157e2ec7cce7b0159708446d9b87cc64"},"original_target_4_custody":{"bytes":94135,"sha256":"ab02d1c8f167381ff9aef9f872ac91b849b5c9fbe0dff46ffa88345a622c3183","git_blob":"d9059c427a1d8fecea0a96c9abeb6f901bb11368"},"original_target_5_custody":{"bytes":82014,"sha256":"25de18d84f556da5a63d3ac533504599418b5d5b9b7a67fc70fe8234c6fa9126","git_blob":"0321cf05557a8bdbfb5fc1737bd4440ccec2a22b"},"original_target_6_custody":{"bytes":99619,"sha256":"0c0510dd3aeab835d97a67b10674e21cd6b127073a897d9d7a05c174b5ffb000","git_blob":"6581018e0c8e1a88ea265907b7ec8ed61768f13a"}},"original_log":{"bytes":1502932,"sha256":"8af8b66beb5ce883f95dfb390d8ca47a17ef2b03531a8a9424133c6fd1929d4a","git_blob":"2d44ca35d0572b07453ef722f51ec962cbb940e9"},"original_frame_count":81,"original_unique_frames":48,"original_terminal_disposition":[{"source":{"bytes":10080,"sha256":"d84d82b629122cb6b8dd37e82137b1d64d075e08e0e4cbd00289494bcd4e2d6f","git_blob":"52a20d0ab91c4eaf509007603a416f1876ab014e"},"status":"COMPILE_OR_INLINE_AUDIT_REJECTED","invocations":1},{"source":{"bytes":80732,"sha256":"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25","git_blob":"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"},"status":"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","invocations":1},{"source":{"bytes":15106,"sha256":"e9ac88fa4fe3915dcc13d430cd00569610a7c26d0b275fa75df5080820c0e6f7","git_blob":"595341b060a99fa758a1d9ccd1f08f0e79ccc003"},"status":"COMPILE_OR_INLINE_AUDIT_REJECTED","invocations":1},{"source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"status":"UNENTERED_BLOCKED","invocations":0},{"source":{"bytes":10488,"sha256":"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d","git_blob":"8610cc84df29e818dbf7169ff52bf5093696adf1"},"status":"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","invocations":1},{"source":{"bytes":92630,"sha256":"1ee7499b4c4c336fb2ac3c4c06220c55920f276cbfb2d8432210b5b7c1219742","git_blob":"bb74ce90df3360b483ac3db167bcdabd4175ba3e"},"status":"UNENTERED_BLOCKED","invocations":0}],"original_entry_invariant_functions":{"run_cohort":{"identity":{"bytes":797,"sha256":"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866","git_blob":"2015e9d3f24a379edb6ccc87081b0f9ec7931538"},"start_utf8":163139,"end_utf8":163936,"qualification":"Complete original function and retained delimiter bytes; main includes the literal module-entry guard."},"record_unentered":{"identity":{"bytes":1323,"sha256":"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948","git_blob":"dbcba05f4ca36efc9955988a46ad30e3947e9929"},"start_utf8":161382,"end_utf8":162705,"qualification":"Complete original function and retained delimiter bytes; main includes the literal module-entry guard."},"finish_unentered":{"identity":{"bytes":434,"sha256":"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b","git_blob":"38b5e14681b1760926633283d3ded66beb532ca1"},"start_utf8":162705,"end_utf8":163139,"qualification":"Complete original function and retained delimiter bytes; main includes the literal module-entry guard."},"check_target":{"identity":{"bytes":7370,"sha256":"3833ac043bb0f03b3926351dd18e493582930d74e4f2a906d7429eda376c0461","git_blob":"94ee712fe1f0215bfe0ec85a88837e5d5a4575e4"},"start_utf8":154012,"end_utf8":161382,"qualification":"Complete original function and retained delimiter bytes; main includes the literal module-entry guard."},"reserve_original":{"identity":{"bytes":978,"sha256":"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480","git_blob":"02138a52d3b0fe3939e14974d9f50235f305dc5d"},"start_utf8":190141,"end_utf8":191119,"qualification":"Complete original function and retained delimiter bytes; main includes the literal module-entry guard."},"main":{"identity":{"bytes":3729,"sha256":"42130ca3759f43002a58d3f1c41f89a5c34beff1ab41e09a86a87f0df02c4dcd","git_blob":"3a7e20a5e29f4aa2c33e93bb4ff830079b7e21d5"},"start_utf8":191119,"end_utf8":194848,"qualification":"Complete original main function and literal module-entry guard, including all retained delimiter bytes."}},"source_contracts":[{"source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","imports":["P196.OriginalCountObserver.RawPrefixProjection","P196.OriginalCountObserver.FixedDepthTwoBase","P196.OriginalCountObserver.CarryParityFactor"],"ordered_audits":["P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact full-depth-two counted carry projections to strong-image, first-image and depth-one observations; no literal196 impossibility claim.","original_target_index":4,"current_target_index":3,"original_summary_row":{"module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact full-depth-two counted carry projections to strong-image, first-image and depth-one observations; no literal196 impossibility claim.","expected_public_theorem_audits":7,"expected_imported_axiom_reports":7,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target004.json","blocked_by":["P196.OriginalCountObserver.RawPrefixProjection"],"original_entry":null},"original_summary_record":{"container":{"bytes":76667,"sha256":"0b1a179eb3ada8650b3c8517b168dbfa510f1599e1cd1cc18deeb02ba77f3fdc","git_blob":"e9fb970ffaa64fd0d04c734152e03fb0b0ce20a9"},"json_pointer":"/targets/3","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_binding_identity":{"bytes":11544,"sha256":"e7926ebb6d2be7e8a9b54ccce76be78b5b6a53fcd511ad8aef7d89b75a5ba53a","git_blob":"df9bec1cfd45cf91b184a3ad0309493dfd62b00b"},"original_binding_commit":"c21f012d371c67b2642ce08bdd78ab5060ae1243","original_binding_parent":"74d82bf97a7db0e3064ffd7553454e80f6518a42","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json","original_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.RawPrefixProjection","source":{"bytes":15106,"sha256":"e9ac88fa4fe3915dcc13d430cd00569610a7c26d0b275fa75df5080820c0e6f7","git_blob":"595341b060a99fa758a1d9ccd1f08f0e79ccc003"},"target_index":3,"ordered_audits":["P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection","P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base","P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection","P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"},{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.FixedDepthTwoBase","source":{"bytes":80732,"sha256":"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25","git_blob":"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"},"target_index":2,"ordered_audits":["P196.OriginalCountObserver.FixedDepthTwoBase.observer"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.CarryParityFactor","source":{"bytes":2632,"sha256":"fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e","git_blob":"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3"},"object":{"bytes":138056,"sha256":"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4","git_blob":"69282c4052d645096897003ce845112d5831c234"}}],"original_native_entries":0,"maximum_total_source_native_entries":1,"recursive_continuation":false,"proposed_once_only_continuation_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json","current_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.RawPrefixProjection","source":{"bytes":15270,"sha256":"7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8","git_blob":"ebc1388c7ac2776911ea7f8224180d89d18bf9fb"},"target_index":2,"ordered_audits":["P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection","P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base","P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection","P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.FixedDepthTwoBase","source":{"bytes":80732,"sha256":"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25","git_blob":"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"},"object":{"bytes":10125696,"sha256":"957e4490cb8adbe567dbc15836a3fdf9677cc15874ea77d3550f99c1cdb71a73","git_blob":"c5631b30a3d4e70335f256831aae951725ce3140"}},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.CarryParityFactor","source":{"bytes":2632,"sha256":"fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e","git_blob":"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3"},"object":{"bytes":138056,"sha256":"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4","git_blob":"69282c4052d645096897003ce845112d5831c234"}}],"original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53192185183\",\n  \"run_attempt\": 1,\n  \"head\": \"63bde8be6331babdc23a702813b3567f464e534c\",\n  \"workflow_id\": 477074464,\n  \"workflow_path\": \".github/workflows/original196-full-depth-two-collision-six-source-current15-artifact-only.yml\",\n  \"job_id\": 164719864448,\n  \"job_name\": \"Original196 full depth two collision six-source current15 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_FULL_DEPTH_TWO_COLLISION_SIX_SOURCE_CURRENT15_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 81150,\n    \"sha256\": \"927f2047b3964da0c13e4b88badda0e76b1acde8e325d8b5a557a6c1e0fd81a4\",\n    \"git_blob\": \"fa5a91ea59feab0254c427f200eab2c1a71c7bfa\"\n  },\n  \"controller\": {\n    \"bytes\": 194848,\n    \"sha256\": \"6d7666ab9df5d86e9b725842dfc51d433d4ba23d9d85c94ee59ed57a0a59f741\",\n    \"git_blob\": \"64f691e888977ee038a6db8becdbe14b49e26dac\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 359129,\n    \"sha256\": \"f7916e489cf9169b6041b8cd64f263600bca0f24889a65bcbf51de43c909023e\",\n    \"git_blob\": \"3fead928ce23a2031233c5222e468dbba4a94551\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 442246,\n    \"sha256\": \"27cc717a22580bb94da4596eef60910abdf270c055cbbc1cb842d30ce4c35874\",\n    \"git_blob\": \"69052cf61af3ccf5f7b2190c52276b410b74c92d\"\n  },\n  \"module\": \"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\n  \"source\": {\n    \"bytes\": 48078,\n    \"sha256\": \"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\n    \"git_blob\": \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"\n  },\n  \"ordered_audits\": [\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact full-depth-two counted carry projections to strong-image, first-image and depth-one observations; no literal196 impossibility claim.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18423196096,\n  \"initial_context_artifact\": 18422731505,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.RawPrefixProjection\",\n      \"source\": {\n        \"bytes\": 15106,\n        \"sha256\": \"e9ac88fa4fe3915dcc13d430cd00569610a7c26d0b275fa75df5080820c0e6f7\",\n        \"git_blob\": \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\"\n      },\n      \"target_index\": 3,\n      \"ordered_audits\": [\n        \"P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\",\n        \"P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\",\n        \"P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\",\n        \"P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    },\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.FixedDepthTwoBase\",\n      \"source\": {\n        \"bytes\": 80732,\n        \"sha256\": \"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25\",\n        \"git_blob\": \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\"\n      },\n      \"target_index\": 2,\n      \"ordered_audits\": [\n        \"P196.OriginalCountObserver.FixedDepthTwoBase.observer\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    },\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.CarryParityFactor\",\n      \"source\": {\n        \"bytes\": 2632,\n        \"sha256\": \"fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e\",\n        \"git_blob\": \"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\"\n      },\n      \"object\": {\n        \"bytes\": 138056,\n        \"sha256\": \"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4\",\n        \"git_blob\": \"69282c4052d645096897003ce845112d5831c234\"\n      }\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json\"\n}\n","original_admission_entry":{"source_git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c","tool":"mcp__codex_apps__github_create_file","request":{"repository_full_name":"taco-jpg/p196-algorithm","branch":"main","path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json","content_identity":{"bytes":11544,"sha256":"e7926ebb6d2be7e8a9b54ccce76be78b5b6a53fcd511ad8aef7d89b75a5ba53a","git_blob":"df9bec1cfd45cf91b184a3ad0309493dfd62b00b"},"sha_argument_supplied":false},"response_disposition":"ORIGINAL_SUCCESS_RESULT_COLLECTED","response":{"commit_sha":"c21f012d371c67b2642ce08bdd78ab5060ae1243"}},"Root_adoption_outcome":{"module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact full-depth-two counted carry projections to strong-image, first-image and depth-one observations; no literal196 impossibility claim.","expected_public_theorem_audits":7,"expected_imported_axiom_reports":7,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target004.json","blocked_by":["P196.OriginalCountObserver.RawPrefixProjection"],"original_entry":null},"original_binding_pin_key":"original_fffd_binding","original_creation_pin_key":"original_target_4_custody"},{"source":{"bytes":92630,"sha256":"1ee7499b4c4c336fb2ac3c4c06220c55920f276cbfb2d8432210b5b7c1219742","git_blob":"bb74ce90df3360b483ac3db167bcdabd4175ba3e"},"module":"P196.OriginalCountObserver.FullDepthTwoCarryCollision","imports":["P196.OriginalCountObserver.WeightedPrefixComputation","P196.OriginalCountObserver.FixedDepthTwoImageProjection","P196.OriginalCountObserver.FullDepthTwoCountTenObstruction"],"ordered_audits":["P196.OriginalCountObserver.FullDepthTwoCarryCollision.concrete_base_facts","P196.OriginalCountObserver.FullDepthTwoCarryCollision.alias_prefix_certificates","P196.OriginalCountObserver.FullDepthTwoCarryCollision.full_raw_collision","P196.OriginalCountObserver.FullDepthTwoCarryCollision.no_safe_full_raw_signature_factor"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact full raw six-coordinate depth-two/carry/count collision and obstruction to a safe original seed invariant factoring through this particular signature; no literal196 disproof.","original_target_index":6,"current_target_index":4,"original_summary_row":{"module":"P196.OriginalCountObserver.FullDepthTwoCarryCollision","source":{"bytes":92630,"sha256":"1ee7499b4c4c336fb2ac3c4c06220c55920f276cbfb2d8432210b5b7c1219742","git_blob":"bb74ce90df3360b483ac3db167bcdabd4175ba3e"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact full raw six-coordinate depth-two/carry/count collision and obstruction to a safe original seed invariant factoring through this particular signature; no literal196 disproof.","expected_public_theorem_audits":4,"expected_imported_axiom_reports":4,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target006.json","blocked_by":["P196.OriginalCountObserver.WeightedPrefixComputation","P196.OriginalCountObserver.FixedDepthTwoImageProjection"],"original_entry":null},"original_summary_record":{"container":{"bytes":76667,"sha256":"0b1a179eb3ada8650b3c8517b168dbfa510f1599e1cd1cc18deeb02ba77f3fdc","git_blob":"e9fb970ffaa64fd0d04c734152e03fb0b0ce20a9"},"json_pointer":"/targets/5","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_binding_identity":{"bytes":12410,"sha256":"1661c06cd5c8620a327a07a15695aa223a98d15c43d7d35324dc5c4012b288a6","git_blob":"3dbc1d77605110a4ebcd89426931d77bbbe50dc1"},"original_binding_commit":"61b10b30b1136d982e6e91a23eaa9ff921cefe14","original_binding_parent":"c6b10383cd8087fe2945a795e3a7c2be85415281","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json","original_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.WeightedPrefixComputation","source":{"bytes":10080,"sha256":"d84d82b629122cb6b8dd37e82137b1d64d075e08e0e4cbd00289494bcd4e2d6f","git_blob":"52a20d0ab91c4eaf509007603a416f1876ab014e"},"target_index":1,"ordered_audits":["P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode","P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact","P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact","P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask","P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"},{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"target_index":4,"ordered_audits":["P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"},{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction","source":{"bytes":10488,"sha256":"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d","git_blob":"8610cc84df29e818dbf7169ff52bf5093696adf1"},"target_index":5,"ordered_audits":["Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.seed_is_original196","Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.terminal_is_original_bad","Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.one_switch_impossible","Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.necessary_switch_separation"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}],"original_native_entries":0,"maximum_total_source_native_entries":1,"recursive_continuation":false,"proposed_once_only_continuation_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json","current_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.WeightedPrefixComputation","source":{"bytes":11044,"sha256":"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c","git_blob":"48e519de0dbdbcdeb43144a855bc56de75e0bb3e"},"target_index":1,"ordered_audits":["P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode","P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact","P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact","P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask","P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"},{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"target_index":3,"ordered_audits":["P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection","P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction","source":{"bytes":10488,"sha256":"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d","git_blob":"8610cc84df29e818dbf7169ff52bf5093696adf1"},"object":{"bytes":426408,"sha256":"da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be","git_blob":"6f138d29e306b10a1a5e416f5945fd0877570d18"}}],"original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53192185183\",\n  \"run_attempt\": 1,\n  \"head\": \"63bde8be6331babdc23a702813b3567f464e534c\",\n  \"workflow_id\": 477074464,\n  \"workflow_path\": \".github/workflows/original196-full-depth-two-collision-six-source-current15-artifact-only.yml\",\n  \"job_id\": 164719864448,\n  \"job_name\": \"Original196 full depth two collision six-source current15 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_FULL_DEPTH_TWO_COLLISION_SIX_SOURCE_CURRENT15_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 81150,\n    \"sha256\": \"927f2047b3964da0c13e4b88badda0e76b1acde8e325d8b5a557a6c1e0fd81a4\",\n    \"git_blob\": \"fa5a91ea59feab0254c427f200eab2c1a71c7bfa\"\n  },\n  \"controller\": {\n    \"bytes\": 194848,\n    \"sha256\": \"6d7666ab9df5d86e9b725842dfc51d433d4ba23d9d85c94ee59ed57a0a59f741\",\n    \"git_blob\": \"64f691e888977ee038a6db8becdbe14b49e26dac\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 359129,\n    \"sha256\": \"f7916e489cf9169b6041b8cd64f263600bca0f24889a65bcbf51de43c909023e\",\n    \"git_blob\": \"3fead928ce23a2031233c5222e468dbba4a94551\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 442246,\n    \"sha256\": \"27cc717a22580bb94da4596eef60910abdf270c055cbbc1cb842d30ce4c35874\",\n    \"git_blob\": \"69052cf61af3ccf5f7b2190c52276b410b74c92d\"\n  },\n  \"module\": \"P196.OriginalCountObserver.FullDepthTwoCarryCollision\",\n  \"source\": {\n    \"bytes\": 92630,\n    \"sha256\": \"1ee7499b4c4c336fb2ac3c4c06220c55920f276cbfb2d8432210b5b7c1219742\",\n    \"git_blob\": \"bb74ce90df3360b483ac3db167bcdabd4175ba3e\"\n  },\n  \"ordered_audits\": [\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.concrete_base_facts\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.alias_prefix_certificates\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.full_raw_collision\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.no_safe_full_raw_signature_factor\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact full raw six-coordinate depth-two/carry/count collision and obstruction to a safe original seed invariant factoring through this particular signature; no literal196 disproof.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18423196096,\n  \"initial_context_artifact\": 18422731505,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.WeightedPrefixComputation\",\n      \"source\": {\n        \"bytes\": 10080,\n        \"sha256\": \"d84d82b629122cb6b8dd37e82137b1d64d075e08e0e4cbd00289494bcd4e2d6f\",\n        \"git_blob\": \"52a20d0ab91c4eaf509007603a416f1876ab014e\"\n      },\n      \"target_index\": 1,\n      \"ordered_audits\": [\n        \"P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\",\n        \"P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\",\n        \"P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\",\n        \"P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\",\n        \"P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    },\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\n      \"source\": {\n        \"bytes\": 48078,\n        \"sha256\": \"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\n        \"git_blob\": \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"\n      },\n      \"target_index\": 4,\n      \"ordered_audits\": [\n        \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\",\n        \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\",\n        \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\",\n        \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\",\n        \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\",\n        \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\",\n        \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    },\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction\",\n      \"source\": {\n        \"bytes\": 10488,\n        \"sha256\": \"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d\",\n        \"git_blob\": \"8610cc84df29e818dbf7169ff52bf5093696adf1\"\n      },\n      \"target_index\": 5,\n      \"ordered_audits\": [\n        \"Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.seed_is_original196\",\n        \"Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.terminal_is_original_bad\",\n        \"Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.one_switch_impossible\",\n        \"Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.necessary_switch_separation\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json\"\n}\n","original_admission_entry":{"source_git_blob":"bb74ce90df3360b483ac3db167bcdabd4175ba3e","tool":"mcp__codex_apps__github_create_file","request":{"repository_full_name":"taco-jpg/p196-algorithm","branch":"main","path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json","content_identity":{"bytes":12410,"sha256":"1661c06cd5c8620a327a07a15695aa223a98d15c43d7d35324dc5c4012b288a6","git_blob":"3dbc1d77605110a4ebcd89426931d77bbbe50dc1"},"sha_argument_supplied":false},"response_disposition":"ORIGINAL_SUCCESS_RESULT_COLLECTED","response":{"commit_sha":"61b10b30b1136d982e6e91a23eaa9ff921cefe14"}},"Root_adoption_outcome":{"module":"P196.OriginalCountObserver.FullDepthTwoCarryCollision","source":{"bytes":92630,"sha256":"1ee7499b4c4c336fb2ac3c4c06220c55920f276cbfb2d8432210b5b7c1219742","git_blob":"bb74ce90df3360b483ac3db167bcdabd4175ba3e"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact full raw six-coordinate depth-two/carry/count collision and obstruction to a safe original seed invariant factoring through this particular signature; no literal196 disproof.","expected_public_theorem_audits":4,"expected_imported_axiom_reports":4,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target006.json","blocked_by":["P196.OriginalCountObserver.WeightedPrefixComputation","P196.OriginalCountObserver.FixedDepthTwoImageProjection"],"original_entry":null},"original_binding_pin_key":"original_bb74_binding","original_creation_pin_key":"original_target_6_custody"}],"continued_target_indices":[3,4],"fresh_target_indices":[1,2],"current_copy_base":{"bytes":442246,"sha256":"27cc717a22580bb94da4596eef60910abdf270c055cbbc1cb842d30ce4c35874","git_blob":"69052cf61af3ccf5f7b2190c52276b410b74c92d"},"current_context_count":17,"current_donor_count":0,"current_required_count":17,"current_unused_count":0,"current_source_catalog":{"bytes":255571,"sha256":"00101d7bfeb733107642cb25a505c00aaab3af72b37eb0471d4c4f1ef96c522e","git_blob":"f6f6aaf1a4908c71e6b39ccd07c8102e56438b5e"},"original_creation_parents":{"52a20d0ab91c4eaf509007603a416f1876ab014e":"99966dcdedd873a5d67d1696d6d3c55b2d52eb15","19bfc1854a431c69ebbdcf9b2ad136c38cacedc4":"5d80b47596e8cdc8f1a62f6316e5af5b2b5c0dc6","595341b060a99fa758a1d9ccd1f08f0e79ccc003":"321d6b22a38d76a65db432d2e7960dc81b9510a9","fffd0ec2ccf4cd7a1f355b3835f894c74507c34c":"74d82bf97a7db0e3064ffd7553454e80f6518a42","8610cc84df29e818dbf7169ff52bf5093696adf1":"254993840230748bdfa3d2d0eb2df55a279c8028","bb74ce90df3360b483ac3db167bcdabd4175ba3e":"c6b10383cd8087fe2945a795e3a7c2be85415281"},"original_absence_heads":{"52a20d0ab91c4eaf509007603a416f1876ab014e":"99966dcdedd873a5d67d1696d6d3c55b2d52eb15","19bfc1854a431c69ebbdcf9b2ad136c38cacedc4":"5d80b47596e8cdc8f1a62f6316e5af5b2b5c0dc6","595341b060a99fa758a1d9ccd1f08f0e79ccc003":"321d6b22a38d76a65db432d2e7960dc81b9510a9","fffd0ec2ccf4cd7a1f355b3835f894c74507c34c":"74d82bf97a7db0e3064ffd7553454e80f6518a42","8610cc84df29e818dbf7169ff52bf5093696adf1":"fb0630e4f4da3a2966c82456e1d37cb501f7d552","bb74ce90df3360b483ac3db167bcdabd4175ba3e":"c6b10383cd8087fe2945a795e3a7c2be85415281"},"original_absence_parent_qualification":"Each original create_file capture records its exact read-only absent-at parent; the complete sole-added commit and full file readback are preserved.","original_probe_artifact":18423196096,"original_context_artifact":18422731505,"original_artifact_count":12,"original_controller_artifacts":11,"original_verified_audits":5,"current_same_run_edges":[{"consumer_index":3,"provider_index":2,"module":"P196.OriginalCountObserver.RawPrefixProjection","source":{"bytes":15270,"sha256":"7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8","git_blob":"ebc1388c7ac2776911ea7f8224180d89d18bf9fb"},"required_status":"REQUIRE_FULL_PASS"},{"consumer_index":4,"provider_index":1,"module":"P196.OriginalCountObserver.WeightedPrefixComputation","source":{"bytes":11044,"sha256":"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c","git_blob":"48e519de0dbdbcdeb43144a855bc56de75e0bb3e"},"required_status":"REQUIRE_FULL_PASS"},{"consumer_index":4,"provider_index":3,"module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"required_status":"REQUIRE_FULL_PASS"}],"selected_parent_overlays":[{"kind":"FRESH_REVIEWED_SAME_MODULE_SOURCE_REPAIR_REQUIRES_SAME_RUN_FULL_PASS","module":"P196.OriginalCountObserver.WeightedPrefixComputation","original_target_index":1,"current_target_index":1,"original_source":{"bytes":10080,"sha256":"d84d82b629122cb6b8dd37e82137b1d64d075e08e0e4cbd00289494bcd4e2d6f","git_blob":"52a20d0ab91c4eaf509007603a416f1876ab014e"},"selected_source":{"bytes":11044,"sha256":"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c","git_blob":"48e519de0dbdbcdeb43144a855bc56de75e0bb3e"},"delta":{"bytes":5552,"sha256":"83f2d64ea05a9bd3addb34bc111decf34de70c30b255d335ef02d465aa2fba8b","git_blob":"9b44ca1f03efa3273fc59d47ac40dad7eb65258a"},"delta_pin_key":"selected_weighted_delta","all_public_statements_imports_and_audits_literal":true,"original_source_reentry":false,"current_parent_must_pass_before_child_entry":true,"copied_parent_assumption":false,"current_source_peer":{"bytes":10012,"sha256":"f2f3532cdaa795555a2b8fd93ba92d58ab3037996f1f089e221a37867c5cb760","git_blob":"e8b775f636a2208be6db2abba262a85e22c67ae9"}},{"kind":"FRESH_REVIEWED_SAME_MODULE_SOURCE_REPAIR_REQUIRES_SAME_RUN_FULL_PASS","module":"P196.OriginalCountObserver.RawPrefixProjection","original_target_index":3,"current_target_index":2,"original_source":{"bytes":15106,"sha256":"e9ac88fa4fe3915dcc13d430cd00569610a7c26d0b275fa75df5080820c0e6f7","git_blob":"595341b060a99fa758a1d9ccd1f08f0e79ccc003"},"selected_source":{"bytes":15270,"sha256":"7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8","git_blob":"ebc1388c7ac2776911ea7f8224180d89d18bf9fb"},"delta":{"bytes":2766,"sha256":"2b130affa143345baba4a0dc552ddc90b01ff3364ef1de624dc7b4778407a1dd","git_blob":"5002114f5e4a0665c187d2153cd333d1de0766ae"},"delta_pin_key":"selected_projection_delta","all_public_statements_imports_and_audits_literal":true,"original_source_reentry":false,"current_parent_must_pass_before_child_entry":true,"copied_parent_assumption":false,"current_source_peer":{"bytes":8280,"sha256":"482933c813084413922d0c32b711bd83420a11cb227bf3c37992101ea4571949","git_blob":"fe25ad0a132131802f8f089dd1c53a8e64d50ee4"}}],"original_accepted_parent_overlays":[{"module":"P196.OriginalCountObserver.FixedDepthTwoBase","source":{"bytes":80732,"sha256":"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25","git_blob":"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"},"object":{"bytes":10125696,"sha256":"957e4490cb8adbe567dbc15836a3fdf9677cc15874ea77d3550f99c1cdb71a73","git_blob":"c5631b30a3d4e70335f256831aae951725ce3140"},"imports":["P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA"],"original_target_index":2,"original_receipt":{"bytes":108479,"sha256":"66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7","git_blob":"85c58868786132c25f2b0c821902bd7820fd2c9b"}},{"module":"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction","source":{"bytes":10488,"sha256":"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d","git_blob":"8610cc84df29e818dbf7169ff52bf5093696adf1"},"object":{"bytes":426408,"sha256":"da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be","git_blob":"6f138d29e306b10a1a5e416f5945fd0877570d18"},"imports":["P196.Agent107FoldedTransducer.Agent107TransducerDefs"],"original_target_index":5,"original_receipt":{"bytes":40354,"sha256":"af6b87e3410b13625343524b4ad5797fd0f9eb6416c38625488e1f6d6d236155","git_blob":"816f76d34d6667324c2bd916462c8c51f78bfec9"}}]}''')
    require(same(policy, expected_policy) and same(M["zero_entry_continuation_policy"], policy),
            "the complete reviewed policy or frozen policy differs")
    pins = policy["pins"]
    require(len(pins) == 25, "the twenty-five original text inputs differ")
    values, raw_values = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, "Original SIX controller")
        else:
            value, raw = pinned_json(pin, "Original SIX zero-entry " + name)
            values[name] = json.loads(raw)
        raw_values[name] = raw
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    custody, terminal = values["original_admission_custody"], values["terminal_metadata"]
    adoption, frames = values["adoption"], values["frame_index"]
    old_run, old_job, old_head = "53192185183", 164719864448, "63bde8be6331babdc23a702813b3567f464e534c"
    source_ids = [
        "52a20d0ab91c4eaf509007603a416f1876ab014e",
        "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4",
        "595341b060a99fa758a1d9ccd1f08f0e79ccc003",
        "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c",
        "8610cc84df29e818dbf7169ff52bf5093696adf1",
        "bb74ce90df3360b483ac3db167bcdabd4175ba3e",
    ]
    selected_ids = [
        "48e519de0dbdbcdeb43144a855bc56de75e0bb3e",
        "ebc1388c7ac2776911ea7f8224180d89d18bf9fb",
        source_ids[3], source_ids[5],
    ]
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and len(TARGETS) == 4 and len(TARGET_SPECS) == 4
            and list(TARGET_SOURCES) == selected_ids
            and tuple(CONTINUED_SOURCES) == (source_ids[3], source_ids[5])
            and policy["continued_target_indices"] == [3, 4] and policy["fresh_target_indices"] == [1, 2]
            and policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0,
            "only the exact two fresh repairs and original4/current3 plus original6/current4 are permitted")
    require(policy["original_binding_schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            and policy["current_binding_schema"] == "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"
            and policy["current_admission_schema"] == "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            and policy["continuation_entry_schema"] == "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
            and policy["continuation_receipt_schema"] == "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1"
            and GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
            and CONTINUATION_PREFIX == policy["continuation_entry_prefix"],
            "the established first-entry schemas or paths changed")
    contracts = policy["source_contracts"]
    require(len(contracts) == 2
            and [c["source"]["git_blob"] for c in contracts] == [source_ids[3], source_ids[5]]
            and all(type(c["original_target_index"]) is int and type(c["current_target_index"]) is int for c in contracts)
            and [c["original_target_index"] for c in contracts] == [4, 6]
            and [c["current_target_index"] for c in contracts] == [3, 4],
            "the exact two continuation subjects or either index changed")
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
            and original["source_selection"]["source_count"] == 6
            and len(old_catalog["sources"]) == 6
            and [t["source_identity"]["git_blob"] for t in old_catalog["sources"]] == source_ids
            and original["provider_policy"]["count"] == 15,
            "the original frozen runtime, source order or copied context differs")
    old_rows = old_providers["accepted_pairs"] + old_providers["compiled_proof_providers"]
    current_rows = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]
    require(old_providers["count"] == 15 and len(old_providers["accepted_pairs"]) == 12
            and len(old_providers["compiled_proof_providers"]) == 3
            and old_providers["native_inline_providers"] == [] and old_providers["donors"] == []
            and old_providers["topological_order"] == [v["module"] for v in old_rows]
            and PROVIDERS["count"] == 17 and len(PROVIDERS["accepted_pairs"]) == 12
            and len(PROVIDERS["compiled_proof_providers"]) == 5
            and PROVIDERS["native_inline_providers"] == [] and PROVIDERS["donors"] == []
            and same(PROVIDERS["accepted_pairs"], old_providers["accepted_pairs"])
            and same(PROVIDERS["compiled_proof_providers"][:3], old_providers["compiled_proof_providers"])
            and PROVIDERS["topological_order"] == [v["module"] for v in current_rows]
            and len({v["module"] for v in current_rows}) == 17
            and PROVIDERS["required_union"] == 17 and PROVIDERS["unused_providers"] == 0
            and same(policy["current_copy_base"], pins["original_provider_catalog"])
            and same(M["source_catalog"], policy["current_source_catalog"])
            and policy["current_context_count"] == 17 and policy["current_donor_count"] == 0
            and policy["current_required_count"] == 17 and policy["current_unused_count"] == 0,
            "the literal original fifteen rows or exact current seventeen/zero-donor boundary differs")
    require(len(policy["original_accepted_parent_overlays"]) == 2,
            "the two original accepted-copy qualifications differ")
    for provider, spec in zip(PROVIDERS["compiled_proof_providers"][3:], policy["original_accepted_parent_overlays"]):
        require(provider["module"] == spec["module"]
                and same(provider["source"], spec["source"]) and same(provider["object"], spec["object"])
                and provider["imports"] == spec["imports"]
                and provider["status"] == "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY"
                and same(provider["qualified_receipt"], spec["original_receipt"])
                and same(provider["root_adoption"], pins["adoption"]),
                "a new copied row is not the exact original accepted source/object/receipt")
    # Object transport and installation remain the separately validated copy gate.
    # This helper neither downloads a payload nor grants credit from transport.

    overlays = policy["selected_parent_overlays"]
    require(len(overlays) == 2
            and [o["original_target_index"] for o in overlays] == [1, 3]
            and [o["current_target_index"] for o in overlays] == [1, 2],
            "the two reviewed same-module replacement mappings differ")
    for overlay in overlays:
        parent = TARGETS[overlay["current_target_index"] - 1]
        parent_spec = TARGET_SPECS[overlay["current_target_index"] - 1]
        old_parent = old_catalog["sources"][overlay["original_target_index"] - 1]
        require(overlay["kind"] == "FRESH_REVIEWED_SAME_MODULE_SOURCE_REPAIR_REQUIRES_SAME_RUN_FULL_PASS"
                and overlay["all_public_statements_imports_and_audits_literal"] is True
                and overlay["original_source_reentry"] is False
                and overlay["current_parent_must_pass_before_child_entry"] is True
                and overlay["copied_parent_assumption"] is False
                and same(overlay["original_source"], old_parent["source_identity"])
                and same(overlay["selected_source"], parent["source"])
                and same(parent_spec["source"], parent["source"])
                and parent["module"] == old_parent["module"] == overlay["module"]
                and parent["imports"] == old_parent["imports"]
                and parent["audits"] == old_parent["exact_ordered_audit_names"]
                and parent["imported_audits"] == old_parent["exact_ordered_imported_audit_names"]
                and parent["verification_scope"] == old_parent["verification_scope"]
                and parent["proof_claim"] == old_parent["proof_claim"]
                and parent["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
                and parent["module"] not in {v["module"] for v in current_rows}
                and overlay["original_source"]["git_blob"] in EXCLUDED_PRIOR_SOURCES
                and parent["source"]["git_blob"] not in EXCLUDED_PRIOR_SOURCES
                and same(parent["source_review"]["PEER"], overlay["current_source_peer"])
                and same(parent["source_review"]["DELTA"], overlay["delta"]),
                "a fresh repair changed source contracts, qualification or original consumed-source exclusion")
        checked(parent["source_utf8"].encode(), overlay["selected_source"], "Selected fresh repair source")
        delta_key = overlay["delta_pin_key"]
        delta = values[delta_key]
        require(same(overlay["delta"], pins[delta_key])
                and delta["forward_exact"] is True and delta["inverse_exact"] is True,
                "the exact measured repair delta differs")
        old_text, new_text = old_parent["full_source_utf8"], parent["source_utf8"]
        require(all(ord(c) <= 0xffff for c in old_text + new_text),
                "the recorded UTF16 offsets cannot be reused as Python indices")
        if delta_key == "selected_weighted_delta":
            require(same(identity_fields(delta["old_source"]), overlay["original_source"])
                    and same(identity_fields(delta["selected_source"]), overlay["selected_source"])
                    and delta["module"] == parent["module"]
                    and same(delta["original_receipt"], pins["original_failed_weighted_receipt"])
                    and same(delta["original_stdout"], values["original_failed_weighted_receipt"]["stages"]["compile"]["stdout_identity"])
                    and len(delta["spans"]) == 8,
                    "the eight-span weighted proof repair or measured evidence differs")
            spans = [(s["offset"], s["old"], s["new"], s["new_offset"]) for s in delta["spans"]]
        elif delta_key == "selected_projection_delta":
            require(same(delta["original"], overlay["original_source"])
                    and same(delta["selected"], overlay["selected_source"])
                    and same(delta["original_evidence"]["receipt"], pins["original_failed_projection_receipt"])
                    and same(delta["original_evidence"]["stdout"], values["original_failed_projection_receipt"]["stages"]["compile"]["stdout_identity"])
                    and delta["source_changes"] == 2 and len(delta["spans"]) == 2,
                    "the two-span typed projection repair or measured evidence differs")
            spans, shift = [], 0
            for span in delta["spans"]:
                start, before, after = span["original_start_utf16"], span["before"], span["after"]
                require(type(start) is int and len(old_text[:start].encode()) == span["original_start_utf8"],
                        "a typed projection byte/UTF16 offset differs")
                checked(before.encode(), span["before_identity"], "Original projection span")
                checked(after.encode(), span["after_identity"], "Selected projection span")
                spans.append((start, before, after, start + shift))
                shift += len(after) - len(before)
        else:
            raise RuntimeError("Unreviewed measured repair delta")
        require(spans == sorted(spans, key=lambda s: s[0])
                and all(type(s[0]) is int and type(s[3]) is int for s in spans)
                and all(0 <= start <= len(old_text) and old_text[start:start + len(before)] == before
                        and new_text[new_start:new_start + len(after)] == after
                        for start, before, after, new_start in spans)
                and all(spans[i][0] + len(spans[i][1]) <= spans[i + 1][0]
                        and spans[i][3] + len(spans[i][2]) <= spans[i + 1][3]
                        for i in range(len(spans) - 1)),
                "the exact nonoverlapping measured proof spans differ")
        rebuilt, restored = old_text, new_text
        for start, before, after, new_start in reversed(spans):
            rebuilt = rebuilt[:start] + after + rebuilt[start + len(before):]
            restored = restored[:new_start] + before + restored[new_start + len(after):]
        require(rebuilt == new_text and restored == old_text,
                "the full measured proof repair does not reproduce both exact source texts")

    current_plans, actual_edges = {}, []
    for index, target in enumerate(TARGETS, 1):
        plan = direct_dependency_plan(target)
        current_plans[index] = plan
        for item in plan:
            if item["kind"] == "PLANNED_EARLIER_FRESH_TARGET":
                require(type(item["target_index"]) is int and item["target_index"] < index
                        and item["required_status"] == "REQUIRE_FULL_PASS"
                        and item["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
                        and "object" not in item,
                        "a planned same-run dependency received premature object credit")
                actual_edges.append({"consumer_index": index, "provider_index": item["target_index"],
                                     "module": item["module"], "source": item["source"],
                                     "required_status": "REQUIRE_FULL_PASS"})
            else:
                require(item["kind"] == "COPIED_EXACT_PROVIDER",
                        "an unexpected current dependency kind appeared")
    require(same(actual_edges, policy["current_same_run_edges"])
            and [(e["consumer_index"], e["provider_index"]) for e in actual_edges] == [(3, 2), (4, 1), (4, 3)]
            and all(same(current_plans[c["current_target_index"]], c["current_dependency_plan"]) for c in contracts),
            "the complete current dependency plans or selected-edge set differ")
    # Preflight binds plans only. The unchanged reserve_original resolves them
    # before local intent; unchanged revalidate_continuation_before_process
    # resolves them again before every continued-target native process.

    raw_controller = ZERO_ENTRY_CONTROLLER_BYTES
    require(set(policy["original_entry_invariant_functions"]) == {
        "run_cohort", "record_unentered", "finish_unentered", "check_target", "reserve_original", "main"},
        "the original six control-flow witnesses differ")
    for name, span in policy["original_entry_invariant_functions"].items():
        start, end = span["start_utf8"], span["end_utf8"]
        require(type(start) is int and type(end) is int and 0 <= start < end <= len(raw_controller),
                "an original control-flow byte span is invalid")
        fragment = raw_controller[start:end]
        checked(fragment, span["identity"], "Original SIX entry invariant " + name)
        require(fragment.startswith(("def " + name + "(").encode()),
                "an original control-flow span does not begin at its named definition")
    text = raw_controller.decode("utf-8")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
            and text.count("        run_cohort(lean, checker, env)\n") == 1
            and text.count("        await_root_bindings()\n") == 1,
            "the original synchronous sole-entry path differs")

    run, jobs, artifacts = terminal["run"]["data"], terminal["jobs"]["data"], terminal["artifacts"]["data"]
    for key in ("run", "jobs", "artifacts"):
        require(same(json.loads(captured_text(terminal[key]["response"], "terminal " + key)), terminal[key]["data"])
                and same(json.loads(terminal[key]["raw"]), terminal[key]["data"]),
                "the complete original terminal " + key + " response differs")
    require(same(terminal["saved_original_log"], policy["original_log"])
            and terminal["endpoint_consumed"] is True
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
            and artifacts["total_count"] == policy["original_artifact_count"] == 12
            and len(artifacts["artifacts"]) == 12,
            "the original terminal run, sole job or twelve artifacts differ")
    preentry = values["original_preentry"]
    require(preentry["activation"] == old_head
            and same(custody["preentry"], pins["original_preentry"])
            and custody["schema"] == "ROOT361_SIX_ORIGINAL_ADMISSION_CUSTODY_V1"
            and same(custody["admission"], pins["original_admission"])
            and same(custody["original_creation_custodies"], [
                pins["original_target_" + str(i) + "_custody"] for i in range(1, 7)])
            and custody["update"].get("isError") is False
            and same(custody["update"]["structuredContent"], {"id": policy["original_owner_anchor"]}),
            "the complete original preentry/admission custody differs")
    owner = json.loads(captured_text(custody["readback"], "original owner"))
    require(type(owner["id"]) is int and owner["id"] == policy["original_owner_anchor"]
            and isinstance(owner["body"], str),
            "the original full owner readback differs")
    admission = values["original_admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and admission["schema"] == policy["original_admission_schema"]
            and admission["repository"] == REPO and type(admission["run_id"]) is str
            and admission["run_id"] == old_run and type(admission["run_attempt"]) is int
            and admission["run_attempt"] == 1 and admission["head"] == old_head
            and same(admission["manifest"], pins["original_manifest"])
            and len(admission["entries"]) == 6,
            "the exact original seven-field admission differs")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    require(begin == "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
            and end == "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
            and owner["body"].count(begin) == 1 and owner["body"].count(end) == 1
            and owner["body"].index(begin) < owner["body"].index(end),
            "the original owner admission markers differ")
    inner = owner["body"][owner["body"].index(begin) + len(begin):owner["body"].index(end)]
    require(inner == "\n" + raw_values["original_admission"].decode("utf-8")
            and same(json.loads(inner), admission),
            "the complete original admission is not the same literal object in the owner readback")

    statuses = [
        "COMPILE_OR_INLINE_AUDIT_REJECTED", "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
        "COMPILE_OR_INLINE_AUDIT_REJECTED", "UNENTERED_BLOCKED",
        "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS", "UNENTERED_BLOCKED",
    ]
    require(summary["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"
            and type(summary["run_id"]) is str and summary["run_id"] == old_run
            and summary["head"] == old_head and summary["branch"] == BRANCH
            and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            and len(summary["targets"]) == 6
            and [r["status"] for r in summary["targets"]] == statuses
            and all(type(r["invocations"]) is int for r in summary["targets"])
            and [r["invocations"] for r in summary["targets"]] == [1, 1, 1, 0, 1, 0]
            and [r["source"]["git_blob"] for r in summary["targets"]] == source_ids
            and summary["usable_provider_count"] == 17
            and summary["artifact_count"] == policy["original_controller_artifacts"] == 11
            and summary["verified_public_theorem_audits"] == policy["original_verified_audits"] == 5
            and summary["accepted_provider_compiles"] == 0 and summary["accepted_provider_replays"] == 0
            and summary["repository_api_mutations"] == 0 and summary["repository_checkpoint_operations"] == 0
            and summary["source_entry_claims_for_blocked_targets"] == 0
            and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
            and summary["audit_probe"]["project_source_entries"] == 0,
            "the original two rejection/two PASS/two zero-entry partition differs")
    require(adoption["schema"] == "ROOT361_NATIVE_SIX_PARTIAL_ADOPTION_V1"
            and adoption["status"] == "ADOPT_TWO_FULL_PASS_PRESERVE_TWO_REJECTIONS_TWO_UNENTERED"
            and type(adoption["run_id"]) is int and adoption["run_id"] == int(old_run)
            and type(adoption["job_id"]) is int and adoption["job_id"] == old_job
            and adoption["run_attempt"] == 1 and adoption["head"] == old_head
            and same(adoption["manifest"], pins["original_manifest"])
            and same(adoption["original_log"], policy["original_log"])
            and same(adoption["summary"], pins["terminal_summary"])
            and same(adoption["terminal_metadata"], pins["terminal_metadata"])
            and adoption["check_count"] == 55 and len(adoption["checks"]) == 55
            and all(c["passed"] is True for c in adoption["checks"])
            and [v["target"] for v in adoption["adopted"]] == [2, 5]
            and same(adoption["accepted_receipts"], [pins["original_base_receipt"], pins["original_physical_receipt"]])
            and [v["source"]["git_blob"] for v in adoption["rejected"]] == [source_ids[0], source_ids[2]]
            and same([v["receipt"] for v in adoption["rejected"]], [
                pins["original_failed_weighted_receipt"], pins["original_failed_projection_receipt"]])
            and same(adoption["unentered"], [summary["targets"][3], summary["targets"][5]])
            and all(same(c["Root_adoption_outcome"], summary["targets"][c["original_target_index"] - 1])
                    for c in contracts),
            "the complete Root partial adoption differs")
    require(frames["schema"] == "ROOT361_SIX_ORIGINAL_FRAME_INDEX_V1"
            and same(frames["original_log"], policy["original_log"])
            and frames["frame_count"] == policy["original_frame_count"] == 81
            and frames["unique_count"] == policy["original_unique_frames"] == 48
            and len(frames["frames"]) == 48
            and len({f["identity"]["git_blob"] for f in frames["frames"]}) == 48,
            "the complete original frame identity inventory differs")
    frame_by_label = {}
    for frame in frames["frames"]:
        require(isinstance(frame["labels"], list) and len(frame["labels"]) > 0,
                "an original frame has no labels")
        for label in frame["labels"]:
            require(isinstance(label, str) and label not in frame_by_label,
                    "an original frame label is duplicated or malformed")
            frame_by_label[label] = frame["identity"]
    require(len(frame_by_label) == 81
            and [label for label in frame_by_label if label.startswith("source-entry/")] == [
                "source-entry/" + source_ids[i] + ".json" for i in (0, 1, 2, 4)],
            "the original source-entry inventory includes a held source or omits an entered source")
    receipt_keys = {
        0: "original_failed_weighted_receipt", 1: "original_base_receipt",
        2: "original_failed_projection_receipt", 4: "original_physical_receipt",
    }
    require(same(frame_by_label["cohort/final-summary.json"], pins["terminal_summary"]),
            "the original complete summary frame differs")
    for offset, key in receipt_keys.items():
        require(same(frame_by_label["target" + str(offset + 1).zfill(3) + "-complete/receipt.json"], pins[key]),
                "an original entered receipt frame differs")

    initial = {v["module"]: v for v in old_rows}
    selected = {v["module"]: (i + 1, v) for i, v in enumerate(old_catalog["sources"])}
    original_bindings = []
    original_creates = [values["original_target_" + str(i) + "_custody"] for i in range(1, 7)]
    for offset in range(6):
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
        require(same(created["binding"], binding) and same(created["binding_identity"], binding_identity),
                "the embedded original binding or identity differs")
        readback = created["full_file_readback"]
        require(readback.get("isError") is False
                and readback["structuredContent"]["encoding"] == "utf-8"
                and readback["structuredContent"]["sha"] == binding_identity["git_blob"]
                and readback["structuredContent"]["content"] == args["content"],
                "the complete original source-binding readback differs")
        commit = json.loads(captured_text(created["full_commit_response"], "original creation commit"))
        require(same(commit, created["full_creation_commit"]) and commit["sha"] == response["commit_sha"]
                and len(commit["parents"]) == 1
                and commit["parents"][0]["sha"] == policy["original_creation_parents"][source["git_blob"]]
                and created["absence_head"] == policy["original_absence_heads"][source["git_blob"]]
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == path
                and commit["files"][0]["status"] == "added"
                and commit["files"][0]["sha"] == binding_identity["git_blob"],
                "the original supported success is not the exact sole-added commit")
        # Target5 recorded an earlier absence head; preserve both exact originals.
        # Held targets4 and6 must match their actual creation parents.
        if offset in (3, 5):
            require(created["absence_head"] == commit["parents"][0]["sha"],
                    "a held source absence/creation parent differs")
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
            "max_original_compiler_entries": 1, "probe_artifact": policy["original_probe_artifact"],
            "initial_context_artifact": policy["original_context_artifact"], "direct_project_dependency_plan": old_plan,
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

    accepted_objects = {s["original_target_index"] - 1: s for s in policy["original_accepted_parent_overlays"]}
    for offset, key in receipt_keys.items():
        receipt, row, origin = values[key], summary["targets"][offset], original_bindings[offset]
        old_target = old_catalog["sources"][offset]
        require(same(receipt["source"], old_target["source_identity"]) and receipt["module"] == old_target["module"]
                and receipt["exact_source_utf8"] == old_target["full_source_utf8"]
                and type(receipt["source_catalog_index"]) is int and receipt["source_catalog_index"] == offset
                and receipt["source_commit"] == old_head
                and same(receipt["input_manifest"], pins["original_manifest"])
                and same(receipt["source_catalog"], pins["original_source_catalog"])
                and type(receipt["invocations"]) is int and receipt["invocations"] == 1
                and receipt["status"] == row["status"] == statuses[offset]
                and receipt["verification_status"] == statuses[offset]
                and same(receipt["original_entry"], row["original_entry"])
                and receipt["original_entry"]["commit"] == origin["commit"]["sha"]
                and same(receipt["original_entry"]["binding"], origin["binding"])
                and receipt["expected_public_theorem_audits"] == len(old_target["exact_ordered_audit_names"])
                and receipt["expected_imported_axiom_reports"] == len(old_target["exact_ordered_imported_audit_names"])
                and receipt["accepted_provider_compiles"] == 0 and receipt["accepted_provider_replays"] == 0
                and receipt["source_entry_claim_created_by_runner"] is False
                and receipt["root_original_binding_validated"] is True
                and receipt["local_exclusive_intent_created"] is True
                and receipt["compile_preserved_before_checker"] is True
                and receipt["provider_source_objects_unchanged"] is True
                and same(receipt["runtime_integrity_before"], receipt["runtime_integrity_after"])
                and receipt["runtime_integrity_after"]["status"] == "EXACT"
                and same(receipt["source_after"], old_target["source_identity"]),
                "an original entered receipt differs from its exact source, binding or terminal row")
        stage = receipt["stages"]["compile"]
        require(stage["status"] == "COLLECTED" and stage["process_created"] is True
                and type(stage["exit_code"]) is int and stage["wall_timeout"] is False
                and stage["label"] == "target" + str(offset + 1).zfill(3) + "-compile"
                and stage["argv"][1:3] == ["-j1", "-o"]
                and stage["argv"][-1] == old_target["module"].replace(".", "/") + ".lean",
                "the original strict compile process descriptor differs")
        for name, observed in receipt["stages"].items():
            checked(observed["stdout"].encode(), observed["stdout_identity"], "Original " + key + " " + name + " stdout")
            checked(observed["stderr"].encode(), observed["stderr_identity"], "Original " + key + " " + name + " stderr")
        checked((json.dumps(receipt["original_entry"], ensure_ascii=False, indent=2) + "\n").encode(),
                frame_by_label["source-entry/" + source_ids[offset] + ".json"],
                "Original local entry frame " + str(offset + 1))
        if offset in (0, 2):
            require(set(receipt["stages"]) == {"compile"} and stage["exit_code"] == 1
                    and receipt["inline_axiom_audit"]["passed"] is False
                    and receipt.get("object") is None and "imported_axiom_audit" not in receipt
                    and source_ids[offset] in EXCLUDED_PRIOR_SOURCES,
                    "a consumed strict rejection acquired accepted object or imported-audit credit")
            rejected = adoption["rejected"][0 if offset == 0 else 1]
            require(same(rejected["compiler_stdout"], stage["stdout_identity"]),
                    "the adopted original rejected stdout differs")
        else:
            spec = accepted_objects[offset]
            require(set(receipt["stages"]) == {"compile", "official_checker", "imported_axiom_audit"}
                    and all(s["status"] == "COLLECTED" and s["process_created"] is True
                            and type(s["exit_code"]) is int and s["exit_code"] == 0
                            and s["wall_timeout"] is False for s in receipt["stages"].values())
                    and receipt["stages"]["official_checker"]["argv"][-2:] == ["-v", old_target["module"]]
                    and same(receipt["object"], spec["object"])
                    and len(receipt["object_versions"]) == 1
                    and receipt["object_versions"][0]["stage"] == "compile"
                    and same(receipt["object_versions"][0]["identity"], spec["object"])
                    and same(pins[key], spec["original_receipt"])
                    and receipt["inline_axiom_audit"]["passed"] is True
                    and receipt["imported_axiom_audit"]["passed"] is True
                    and receipt["imported_audit_source_utf8"] == old_target["imported_audit_source_utf8"],
                    "an original copied parent lacks its exact three-gate same-object PASS")
            for report_name, expected_names in (
                    ("inline_axiom_audit", old_target["exact_ordered_audit_names"]),
                    ("imported_axiom_audit", old_target["exact_ordered_imported_audit_names"])):
                report = receipt[report_name]
                require(report["expected"] == expected_names
                        and [v["name"] for v in report["reports"]] == expected_names
                        and all(set(v["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
                                for v in report["reports"]),
                        "an original accepted ordered audit or axiom set differs")
            adopted = adoption["adopted"][0 if offset == 1 else 1]
            require(adopted["target"] == offset + 1 and adopted["module"] == old_target["module"]
                    and same(adopted["source"], receipt["source"]) and same(adopted["object"], receipt["object"])
                    and adopted["audits"] == old_target["exact_ordered_audit_names"]
                    and adopted["status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
                    and same(adopted["compile_carrier"], receipt["compile_carrier"])
                    and same(adopted["final_carrier"], receipt["final_carrier"]),
                    "an adopted source/object/audit/carrier tuple differs")

    carriers = [summary["audit_probe"]["carrier"], summary["initial_context_carrier"]]
    for key in receipt_keys.values():
        carriers.extend([values[key]["compile_carrier"], values[key]["final_carrier"]])
    carriers.append(summary["final_evidence_carrier"])
    require(len(carriers) == 11 and len({c["artifact_id"] for c in carriers}) == 11
            and carriers[0]["artifact_id"] == policy["original_probe_artifact"] == 18423196096
            and carriers[1]["artifact_id"] == policy["original_context_artifact"] == 18422731505
            and carriers[-1]["artifact_id"] == 18423576044,
            "the original eleven carrier identities differ")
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
    require(len(fallback) == 1 and fallback[0]["id"] == 18422507565
            and fallback[0]["name"] == "original196-full-depth-two-collision-six-source-current15-artifact-only-53192185183-1-fallback"
            and type(fallback[0]["workflow_run"]["id"]) is int
            and fallback[0]["workflow_run"]["id"] == int(old_run)
            and fallback[0]["workflow_run"]["head_sha"] == old_head,
            "the sole original fallback metadata differs")

    validated = {}
    for contract in contracts:
        old_index, current_index = contract["original_target_index"], contract["current_target_index"]
        row, origin = summary["targets"][old_index - 1], original_bindings[old_index - 1]
        target, spec = TARGETS[current_index - 1], TARGET_SPECS[current_index - 1]
        old_target = old_catalog["sources"][old_index - 1]
        source, module = contract["source"], contract["module"]
        old_plan = contract["original_dependency_plan"]
        expected_blocked = [p["module"] for p in old_plan
                            if p["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
                            and summary["targets"][p["target_index"] - 1]["status"] != "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"]
        current_plan = current_plans[current_index]
        require(same(row, contract["original_summary_row"])
                and type(row["invocations"]) is int and row["invocations"] == 0
                and row["status"] == "UNENTERED_BLOCKED" and row["verification_status"] is None
                and row["original_entry"] is None
                and not any(k in row for k in ("stages", "object", "object_versions", "compile_carrier", "final_carrier"))
                and row["blocked_by"] == expected_blocked and len(expected_blocked) > 0
                and same(row["source"], source) and row["module"] == module
                and contract["original_native_entries"] == 0 and contract["maximum_total_source_native_entries"] == 1
                and contract["recursive_continuation"] is False,
                "a held source is not its exact original zero-entry row")
        require(same(target["source"], source) and same(spec["source"], source)
                and same(old_target["source_identity"], source)
                and target["module"] == module == old_target["module"]
                and target["imports"] == contract["imports"] == old_target["imports"]
                and target["source_utf8"] == old_target["full_source_utf8"]
                and target["audits"] == contract["ordered_audits"] == old_target["exact_ordered_audit_names"]
                and target["imported_audits"] == old_target["exact_ordered_imported_audit_names"]
                and target["verification_scope"] == contract["verification_scope"] == old_target["verification_scope"]
                and target["proof_claim"] == contract["proof_claim"] == old_target["proof_claim"]
                and target["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                and row["expected_public_theorem_audits"] == len(target["audits"])
                and row["expected_imported_axiom_reports"] == len(target["imported_audits"])
                and source["git_blob"] not in EXCLUDED_PRIOR_SOURCES,
                "a current continued Lean source, imports, audits or source-entry kind changed")
        checked(target["source_utf8"].encode(), source, "Unchanged original continuation source")
        binding_key, creation_key = contract["original_binding_pin_key"], contract["original_creation_pin_key"]
        require(creation_key == "original_target_" + str(old_index) + "_custody"
                and contract["original_global_path"] == GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
                and contract["proposed_once_only_continuation_path"] == CONTINUATION_PREFIX + "/" + source["git_blob"] + ".json"
                and same(contract["original_summary_record"], {
                    "container": pins["terminal_summary"], "json_pointer": "/targets/" + str(old_index - 1),
                    "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"})
                and same(origin["binding_identity"], contract["original_binding_identity"])
                and same(origin["binding_identity"], pins[binding_key])
                and origin["commit"]["sha"] == contract["original_binding_commit"]
                and origin["commit"]["parents"][0]["sha"] == contract["original_binding_parent"]
                and origin["path"] == contract["original_global_path"]
                and origin["args"]["content"] == contract["original_binding_full_utf8"]
                and raw_values[binding_key].decode("utf-8") == origin["args"]["content"]
                and same(values[binding_key], origin["binding"])
                and same(origin["binding"]["direct_project_dependency_plan"], old_plan)
                and same(origin["admission_entry"], contract["original_admission_entry"])
                and same(current_plan, contract["current_dependency_plan"]),
                "the original held file, complete contents, creation, old plan or current plan differs")

        commit, files = origin["commit"], origin["commit"]["files"]
        validated[source["git_blob"]] = {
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
                "container": pins[creation_key],
                "original_create_file_success_container": pins[creation_key]},
            "original_owner_admission": admission,
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
            "original_binding_run_id_preserved_as_string": True,
            "original_failure_status_preserved": True, "current_dependency_plan": current_plan,
            "recursive_continuation": False,
        }
    require(set(validated) == set(CONTINUED_SOURCES) and len(validated) == 2
            and all(len(v) == 25 for v in validated.values()),
            "the established continuation source set or25-field authority shape differs")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated


