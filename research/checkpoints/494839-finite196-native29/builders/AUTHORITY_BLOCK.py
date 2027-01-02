    adoption28 = json.loads(get_blob(m["baseline"]["native28_adoption"]))
    require(adoption28["schema"] == "P196_FINITE196_NATIVE28_ROOT_ADOPTION_V1" and
        adoption28["status"] == "VERIFIED_COMPLETE_NATIVE28_PARTITION" and
        adoption28["origin"] == json.loads(r"""{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}""") and
        adoption28["prior_actual171"] == m["baseline"]["actual171"] and
        adoption28["prior_adoption"] == m["baseline"]["native27_adoption"] and
        adoption28["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption28["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption28["findings"] == [] and adoption28["complete_batch"] is True and
        adoption28["comparisons"] == 817 and
        len(adoption28["source_and_type_admissions"]) == 2 and
        len(adoption28["consumed"]) == 6 and len(adoption28["rejected_sources"]) == 4 and
        adoption28["uninvoked"] == [] and
        adoption28["unresolved_sources"] == adoption28["no_source_entry"] == [] and
        adoption28["original_provider_count"] == 171 and
        adoption28["provider_count_after_admission"] == 173 and
        adoption28["prior_provider_scopes_unchanged"] is True and
        adoption28["provider_recompilations"] == 0 and
        adoption28["new_original_object_bytes"] == 1783392 and
        adoption28["binary_full_readback"] == m["baseline"]["native28_member_readback"],
        "Exact actual Native28 two-admission six-consumed mixed partition")
    require(adoption28["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifSixTwelveAliasSeam","source":{"git_blob":"c1c44b2bbc66334e1d9c197ab8feea5ee9f4b84c","bytes":35974,"sha256":"7b36cea16d0766c420f187022414221ae97973a2a7a1673e6d6e3339d3dd106b"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifSixTwelveAliasPredecessors","source":{"git_blob":"c9eb9ddf6b9bd02b2ec4041dd475eb4f660c1b85","bytes":29707,"sha256":"8c2a564b600c77a13e7584cce7372e901fea622e4a1c335749f0a2d6542e2e4c"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":2,"module":"P196.OriginalMotifNineLongCapProbe","source":{"git_blob":"a5f3e3a1314b54de4ed3019d5c373a7847b8607a","bytes":17345,"sha256":"d8c71530dd23d513a9d9b76f823126b0e8a3d63536578cbf8955bb32a1d74cc1"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":3,"module":"P196.OriginalMotifRightPadding","source":{"git_blob":"9a7409aa62fba779b23b69220bc9e69917a811c8","bytes":12415,"sha256":"a2e15e3263291f861ca9aa3b0ba0e42699632c220693cc731eec7c6f34795e74"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":4,"module":"P196.OriginalMotifScalarGrowthDebt","source":{"git_blob":"613616b29c9dc7ad944b621a1d1eb85c39612791","bytes":16374,"sha256":"7ee255917892d91ae9675b067b260f6ce413fc9f96fd7f6c13fff77306c6352f"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":5,"module":"P196.OriginalMotifScalarSuffixGrowth","source":{"git_blob":"1f68aee102f7a7c3d552bfda2a1feb42135fb7d8","bytes":4069,"sha256":"6190c5a75621d8764d69a487fc6cdb1a4ce006c7f9d78a663e959456f85b4530"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true}]""") and
        adoption28["consumed"] == [row for row in adoption28["source_dispositions"] if row["consumed"] is True] and
        adoption28["rejected_sources"] == adoption28["source_dispositions"][1:5] and
        adoption28["uninvoked"] == [] and
        all(row["admitted"] is False for row in adoption28["rejected_sources"]) and
        [row["index"] for row in adoption28["source_and_type_admissions"]] == [0,5],
        "Two exact source and full-type admissions; four rejected identities consumed; no uninvoked sources")
    expected_scopes28 = json.loads(r"""[{"index":0,"module":"P196.OriginalMotifSixTwelveAliasSeam","source":{"git_blob":"c1c44b2bbc66334e1d9c197ab8feea5ee9f4b84c","bytes":35974,"sha256":"7b36cea16d0766c420f187022414221ae97973a2a7a1673e6d6e3339d3dd106b"},"driver":{"git_blob":"e5d7ed17bc4b0b6117d57d55c66712092856301d","bytes":1417,"sha256":"0591b0308c3cb20c5422650c86ca64233cc242d090f09d1bf7a60e588ba13eab"},"source_API":{"git_blob":"98a1a20306f5f3df04f3afe19314c1040153fe28","bytes":338330,"sha256":"8e6e43c942a30879fb5e6c827800eb7dcddfca3e3108ad51b029c939cf769902"},"source_peer":{"git_blob":"cc9093f3ded7d239f68b1cc89295761245a7bf2f","bytes":4761,"sha256":"17278d92494044ade13d25e972eb2080595961adf4468dcd630719812f11487f"},"imports":["P196.OriginalMotifCarryBudget","P196.OriginalMotifWidthBudget"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias"],"ordered_type_audits":["P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias"],"printed_axioms":[{"declaration":"P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1693712,"git_blob":"177caf316b873a6dda69956304dab1e867dc2476","sha256":"1b78a903aa8d7a1f6ae190943479e38c0e6930266df5f2edd25c54ba6dd9df73"},"object_member":{"path":"source_0/OriginalMotifSixTwelveAliasSeam.olean","pin":{"git_blob":"177caf316b873a6dda69956304dab1e867dc2476","bytes":1693712,"sha256":"1b78a903aa8d7a1f6ae190943479e38c0e6930266df5f2edd25c54ba6dd9df73"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"b9b4e75b23f6413157b13e00e3ccaaf6e234fe1b","bytes":17488,"sha256":"4983ade2fed20b433e35c56c549fcfe155dc3ccf52215ba5f885753762ed07c9"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"cb7ca7ccf1731818cfed86673cb43423b19d7105","bytes":2679,"sha256":"2d825e4acc387320d54c6ae9ec75da17245e459d88d0c49998bc1a69d0fe9587"},"started":{"git_blob":"cc27f76e12713096f4518005ffd8839fc63952a2","bytes":372,"sha256":"f23bc0e0dc8edab92e12548157fbf80bd8eaa811fa3a282725240f4e8c6f6bc3"},"source_receipt":{"git_blob":"849bec176ac0f893769953e19665b8432d0289bf","bytes":1390,"sha256":"20b300838cd167fdda14c7224ad221c6d6e111e9d4aff4f5eb7c242937efeabb"},"qualified_receipt":{"git_blob":"b2213cb79fc281a10efc22b18bf682f9fb50428f","bytes":3506,"sha256":"e97c99a3f3bb1fbc26f7541a3890110fba6d0710c51e6cbd2e8ecabd7fd1fb79"},"source_stdout":{"git_blob":"7783b59dc5e28eec798a61ee3640710eb1ef05cb","bytes":413,"sha256":"0851f08604206f475dc7912243e3ae9c66d653c82a5c73efd4cd5e49918a59bf"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"9bf745562e2f8b99f76f0667da3eb0463d1ebb35","bytes":822,"sha256":"d6824987254b97d80278c963e4d5f657700e28c654deebccda70b7ffcc84f100"},"type_receipt":{"git_blob":"c1a650774a3d00630a7a6d719ce323f9d76094b5","bytes":1505,"sha256":"7cbe66a1b55a8a11d66da550b88ab1e03c9286a86279f2d7d41c2d6a63c4aba5"},"type_stdout":{"git_blob":"ac9d36865e1b0cc7b4921cdba61a12844bf65670","bytes":679,"sha256":"9addbe584a7b90f6a78fcc0d6e36c3525006c896a00d34894261a287d6a21c52"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}},{"index":5,"module":"P196.OriginalMotifScalarSuffixGrowth","source":{"git_blob":"1f68aee102f7a7c3d552bfda2a1feb42135fb7d8","bytes":4069,"sha256":"6190c5a75621d8764d69a487fc6cdb1a4ce006c7f9d78a663e959456f85b4530"},"driver":{"git_blob":"5dd326ecf004f22e181b97859a66174e08763ae3","bytes":862,"sha256":"80b2bb45c45fb5d26b8812b26e58b1ddeef78d8ac3232bdee18d0deb2936b9d8"},"source_API":{"git_blob":"895439c4dd148b11cd8691f58c718a62a70b3e57","bytes":143526,"sha256":"64e2a34bb2a0f254ed0f510dee1c3e11f0e90e09fb258998c5e0b03e5bb577c0"},"source_peer":{"git_blob":"c1c512c917c9fd5da78f131d40616f5a166bb9e3","bytes":7853,"sha256":"fc0bdce39d65c6a3ce42c17d60fccda9fa8494d910b0d3600ce56a6839e15f8c"},"imports":["P196.OriginalMotifCertificate"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifScalarSuffixGrowth.matched_scalar_suffix_can_grow"],"ordered_type_audits":["P196.OriginalMotifScalarSuffixGrowth.matched_scalar_suffix_can_grow"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarSuffixGrowth.matched_scalar_suffix_can_grow","axioms":["propext","Quot.sound"]}],"object":{"bytes":89680,"git_blob":"1031107a09baa451e66db9233b43024074e6e95b","sha256":"ee1b3851b54f0db8d33d852752e93c9466180a39a7a8d11ccebdf4adda8bb352"},"object_member":{"path":"source_5/OriginalMotifScalarSuffixGrowth.olean","pin":{"git_blob":"1031107a09baa451e66db9233b43024074e6e95b","bytes":89680,"sha256":"ee1b3851b54f0db8d33d852752e93c9466180a39a7a8d11ccebdf4adda8bb352"}},"type_object_member":{"path":"source_5_public_types/Audit.olean","pin":{"git_blob":"8c14c52d65c9705a8cd8ec3d78d6934705ab554e","bytes":17336,"sha256":"fe419ea5a8149d9de65ddc0ebc1bdda09c273724b9aaacf3f9be66c1f4ac33fa"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"7519bce2400df3f6ee447f83a146e1225a9dd622","bytes":2634,"sha256":"dfbf938927d26f38f3cb4db14076148699cead98edeba23080f35feb0429bc41"},"started":{"git_blob":"2f84c471745e69a5340701dde16a066c334c79a0","bytes":371,"sha256":"b42cb81c17e2ea87c1951048c8ec03d2d360b1865c80c833e468893f7cad0c7b"},"source_receipt":{"git_blob":"327a3d7434a7318bc5cdf3b45e63e126ba4837af","bytes":1359,"sha256":"85f26bd79b99e1c13268852b38065a52da09d7808cdc9d7e2d7856b7622db072"},"qualified_receipt":{"git_blob":"aec18b9eb19802a519baa4a793e8ea77c6518af0","bytes":3438,"sha256":"408ba86a5b9e797cbdd9d685ea33c24dd031acdf02302433d3cc26fae9445bd0"},"source_stdout":{"git_blob":"a649600d22ffb9e3952cfc79a3af4254426146d3","bytes":111,"sha256":"341e6ece9655bf1b91e475127bbfd4776f247f326f8b84bae5f6765ce69a09d8"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"d18deda464a8a87f5f36a6761ed7072017eb9ab6","bytes":821,"sha256":"17da59cbcca01d2e2919b2dd6f84cdb61caab6918d2a24879976992272aef444"},"type_receipt":{"git_blob":"ed5b4aa6524e70be14a2e77f280d289dcdd74bec","bytes":1473,"sha256":"5722e123a9cdaaef94950110d4fc57fd0a8f2eee56938cb209937445da06b372"},"type_stdout":{"git_blob":"a649600d22ffb9e3952cfc79a3af4254426146d3","bytes":111,"sha256":"341e6ece9655bf1b91e475127bbfd4776f247f326f8b84bae5f6765ce69a09d8"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}}]""")
    scope_fields28 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields28} for row in adoption28["source_and_type_admissions"]] == expected_scopes28 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption28["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption28["source_and_type_admissions"]),
        "Exact module/source/driver/API/peer/import/object/type/audit and whole original receipt provenance")
    require(adoption28["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption28["actual_observer_invocations"] == 1 and adoption28["complete_results"] == 1 and
        adoption28["original_job_log_requests"] == 1 and
        adoption28["prior_native24_observer_execution"] == adoption24["observer_execution"] and
        adoption28["prior_native24_ratification"] == m["baseline"]["native24_ratification"] and
        adoption28["prior_native24_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}}""") and
        adoption28["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption28["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption28["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption28["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adoption28["prior_native24_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}}"""),
        "One current observer; exact prior two completed data evaluations and one distinct result")
    require(adoption28["prior_native27_observer_execution"] == adoption27["observer_execution"] and
        adoption28["prior_native27_ratification"] == m["baseline"]["native27_ratification"] and
        adoption28["prior_native27_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fa89b161b05a75a42dc46076c299c0d6ef900a52","bytes":1950,"sha256":"8ddcd1fabfdb803072c2a0364b037bcd067df9793534ae4d2205781af60d512a"}}""") and
        adoption28["prior_native27_data_adopter_history"]["receipt"] == m["baseline"]["native27_adopter_actual_receipt"] and
        adoption28["prior_native27_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"origin":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}}""") and
        adoption28["prior_native24_data_adopter_history"] == adoption27["prior_native24_data_adopter_history"] and
        adoption28["prior_native25_zero_entry_history"] == adoption27["prior_native25_zero_entry_history"],
        "Exact immediate Native27 history and literal older reset/zero-entry histories")
    for old_history_key, old_history_value in adoption27.items():
        if old_history_key.startswith("prior_native"):
            require(adoption28[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    for prior_n in (23,22,21,20,19,18,17,16):
        require(adoption28["prior_native"+str(prior_n)+"_observer_execution"] ==
                adoption24["prior_native"+str(prior_n)+"_observer_execution"] and
            adoption28["prior_native"+str(prior_n)+"_ratification"] ==
                m["baseline"]["native"+str(prior_n)+"_ratification"],
            "Literal historical observer execution and original ratification "+str(prior_n))
    require(adoption28["prior_native23_publication_history"] == adoption24["prior_native23_publication_history"] and
        adoption28["prior_native16_observer_error_history"] == adoption24["prior_native16_observer_error_history"],
        "Historical publisher2/native1 and observer2/complete1 remain separate")
    zero_history28 = adoption28["prior_native25_zero_entry_history"]
    require(zero_history28 == json.loads(r"""{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false}""") and
        zero_history28["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history28["counts"] == zero25["counts"] and
        zero_history28["execution"] == zero25["execution"] and
        zero_history28["source_dispositions"] == zero25["source_dispositions"] and
        zero_history28["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history28["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Separate immutable Native25 zero-source-entry history without a Native25 adoption")
    current28 = json.loads(get_blob(m["baseline"]["current1099"]))
    ids28 = sorted(set(current27["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption28["consumed"]]))
    require(current28["schema"] == "P196_CURRENT_ORIGINAL1099_CONSUMPTION_V1" and
        current28["status"] == "ROOT_ADOPTED_CURRENT_EXACT1099" and
        current28["prior_context"] == m["baseline"]["current1093"] and current28["prior_count"] == 1093 and
        current28["native28_adoption"] == m["baseline"]["native28_adoption"] and
        current28["native28_observation"] == adoption28["observer_result"] and
        current28["native28_inventory"] == adoption28["inventory"] and
        current28["entered_native28"] == adoption28["consumed"] and
        current28["entered_native28_count"] == 6 and
        current28["native28_uninvoked"] == adoption28["uninvoked"] and
        current28["native28_unresolved"] == current28["native28_no_source_entry"] == [] and
        current28["count"] == CURRENT_CONSUMED_COUNT and
        current28["excluded_source_ids"] == ids28 and len(set(ids28)) == CURRENT_CONSUMED_COUNT,
        "Exact sorted current1099 union of the six actually entered source identities")
    providers29 = json.loads(get_blob(m["baseline"]["actual173"]))
    require(providers29["schema"] == "P196_ACTUAL173_QUALIFIED_PROVIDER_TABLE_V1" and
        providers29["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE28_PARTITION_ADOPTED" and
        providers29["retained_actual171"] == m["baseline"]["actual171"] and
        providers29["adoption"] == m["baseline"]["native28_adoption"] and
        providers29["current1099"] == m["baseline"]["current1099"] and
        providers29["providers"][:171] == providers28["providers"] and
        providers29["providers"][171:] == adoption28["source_and_type_admissions"] and
        len(providers29["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers29["counts"] == json.loads(r"""{"prior_qualified":171,"new_source_and_type_admissions":2,"providers":173,"total_object_bytes":90506944,"new_object_bytes":1783392,"new_public_types":2,"new_ordered_audits":2}""") and
        sum(row["object"]["bytes"] for row in providers29["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers29["binary_full_readback"] ==
            {"prior171":providers28["binary_full_readback"],"native28":adoption28["binary_full_readback"]},
        "First171 complete scopes literal plus two exact source/type-qualified object rows")
    ratification28 = json.loads(get_blob(m["baseline"]["native28_ratification"]))
    require(ratification28["schema"] == "P196_NATIVE28_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification28["status"] == "ROOT_ADOPTED_EXACT_NATIVE28_SOURCE_AND_IMPORTED_TYPES" and
        ratification28["prior"] == {"providers":m["baseline"]["actual171"],"current":m["baseline"]["current1093"],
            "adoption":m["baseline"]["native27_adoption"],"ratification":m["baseline"]["native27_ratification"]} and
        ratification28["adoption"] == m["baseline"]["native28_adoption"] and
        ratification28["providers"] == m["baseline"]["actual173"] and ratification28["current"] == m["baseline"]["current1099"] and
        ratification28["origin"] == adoption28["origin"] and
        ratification28["observation"] == adoption28["observer_result"] and
        ratification28["observer_peer"] == adoption28["observer_peer"] and
        ratification28["member_readback"] == m["baseline"]["native28_member_readback"] and
        ratification28["original_evidence_checkpoint"]["commit"] == adoption28["physical_checkpoint"]["commit"] and
        ratification28["original_evidence_checkpoint_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"] and
        ratification28["counts"] == json.loads(r"""{"providers":173,"consumed":1099,"object_bytes":90506944,"native28_admissions":2,"native28_consumed":6,"native28_rejected":4,"native28_uninvoked":0,"native28_unresolved":0,"new_full_types":2,"new_ordered_audits":2}""") and
        ratification28["admitted"] == adoption28["source_and_type_admissions"] and
        ratification28["rejected_sources"] == adoption28["rejected_sources"] and
        ratification28["uninvoked_sources"] == adoption28["uninvoked"] and
        ratification28["execution"] == json.loads(r"""{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification28["prior_native24_data_adopter_history"] == adoption28["prior_native24_data_adopter_history"] and
        ratification28["prior_native25_zero_entry_history"] == zero_history28,
        "Root actual173 ratification retains exact current counts and distinct prior histories")
    adopter_receipt28 = json.loads(get_blob(m["baseline"]["native28_adopter_actual_receipt"]))
    observer_receipt28 = json.loads(get_blob(m["baseline"]["native28_observer_actual_receipt"]))
    require(adopter_receipt28 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE28_ACTUAL_DATA_ADOPTER_RECEIPT_V1","status":"ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","source":{"git_blob":"5e8f2cb9c5bc00ddceab6dc0170e1c6f5b320cd6","bytes":69292,"sha256":"2d36fd991df3472e12445ee20f77c0430c304f743b44e39da17be8ee01c17572"},"interface":{"git_blob":"c210be88edcbe15f6e60a0d159920fce1deefa7f","bytes":31457,"sha256":"f73fe8fc4a006fb850bc4e3b59bcb261f15be8f950010c64e3f92bcd18a2821f"},"peer":{"git_blob":"bcfd0e19883c1460a7e0924eecf6b26eb21ea02a","bytes":4604,"sha256":"2c4011fd1117c3b26fcb577570154b87e2797ca912fc51dda9ff6d899b7c1d22"},"input":{"git_blob":"fc4192eb5d29b280c6294034edffba7e08b74705","bytes":1673419,"sha256":"654e04ac95002de3d457766615199580ab1143f62ccb183e782ba9efb596bbac"},"result":{"git_blob":"1bd88c1a9cc72cb02a49aba7b35f1fecba7fc9fe","bytes":2054747,"sha256":"b47f26ea32ff4aaf6363e73530ed21bf09de9af39cc59d1d90e4dced43398d96"},"documents":{"adoption":{"git_blob":"f09d7ee1111db9b04831cbc8e6328efc01042000","bytes":65653,"sha256":"24658d4272f9a31689c11b4fa9fffb207d24319a1a711dea855c777036db153e"},"current":{"git_blob":"80b16dea43020d56ec1711d65baa10ecc8f3d09e","bytes":56258,"sha256":"86178a70026869a4d5f3d5893d96849a3c23da5a6bfd3c29f4a03a3a53abde42"},"providers":{"git_blob":"e9c50838094ab1a18ccff0e4dc73d8b3d683d895","bytes":798495,"sha256":"ea57029e61fd7b6cf58a0173c570623b79c562d1e21e4ad904a8bc268c8c138f"}},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0,"root_ratification_pending":true}""") and
        observer_receipt28 == json.loads(r"""{"schema":"P196_NATIVE28_ACTUAL_OBSERVER_RECEIPT_V1","status":"ACTUAL_ORIGINAL_EVIDENCE_OBSERVER_COMPLETED","source":{"git_blob":"85ae1fcbb84d68f4c6d973186b515414be7cf85b","bytes":29366,"sha256":"f5d83e6d37cf2d1ce8f67a90946d6f7a0d70ca0585b11e89fd96ee6279645ecf"},"plan":{"git_blob":"23a3af6fffe88097fc55a0341a3a247e153d2a3e","bytes":302102,"sha256":"2dff3a3f4402c2f23b6f99102e7173e55558fa37a48b7cb7ad293cbdbf92756b"},"input":{"git_blob":"2e886639306dc5fefd8fe165b39b113515bd04ca","bytes":40947,"sha256":"c81bed8fa4f7702cedad73eb30689afb33d72d63810e305d2c4b32af0cd35711"},"result":{"git_blob":"b6960790773d01f76ba25fad87c8abdbd17058c8","bytes":83889,"sha256":"f4f1a2952ad4115d39d1695475d67983da05e4571e1e0f4f575761c35b26b00b"},"source_peer":{"git_blob":"936d4eb7ae523a52ae93d58e35d053923637d01c","bytes":3400,"sha256":"3155d2c1ddf08a77cb5ba97cd10b20b016774ef08a664272fa1943b839374bff"},"custody":{"git_blob":"6a567c6ea409dc7a86c611ff5798abcc908d0845","bytes":3772,"sha256":"025dc977b2aa229f3d55b956dadd79811ae333ec1c01f304ac5b4d9a4d16fdda"},"whole_member_readback":{"git_blob":"6f99d647e067b3b909c89096cf7dfd0ad4d8b08f","bytes":18424,"sha256":"b0f3c5b17afb7ac8bc12d5d5388d6c19b7c99ba5ac3ce4a35e36ac4c022e99b2"},"physical_readback":{"git_blob":"63db9372a1e11b58e70f93f5af100248c603017a","bytes":22277,"sha256":"91a5ff9eec28079df752262588a023f481ebe11213a573e474f6fe08d094dd36"},"actual_observer_invocations":1,"complete_results":1,"actual_adopter_invocations":0,"native_invocations":0,"provider_invocations":0,"original_endpoint_requests":0,"ref_actions":0,"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","comparisons":817,"findings":[]}""") and
        ratification28["adopter_actual_receipt"] == m["baseline"]["native28_adopter_actual_receipt"] and
        ratification28["observer_actual_receipt"] == m["baseline"]["native28_observer_actual_receipt"] and
        ratification28["adopter_peer"] == adopter_receipt28["peer"] and
        adopter_receipt28["documents"] == {"adoption":m["baseline"]["native28_adoption"],
            "current":m["baseline"]["current1099"],"providers":m["baseline"]["actual173"]} and
        observer_receipt28["source"] == adoption28["observer"] and
        observer_receipt28["plan"] == adoption28["observer_plan"] and
        observer_receipt28["source_peer"] == adoption28["observer_peer"] and
        observer_receipt28["input"] == adoption28["observer_input"] and
        observer_receipt28["result"] == adoption28["observer_result"] and
        observer_receipt28["whole_member_readback"] == adoption28["binary_full_readback"] and
        observer_receipt28["custody"] == adoption28["custody"] and
        observer_receipt28["physical_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one pure-data adopter receipt with complete byte custody")
    member_readback28 = json.loads(get_blob(m["baseline"]["native28_member_readback"]))
    custody28 = json.loads(get_blob(m["baseline"]["native28_custody"]))
    require(member_readback28["schema"] == "P196_NATIVE28_WHOLE_MEMBER_READBACK_V1" and
        member_readback28["status"] == "ALL_ORIGINAL_MEMBERS_HASH_MATCHED" and
        member_readback28["file_count"] == len(member_readback28["members"]) == 64 and
        member_readback28["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback28["members"]) == 2348008 and
        member_readback28["utf8_members"] == 60 and member_readback28["binary_members"] == 4 and
        len({x["path"] for x in member_readback28["members"]}) == 64 and
        all(x["matched"] is True for x in member_readback28["members"]) and
        member_readback28["physical_checkpoint"] == ratification28["original_evidence_checkpoint"] and
        member_readback28["physical_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"] and
        custody28["whole_member_readback"] == m["baseline"]["native28_member_readback"] and
        custody28["physical_checkpoint"] == member_readback28["physical_checkpoint"] and
        custody28["physical_readback"] == member_readback28["physical_readback"] and
        custody28["original_job_log_requests"] == 1 and
        adoption28["custody"] == m["baseline"]["native28_custody"],
        "Exact Native28 members/pin/matched custody selectors and all64 complete original byte receipts")
    authority_readback28 = json.loads(get_blob(m["baseline"]["native28_adoption_checkpoint_readback"]))
    require(authority_readback28["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback28["status"] == "ALL_PATHS_MATCH" and
        authority_readback28["commit"] == m["baseline"]["native28_adoption_checkpoint"] and
        authority_readback28["mismatches"] == 0 and
        authority_readback28["paths"] == len(authority_readback28["checks"]) and
        all(x["matched"] is True for x in authority_readback28["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback28["checks"])
            for name in ("actual173","current1099","native28_adoption","native28_ratification","native28_adopter_actual_receipt")),
        "Whole physical CP731 publication of the exact adopted authority")
    require(current28["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1099"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1099 exclusion set")
    providers = providers29["providers"]
