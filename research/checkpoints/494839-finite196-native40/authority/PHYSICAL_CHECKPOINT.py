    # Exact physical publication of actual208/current1152 and the Native39 ratification.
    authority_readback39 = json.loads(get_blob(m["baseline"]["native39_adoption_checkpoint_readback"]))
    require(authority_readback39["status"] == "ALL_PATHS_MATCH" and authority_readback39["mismatches"] == 0 and
        authority_readback39["commit"] == m["baseline"]["native39_adoption_checkpoint"] == "fb3cb6773aceedc891e05fce494fe2872992a7fb" and
        authority_readback39["tree"] == "93497a27d9876f0c5a01ae2aa96ed56cd4e9261a" and authority_readback39["parent"] == "2d275347b68ac5d5ede38dd249cdd21a793d28d3" and
        authority_readback39["paths"] == len(authority_readback39["checks"]) == 23 and all(x["matched"] is True for x in authority_readback39["checks"]),
        "Actual208 provider/current/adoption/ratification physical checkpoint is exact")
    authority_rows39 = {x["path"]:x for x in authority_readback39["checks"]}
    authority_paths39 = json.loads("{\"ACTUAL208_PROVIDERS.json\":{\"git_blob\":\"5c02bc85ea89d156b13a87a9adda8f4354e00a81\",\"bytes\":1022569,\"sha256\":\"3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44\"},\"CURRENT1152.json\":{\"git_blob\":\"7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e\",\"bytes\":59061,\"sha256\":\"ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103\"},\"ADOPTION.json\":{\"git_blob\":\"8843d99bc6258ca00f6188f90d9ddbd5f164b9b7\",\"bytes\":168480,\"sha256\":\"9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc\"},\"ROOT_RATIFICATION.json\":{\"git_blob\":\"145036d268356df02364348933ddbc81fd285c4a\",\"bytes\":3110,\"sha256\":\"05ff7619a70ef80882446906be8b7533527677b7c34837a8ccaaa42f0e4a6860\"},\"ENTRY.json\":{\"git_blob\":\"b597c7a31f0448337f86b14f45d2128fecf86619\",\"bytes\":1939,\"sha256\":\"23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad\"},\"RECEIPT.json\":{\"git_blob\":\"048989df316e58a1756ade2fd81563e79a0920db\",\"bytes\":2568,\"sha256\":\"06eced9c4d37696b710ca718a5bca2bcc3a7ad66af847287ee38b3b3805f3c76\"},\"POSTCHECK.json\":{\"git_blob\":\"08e643da1e9bc377827f431467da48ddf7ca5812\",\"bytes\":2014,\"sha256\":\"624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442\"}}")
    for authority_path39,authority_pin39 in authority_paths39.items():
        require(authority_rows39["research/checkpoints/494839-finite196-native39/adopter/"+authority_path39]["sha"] == authority_pin39["git_blob"],
            "Exact physically published Native39 authority "+authority_path39)

