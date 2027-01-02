    # Exact physical publication of actual203, current1146 and Native38 ratification.
    authority_readback38 = json.loads(get_blob(m["baseline"]["native38_adoption_checkpoint_readback"]))
    require(authority_readback38["status"] == "ALL_PATHS_MATCH" and authority_readback38["mismatches"] == 0 and
        authority_readback38["commit"] == m["baseline"]["native38_adoption_checkpoint"] == "ee6f4d294a0c48823374ce05a67e537c81bdd369" and
        authority_readback38["paths"] == len(authority_readback38["checks"]) == 52 and all(x["matched"] is True for x in authority_readback38["checks"]),
        "Actual203 provider/current/adoption/ratification physical checkpoint is exact")
    authority_rows38 = {x["path"]:x for x in authority_readback38["checks"]}
    authority_paths38 = {"ACTUAL203.json":"actual203","CURRENT1146.json":"current1146","ADOPTION.json":"native38_adoption","RATIFICATION.json":"native38_ratification"}
    for authority_path38,authority_role38 in authority_paths38.items():
        require(authority_rows38["research/checkpoints/494839-finite196-native38/adopter/"+authority_path38]["sha"] == m["baseline"][authority_role38]["git_blob"],
            "Exact physically published Native38 authority "+authority_path38)
