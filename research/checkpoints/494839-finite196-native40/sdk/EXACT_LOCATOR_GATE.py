    # Exact additive Nat.succ owner locator; the frozen Strip API and SDK remain literal.
    strip_qualification40 = json.loads(get_blob(json.loads("{\"git_blob\":\"5f5ad5f0285756bc700099a30585aae69e2cabe2\",\"bytes\":7224,\"sha256\":\"5c3f0d22d0bb83e52ab9c587e7954f6ea4e96c158488414c9e9eb299f440e981\"}")))
    strip_sdk40 = json.loads(get_blob(json.loads("{\"git_blob\":\"0e5eff2e2d1843513b6e2b3400d7caf210fc78ae\",\"bytes\":658209,\"sha256\":\"ac2bb1485a7f2165b989623c2fde4f4c18c12e979acc80e383c55f88692c02a0\"}")))
    strip_owner40 = get_blob(json.loads("{\"git_blob\":\"1ec8c437524df1895fb9df8b53964409934d987a\",\"bytes\":206229,\"sha256\":\"8a8aa790a4be65e5c8987b7d87eab3102af62ad812cc341c1b452341f740cd5c\"}"))
    strip_owner_audit40 = json.loads(get_blob(json.loads("{\"git_blob\":\"dc37c485cd1c3b58699aafcd338b2b253db1cb69\",\"bytes\":69351,\"sha256\":\"8396b257fbf558ed0729baac7f103b304e6c48cb867571479bbed96b57697b4e\"}")))
    require(m["current_generated_SDK_qualification"] == json.loads("{\"git_blob\":\"5f5ad5f0285756bc700099a30585aae69e2cabe2\",\"bytes\":7224,\"sha256\":\"5c3f0d22d0bb83e52ab9c587e7954f6ea4e96c158488414c9e9eb299f440e981\"}") and
        m["current_generated_SDK_owner_audit"] == json.loads("{\"git_blob\":\"dc37c485cd1c3b58699aafcd338b2b253db1cb69\",\"bytes\":69351,\"sha256\":\"8396b257fbf558ed0729baac7f103b304e6c48cb867571479bbed96b57697b4e\"}") and
        strip_qualification40["status"] == "EXACT_ADDITIVE_GENERATED_OWNER_SELECTOR_CORRECTION" and
        strip_qualification40["subject"] == json.loads("{\"module\":\"P196.OriginalMotifScalarPrefixStrip\",\"source\":{\"git_blob\":\"17453a16a2ebfcb0e686eda6e6474b6b4d99ab68\",\"bytes\":23188,\"sha256\":\"9230d388f31136fa1931f5330f271a4f07694ef707e38ac49a1bbc1341cec511\"},\"driver\":{\"git_blob\":\"f732a14454c5dcd7323f11af415de20d546b3d88\",\"bytes\":3814,\"sha256\":\"31419da23c9a347a35dbe27dddfa1959e6cf5f18569db18598098563d46f11e1\"},\"API\":{\"git_blob\":\"07e53c07d7f4ad043e08f21202abdfd4bc2d703d\",\"bytes\":187850,\"sha256\":\"7bb8d8283d72af9b576a7a2d3532d0dc41558cc8c7cef3f89c052d1caa78fbad\"},\"peer\":{\"git_blob\":\"777847e5b67d22d5b242b08a31218d4fb714c9cb\",\"bytes\":3933,\"sha256\":\"f254ab426f2b8038e723d8c02f0a76263b6dd17ccbf922c56f6c14309f18e65d\"}}") and
        strip_qualification40["historical_SDK_document"] == json.loads("{\"git_blob\":\"0e5eff2e2d1843513b6e2b3400d7caf210fc78ae\",\"bytes\":658209,\"sha256\":\"ac2bb1485a7f2165b989623c2fde4f4c18c12e979acc80e383c55f88692c02a0\"}"),
        "Current Strip SDK locator qualification binds the exact unchanged source driver API peer")
    require(strip_sdk40["generated_declaration_bindings"][3] == strip_qualification40["before_binding"] and
        strip_sdk40["generated_declaration_bindings"][3]["name"] == "Nat.succ" and
        strip_sdk40["generated_declaration_bindings"][3]["contract_index"] == 9 and
        strip_sdk40["contracts"][9]["qualified_name"] == "List.length_pos_iff",
        "Historical SDK selector finding is preserved exactly")
    strip_corrected_binding40 = dict(strip_sdk40["generated_declaration_bindings"][3])
    strip_corrected_binding40["contract_index"] = 13
    require(strip_corrected_binding40 == strip_qualification40["corrected_binding"] and
        strip_sdk40["contracts"][13] == strip_qualification40["exact_unchanged_owner_contract"] and
        strip_sdk40["contracts"][13]["name"] == strip_corrected_binding40["owner"] == "Nat" and
        strip_sdk40["contracts"][13]["source"] == strip_corrected_binding40["source"] == json.loads("{\"git_blob\":\"1ec8c437524df1895fb9df8b53964409934d987a\",\"bytes\":206229,\"sha256\":\"8a8aa790a4be65e5c8987b7d87eab3102af62ad812cc341c1b452341f740cd5c\"}"),
        "Only the generated-owner array locator changes to exact Nat contract13")
    strip_owner_contract40 = strip_sdk40["contracts"][13]
    require(strip_owner40[strip_owner_contract40["source_start_byte"]:strip_owner_contract40["source_end_byte"]].decode("utf-8") == strip_owner_contract40["full_declaration"],
        "Complete official Nat owner byte extent remains exact")
    check(strip_owner_contract40["full_declaration"].encode("utf-8"), strip_owner_contract40["declaration_identity"],
        "Complete official Nat declaration identity")
    check(strip_owner_contract40["full_header"].encode("utf-8"), strip_owner_contract40["header_identity"],
        "Complete official Nat header identity")
    require(strip_owner_audit40["status"] == "BOUNDED_SELECTOR_AUDIT_CLOSED_WITH_EXACT_STRIP_ADJUNCT" and
        strip_owner_audit40["comparisons"] == 261 and strip_owner_audit40["total_generated_bindings"] == 82 and
        strip_owner_audit40["selector_findings_after_qualification"] == [] and
        strip_qualification40["findings_after_qualification"] == [],
        "All seven current generated owner selectors use the exact qualified locator")

