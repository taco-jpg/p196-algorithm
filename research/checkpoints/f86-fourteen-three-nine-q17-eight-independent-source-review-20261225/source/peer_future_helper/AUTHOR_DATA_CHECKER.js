"use strict";
function verifyFutureHelperPacket(files,H){
 const checks=[],check=(name,passed)=>checks.push({check:name,passed:!!passed}),same=(a,b)=>H.canon(a)===H.canon(b);
 const source=files["reference/CURRENT_Q17_SOURCE.lean.txt"],helper=files["HELPER.lean.txt"],standalone=files["SELF_CONTAINED.lean.txt"];
 const binding=JSON.parse(files["SOURCE_BINDINGS.json"]),contract=JSON.parse(files["PROOF_CONTRACT.json"]);
 check("reference.complete_sha",H.fingerprint(source).sha256==="e2e7cd133566f0cea6e1f86909763bdd12ed2300fb60efff24533f20334272ae");
 check("reference.complete_git",H.fingerprint(source).git_blob_sha1==="c299058473d1ffde84649c1c1436e463a76c9744");
 check("helper.exact_identity",same(H.fingerprint(helper),binding.helper));
 check("standalone.exact_identity",same(H.fingerprint(standalone),binding.standalone));
 check("five_row_helpers",binding.copied_row_helpers.length===5);
 for(const r of binding.copied_row_helpers){check("copy.source:"+r.name,source.includes(r.body));check("copy.standalone:"+r.name,standalone.includes(r.body));check("copy.sha:"+r.name,H.fingerprint(r.body).sha256===r.sha256);}
 let h=binding.interface_template.full_header;
 for(const [before,after]of binding.interface_template.changes){check("interface.unique:"+before,h.split(before).length===2);h=h.replace(before,after);}
 check("interface.same_ambient_hypotheses",h===helper.slice(0,helper.indexOf(":= by"))+" := by");
 check("interface.full_header_contract",contract.complete_private_header===helper.slice(0,helper.indexOf(":= by")).trimEnd());
 check("standalone.literal_helper",standalone.includes(helper));
 check("same_B_definition",helper.includes("let B := nextColumns q L"));
 check("same_C_definition",helper.includes("let C := nextColumns B (L + 1)"));
 check("normalized_B_admissibility",helper.includes("change Admissible (L + 1) B at hB"));
 check("normalized_C_nongrowth",helper.includes("change carry C (L + 1) = 0 at hC0"));
 check("q_width_reflected20",helper.includes("carry q (L - 20)"));
 check("BC_width_reflected21",helper.includes("carry B ((L + 1) - 21)")&&helper.includes("carry C ((L + 1) - 21)"));
 check("two_bit_cases",helper.includes("rcases hb21 with hb21 | hb21"));
 check("D19_existing_bound",helper.includes("have hd := hsmall 19 (by omega)"));
 check("D20_existing_bound",helper.split("have hd := hsmall 20 (by omega)").length===3);
 check("only_private_theorems",!/^theorem /m.test(standalone)&&(/^private theorem /gm[Symbol.match](standalone)||[]).length===6);
 check("no_escape",!/\b(sorry|admit|axiom|native_decide|by_contra|unsafe|implemented_by)\b/.test(helper));
 check("source_only",contract.status==="SOURCE_ONLY_UNCOMPILED_PRIVATE_HELPER"&&contract.source_compilations===0&&contract.native_acceptance===null);
 check("no_public_edit",contract.new_public_premises===0&&contract.public_endpoint_edited===false&&binding.existing_public_endpoint_unchanged===true);
 check("no_preset_closure",binding.new_transitive_closure_claimed===false);
 return{schema:1,status:checks.every(x=>x.passed)?"PASS_PRIVATE_HELPER_DATA_BINDINGS":"FAIL_PRIVATE_HELPER_DATA_BINDINGS",checks,check_count:checks.length,failed:checks.filter(x=>!x.passed),Lean_execution:0,mathematical_proof_execution:0,native_acceptance:null};
}
