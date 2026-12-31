import fs from "node:fs";
import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const pin=s=>({bytes:Buffer.byteLength(s,"utf8"),sha256:crypto.createHash("sha256").update(s,"utf8").digest("hex")});
function checkRepair(input,pin){
 const {original,selected,audit,originalAudit,donor,privateName,oldPlan,newPlan,repair}=input;
 const checks=[];const add=(name,ok,detail)=>checks.push({name,passed:!!ok,detail});
 let forward=original;
 for(let i=0;i<repair.edits.length;i++){const e=repair.edits[i];add(`edit_${i+1}_unique`,forward.split(e.old).length===2);forward=forward.replace(e.old,e.new);}
 add("whole_forward_exact",forward===selected);
 let inverse=selected;
 for(let i=repair.edits.length-1;i>=0;i--){const e=repair.edits[i];add(`inverse_${i+1}_unique`,inverse.split(e.new).length===2);inverse=inverse.replace(e.new,e.old);}
 add("whole_inverse_exact",inverse===original);
 add("original_source_pin",JSON.stringify(pin(original))===JSON.stringify({bytes:11885,sha256:"d6f7ec309d2021b8dad1974962bd02db5ef607e360f4387ac15e56ef6637fe92"}));
 add("selected_source_pin",JSON.stringify(pin(selected))===JSON.stringify(repair.selected));
 add("full_audit_literal",audit===originalAudit);
 add("full_audit_pin",pin(audit).sha256==="696d42d59c1688e57aab8f7a864f2ca4e2feb54fcb587a0990ce4e0b9042c2cc");
 const marker="/-- The final nongrowing ancestor is the SAME actual [1,0,8] row.";
 add("entire_public_suffix_literal",original.slice(original.indexOf(marker))===selected.slice(selected.indexOf(marker))&&original.includes(marker));
 add("five_public_theorems",(selected.match(/^theorem /gm)||[]).length===5);
 add("five_full_typed_checks",(audit.match(/^#check /gm)||[]).length===5);
 add("five_source_axiom_prints",(selected.match(/^#print axioms /gm)||[]).length===5);
 add("five_audit_axiom_prints",(audit.match(/^#print axioms /gm)||[]).length===5);
 add("donor_whole_pin",pin(donor).sha256==="9a5e6d8a98c49fcf7dc62269bd41082e95d056c220d8f42c46664248c846e089");
 add("exact_private_declaration",donor.includes(repair.donor.exact_declaration)&&repair.donor.exact_declaration.startsWith("private theorem zero_zero_ports\n"));
 add("private_declaration_not_public",!/^theorem zero_zero_ports\b/m.test(donor));
 add("private_body_not_reproved",!/^private theorem zero_zero_ports\b/m.test(selected));
 add("official_private_name_definition",privateName.includes("def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
 add("official_whole_pin",pin(privateName).sha256===repair.mechanism.sha256);
 add("Lean_import_added",selected.startsWith("import Lean\nimport P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext\n"));
 add("exact_module_quote",selected.includes("`P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext"));
 add("exact_declaration_quote",selected.includes("`Actual196TwoFourteenOuterOneZero.zero_zero_ports"));
 add("old_inaccessible_reference_removed",!selected.includes("    Actual196TwoFourteenOuterOneZero.zero_zero_ports B y hB hy hy1 hv1"));
 add("single_alias_application",selected.split("    acceptedZeroZeroPorts B y hB hy hy1 hv1").length===2);
 add("all_125_provider_tuples_literal",JSON.stringify(oldPlan.providers)===JSON.stringify(newPlan.providers)&&Object.keys(newPlan.providers).length===125);
 add("P196_graph_126_unchanged",oldPlan.p196_graph_nodes===126&&newPlan.p196_graph_nodes===126);
 add("provider_order_literal",JSON.stringify(oldPlan.topological_order)===JSON.stringify(newPlan.topological_order));
 add("historical_authority_literal",oldPlan.historical_authorities===newPlan.historical_authorities);
 add("Lean_Std_standard_roots",JSON.stringify(newPlan.standard_roots)===JSON.stringify(["Lean","Std"]));
 add("all_four_options_literal",JSON.stringify(original.match(/^set_option .+$/gm))===JSON.stringify(selected.match(/^set_option .+$/gm)));
 add("no_proof_escape",!/\b(sorry|admit|native_decide)\b|^axiom /m.test(selected));
 add("no_activity_credit",Object.values(repair.activities).every(v=>v===0));
 return {schema:"p196.1670.private-alias-author-checks.v1",status:"SOURCE_ONLY_AUTHOR_DELTA_CHECKS_NOT_INDEPENDENT_OR_NATIVE",passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks};
}
const report=checkRepair({
 original:read("original/BSixteenSevenZero.lean.txt"),
 selected:read("source/BSixteenSevenZero.lean.txt"),
 audit:read("audit/BSixteenSevenZero.full5.audit.lean.txt"),
 originalAudit:read("audit/BSixteenSevenZero.full5.audit.lean.txt"),
 donor:read("reference/FixedSourceNext.lean.txt"),
 privateName:read("reference/PrivateName.lean"),
 oldPlan:JSON.parse(read("original/dependency_plan.json")),
 newPlan:JSON.parse(read("dependency_plan.json")),
 repair:JSON.parse(read("repair.json"))
},pin);
process.stdout.write(JSON.stringify(report,null,2)+"\n");
if(report.failed)process.exitCode=1;
