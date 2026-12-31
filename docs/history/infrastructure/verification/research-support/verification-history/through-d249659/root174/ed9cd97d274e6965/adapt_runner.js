
function adaptRunner(original, planBody, targetBody, sourcePeerClause) {
 const plan=JSON.parse(planBody),target=JSON.parse(targetBody)[0],pp=H.pin(planBody);
 let text=original;const edits=[];
 function rep(label,before,after,n=1){const got=text.split(before).length-1;if(got!==n)throw Error(label+": expected"+n+" got"+got);edits.push({label,before,after,occurrences:n});text=text.split(before).join(after);}
 rep("scope docstring","Unactivated a0 core: exact124 accepted pairs","Unactivated late333 core: exact26 accepted pairs");
 rep("packet location",'PACKET = "research/checkpoints/direct196-5c8c/a0-core124-receiver"','PACKET = "research/checkpoints/direct196-5c8c/late333-core26-receiver"');
 rep("selected plan bytes/hash",/^PHYSICAL_CUSTODY = .*$/m.exec(text)[0],"PHYSICAL_CUSTODY = ("+pp.bytes+', "'+pp.sha256+'")');
 rep("selected plan Git",/^PHYSICAL_CUSTODY_GIT = .*$/m.exec(text)[0],'PHYSICAL_CUSTODY_GIT = "'+pp.git_blob+'"');
 rep("exact26 provider set",/^SELECTED_PROVIDERS = .*$/m.exec(text)[0],"SELECTED_PROVIDERS = "+JSON.stringify(plan.topological_order.filter(m=>m!==target.module)));
 rep("single core target",/^TARGETS = .*$/m.exec(text)[0],"TARGETS = json.loads("+JSON.stringify(JSON.stringify([target]))+")");
 rep("closed26 count",'closure["provider_count"] == 124','closure["provider_count"] == 26');
 rep("exact26 text","Wrong exact124 transport","Wrong exact26 transport");
 rep("core26 frozen plan schema",'custody["provider_count"] == 124','custody["inherited_provider_count"] == 26');
 rep("graph27 count",'custody["node_count"] == 125','custody["node_count"] == 27');
 rep("provider26 count","len(providers) == 124","len(providers) == 26");
 rep("selected26 label","Selected124 provider set changed","Selected26 provider set changed");
 rep("row26 count","len(rows) == 124","len(rows) == 26");
 rep("row26 uniqueness",'len({r["module"] for r in rows}) == 124','len({r["module"] for r in rows}) == 26');
 rep("selected actions-only routes",'            transport(row[kind + "_transport"], pin)',
'            require(row[kind + "_transport"]["kind"] == "actions_artifact_member" and\n                    row[kind + "_transport"]["archive"] == "original334_actions",\n                    "The selected26 cannot fetch an ancillary carrier or archive")\n            transport(row[kind + "_transport"], pin)');
 rep("selected26 categories",'{"original334_actions": 84, "historical_physical_carriers": 38,\n            "individual_accepted_archives": 2, "m203_ordinary_git_files": 0}','{"original334_actions": 26, "historical_physical_carriers": 0,\n            "individual_accepted_archives": 0, "m203_ordinary_git_files": 0}');
 rep("graph27 topological order","len(order) == 125 and len(set(order)) == 125","len(order) == 27 and len(set(order)) == 27");
 rep("result schema","p196-a0-core124-native-result-v1","p196-late333-core26-native-result-v1");
 rep("selected token name",'"A0_ACTIONS_TOKEN"','"LATE333_ACTIONS_TOKEN"');
 rep("restored26 count",'len(self.report["restored_accepted_objects"]) == 124','len(self.report["restored_accepted_objects"]) == 26',2);
 rep("restored26 label","Not all exact124 source/object pairs were restored","Not all exact26 source/object pairs were restored");
 rep("source byte total","== 1481532 and","== 461166 and");
 rep("object byte total","== 97609120,","== 26342944,");
 rep("result PASS scope","PASS_A0_CORE124_ALL_FOUR_GATES","PASS_LATE333_CORE26_ALL_FOUR_GATES");
 rep("activation status scope","ROOT_APPROVED_A0_CORE124_FOUR_GATES","ROOT_APPROVED_LATE333_CORE26_FOUR_GATES");
 rep("activation provider26",'"accepted_modules": 124','"accepted_modules": 26');
 rep("selected26 file","SELECTED124_DEPENDENCY_PLAN.json","SELECTED26_DEPENDENCY_PLAN.json");
 rep("selected26 custody label","Pinned literal selected124 accepted dependency plan","Pinned literal selected26 accepted dependency plan");
 rep("source review label","Current exact a0 source review","Current exact late333 source review");
 rep("control peer scope","PASS_A0_CORE124_RECEIVER_CONTROL_REVIEW","PASS_LATE333_CORE26_RECEIVER_CONTROL_REVIEW");
 rep("control peer count",'review.get("provider_count") == 124','review.get("provider_count") == 26');
 rep("external26 label","External124 intersection changed; rejoin before entry","External26 intersection changed; rejoin before entry");
 if(sourcePeerClause!==null) {
 const before='        require(source_review["status"] == "SOURCE_API_REVIEW_PASS_AFTER_TWO_RESOLVED_FINDINGS" and\n                source_review["selected"]["core_source"]["git_blob"] == TARGETS[0]["source_git_sha1"] and\n                source_review["selected"]["core_full_audit"]["git_blob"] == TARGETS[0]["audit_git_sha1"] and\n                source_review["selected"]["core_imported_audit"]["git_blob"] == TARGETS[0]["imported_axiom_git_sha1"] and\n                source_review["actual_checks"]["failed"] == 0, "Exact core source/API peer mismatch")';
 rep("actual distinct late333 peer schema",before,sourcePeerClause);
 }
 let inverse=text;for(const e of [...edits].reverse()){if(inverse.split(e.after).length-1!==e.occurrences)throw Error("inverse "+e.label);inverse=inverse.split(e.after).join(e.before);}
 if(inverse!==original)throw Error("runner inverse mismatch");
 return {text,edits,original:H.pin(original),selected:H.pin(text),inverse_exact:true,source_peer_bound:sourcePeerClause!==null};
}
return adaptRunner(I.original,I.plan,I.targets,I.sourcePeerClause);
