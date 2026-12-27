(function composeNative639(H,oldMap,baseFiles,basePlan,root,draft){
 const J=x=>JSON.stringify(x,null,2)+"\n";
 const clone=x=>JSON.parse(JSON.stringify(x));
 const files=clone(baseFiles),plan=clone(basePlan),edits=[];
 function replaceExact(path,before,after,count,reason){
  const actual=files[path].split(before).length-1;
  if(actual!==count)throw Error("Literal occurrence mismatch "+path+" "+before+" "+actual);
  files[path]=files[path].split(before).join(after);
  edits.push({path,before,after,occurrences:count,reason});
 }
 if(!/^[0-9a-f]{40}$/.test(root.commit)||!/^[0-9a-f]{40}$/.test(root.tree))throw Error("Final exact Root base is required");
 if(typeof root.inventory_text!=="string"||!Number.isInteger(root.workflow_count))throw Error("Actual inherited workflow inventory required");
 files["history/native638_inherited69_workflow_inventory.json"]=oldMap.files["inherited69_workflow_inventory.json"];
 delete files["inherited69_workflow_inventory.json"];
 files["inherited_workflow_inventory.json"]=root.inventory_text;
 files["root_authority/original638_terminal_checkpoint.json"]=root.terminal_checkpoint_text;
 if(root.publication_authentication_text)files["root_authority/base_metadata_authentication.json"]=root.publication_authentication_text;
 const oldScope=JSON.parse(oldMap.files["root_authority/ROOT_SCOPE.json"]);
 const rootScope={
  schema:"p196-native639-fixed-repair-scope/v1",status:"INACTIVE_ROOT_ACTIVATION_REQUIRED",owner:"Root",
  accepted_count:654,accepted_input_pairs:320,source_object_bytes:234989556,targets:39,theorem_bodies:423,audits:239,source_bytes:727539,
  base_commit:root.commit,base_tree:root.tree,inherited_workflow_count:root.workflow_count,prospective_workflow_count:root.workflow_count+1,
  original637:oldScope.original637,
  original638:JSON.parse(files["history/original638_failure_metadata.json"]),
  original638_terminal_checkpoint:{file:"root_authority/original638_terminal_checkpoint.json",...H.id(root.terminal_checkpoint_text)},
  repair:{source:draft.source,bodies:24,audits:4,interfaces_preserved:true,source_peer_checks:102,report_file:"adopted_peers/opening_7f4c_tail102_review.json"},
  fixed_order:"Literal native638 positions1..39. Only source1 bf3c becomes7f4c; all other38 source texts remain literal, including position18 1c804. All320 accepted pairs remain input-only.",
  no_accepted_reexecution:true,native_resource_changes:false,newer_source_branches_excluded:true,
  retained_late_repeated:oldScope.late_repeated_preventive,
  provider_directory:oldMap.provider_directory,provider_author_map_git_blob:oldMap.provider_author_map_git_blob,
  provider_changes:0,upload_only_exclusions:plan.upload_only_exclusions
 };
 files["root_authority/ROOT_SCOPE.json"]=J(rootScope);
 plan.scope_revision.proposed_parent=root.commit;
 plan.scope_revision.root_scope_sha256=H.sha256(files["root_authority/ROOT_SCOPE.json"]);
 plan.predecessor_control_authority.original_terminal_checkpoint={file:"root_authority/original638_terminal_checkpoint.json",...H.id(root.terminal_checkpoint_text)};
 plan.base_authority={commit:root.commit,tree:root.tree,inherited_workflow_count:root.workflow_count,inventory_file:"inherited_workflow_inventory.json",inventory_sha256:H.sha256(root.inventory_text),candidate_owner:"Root"};
 files["target_plan.json"]=J(plan);
 const selection=JSON.parse(oldMap.files["source_selection.json"]);
 selection.schema="p196-native639-thirtynine-source-selection/v1";
 selection.source_bytes=727539;selection.targets=clone(plan.targets);
 selection.only_source_revision="Native638 first source bf3c becomes7f4c; all remaining38 source texts are literal, including position18 1c804.";
 files["source_selection.json"]=J(selection);
 files["adopted_plan/current_scope_adoption.json"]=J({
  schema:"p196-native639-source-and-control-peer-adoption/v1",accepted_count:654,exact_closure_pairs:320,source_count:39,bodies:423,audits:239,
  current_changed_source:plan.targets[0].source_review,
  unchanged_other38_full_source_reports_preserved:true,
  previous_complete_control_peer:plan.predecessor_control_authority.cap,
  previous_independent_scope_comparison:plan.predecessor_control_authority.env,
  native638_completed_targets:0,original638_failure_not_replayed:true,
  all_full_audit_names_literal:true,provider_and_resources_literal:true,
  whole_current_control_peer:"Separate final complete639 peer required before Root activation."
 });
 const planSha=H.sha256(files["target_plan.json"]);
 const oldPlanSha=H.sha256(oldMap.files["target_plan.json"]);
 replaceExact("run_new_targets.py",'PLAN_SHA = "'+oldPlanSha+'"','PLAN_SHA = "'+planSha+'"',1,"Bind exact current639 plan only");
 replaceExact("run_new_targets.py","p196-native638-ordered-target-original/v1","p196-native639-ordered-target-original/v1",1,"Fresh current batch receipt schema");
 replaceExact("run_new_targets.py","p196-native638-new-target-original/v1","p196-native639-new-target-original/v1",1,"Fresh current target receipt schema");
 replaceExact("restore_runtime36.py",'PLAN_SHA = "'+oldPlanSha+'"','PLAN_SHA = "'+planSha+'"',1,"Bind exact current639 plan only");
 replaceExact("restore_runtime36.py","p196-native638-runtime-restoration/v1","p196-native639-runtime-restoration/v1",1,"Fresh current runtime-consumer receipt schema; historical runtime unchanged");
 replaceExact("validate_static.py","p196-native608-static-resource-preflight/v1","p196-native639-static-resource-preflight/v1",1,"Fresh current preflight receipt label only; inherited608 bytes preserved in inverse");
 const runtime=JSON.parse(oldMap.files["runtime_provider_metadata.json"]);
 runtime.schema="p196-native639-existing-runtime-transport/v1";
 runtime.restoration_source=H.id(files["restore_runtime36.py"]);
 files["runtime_provider_metadata.json"]=J(runtime);
 files["README.md"]=[
 "# Inactive native639 opening-rows continuation","",
 "Exact scope:39 pending targets,423 bodies,239 fully qualified audits,727539 source bytes,320 accepted654 pairs.",
 "Only the first native638 source changes from bf3c to7f4c. Tail102 adopts complete Tail370; all38 other source texts, including1c804, are literal.",
 "The original637 selected320 provider, its entire input manifest, runtime ZIP identity, accepted core/closure/catalog 和 all native resource guards remain exact.",
 "Original638 produced zero accepted targets. Its Root terminal checkpoint 和 closed-failure metadata are bound; no original endpoint is reopened.",
 "Fresh639 receipt schemas 和 work roots identify the new original. The strict verifier, builder, installer, stop-on-failure behavior 和 full evidence retention remain unchanged.",
 "The sole upload-only exclusion is the exact newly downloaded original637 enclosing ZIP at the new639 work root. Selected proofs, runtime ZIP, receipts, partial originals 和 all controls remain retained.",
 "Root alone authenticates the final candidate, creates the fresh activation ref 和 assesses original outcomes. This author packet performs no provider/runtime/native/ref action.",""
 ].join("\n");
 return{files,plan,rootScope,edits};
})
