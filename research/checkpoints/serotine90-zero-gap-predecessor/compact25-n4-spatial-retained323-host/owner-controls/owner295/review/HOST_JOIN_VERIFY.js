function verifyN4HostComposition(files,I){
 const rs=[],c=(n,p)=>rs.push({name:n,pass:p===true}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.computed_git_blob}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const spec=JSON.parse(files["host/host_spec.json"]),contract=JSON.parse(files["host/host_contract.json"]),idx=JSON.parse(files["host/host_peer_index.json"]),peer=JSON.parse(files["host/host_peer.json"]),ready=JSON.parse(files["host/host_readiness.json"]),act=JSON.parse(files["host/host_activation.json"]),host=files["host/host_controller.py"],workflow=files["host/host_workflow.yml"],component=JSON.parse(files["selected/scope.json"]);
 const ids={
 "host/host_index.json":"3bab3ef3e7118262e6146be9f7da92e3d6763a9e","host/host_contract.json":"db791d34d27891e9f6412063b8a88c7935adc7a4","host/host_peer_index.json":"27700a221212731c9f98ded499043ef7f450dbc7","host/host_peer.json":"637d7f3b3f3484b01e7839e13aaca400a58cda8a","host/host_readiness.json":"ff22538e32491e75de298e241d3bfbc8e8a47dda","host/host_controller.py":"c6eccdd8decc1b2a3e8d41ef61f04f34bd20a0f2","host/host_spec.json":"7ad6364b0d2eaea098adf7eaaa6342049f3269a1","host/host_workflow.yml":"1aafd5006beb6dd69d8cb3678bb8a41cb7dc910d","host/host_activation.json":"26000b20b4f7cd51563f0ba388680c186e8af775"};
 for(const[p,id]of Object.entries(ids))c("full immutable host evidence "+p,I(files[p]).git_blob===id);
 c("complete peer84 exact host revision",idx.status==="SEALED_PASS84_SOURCE_AND_INTERFACE_REVIEW"&&idx.focused_checks===84&&peer.independent_checks===84&&peer.author_index===ids["host/host_index.json"]&&peer.remaining_blockers.length===0);
 c("peer full body/index join",eq(I(files["host/host_peer.json"]),pin(idx.review)));
 c("root60 references exact peer",ready.root_static.checks===60&&ready.independent_static.index===ids["host/host_peer_index.json"]&&ready.independent_static.review===ids["host/host_peer.json"]);
 for(const[key,path]of [["controller","host/host_controller.py"],["spec","host/host_spec.json"],["workflow","host/host_workflow.yml"],["inactive_activation","host/host_activation.json"]])c("peer-selected actual body "+key,eq(I(files[path]),pin(peer.selected[key])));
 c("same component index",spec.component.index==="ac150631557f7d9a255a2260036ad383f2dc2d64"&&peer.selected.component_index===spec.component.index);
 for(const[key,pk,path]of [["controller","component_controller","selected/fresh2.py"],["spec","component_scope","selected/scope.json"],["binding_template","component_template","selected/run-binding.inactive.json"]])c("same component body "+key,eq(I(files[path]),pin(spec.component[key]))&&eq(I(files[path]),pin(peer.selected[pk])));
 const pref=spec.component.directory+"/",rows=spec.source_files.filter(x=>x.path.startsWith(pref));
 c("all ten component runtime inputs joined",rows.length===10);
 for(const r of rows)c("literal component input "+r.path,eq(I(files["selected/"+r.path.slice(pref.length)]),pin(r)));
 c("new2/full7+9/16/six stage unchanged",spec.component.unchanged_scope.new_modules===2&&spec.component.unchanged_scope.full_endpoints===2&&spec.component.unchanged_scope.explicit_arguments===16&&spec.component.unchanged_scope.native_stages===6);
 c("module1190/stage1200/resource settings unchanged",JSON.stringify(spec.component.per_module_limits)===JSON.stringify(component.targets[0].module_limits)&&JSON.stringify(spec.component.per_stage_limits)===JSON.stringify(component.targets[0].stage_limits)&&JSON.stringify(spec.native_limits)===JSON.stringify(component.limits));
 c("only current323 carrier selected",spec.parent.artifact.id===17953300472&&spec.parent.artifact.bytes===1305798291&&spec.parent.artifact.sha256==="f7485a1328bc9607183d47e614e1eab7ea94b0a7de0fd6d51ff271f972f1888c");
 c("whole462 members bound",spec.parent.payload_files===461&&spec.parent.regular_files===462);
 c("old compact local nested identity",spec.parent.retained_compact_member==="original/compact320.zip"&&contract.nested_compact.artifact.id===17951617177&&contract.nested_compact.artifact.bytes===622486777);
 c("no spent compact endpoint reacquisition",spec.counts.historical_compact320_archive_requests===0&&spec.counts.historical_archive_requests===0&&contract.nested_compact.additional_network_requests===0);
 c("actual323 objects stay outside dependencies",ready.carrier.current323_binary_objects_installed_as_dependencies===0&&spec.parent.role.includes("native dependency authority remains original317"));
 c("NULL source-only host activation",act.state==="INACTIVE_SOURCE_ONLY");
 for(const k of ["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"])c("unbound host field "+k,act[k]===null);
 c("host rejects NULL activation",host.includes('activation["state"] == "ROOT_BOUND_ONE_CURRENT323_FOR_N4_SPATIAL"')&&host.includes('"Inactive current host activation"'));
 c("host uses exact workflow job key for component",host.includes('workflow_name=self.spec["workflow"]["name"], job_name=self.spec["workflow"]["job_key"]'));
 c("host checks component constructed binding",host.includes("self.component.check_binding(binding, self.scope)"));
 c("host materializes exact component input/runtime",host.includes("binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime)")&&host.includes("whole_current_carrier_custody=str(prepared.archive)"));
 c("N4 binary and receipt observed by collector",host.includes('"observed_N4_ilean": files.get(spec["component"]["N4_auxiliary_ilean"]["path"])')&&host.includes('"observed_N4_ilean_receipt": files.get(spec["component"]["N4_auxiliary_ilean"]["receipt"])'));
 c("always collection and hidden artifact evidence",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("p196-original18-standalone")&&workflow.includes("p196-fresh2-compact25-input"));
 c("reviewer did not rerun peer103 or84",ready.independent_static.root_reexecuted_author_or_peer===false&&peer.operations.native_processes===0&&peer.operations.python_or_AST_execution===false);
 const failed=rs.filter(x=>!x.pass);
 return{schema:"p196-owner295-n4-host-composition-addendum-checks-v1",status:failed.length?"FAIL":"PASS_BOUND_SOURCE_JOIN_ONLY_ACTIVATION_UNBOUND",checks:rs.length,passed:rs.length-failed.length,failed:failed.length,failures:failed,records:rs,independent_host_review_reused:ids["host/host_peer.json"],host_peer_reexecuted:false,host_inverse47_reaudited:false,own_review_scope:"Exact component/host/peer/current-context source joins only",dispatch_authorized:false,native_actions:0,provider_requests:0,role_note:"Logical reviewer295 delegated by Root lineage82/current358; no Serotine session registration or old295 historical-ledger authority transfer."};
}
