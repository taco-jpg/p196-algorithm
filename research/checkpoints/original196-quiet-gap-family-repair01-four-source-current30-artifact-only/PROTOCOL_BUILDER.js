function buildFamilyRepairFourProtocol(B) {
 const m=JSON.parse(B.manifest.text),model=JSON.parse(B.control_metadata.text),cat=JSON.parse(B.catalog.text);
 const p=JSON.parse(B.basis_protocol.text),t=JSON.parse(B.basis_templates.text);
 p.schema="P196_FAMILY_REPAIR01_FOUR_CURRENT30_ROOT_ACTIVATION_PROTOCOL_V1";
 p.prefix=model.prefix;p.live_owner=model.owner;
 p.operative=Object.fromEntries([["controller","controller"],["prepared_manifest","manifest"],["catalog","catalog"],["providers","providers"],["renderer","renderer"],["workflow","workflow"],["action","action"],["launcher","launcher"]].map(([k,v])=>[k,B[v].identity]));
 p.runtime_paths={controller:model.prefix+"/controller.py",manifest:model.prefix+"/MANIFEST.json",launcher:model.prefix+"/entry.js",action:model.prefix+"/action.yml",workflow:m.workflow_path};
 p.activation.path=model.prefix+"/ACTIVATE.json";p.activation.source_git_blobs=model.source_ids;p.activation.owner_anchor=model.owner;
 p.authority.fresh_global_paths=model.source_ids.map(x=>m.global_source_entry_prefix+"/"+x+".json");
 p.authority.schema=model.admission;p.authority.begin="<!-- "+model.admission+" -->";p.authority.end="<!-- /"+model.admission+" -->";
 p.authority.renderer_function="renderFamilyRepairFourAuthority(input,identityOf)";
 p.selected_dependencies=cat.selected_target_dependencies.map(e=>({consumer:e.consumer_index,provider:e.provider_index,required:"same-run complete compiler/kernel/full-type imported audit PASS plus both compile/result original artifact carriers before local reservation and Popen"}));
 p.measured_predecessor_evidence=B.history.identity;
 p.qualification="Four fresh exact source identities: two measured proof repairs and two never-entered reviewed children. The original consumed/held globals and raw owner admission remain immutable history. All30 copy rows and qualification bodies are literal. Only Root may freeze, publish ACTIVATE, create fresh source files, append the single current raw admission and collect the eventual original log. No author Python/native/payload/ref/source-claim action.";
 t.schema="P196_FAMILY_REPAIR01_FOUR_CURRENT30_TYPED_AUTHORITY_TEMPLATES_V1";t.renderer=B.renderer.identity;t.prepared_manifest=B.manifest.identity;t.source_catalog=B.catalog.identity;t.provider_catalog=B.providers.identity;t.admission_schema=model.admission;
 t.selected_sources=cat.sources.map((r,i)=>({target_index:i+1,module:r.module,source:r.source_identity,global_entry_path:m.global_source_entry_prefix+"/"+r.source_identity.git_blob+".json",binding_fields:31}));
 t.selected_edges=cat.selected_target_dependencies;t.fixture_checker=B.integration_checker.identity;t.fixture_report=B.integration_checks.identity;
 t.qualification="Exact actual JavaScript renderer and complete Python-predicate translations; original native authority is absent until Root supplies current run/job/probe/context and supported create_file successes. Synthetic fixture IDs confer no authority. Python remains unexecuted.";
 return{protocol:p,templates:t};
}
