function checkHead13Metadata(x,pinText){
 const checks=[],canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const b=x.baseline,c=x.contract,r=x.current.restoration,a=x.current.api,h=x.current.subjectHistory,iv=x.inverse;
 ck("exact restoration schema",r.schema===c.restoration_schema);
 ck("exact status and ready false",r.status===c.restoration_status&&r.ready===false&&c.ready===false);
 ck("exact scope",eq(r.scope,c.scope));
 ck("exact subjects",eq(r.subjects,c.subjects));
 ck("exact imports",eq(r.imports,c.imports));
 ck("exact two subject order",eq(r.subjects.map(s=>s.module),x.manifest.new_subject_order));
 ck("exact original order",eq(r.original_order,c.original_order)&&eq(r.original_order,x.manifest.original_order));
 ck("exact dependency order",eq(r.dependency_order,c.dependency_order)&&eq(r.dependency_order,x.manifest.dependency_order));
 ck("exact external toolchain modules",eq([...r.external].sort(),[...x.manifest.external_toolchain_modules].sort()));
 ck("no extra import modules",Object.keys(r.imports).length===59);
 ck("CP209 is base only",r.source_checkpoint===c.source_checkpoint&&r.source_checkpoint_provenance.role==="BASE_ONLY"&&r.source_checkpoint_provenance.source_presence_at_base==="NOT_ASSUMED");
 ck("base provenance role exact",r.source_checkpoint_role===c.source_checkpoint_role);
 ck("no existing base-source presence assumption",r.source_checkpoint_provenance.separately_pinned_sources.length===2);
 ck("exact fixed37",r.required_synthetic_cases===37&&r.required_synthetic_cases===c.required_synthetic_cases);
 ck("exact branch workflow prefix",eq(r.runtime_routes,{branch:c.branch,workflow:c.workflow,owned_prefix:c.owned_prefix,protocol_prefix:c.protocol_prefix}));
 for(const field of c.preserve_baseline_fields) ck("preserve complete baseline "+field,eq(r[field],b[field]));
 for(const field of ["recent_originals_api","selected_recent_modules","recent_originals","prior_recent_verifications","recent_metadata_bindings"]){
  ck("preserve exact Native33 "+field,eq(r[field],b[field])&&eq(r[field],c.preserve_native33_exact[field]));
 }
 ck("unchanged Native33 f2cf API pin",eq(r.recent_originals_api,x.native33ApiPin));
 ck("Native33 selected2 only",r.selected_recent_modules.length===2&&eq(r.selected_recent_modules,x.native33Api.selected_modules));
 ck("Native33 full33 outcome history retained",x.native33Api.prior_native33_complete_history.original_subjects===33&&x.native33Api.prior_native33_complete_history.successful===14&&x.native33Api.prior_native33_complete_history.failed===6&&x.native33Api.prior_native33_complete_history.blocked===13);
 ck("historical qualified Forward whole descriptor",eq(r.qualified_forward_original,b.qualified_forward_original)&&r.qualified_forward_original.official_acceptance===false);
 const all=[...r.foundation_bundle.selected,...r.original_objects],am=new Map(all.map(z=>[z.module,z])),cm=new Map(c.original_objects.map(z=>[z.module,z]));
 ck("57 exact originals",am.size===57&&all.length===57&&cm.size===57);
 ck("50 exact foundation selected records",r.foundation_bundle.selected.length===50&&eq(r.foundation_bundle,b.foundation_bundle));
 ck("7 nonfoundation records",r.original_objects.length===7);
 for(const z of all){
  ck(z.module+" exact contract original row",eq(z,cm.get(z.module)));
  ck(z.module+" original source/raw identity exists",/^[a-f0-9]{64}$/.test(z.source_sha256||z.source?.sha256||"")&&Number.isSafeInteger(z.object.bytes)&&z.object.bytes>0&&/^[a-f0-9]{64}$/.test(z.object.sha256));
  ck(z.module+" no subject recompile",!r.subjects.some(s=>s.module===z.module));
 }
 const forwardModule="P196.W20ScalarT240.ActualPrefixForward",old=[...b.foundation_bundle.selected,...b.original_objects];
 for(const z of old.filter(z=>z.module!==forwardModule)) ck(z.module+" full old row unchanged",eq(z,am.get(z.module)));
 ck("exact54 old non-Forward rows unchanged",old.filter(z=>z.module!==forwardModule).length===54);
 const append=r.original_objects.filter(z=>!b.original_objects.some(t=>t.module===z.module));
 ck("exact2 appended legacy rows",eq(append.map(z=>z.module),["P196.W20ScalarT240.ActualPrefixGuardedForward","P196.W20ScalarT240.PrefixTreeMembership"]));
 for(const z of append) ck(z.module+" exact frozen inherited row",eq(z,x.reuse.records.find(y=>y.module===z.module)?.record));
 ck("GuardedForward qualification retained",am.get("P196.W20ScalarT240.ActualPrefixGuardedForward").qualification==="QUALIFIED_LOCAL_PASS");
 ck("Membership qualification retained",am.get("P196.W20ScalarT240.PrefixTreeMembership").qualification==="QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING");
 ck("current Forward exact released row",eq(am.get(forwardModule),c.official_forward.original_row)&&eq(am.get(forwardModule),x.forwardProposal.current_official_original_row));
 ck("full historical Forward row retained",eq(r.history.historical_Forward_original_row,x.forwardProposal.historical_original_row)&&eq(r.history.historical_Forward_original_row,b.original_objects.find(z=>z.module===forwardModule)));
 ck("Forward exact same source/raw identities",eq(am.get(forwardModule).source,r.history.historical_Forward_original_row.source)&&eq(am.get(forwardModule).object,r.history.historical_Forward_original_row.object));
 ck("Forward explicit raw gate",am.get(forwardModule).raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_INSTALL");
 ck("Forward separate API schema/status",a.schema===c.official_forward.api_schema&&a.status===c.official_forward.api_status);
 ck("Forward exact one batch",eq(Object.keys(a.batches),["forward_official"])&&eq(a.batches.forward_official,c.official_forward.batch));
 ck("Forward exact one selected original",eq(a.selected_modules,c.official_forward.selected_modules)&&eq(a.original_objects,[c.official_forward.original_row]));
 ck("Forward exact full batch contract",eq(a.batch_contracts,{forward_official:c.official_forward.batch_contract}));
 ck("Forward five exact metadata files",eq(a.metadata_bindings,c.official_forward.metadata_bindings)&&Object.keys(a.metadata_bindings).length===5);
 ck("Forward exact counts",eq(a.counts,c.official_forward.counts));
 ck("Forward full prior descriptor",eq(a.historical_qualified_forward_original,b.qualified_forward_original));
 ck("Forward no raw install claim",a.raw_verification_completed===false&&a.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_INSTALL");
 ck("Forward API bytes identity",eq(pinText(x.current.apiText),r.forward_official_originals_api));
 ck("Forward all separate fields",eq(r.selected_forward_official_modules,a.selected_modules)&&eq(r.forward_official_originals,a.original_objects)&&eq(r.prior_forward_official_verifications,a.batches)&&eq(r.forward_official_metadata_bindings,a.metadata_bindings));
 ck("Forward separate proposal/review pins",eq(r.forward_provenance_binding,c.official_forward.provenance_binding)&&eq(r.forward_provenance_review,c.official_forward.provenance_review)&&eq(a.provenance_binding,r.forward_provenance_binding)&&eq(a.provenance_review,r.forward_provenance_review));
 ck("history complete predecessor pin",eq(r.history.complete_predecessor_restoration,x.baselinePin)&&eq(r.baseline_restoration,x.baselinePin));
 for(const [newKey,oldKey] of [["complete_previous_history","history"],["previous_source_checkpoint_provenance","source_checkpoint_provenance"],["previous_source_packet","source_packet"],["previous_subjects","subjects"],["previous_scope","scope"],["previous_subject_history","subject_history"],["previous_source_reviews","source_reviews"],["previous_qualification","qualification"],["previous_method","method"],["previous_stage_needs","stage_needs"]])ck("history preserves entire "+oldKey,eq(r.history[newKey],b[oldKey]));
 ck("subject history exact schema and source count",h.schema===c.subject_history_schema&&h.subjects.length===2&&eq(h,r.subject_history));
 ck("subject history first invocations only",eq(h.counts,{current_source_first_invocations:2,observed_failure_repair_invocations:0,qualification_gap_reverifications:0,accepted_original_recompiles:0}));
 for(const z of h.subjects){const s=r.subjects.find(s=>s.module===z.module);ck(z.module+" exact subject history",eq(z.current_source,s.source)&&eq(z.previous_source,s.previous_source)&&z.prior_status==="NOT_INVOKED"&&z.verification_kind==="CURRENT_SOURCE_FIRST_INVOCATION"&&z.source_changed===false&&z.new_source_invoked===false&&!z.original_failure_claimed&&!z.original_subject_invocation_observed&&!z.successful_original_recompile);}
 ck("separate subject-history pin",eq(pinText(x.current.subjectHistoryText),r.source_packet.subject_history));
 ck("closed5001 peer retained",eq(r.source_packet.source_peer,c.source_review)&&eq(r.source_packet.source_peer_handoff,c.source_peer_handoff)&&eq(r.source_packet.closed_source_API,c.closed_source_API));
 ck("exact metadata amendment bound",r.source_packet.corrected_author13_API.git_blob==="874f381826585eb190c649b928af4f26446ee8cf"&&r.source_packet.called_type_metadata_amendment.git_blob==="d69ac8f8a6dcbed9513d6322f455bc41adfc1c22");
 for(const [name,pin] of Object.entries({...r.recent_metadata_bindings,...r.forward_official_metadata_bindings})) ck(name+" exact complete saved file",eq(pin,x.metadataFiles[name]?.pin)&&x.metadataFiles[name]?.remote_full_readback===true);
 ck("all22 aliases exact",eq(r.stage_needs.required_aliases,c.stage_needs.required_aliases)&&r.stage_needs.required_aliases.length===22&&new Set(r.stage_needs.required_aliases).size===22);
 ck("metadata file count22",r.stage_needs.metadata_files===22);
 ck("AST and37 before restoration gate",r.stage_needs.workflow_first==="AST_AND37_SYNTHETIC_CASES_BEFORE_RESTORE_OR_LEAN");
 ck("all zero operational counters",Object.entries(r.execution).filter(([k])=>k!=="metadata_projection_method").every(([,v])=>v===0));
 ck("no small11 mutation",r.qualification.small11_unchanged===true&&eq(r.history.active_small11_restoration_unchanged,x.small11Pin));
 ck("no canonical or ledger adoption",r.scope.canonical_acceptance===false&&r.scope.ledger_adoption===false&&r.qualification.canonical_acceptance===false&&r.qualification.ledger_adoption===false);
 const clone=v=>JSON.parse(JSON.stringify(v)),forward=clone(b),reverse=clone(r);
 for(const op of iv.operations){
  ck("inverse"+op.index+" before field exact",op.before_present===Object.hasOwn(b,op.field)&&(!op.before_present||eq(op.before,b[op.field])));
  ck("inverse"+op.index+" after field exact",op.after_present===Object.hasOwn(r,op.field)&&(!op.after_present||eq(op.after,r[op.field])));
  if(op.after_present)forward[op.field]=clone(op.after);else delete forward[op.field];
 }
 for(const op of [...iv.operations].reverse()){if(op.before_present)reverse[op.field]=clone(op.before);else delete reverse[op.field];}
 ck("whole forward values",eq(forward,r));
 ck("whole inverse values",eq(reverse,b));
 ck("whole forward byte identity",eq(pinText(JSON.stringify(forward,null,2)+"\n"),x.current.restorationPin));
 ck("whole reverse exact original bytes",eq(pinText(JSON.stringify(reverse,null,2)+"\n"),x.baselinePin));
 ck("current whole serialization identity",eq(pinText(x.current.restorationText),iv.current));
 ck("30 whole-field edits only",iv.operation_count===30&&iv.operations.length===30);
 return {schema:"p196-head13-restoration-author-comparison-v1",status:checks.every(z=>z.pass)?"PASS":"FAIL",check_count:checks.length,checks,scope:r.scope,whole_field_inverse_operations:iv.operation_count,source_peer_reused:5001,independent_cone_checks_reused:925,original_metadata_checks_reused:193,metadata_only:true,source_changes:0,raw_object_reads:0,subject_controller_fixture_native_invocations:0};
}
