function evenCurrentMetadata(I){
 const R=new Function(I.reader+";return makeTypeReader();")();
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(name,pass)=>checks.push({name,pass:!!pass});
 const inherited=I.parentType.definitions,cur=I.type.definitions;
 for(const name of Object.keys(inherited))add("inherited-AST-and-parameters-"+name,eq(cur[name].params,inherited[name].params)&&eq(cur[name].ast,inherited[name].ast));
 for(const name of ["EvenHighStripRow","EvenHighSwitchFrame","EvenFirstHighSwitch","FullEvenFirstHighJoin"]){
  const actual=R.defFrom(I.source,name);add("new-definition-AST-and-parameters-"+name,eq(cur[name].params,actual.params)&&eq(cur[name].ast,actual.ast));
 }
 for(const [name,pin]of[["source",I.sourcePin],["full_audit",I.auditPin]])add("author-type-exact-"+name,eq(I.type[name],pin));
 for(const name of ["reader","renderer"])add("exact-inherited-type-utility-"+name,I.type[name].text===I.parentType[name].text&&eq(I.type[name].pin,I.parentType[name].pin));
 add("accepted-template-supplement-complete-body",eq(I.type.accepted_literal_template_authority,I.supplement));
 add("actual295-admission-pin",eq(I.type.actual295_admission,I.admissionPin));
 add("actual295-admission-module-and-source",I.admission.module==="OneEightLow111Complete31FirstHitJoinCore"&&I.admission.source.git_blob_sha1===I.parent295Pin.git_blob_sha1&&I.admission.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 add("parent297-actual-correct-publication-path-body",I.parentPath===I.parentSource);
 add("parent297-remains-native-pending",I.main.parent.native_status==="PENDING_NOT_ASSERTED"&&I.descriptor.parent_native_status.startsWith("297_PENDING"));
 add("source-and-audit-author-main-identities",eq(I.main.source,I.sourcePin)&&eq(I.main.full_audit,I.auditPin));
 add("source-and-audit-author-descriptor-identities",eq(I.descriptor.source,I.sourcePin)&&eq(I.descriptor.full_audit,I.auditPin));
 add("source-carrier-exact-current-body",I.carrier.files["source/OneEightLow111FirstHitEvenHighSwitchCore.lean.txt"].text===I.source);
 add("audit-carrier-exact-current-body",I.carrier.files["source/OneEightLow111FirstHitEvenHighSwitchCoreLiteralAudit.lean.txt"].text===I.audit);
 for(const record of I.index.current_files)add("whole-current-index-joins-carrier-"+record.path,eq(record.pin,I.carrier.files[record.path]?.pin));
 add("exact-twenty-definition-map-and-reached",Object.keys(cur).length===20&&I.type.reached.length===20&&I.type.definition_count===20);
 add("author-lost-scalar-data-not-credited",I.main.current_author_evidence.raw_scalar_cells_credited===0&&I.descriptor.scalar_raw_credit===0&&I.descriptor.observed_pre_reset_scalar_summary.raw_lost===true&&I.descriptor.observed_pre_reset_scalar_summary.rerun===false);
 add("author-current-source-unchanged-and-no-native",I.main.current_author_evidence.candidate_corrections===0&&Object.values(I.main.executions).every(x=>x===0));
 add("author-current10-files-and19-origins",Object.keys(I.carrier.files).length===10&&I.index.current_files.length===10&&I.index.direct_origins.length===9);
 return{schema:"p196-independent-even-C-current-metadata-joins-v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass)};
}
