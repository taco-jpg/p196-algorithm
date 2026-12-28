function verifyFifthCollectorMetadata(I,T,G) {
  const J=k=>JSON.parse(T[k]), packet=J("packet"), author=J("author"), manifest=J("manifest"), rb=J("readbacks");
  const checks=[]; const c=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>["git_blob","sha256","bytes"].every(k=>a&&b&&a[k]===b[k]);
  const roleMap={publisher:"publisher",workflow_pin:"workflow",config:"config",API:"API",exact_derivation:"derivation",generator:"generator",verifier:"verifier",inputs:"static_inputs",checks:"static_checks",reproduction:"reproduction_run",contract:"contract",source_scope:"scope",producer_terminal:"producer_terminal",prepared_source:"prepared_source",prepared_source_genuine:"source_review",current_required104:"current_required104",source_dependencies:"source_dependencies",fresh_bindings:"fresh_bindings"};
  for(const [field,role] of Object.entries(roleMap)) c("packet full body "+field,pin(packet[field],G.textPin(T[role])));
  for(const f of packet.files)c("packet file full identity "+f.role,pin(f.pin,G.textPin(T[f.role])));
  c("packet unique file paths",new Set(packet.files.map(x=>x.path)).size===packet.files.length);
  c("packet declared primary byte total",packet.files.reduce((s,x)=>s+x.pin.bytes,0)===packet.all_primary_ordinary_bytes_before_packet);
  c("packet additions include packet",packet.files.length+1===packet.expected_additions&&packet.expected_additions===34);
  c("packet zero overwrite delete",packet.expected_overwrites===0&&packet.expected_deletions===0);
  c("packet fixed ROOT156",packet.fixed_parent.commit==="305127fee2bb6e8898adea6613ccf5f642ab27e0"&&packet.fixed_parent.tree==="963b281bdb72733f4ba944b3a4d24286557e22ce");
  c("packet exact transformation census",same(packet.transformations,{publisher_groups:9,publisher_occurrences:12,workflow_groups:4,workflow_occurrences:13,publisher_bytes_unchanged:15240,headers_unchanged:11,complete_bodies_unchanged:10,archive_loop_body_unchanged:true,producer_success_predicates_unchanged:true,resource_changes:0}));
  c("packet actual slots all null",["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","actual_source_freeze","actual_source_admission","native_result","collector_genuine_review","first_activation"].every(k=>packet[k]===null));
  c("packet no source control edit",packet.source_controls_edited===false);
  c("packet actions all zero",Object.values(packet.actions).every(x=>x===0));
  c("author subject identity",author.candidate==="531c429cb74f234b6eb36e4cbc6282043979cffd"&&author.tree==="2512483da7238eaf2d70bf447c5d9be3466a55ba"&&author.sole_parent===packet.fixed_parent.commit&&author.parent_tree===packet.fixed_parent.tree);
  for(const field of ["packet","publisher","workflow","API","derivation"])c("author complete pin "+field,pin(author[field],G.textPin(T[field])));
  c("author exact baseline descriptor",same(author.actual_successful_baseline,packet.baseline));
  c("author exact producer descriptor",same(author.producer,packet.producer));
  c("author exact artifact descriptors",same(author.selected_originals,packet.selected_originals)&&same(author.download_order,packet.download_order));
  c("author exact static checks pin",pin(author.checks.static,G.textPin(T.static_checks)));
  c("author exact whole checks pin",pin(author.checks.whole,G.textPin(T.whole)));
  c("author exact reproduction pin",pin(author.checks.reproduction,G.textPin(T.reproduction_run)));
  c("author count arithmetic",author.checks.static_count===413&&author.checks.whole_count===1412&&author.checks.total===1825);
  c("author source scope counts",author.public_source_statements===2&&author.accepted_supplier_records===104);
  c("author findings all PASS",author.findings.length===author.findings_count&&author.findings_count===17&&author.findings.every(x=>x.result==="PASS"));
  c("author no requested changes",author.known_blockers.length===0&&author.source_changes_requested.length===0&&author.control_changes_requested.length===0);
  c("author actual slots null",["actual_source_freeze","actual_source_admission","native_result","first_ref"].every(k=>author[k]===null));
  c("author actions zero",Object.values(author.actions).every(x=>x===0));
  c("readback manifest counts",rb.count===manifest.full_payloads&&rb.count===38&&rb.bytes===manifest.full_bytes&&rb.bytes===2100788&&rb.payloads.length===38);
  c("readback uniqueness",new Set(rb.payloads.map(x=>x.path)).size===rb.payloads.length);
  c("readback every full flag",rb.status==="PASS"&&rb.all_full_bodies_verified===true&&rb.payloads.every(x=>x.full_ordinary_readback===true));
  for(const f of manifest.payloads) {
    const rr=rb.payloads.find(x=>x.path===f.path);
    c("readback exact member "+f.role,!!rr&&pin(rr.pin,f.pin)&&pin(rr.pin,G.textPin(T[f.role])));
  }
  const passed=checks.filter(x=>x.pass).length;
  return {schema:"p196.e8.fifth-source03-collector-independent-metadata-checks.v1",status:passed===checks.length?"PASS":"FAIL",passed,failed:checks.length-passed,checks,original_requests:0,opaque_reads:0,compiler_calls:0,ref_writes:0};
}
