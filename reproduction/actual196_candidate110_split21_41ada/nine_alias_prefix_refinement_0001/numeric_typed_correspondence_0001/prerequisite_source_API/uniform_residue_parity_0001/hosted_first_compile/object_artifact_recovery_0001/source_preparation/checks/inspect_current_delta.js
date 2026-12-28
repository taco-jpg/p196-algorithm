function inspectUniformRecoveryCurrentDelta(input){
 const {contract:c,mapping:m,sourceContract:s,scope,artifactMetadata,source,workflow,activation:a,derivations,receiptPins,sourcePins}=input,checks=[];
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 function check(id,pass,expected,actual){checks.push({id,pass:!!pass,expected,actual:expected===true&&actual===true?!!pass:actual});}
 function before(raw,left,right){const l=raw.indexOf(left),r=raw.indexOf(right);return l>=0&&r>=0&&l<r;}
 const expectedFields={repository:"taco-jpg/p196-algorithm",repository_id:1417407400,workflow_job:"artifact-recovery",expected_workspace:"/home/runner/work/p196-algorithm/p196-algorithm",object_custody_claimed:false,actual_recovery:null,proof_acceptance:false,P196:"UNRESOLVED"};
 for(const[k,v]of Object.entries(expectedFields))check("current_contract."+k,eq(c[k],v),v,c[k]);
 for(const[k,v]of Object.entries(scope.origin))check("origin."+k,eq(c.origin[k],v),v,c.origin[k]);
 for(const k of["id","name","size_in_bytes","archive_download_url","digest","expired"])check("artifact."+k,eq(c.artifact[k],scope.artifact[k]),scope.artifact[k],c.artifact[k]);
 check("artifact_metadata.unique",artifactMetadata.total_count===1&&artifactMetadata.artifacts.length===1,1,artifactMetadata.total_count);
 check("artifact_metadata.current",eq(artifactMetadata.artifacts[0],c.artifact),c.artifact,artifactMetadata.artifacts[0]);
 const limits={archive_bytes:11537297,archive_sha256:"1c71d95fab68d491cb3ee951fb2584529ac0a92509c342d6fbc442cf9c934568",archive_api_requests:1,signed_archive_requests:1,retries:0,role_count:1,role_bytes:16777216,total_role_bytes:16777216,part_bytes:1048576,published_total_bytes:50331648};
 for(const[k,v]of Object.entries(limits))check("limits."+k,c.limits[k]===v,v,c.limits[k]);
 check("object.scope",eq(c.object,scope.object),scope.object,c.object);
 check("object.source_contract",eq(s.expected_object,c.object),c.object,s.expected_object);
 check("object.size_within_limit",0<c.object.bytes&&c.object.bytes<=c.limits.role_bytes,true,0<c.object.bytes&&c.object.bytes<=c.limits.role_bytes);
 check("object.git_not_fabricated",s.object_git_blob===null&&s.serialized_object_received===false,null,s.object_git_blob);
 check("mapping.one",m.role_count===1&&m.rows.length===1&&s.role_count===1&&s.roles.length===1,1,m.rows.length);
 const row=m.rows[0];
 for(const[k,v]of Object.entries({index:1,role:c.object.role,source_absolute_path:c.object.path,archive_member:c.object.path.slice(1),expected_bytes:c.object.bytes,expected_sha256:c.object.sha256,original_stdout_cap:4194304}))check("mapping."+k,row[k]===v,v,row[k]);
 check("mapping.root",m.documented_archive_root==="/","/",m.documented_archive_root);
 check("mapping.actual_inventory_pending",m.actual_archive_inventory_observed===false,false,m.actual_archive_inventory_observed);
 check("mapping.action_revision_unobserved",m.resolved_upload_action_revision_observed===false,false,m.resolved_upload_action_revision_observed);
 for(const key of["role_mapping","integration_contract","origin_workflow","disposition","compiler_receipt","object_binding_receipt","kernel_receipt","axiom_receipt","origin_manifest"]){
  const p=receiptPins[key]??sourcePins[key];
  check("reference."+key,!!p&&c[key].bytes===p.bytes&&c[key].sha256===p.sha256&&c[key].git_blob===p.git_blob,p,c[key]);
 }
 for(const[k,v]of Object.entries(a.common_approval_fields)){if(k==="subject_source_commit")continue;const expected=({contract:sourcePins.contract,artifact_id:c.artifact.id,origin_source_commit:c.origin.source_commit,origin_run_id:c.origin.run_id,role_count:1})[k];check("activation.common."+k,eq(v,expected),expected,v);}
 for(const[k,v]of Object.entries({schema:c.activation.schema,authorized:false,contract:sourcePins.contract,script:sourcePins.script,workflow:sourcePins.workflow,reviewed_source_commit:null,reviewed_source_tree:null,source_manifest:null,independent_review:null,root_adoption:null,reservation:null}))check("activation.template."+k,eq(a.activation[k],v),v,a.activation[k]);
 check("activation.independent_status",a.independent_review_additions.status===c.activation.independent_status,c.activation.independent_status,a.independent_review_additions.status);
 check("activation.Root_status",a.root_adoption_additions.status===c.activation.root_status,c.activation.root_status,a.root_adoption_additions.status);
 check("activation.reservation_status",a.reservation_additions.status===c.activation.reservation_status,c.activation.reservation_status,a.reservation_additions.status);
 for(const k of["branch","workflow_path"])check("activation.reservation."+k,a.reservation_additions[k]===c[k],c[k],a.reservation_additions[k]);
 check("closed.original",c.closed_scopes.original_requests===1&&c.closed_scopes.original_raw_bytes===528562&&c.closed_scopes.original_retry===false,true,c.closed_scopes);
 check("closed.decoder",c.closed_scopes.decoder_invocations===1&&c.closed_scopes.original_and_decoder_permanently_closed===true,true,c.closed_scopes.decoder_invocations);
 check("contract.hash_literal",source.includes('CONTRACT_SHA256 = "'+sourcePins.contract.sha256+'"'),sourcePins.contract.sha256,source.match(/CONTRACT_SHA256 = "([^"]+)"/)?.[1]);
 check("source.no_stale_cardinality",!source.includes("== 37"),false,source.includes("== 37"));
 check("source.no_old_namespace",!source.includes("p196.lengthfive398.artifact_recovery"),false,source.includes("p196.lengthfive398.artifact_recovery"));
 check("source.expected_object_preflight",before(source,'"EXACT_SINGLE_OBJECT_CONTRACT"',"    def provider_preflight("),true,source.indexOf('"EXACT_SINGLE_OBJECT_CONTRACT"'));
 check("source.receipts_saved",source.includes('"compiler_receipt", "object_binding_receipt", "kernel_receipt",\n                    "axiom_receipt", "origin_manifest"'),true,true);
 const copy=source.slice(source.indexOf("    def inventory_and_copy("),source.indexOf("    def partition("));
 check("source.size_before_member_open",before(copy,'if info.file_size != self.contract["object"]["bytes"]:','with archive.open(info, "r")'),true,true);
 check("source.identity_before_parts",before(copy,'"RECOVERED_OBJECT_IDENTITY_MISMATCH"','row["parts"] = self.partition'),true,true);
 check("source.bytes_and_hash",copy.includes('whole["bytes"] != self.contract["object"]["bytes"]')&&copy.includes('whole["sha256"] != self.contract["object"]["sha256"]'),true,true);
 check("source.mismatch_retained",copy.includes('"OBJECT_IDENTITY_MISMATCH_ARCHIVE_RETAINED"')&&copy.includes('self.save_json("role_receipts/" + row["role"] + ".json", row)'),true,true);
 check("source.complete_single",source.includes('and len(self.role_rows) == 1 and len(recovered) > 0 and not unresolved'),true,true);
 check("workflow.branch",workflow.includes("      - "+c.branch+"\n"),c.branch,c.branch);
 check("workflow.package",workflow.split(c.package).length-1===2,2,workflow.split(c.package).length-1);
 check("workflow.path",workflow.includes(c.workflow_path),c.workflow_path,c.workflow_path);
 check("workflow.always_upload",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true"),true,true);
 check("workflow.only_recovery_entry",workflow.includes('python3 "$GITHUB_WORKSPACE/$PACKAGE/recover_artifact.py" --package "$GITHUB_WORKSPACE/$PACKAGE" --custody "$CUSTODY_DIR/evidence"'),true,true);
 for(const d of derivations){check("derivation."+d.path+".exact_inverse",d.exact_forward_and_positional_inverse===true,true,d.exact_forward_and_positional_inverse);check("derivation."+d.path+".not_executed",d.subject_executed===false,false,d.subject_executed);}
 return {schema:"p196.uniform_residue_parity_data0001.object_artifact_recovery.author_current_delta_checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_CURRENT_DELTA":"FAIL_SOURCE_ONLY_CURRENT_DELTA",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,adopted_donor_Root_checks:108,adopted_donor_peer_checks:637,old_accepted_checks_replayed:0,python_parse_calls:0,recovery_script_executions:0,archive_requests:0,original_requests:0,decoder_calls:0,proof_calls:0,ref_calls:0};
}