function spanMap(src){const lines=src.match(/[^\n]*(?:\n|$)/g).filter(Boolean),o=[];let pos=0;for(let i=0;i<lines.length;i++){const m=/^( *)(def|class) ([A-Za-z_]\w*)/.exec(lines[i]);if(m){let e=i+1;for(;e<lines.length;e++){const l=lines[e];if(l.trim()===""||/^\s*#/.test(l))continue;const ind=/^ */.exec(l)[0].length;if(ind<=m[1].length)break;}let body=lines.slice(i,e).join("").trimEnd()+"\n";o.push({name:m[1].length+":"+m[3],kind:m[2],start:pos,text:body});}pos+=lines[i].length;}return o;}

function reviewBoundaryOutputSuccessor(I,U,G){
 const checks=[],C=(id,pass)=>checks.push({id,pass:!!pass}),pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=I.delta,b=I.baseline.body,a=I.records.controller.body,p=d.controller.patches[0],inv=d.controller.inverse_patches[0];
 for(const [k,r] of Object.entries(I.records).filter(([k])=>!k.endsWith("_JSON"))){const actual=pin(r.body);C("read:"+k+":size",actual.bytes===r.bytes);C("read:"+k+":sha",actual.sha256===r.sha256);C("read:"+k+":git",actual.git_blob===r.git_blob&&r.git_blob===r.api_git_blob);}
 C("one_forward_one_inverse",d.controller.patches.length===1&&d.controller.inverse_patches.length===1);
 C("forward_slice",b.slice(p.offset,p.offset+p.before.length)===p.before);
 C("whole_forward",b.slice(0,p.offset)+p.after+b.slice(p.offset+p.before.length)===a);
 C("inverse_slice",a.slice(inv.offset,inv.offset+inv.before.length)===inv.before);
 C("whole_inverse",a.slice(0,inv.offset)+inv.after+a.slice(inv.offset+inv.before.length)===b);
 C("inverse_is_exact_swap",p.offset===inv.offset&&p.before===inv.after&&p.after===inv.before);
 C("before_identity",eq(pin(b),d.controller.before));C("after_identity",eq(pin(a),d.controller.after));
 C("exact_size_change",pin(a).bytes-pin(b).bytes===1143);
 const bs=I.extract(b),as=I.extract(a),bm=Object.fromEntries(bs.map(x=>[x.name,x])),am=Object.fromEntries(as.map(x=>[x.name,x]));
 C("no_declaration_add_remove",eq(bs.map(x=>x.name),as.map(x=>x.name)));
 C("only_restorer_changed",eq(bs.filter(x=>x.text!==am[x.name].text).map(x=>x.name),["0:restore_additional_module"]));
 for(const x of bs)if(x.name!=="0:restore_additional_module")C("unchanged_span:"+x.name,x.text===am[x.name].text);
 C("full_native_class_unchanged",bm["0:NativeGate"].text===am["0:NativeGate"].text);
 C("chunk_reconstruction_helper_unchanged",bm["0:boundary_chunk_zip"].text===am["0:boundary_chunk_zip"].text);
 C("zip_tail_and_dispatch_unchanged",bm["0:original_standalone_zip"].text===am["0:original_standalone_zip"].text);
 C("actual_intake_parser_unchanged",bm["0:boundary_spec"].text===am["0:boundary_spec"].text);
 C("restorer_prefix_exact",a.slice(0,p.offset)===b.slice(0,p.offset));
 C("restorer_tail_exact",a.slice(p.offset+p.after.length)===b.slice(p.offset+p.before.length));
 C("fixed_two_condition_dispatch",p.after.startsWith('    if module==BOUNDARY and spec["archive"].get("storage_schema")==BOUNDARY_CHUNK_STORAGE_SCHEMA:\n'));
 C("legacy_else_exact",p.after.endsWith("    else:\n"+p.before.replace(/^    /,"        ")));
 const required=[
 '"schema":"p196-fixed-boundary-original-archive-reference-v1"',
 '"status":"VALIDATED_ORIGINAL_ARCHIVE_REFERENCED_WITHOUT_REDUNDANT_ZIP_COPY"',
 '"module":module,"original":BOUNDARY_CHUNK_ORIGINAL',
 '"archive_descriptor":spec["archive"]',
 '"original_module_intake_descriptor":spec',
 '"recovery_provenance":BOUNDARY_CHUNK_RECOVERY',
 '"validated_archive_bytes":len(raw),"validated_archive_sha256":sha(raw)',
 '"computed_original_zip_git_blob":spec["archive"]["computed_git_blob"]',
 '"computed_original_zip_git_blob_status":"COMPUTED_ONLY"',
 '"original_zip_git_blob":None,"original_zip_git_blob_status":"ABSENT"',
 '"original_archive_body_embedded_in_this_evidence":False',
 '"original_archive_custody":"IMMUTABLE_AUTHENTICATED_CONSECUTIVE_CHUNKS"'
 ];
 required.forEach((s,n)=>C("provenance_field:"+n,p.after.includes(s)));
 C("record_uses_validated_basename",p.after.includes('record("original-inputs/"+Path(spec["archive"]["local_file"]).name+".provenance.json",{'));
 C("no_new_raw_body_output",p.after.split("    else:\n")[0].includes('sha(raw)')&&!p.after.split("    else:\n")[0].includes("put("));
 C("unchanged_source_snapshot",d.source_snapshot_unchanged==="c196d5490dce687e6aec215b09433d13973da474"&&a.match(/^SOURCE_PACKET_COMMIT=.*$/m)[0]===b.match(/^SOURCE_PACKET_COMMIT=.*$/m)[0]);
 C("unchanged_metadata_assertions",["workflow_changes","scope_changes","source_audit_review_changes","metadata_input_changes","selected_input_archive_changes","strict_native_stage_changes"].every(k=>d[k]===0));
 C("historical_report_exact",I.records.HISTORICAL_CHUNK_CONSUMER_REVIEW_JSON.body===I.priorReportBody);
 C("prior_issue_retained",JSON.parse(I.priorReportBody).blockers.includes("ROOT_REQUIRED_BOUNDARY_EVIDENCE_OUTPUT_DEDUPLICATION"));
 const cmp=I.compare,modified=cmp.files.filter(x=>x.status==="modified"),added=cmp.files.filter(x=>x.status==="added");
 C("actual_diff_complete",cmp.too_large!==true&&cmp.files.length===9);
 C("only_controller_modified",modified.length===1&&(modified[0].filename||modified[0].path).endsWith("/prepare_fourth_producers4_gate.py"));
 C("eight_document_additions",added.length===8&&added.every(x=>(x.filename||x.path).includes("/boundary-evidence-reference/")));
 const contract=JSON.parse(I.records.EVIDENCE_REFERENCE_CONTRACT_JSON.body);
 C("exact_removed_redundancy",contract.redundant_boundary_raw_input_bytes_avoided===54681896&&contract.known_distinct_existing_raw_input_bytes===47211890&&contract.prior_known_raw_input_total_bytes===101893786);
 C("final_size_honestly_unknown",contract.final_native_evidence_zip_size===null);
 C("no_new_native_or_payload_operation",!/(urlopen|requests\.|lean4checker|subprocess)/.test(p.after));
 return {schema:"p196-r134-boundary-output-successor-independent-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,blockers:checks.filter(x=>!x.pass).map(x=>x.id),python_invocations:0,original_evidence_validator_invocations:0,native_calls:0};
}
