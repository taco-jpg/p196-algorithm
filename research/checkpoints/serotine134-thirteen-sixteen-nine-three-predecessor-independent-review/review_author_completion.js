function reviewRecoveredThreePredecessorCompletion(C,I,U,G,P){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=t=>t.replace(/\s/g,"");
 const H=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const core="1c025ff01f7734ff7ea5130867304be8f4d13e36",docs="d2b667b86e74baf35a16c99e8071060628f7801b",final="c9e6cc44a3a388138bbd12d8146d1ff027150542",current394="febf3cdc86e1cdf754eb44af58f2bdb551559f0b";
 const source=I.candidate.source.text,audit=I.candidate.audit.text,raw=I.candidate.raw_type,args=I.candidate.caller_order;
 const name="actual196_thirteen_sixteen_nine_three_predecessor_profile",module="P196.Actual196NongrowthAdjacency.ThirteenSixteenNineThreePredecessorProfile",endpoint=module+"."+name;
 const allFiles={...I.author.documents,...C.files,"sources/ThirteenSixteenNineThreePredecessorProfile.lean.txt":source,"sources/ImportedAudit.lean.txt":audit};
 const select=t=>t.tree.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 test("actual source core metadata",C.core===core&&C.metadata.core.sha===core&&C.metadata.core.tree.sha==="64566ab5d70d76ce32fad4a915be4f0ce702ef03");
 test("actual complete author commit metadata",C.docs===docs&&C.metadata.docs.sha===docs&&C.metadata.docs.tree.sha==="63f4b159281423413087fc528a79f673d6c80505");
 test("actual author completion ordered parents",eq(C.metadata.docs.parents.map(p=>p.sha),[core,current394]));
 test("actual author receipt final metadata",C.final===final&&C.metadata.author_final.sha===final&&C.metadata.author_final.tree.sha==="9ca4727fd72df10ee4011cf1db0c1f0adf7708de");
 test("actual receipt sole parent",eq(C.metadata.author_final.parents.map(p=>p.sha),[docs]));
 for(const [before,after]of[["core","docs"],["docs","final"]]){
  for(let depth=0;depth<3;depth++){
   const a=C.lanes[before].chain[depth],b=C.lanes[after].chain[depth],path=C.author_prefix.split("/")[depth];
   test("no outside-prefix changes "+before+" to "+after+" depth"+depth,
    eq(select(C.trees[a.parent]).filter(e=>e.path!==path),select(C.trees[b.parent]).filter(e=>e.path!==path)));
   test("actual path edge "+after+" depth"+depth,C.trees[b.parent].tree.some(e=>e.path===path&&e.sha===b.entry.sha&&e.type==="tree"));
  }
 }
 function flatten(sha,prefix=""){const out={};for(const e of C.trees[sha].tree){if(e.type==="blob")out[prefix+e.path]=e;else Object.assign(out,flatten(e.sha,prefix+e.path+"/"));}return out;}
 const old=flatten(C.lanes.core.node),now=flatten(C.lanes.docs.node),sealed=flatten(C.lanes.final.node);
 const changed=Object.keys(now).filter(p=>!old[p]||old[p].sha!==now[p].sha),added=changed.filter(p=>!old[p]),modified=changed.filter(p=>old[p]);
 test("exact old nine paths",Object.keys(old).length===9);
 test("exact 30 additions and five document modifications",added.length===30&&modified.length===5&&Object.keys(old).every(p=>now[p]));
 test("exact five current modified document names",eq(modified.sort(),["API_BINDINGS.json","ARGUMENT.md","AUTHOR_CHECKS.json","CHECKPOINT.json","PROVIDER_BINDINGS.json"]));
 test("source directory unchanged through docs and final",C.lanes.core.packet_tree.tree.find(e=>e.path==="sources").sha===C.lanes.docs.packet_tree.tree.find(e=>e.path==="sources").sha&&C.lanes.docs.packet_tree.tree.find(e=>e.path==="sources").sha===C.lanes.final.packet_tree.tree.find(e=>e.path==="sources").sha);
 test("receipt-only final file delta",Object.keys(sealed).length===40&&Object.keys(now).every(p=>sealed[p].sha===now[p].sha)&&Object.keys(sealed).filter(p=>!now[p]).join(",")==="PUBLICATION_READBACK.json");
 for(const [path,e]of Object.entries(sealed)){
  const t=allFiles[path],pin=typeof t==="string"?H(t):{};
  test("current complete UTF-8 tree-bound body "+path,typeof t==="string"&&pin.bytes===e.size&&pin.git_blob===e.sha);
 }
 test("new source complete bytes unchanged",pinEq(H(source),C.current_source_pin)&&pinEq(H(source),I.candidate.source.pin));
 test("new audit complete bytes unchanged",pinEq(H(audit),C.current_audit_pin)&&pinEq(H(audit),I.candidate.audit.pin));
 const delta=JSON.parse(C.files["AUTHOR_COMPLETION_DELTA.json"]);
 test("five complete preservation frames",delta.frames.length===5&&eq(delta.frames.map(f=>f.path).sort(),modified.sort()));
 for(const f of delta.frames){
  test("complete old frame "+f.path,f.complete_before===I.author.documents[f.path]&&pinEq(H(f.complete_before),f.before_pin));
  test("complete current frame "+f.path,f.complete_after===C.files[f.path]&&pinEq(H(f.complete_after),f.after_pin));
  test("frame actual tree identities "+f.path,H(f.complete_before).git_blob===old[f.path].sha&&H(f.complete_after).git_blob===now[f.path].sha);
  test("exact inverse "+f.path,f.complete_after===allFiles[f.path]&&f.complete_before===I.author.documents[f.path]);
 }
 test("historical author checks are exact old file",C.files["HISTORICAL_AUTHOR_CHECKS.json"]===I.author.documents["AUTHOR_CHECKS.json"]);
 test("historical incomplete checkpoint is exact old file",C.files["HISTORICAL_CHECKPOINT.json"]===I.author.documents["CHECKPOINT.json"]);
 const m=JSON.parse(C.files["AUTHOR_INPUTS_MANIFEST.json"]);let joined="";
 for(let index=0;index<m.parts.length;index++){const p=m.parts[index],t=C.files[p.path];test("current full author input part "+index,p.index===index&&typeof t==="string"&&pinEq(H(t),p));joined+=t;}
 test("ten complete author input parts",m.parts.length===10);
 test("exact complete author input pin",pinEq(H(joined),m.whole)&&m.whole.bytes===1359435&&m.whole.sha256==="01449c418bf2dff48be7ddf5bad0fe94a8ed55c5a653acb942b303a81000e828");
 const A=JSON.parse(joined),api=JSON.parse(C.files["API_BINDINGS.json"]),pb=JSON.parse(C.files["PROVIDER_BINDINGS.json"]);
 test("author input exact source",A.source.content===source&&pinEq(H(A.source.content),A.source));
 test("author input exact audit",A.audit.content===audit&&pinEq(H(A.audit.content),A.audit));
 test("actual combined origins all bound",api.source_origin===core&&api.audit_origin===core&&api.source.commit===core&&api.audit.commit===core&&api.combined_source_checkpoint===core);
 test("no invented standalone pair",api.standalone_pair_commit===null);
 test("source and audit metadata pins",pinEq(api.source,I.candidate.source.pin)&&pinEq(api.audit,I.candidate.audit.pin));
 test("source and audit actual path strings",api.source.path===I.candidate.source.path&&api.audit.path===I.candidate.audit.path);
 test("exact sole endpoint",api.endpoints.length===1&&api.endpoints[0].endpoint===endpoint&&api.endpoints[0].raw_public_type===raw&&api.endpoints[0].raw_audit_type===raw);
 for(const key of["raw_public_types","raw_expanded_types"])test("full raw alias "+key,api[key][endpoint]===raw);
 for(const key of["full_public_types","full_expanded_types"])test("full trimmed alias "+key,api[key][endpoint]===raw.trim());
 test("literal full raw audit equality",P.auditExamples(audit)[0].raw_type===raw&&api.raw_public_and_audit_byte_identical===true&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 test("exact raw/trim UTF-8 sizes",api.raw_type_bytes===2121&&api.trimmed_type_bytes===2115&&H(raw).bytes===2121&&H(raw.trim()).bytes===2115);
 test("full nine caller map",eq(api.argument_order[endpoint],args)&&api.explicit_argument_counts[endpoint]===9&&eq(P.explicitArguments(raw),args));
 test("current standalone namespace opens",audit.includes("open DecimalDigits FoldedDecimal Lychrel196"));
 test("current strict audit settings",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
 test("all four provider records and full interfaces",pb.providers.length===4&&pb.public_interfaces.length===4);
 for(const q of pb.providers){
  const p=A.providers.find(p=>p.id===q.id),ev=I.evidence[q.id+"_source"],ea=I.evidence[q.id+"_audit"],er=I.evidence[q.id+"_peer"],f=C.provider_final_evidence[q.id],it=pb.public_interfaces.find(p=>p.id===q.id);
  test(q.id+" complete source equals independent original",p.source.content===ev.text&&pinEq(p.source,ev.pin)&&q.source.commit===ev.origin.commit);
  test(q.id+" complete audit equals independent original",p.audit.content===ea.text&&pinEq(p.audit,ea.pin)&&q.audit.commit===ea.origin.commit);
  test(q.id+" genuine report exact complete bytes",p.review.content===er.text&&pinEq(p.review,er.pin)&&q.genuine_report.commit===er.origin.commit);
  const declaration=P.declarations(ev.text).find(d=>d.name===p.name),auditType=P.auditExamples(ea.text).find(a=>a.raw_type===declaration.raw_type);
  test(q.id+" full public/audit raw types",it.raw_public_type===declaration.raw_type&&it.raw_audit_type===declaration.raw_type&&!!auditType);
  test(q.id+" full trimmed aliases",it.full_public_type===declaration.raw_type.trim()&&it.full_expanded_type===declaration.raw_type.trim());
  test(q.id+" full caller order",eq(it.arguments,P.explicitArguments(declaration.raw_type))&&eq(q.full_caller_order,it.arguments));
  test(q.id+" actual current source application",source.includes(it.application)&&it.application===p.call);
  test(q.id+" exact genuine final metadata",q.genuine_final===f.metadata.sha&&p.genuine_final===f.metadata.sha&&p.final_metadata.tree===f.metadata.tree.sha&&eq(p.final_metadata.parents,f.metadata.parents.map(x=>x.sha)));
  test(q.id+" final complete receipt actual pin",pinEq(H(p.final_receipt.content),f.receipt.pin)&&p.final_receipt.commit===f.metadata.sha&&p.final_receipt.path===f.receipt.path);
  let node=f.metadata.tree.sha;
  for(let depth=0;depth<f.path_chain.length;depth++){const e=f.path_chain[depth];test(q.id+" actual final receipt path edge "+depth,e.tree===node&&C.trees[node].tree.some(x=>x.path===e.entry.path&&x.sha===e.entry.sha&&x.type===e.entry.type));node=e.entry.sha;}
  test(q.id+" final path resolves exact receipt",node===f.receipt.pin.git_blob&&f.path_verified);
  test(q.id+" native/object status remains pending",q.native_acceptance===false&&q.portable_objects_ready===false);
 }
 const auditPath=pb.first_edge_audit_path,oldPath=I.thirteen_audit_path_binding;
 test("first-edge audit actual origin record",pb.providers[0].audit.commit===oldPath.commit&&auditPath.node.sha===oldPath.actual_audit_entry.sha&&auditPath.node.size===1384);
 const chainTrees=[oldPath.root_tree,oldPath.research_tree,oldPath.checkpoints_tree,oldPath.packet_tree,oldPath.sources_tree];
 test("first-edge complete five-edge tree chain",auditPath.chain.length===5&&auditPath.chain.every((e,i)=>e.tree===chainTrees[i]&&e.sha===(i<4?chainTrees[i+1]:oldPath.actual_audit_entry.sha)));
 test("current ThreeNineFour genuine report/final",pb.current_three_nine_four_genuine.report.commit==="f39b2b263f22aafc76ff2cc596e4325706a1702e"&&pb.current_three_nine_four_genuine.final===current394);
 const h=JSON.parse(C.files["SAME_HISTORY_DERIVATION.json"]);
 test("all three returned rows and 24 fields documented",h.returned_rows.length===3&&h.returned_row_field_count===24&&h.returned_rows.every(r=>r.fields.length===8));
 for(const r of h.returned_rows)for(let j=0;j<r.fields.length;j++)test("exact independently mapped "+r.row+" field "+j,norm(r.fields[j].literal)===norm(I.field_mapping.conclusion_rows[r.row][j].type)&&norm(raw).includes(norm(r.fields[j].literal)));
 test("40 full provider-field transports",h.provider_field_transports.length===40&&h.provider_field_transport_count===40);
 for(const [i,t]of h.provider_field_transports.entries()){const it=pb.public_interfaces.find(p=>p.id===t.provider);test("provider-field literal and proof binding "+i,norm(it.raw_public_type).includes(norm(t.source_field_literal))&&source.includes(t.proof_binding));}
 test("zero-arm exact row prefixes",eq(h.zero_arm.prefixes,[[6,18,4],[3,9,2],[1,9,11]]));
 test("one-arm exact row prefixes",eq(h.one_arm.prefixes,[[6,18,9],[3,9,4],[1,9,12]]));
 test("ThreeNineFour width5 retained and W7 supplied by SixEighteenNine",h.one_arm.three_nine_four_unchanged_width.includes("width5")&&h.one_arm.final_width==="7 <= W from SixEighteenNine");
 test("no branch exclusion claim",h.zero_arm.global_exclusion===false&&h.one_arm.global_exclusion===false);
 test("Foundation current-clock derivation recorded",eq(h.public_clock_argument.inequalities,["6 <= W","2*Q <= k+7","W=Q"])&&h.public_clock_argument.consequence==="5 <= k"&&h.public_clock_argument.orbit_evaluation===false);
 const assembly=JSON.parse(C.files["SOURCE_ASSEMBLY.json"]);
 test("complete source assembly exact",assembly.preamble+assembly.complete_public_declaration+assembly.suffix===source);
 test("zero copied private declarations",Array.isArray(assembly.copied_private_declarations)&&assembly.copied_private_declarations.length===0);
 const publication=JSON.parse(C.files["SOURCE_PUBLICATION.json"]),pmeta=publication.actual_combined_source_checkpoint;
 test("author actual source-publication metadata",pmeta.sha===core&&pmeta.tree===C.metadata.core.tree.sha&&eq(pmeta.parents,C.metadata.core.parents.map(p=>p.sha)));
 test("author no separate source pair",publication.standalone_pair_commit===null);
 const cp=JSON.parse(C.files["CHECKPOINT.json"]),receipt=JSON.parse(C.files["PUBLICATION_READBACK.json"]),checksA=JSON.parse(C.files["AUTHOR_CHECKS.json"]);
 test("current completed author status",cp.status==="AUTHOR_STATIC_COMPLETE_GENUINE_NATIVE_PENDING"&&cp.source_origin===core&&cp.audit_origin===core);
 test("current author 287 separate from historical26",checksA.checks_passed===287&&checksA.checks_failed===0&&cp.current_checks.passed===287&&cp.historical_preliminary_checks.passed===26&&cp.historical_preliminary_checks.accumulated===false);
 test("complete returned author reproduction",C.author_reproduction.exact_saved_payload&&C.author_reproduction.result.checks_passed===287&&C.author_reproduction.result.checks_failed===0&&C.author_reproduction.result.generated_documents===15&&C.author_reproduction.result.all_generated_documents_exact);
 test("receipt actual source and docs identities",receipt.source_and_audit_origin===core&&receipt.actual_author_documentary_commit.sha===docs);
 test("receipt reports unchanged complete API",receipt.public_api.endpoints===1&&receipt.public_api.explicit_callers===9&&receipt.public_api.raw_type_bytes===2121&&receipt.public_api.trimmed_type_bytes===2115&&receipt.current_source_audit_unchanged===true);
 test("receipt native/object pending",receipt.native_acceptance===false&&receipt.portable_provider_objects_ready===false&&receipt.lean_parse_verified===false);
 test("runtime interruption openly recorded",C.runtime_loss.lost_unpublished_counts.documentary===188&&C.runtime_loss.lost_unpublished_counts.report_contract===45&&C.runtime_loss.no_native_original_binary_ref_operation_in_flight===true);
 test("no source/native/scalar or acquisition execution",Object.values(C.operations).every(x=>x===0||x===false));
 return{schema:"p196-recovered-three-predecessor-author-completion-review-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_changes:0,all_six_documentary_items_closed:checks.every(x=>x.pass),native_acceptance:false,operations:C.operations};
}
