function reviewFourteenWidthCore(i,H,P){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const s=i.source.content,a=i.audit.content,old=i.baseline_source.content,ba=i.baseline_audit.content,prior=JSON.parse(i.baseline_review.content),ds=P(s),bs=P(old),pub=ds.find(x=>!x.private),opub=bs.find(x=>!x.private),ep=prior.endpoints[0],frame=i.derived_frame;
 for(const role of ["source","audit"]){
  const current=i[role],p=H(current.content),baseline=i["baseline_"+role],bp=H(baseline.content);
  add(role+" exact current full pin",pinEq(p,i.config[role+"_pin"])&&pinEq(p,current.pin));
  add(role+" actual Git metadata",current.sha===p.git_blob);
  add(role+" exact paired origin",current.commit===i.config.pair&&current.path===i.config.prefix+"/sources/"+(role==="source"?"FourteenThirteenNineIncomingProfile.lean.txt":"ImportedAudit.lean.txt"));
  add(role+" baseline exact genuine pin",pinEq(bp,prior[role])&&prior[role].git_blob_sha1===bp.git_blob);
  add(role+" baseline original identity",prior[role].commit===i.config.baseline_pair&&baseline.origin.commit===prior[role].commit&&baseline.origin.path===prior[role].path);
 }
 const pp=H(i.baseline_review.content);
 add("actual baseline genuine complete pin",pp.bytes===13326&&pp.git_blob==="94f0c5e25ca04f76babb9fba9ce72b78db0ceda7"&&pp.sha256==="c2c440f681b6d96fae7c347e04a654be9f6227adbd386b9e3c84d49785b692e0"&&i.baseline_review.sha===pp.git_blob);
 add("baseline exact reviewed origin",i.baseline_review.commit===i.config.baseline_review&&i.baseline_review.path===i.config.baseline_review_path&&prior.reviewed_commit===i.config.baseline_pair);
 add("historical source pass/native-pending retained",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.checks_passed===50&&prior.checks_failed===0&&prior.blockers.length===0&&prior.native_acceptance===false);
 add("nine ordered declarations preserved",ds.length===9&&bs.length===9&&eq(ds.map(x=>[x.kind,x.name,x.private]),bs.map(x=>[x.kind,x.name,x.private])));
 add("eight private /one public preserved",ds.filter(x=>x.private).length===8&&ds.filter(x=>!x.private).length===1);
 for(let n=0;n<ds.length;n++){add(ds[n].name+" exact signature",ds[n].raw_type===bs[n].raw_type);if(ds[n].private)add(ds[n].name+" complete unchanged private declaration",ds[n].text===bs[n].text);}
 add("one public proof changed",ds.filter((x,n)=>x.text!==bs[n].text).length===1&&pub.text!==opub.text&&pub.name==="actual196_fourteen_thirteen_nine_incoming_profile");
 add("exact 118-byte delta",H(s).bytes-H(old).bytes===118);
 add("whole-source forward exact",old.split(frame.before).length===2&&old.replace(frame.before,frame.after)===s);
 add("whole-source inverse exact",s.split(frame.after).length===2&&s.replace(frame.after,frame.before)===old);
 add("complete frame pins",pinEq(H(frame.before),frame.before_pin)&&pinEq(H(frame.after),frame.after_pin));
 add("all bytes outside local proof exact",s.replace(frame.after,"<width-proof>")===old.replace(frame.before,"<width-proof>"));
 add("entire audit byte-identical",a===ba);
 const raw=pub.raw_type,at=a.indexOf("example"),ar=a.slice(at+7,a.indexOf(":=",at));
 add("one full audit example",(a.match(/^example\b/gm)||[]).length===1);
 add("literal raw source/audit equality",raw===ar);
 add("raw889 /trim883 type bytes",H(raw).bytes===889&&H(raw.trim()).bytes===883);
 add("complete baseline raw public type",raw===opub.raw_type&&raw===prior.raw_public_types[ep]);
 add("complete baseline raw audit type",ar===prior.raw_expanded_types[ep]);
 add("complete baseline trimmed types",raw.trim()===prior.full_public_types[ep]&&ar.trim()===prior.full_expanded_types[ep]);
 add("nine literal direct-term caller arguments",a.includes(":=\n  "+ep+" k W d hk hcanon hW h0 h1 h2\n")&&prior.explicit_argument_counts[ep]===9);
 add("exact namespace",s.includes("namespace "+prior.module+"\n")&&s.endsWith("end "+prior.module+"\n"));
 add("Foundation-only import retained",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"])&&eq(s.match(/^import .+$/gm),old.match(/^import .+$/gm)));
 add("four strict source options unchanged",eq(s.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm))&&(s.match(/^set_option .+$/gm)||[]).length===4);
 add("source/audit axiom prints intact",(s.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+ep&&(a.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+ep);
 add("no proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|by_contra)\b/.test(s+"\n"+a));
 add("W=L orientation retained",pub.text.includes("have hWL : W = L := by\n    simpa only [nextWidth,if_pos hng] using hrwidth.symm\n  subst hWL"));
 add("original reflected depth2 equality retained",frame.after.includes("have hind : W-3 = 2 := by omega\n      have hbad : carry (columnSum r W) 2 = 1 := by\n        simpa only [hind] using hh3"));
 add("explicit low depth2 identity",frame.after.includes("have hl2n : carry (columnSum r W) 2 = 0 := hl2"));
 add("typed equality transitivity",frame.after.includes("have hfalse : (0 : Nat) = 1 := hl2n.symm.trans hbad"));
 add("constructor discrimination",frame.after.endsWith("      cases hfalse\n"));
 const tail="  have hboundary : W = 6 →";
 add("unchanged width6 and witness suffix",s.slice(s.indexOf(tail))===old.slice(old.indexOf(tail)));
 for(const fragment of ["(hk : 0 < k)","(hcanon : Canonical (orbit 196 k) d W)","(hW : 5 ≤ W)","6 ≤ W ∧ ∃ r","Canonical (orbit 196 (k-1)) r W","nextColumns (columnSum r W) W i = columnSum d W i","= [7,6,9+5*b]","= [0,0,0,b]","= [0,0,1,1]","(W = 6 → b = 1)"])add("retained full public field "+fragment,raw.includes(fragment));
 const fail=JSON.parse(i.failure["ORIGINAL_ACCEPTANCE.json"].content),err=i.failure["LEAN_ERRORS.txt"].content,mod=prior.module;
 for(const [name,r] of Object.entries(i.failure)){const p=H(r.content);add(name+" exact saved Git text",pinEq(p,r.pin)&&r.sha===p.git_blob&&r.commit===i.config.failure_commit&&r.path===i.config.failure_prefix+"/"+name);}
 add("actual failed-run identity",fail.identity.run_id===51996101172&&fail.identity.job_id===160765217074&&fail.identity.run_attempt===1&&fail.identity.head==="2b034f5e9e8dc074f0a14c8799ee7e9bc4708d62");
 add("actual partial parser166 PASS",fail.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&fail.checks_passed===166&&fail.checks_failed===0&&fail.blockers.length===0);
 add("only TwoNine full2 accepted",fail.accepted.length===1&&fail.accepted[0].module==="P196.Actual196NongrowthAdjacency.TwoNineAffineUpperIncomingProfile"&&fail.accepted[0].endpoints.length===2);
 add("Fourteen failed /OneSeven unattempted",eq(fail.partition.failed,[mod])&&eq(fail.partition.unattempted,["P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile"])&&eq(fail.failed_stages,["02-compile"]));
 const fs=fail.stages.find(x=>x.module===mod&&x.kind==="compile");
 add("failed stage binds exact old source",!!fs&&fs.status==="FAILED"&&fs.source_hashes_before[mod]===H(old).sha256&&fs.source_hashes_after[mod]===H(old).sha256);
 add("no failed object acceptance",!!fs&&fs.object_hashes_before[mod]===null&&fs.object_hashes_after[mod]===null);
 add("actual166:6 omega diagnostic retained",err.includes("FourteenThirteenNineIncomingProfile.lean:166:6: error: omega")&&old.split("\n")[165].trim()==="omega");
 add("error-recovery sorryAx retained as failed evidence",err.includes("sorryAx")&&fs.returncode!==0);
 add("literal residual retained without compiler-cause inference",err.includes("carry (columnSum r W) (2 + 1)")&&err.includes("carry (columnSum r W) 3"));
 add("distinct author/reviewer with analogous repair disclosed",i.independence.author!==i.independence.reviewer&&i.independence.disclosure.includes("analogous TwoNine"));
 add("no reviewer source/runtime actions",["source_edits","scalar_diagnostic_invocations","accepted_proof_reexecutions","native_actions","original_endpoint_requests","binary_reads","intake_invocations","ref_mutations"].every(k=>i.independence[k]===0));
 return {schema:"p196-fourteen-thirteen-width-core-review-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,endpoints:[ep],raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:ar},full_public_types:{[ep]:raw.trim()},full_expanded_types:{[ep]:ar.trim()},explicit_argument_counts:{[ep]:9},argument_order:{[ep]:["k","W","d","hk","hcanon","hW","h0","h1","h2"]},type_pins:{[ep]:H(raw)},trimmed_type_pins:{[ep]:H(raw.trim())}};
}


function reviewFourteenWidthDocuments(i,H,P,core){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),parse=n=>JSON.parse(i.docs[n].content);
 const api=parse("API_BINDINGS.json"),delta=parse("REPAIR_DELTA.json"),author=parse("AUTHOR_INPUTS.json"),authorChecks=parse("AUTHOR_CHECKS.json"),provenance=parse("FAILURE_AND_PROVENANCE.json"),checkpoint=parse("CHECKPOINT.json"),ep=core.endpoints[0],old=i.baseline_source.content,s=i.source.content;
 const files=i.documentary_directory;
 add("ten complete author documentary files",files.length===10&&Object.keys(i.docs).filter(n=>n!=="PUBLICATION_READBACK.json").length===10);
 for(const d of files){const r=i.docs[d.name],p=H(r.content);add("actual complete documentary identity "+d.name,pinEq(p,r.pin)&&r.sha===p.git_blob&&d.sha===p.git_blob&&d.bytes===p.bytes&&r.commit===i.documentation.commit&&r.path===d.path);}
 for(const role of ["source","audit"])add("documented exact paired "+role,api[role].commit===i.config.pair&&api[role].path===i[role].path&&pinEq(api[role],H(i[role].content)));
 add("documentary exact module and endpoint",api.module===JSON.parse(i.baseline_review.content).module&&eq(api.endpoints,core.endpoints));
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])add("documentary full "+k,eq(api[k],core[k]));
 add("documentary raw/expanded equality flags",api.raw_public_and_audit_byte_identical===true&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("documentary full argument maps",eq(api.explicit_argument_counts,core.explicit_argument_counts)&&eq(api.argument_order,core.argument_order));
 add("documentary exact imports/axiom queries",eq(api.imports,["P196.Foundations.LychrelDigitSums"])&&eq(api.source_axiom_commands,core.endpoints)&&eq(api.audit_axiom_commands,core.endpoints));
 add("documentary native status pending",api.native_acceptance===false&&api.observed_current_axioms===null);
 add("delta exact paired history",delta.baseline_pair===i.config.baseline_pair&&delta.repaired_pair===i.config.pair);
 add("one complete declared replacement",delta.frame_count===1&&delta.frames.length===1);
 const f=delta.frames[0];
 add("author frame exact whole-source forward",old.split(f.before).length===2&&old.replace(f.before,f.after)===s);
 add("author frame exact whole-source inverse",s.split(f.after).length===2&&s.replace(f.after,f.before)===old&&f.inverse_before===f.after&&f.inverse_after===f.before);
 add("author frame equals suffix of independent wider frame",i.derived_frame.before.endsWith(f.before)&&i.derived_frame.after.endsWith(f.after));
 add("complete public before declaration exact",delta.complete_public_declaration_before.trimEnd()===P(old).find(x=>!x.private).text);
 add("complete public after declaration exact",delta.complete_public_declaration_after.trimEnd()===P(s).find(x=>!x.private).text);
 add("documentary byte and identity flags",delta.bytes_delta===118&&f.delta_bytes===118&&delta.whole_source_forward===true&&delta.whole_source_inverse===true&&delta.all_nine_declaration_headers_unchanged===true&&delta.all_eight_private_declarations_unchanged===true&&delta.full_public_type_unchanged===true&&delta.audit_unchanged===true);
 const matchAlias=(p,v)=>p.bytes===v.bytes&&p.sha256===v.sha256&&p.git_blob===v.git_blob_sha1;
 add("author frame baseline/current full pins",matchAlias(H(old),f.before_whole_source_pin)&&matchAlias(H(s),f.after_whole_source_pin)&&matchAlias(H(i.audit.content),f.audit_pin));
 add("width6 documentary suffix is exact",delta.remaining_boundary.unchanged===true&&old.includes(delta.remaining_boundary.source)&&s.includes(delta.remaining_boundary.source));
 for(const key of ["source","audit","baseline_source","baseline_audit","baseline_review"]){
  const r=author.records[key],actual=i[key],origin=key.startsWith("baseline_")&&key!=="baseline_review"?actual.origin:actual;
  add("author input exact authenticated "+key,r.content===actual.content&&r.commit===origin.commit&&r.path===origin.path&&pinEq(r.pin,H(actual.content)));
 }
 add("author input exact declared frame",eq(author.delta,f)&&author.paired_commit===i.config.pair&&author.endpoint===ep);
 add("author source check counts attributed only",authorChecks.checks_passed===51&&authorChecks.checks_failed===0&&authorChecks.checks.length===51&&authorChecks.checks.every(x=>x.pass===true));
 add("author source complete raw map matches independently",authorChecks.raw_public_type===core.raw_public_types[ep]&&authorChecks.raw_expanded_type===core.raw_expanded_types[ep]&&authorChecks.full_public_type===core.full_public_types[ep]);
 add("author checker has no native process",!/\b(?:child_process|spawnSync|execSync|fetch\(|https?:\/\/)/.test(i.docs["check_repair.js"].content)&&i.docs["reproduce_repair.cjs"].content.includes("repair text/static reproduction mismatch"));
 add("current author inputs source-only",author.native_acceptance===false&&authorChecks.native_acceptance===false&&Object.values(author.operations).every(v=>v===0));
 add("exact documented historical genuine report",provenance.prior_genuine_source_review.commit===i.config.baseline_review&&provenance.prior_genuine_source_review.path===i.config.baseline_review_path&&pinEq(provenance.prior_genuine_source_review,H(i.baseline_review.content)));
 for(const [key,name] of [["receipt","ORIGINAL_ACCEPTANCE.json"],["diagnostic","LEAN_ERRORS.txt"]]){
  const r=provenance.inputs.records[key],actual=i.failure[name];
  add("actual failure copy exact "+key,r.content===actual.content&&r.commit===actual.commit&&r.path===actual.path&&pinEq(r.pin,H(actual.content)));
 }
 add("actual failure partition copied exactly",eq(provenance.inputs.records.receipt.parsed,JSON.parse(i.failure["ORIGINAL_ACCEPTANCE.json"].content))&&eq(checkpoint.original_failure_partition,JSON.parse(i.failure["ORIGINAL_ACCEPTANCE.json"].content).partition));
 add("failure provenance exact current and baseline origins",provenance.saved_failure_commit===i.config.failure_commit&&provenance.current_source_pair===i.config.pair&&provenance.failed_original_source_pair===i.config.baseline_pair);
 add("18 author failure-binding checks attributed separately",provenance.binding_result.checks_passed===18&&provenance.binding_result.checks_failed===0&&provenance.binding_result.checks.length===18&&provenance.binding_result.checks.every(x=>x.pass===true)&&provenance.binding_result.original_parser_reexecuted===false);
 add("failed sorryAx and unattempted partition qualified",provenance.qualification.includes("sorryAx")&&provenance.qualification.includes("TwoNine alone is accepted")&&provenance.qualification.includes("OneSeven was unattempted")&&provenance.qualification.includes("without claiming a unique compiler-internal cause"));
 add("documentary current review and native status separate",provenance.current_genuine_review.reviewer==="Incoming"&&provenance.current_genuine_review.status==="PENDING"&&provenance.current_native_acceptance===false&&checkpoint.genuine_reviewer==="Incoming"&&checkpoint.genuine_review_status==="PENDING"&&checkpoint.native_acceptance===false);
 add("checkpoint actual source/failure origins",checkpoint.paired_commit===i.config.pair&&checkpoint.saved_failure_commit===i.config.failure_commit&&checkpoint.failed_original_source_pair===i.config.baseline_pair);
 add("checkpoint exact paired role pins",["source","audit"].every(k=>checkpoint[k].commit===i[k].commit&&checkpoint[k].path===i[k].path&&pinEq(checkpoint[k],H(i[k].content))));
 add("checkpoint source pair readbacks exact",checkpoint.source_pair_complete_readbacks.length===2&&checkpoint.source_pair_complete_readbacks.every(r=>r.complete===true&&r.exact===true&&r.commit===i.config.pair&&[i.source,i.audit].some(x=>r.path===x.path&&pinEq(r,H(x.content)))));
 add("checkpoint no author runtime actions",Object.values(checkpoint.operations).every(v=>v===0));
 const changes=i.comparisons.pair_to_docs.files,paths=files.map(x=>x.path).sort();
 add("actual pair-to-docs exact ten additions",changes.length===10&&changes.every(x=>x.status==="added")&&eq(changes.map(x=>x.filename||x.path).sort(),paths));
 add("actual author diff contains no source edits",changes.every(x=>!(x.filename||x.path).includes("/sources/")));
 add("argument preserves scope and author direction",i.docs["ARGUMENT.md"].content.includes("Root supplied the actual original compiler diagnosis")&&i.docs["ARGUMENT.md"].content.includes("R126 authored this exact one-frame")&&i.docs["ARGUMENT.md"].content.includes("no unique compiler-internal cause is asserted"));
 return{schema:"p196-fourteen-thirteen-width-documentary-review-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}

function reviewFourteenWidthPublication(i,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const r=i.docs["PUBLICATION_READBACK.json"],p=H(r.content),receipt=JSON.parse(r.content);
 add("author final receipt complete expected pin",p.bytes===9146&&p.git_blob==="acbe804ca6cb886db46c6543c748e598b0a01a72"&&p.sha256==="000b285369ffcd36eb6482573db7e762c492b5489b9bcf11a45cd89d87bee523"&&pinEq(p,r.pin)&&r.sha===p.git_blob);
 add("author final receipt immutable locator",r.commit===i.documentation.final&&r.path===i.config.prefix+"/PUBLICATION_READBACK.json");
 add("author receipt exact paired/documentary origins",receipt.paired_commit===i.config.pair&&receipt.documentary_commit===i.documentation.commit&&receipt.saved_failure_commit===i.config.failure_commit);
 const inputs=[i.source,i.audit,...Object.entries(i.docs).filter(([k])=>k!=="PUBLICATION_READBACK.json").map(([,v])=>v)];
 add("twelve complete author source/document reads",receipt.complete_readbacks.length===12&&receipt.complete_readbacks.every(x=>x.complete===true&&x.exact===true)&&inputs.length===12);
 add("all author readbacks match authenticated texts",receipt.complete_readbacks.every(x=>inputs.some(y=>x.commit===y.commit&&x.path===y.path&&pinEq(x,H(y.content)))));
 add("author source pair exact two additions",receipt.source_pair_added_paths.length===2&&receipt.source_pair_added_paths.every(x=>x.status==="added"&&[i.source,i.audit].some(y=>y.path===x.path&&H(y.content).git_blob===x.git_blob)));
 add("author documents exact ten additions",receipt.documentary_added_paths.length===10&&receipt.documentary_added_paths.every(x=>x.status==="added"&&i.documentary_directory.some(y=>y.path===x.path&&y.sha===x.git_blob)));
 const changes=i.comparisons.docs_to_final.files;
 add("actual final is sole receipt addition",changes.length===1&&changes[0].status==="added"&&(changes[0].filename||changes[0].path)===r.path);
 add("actual final commit and sole documentary parent",i.final_metadata.sha===i.documentation.final&&i.final_metadata.parents.length===1&&i.final_metadata.parents[0].sha===i.documentation.commit);
 add("receipt current source/native flags preserved",receipt.source_pair_unchanged===true&&receipt.source_only===true&&receipt.native_acceptance===false&&receipt.receipt_only_child===true);
 add("receipt all operation counters remain zero",Object.values(receipt.operations).every(v=>v===0));
 add("author publication retries retained separately",receipt.publication_history.length===2&&receipt.publication_history[0].operation==="create_tree");
 return{schema:"p196-fourteen-thirteen-width-publication-review-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}

function reviewFourteenWidth(i,H,P){
 const core=reviewFourteenWidthCore(i,H,P),docs=reviewFourteenWidthDocuments(i,H,P,core),publication=reviewFourteenWidthPublication(i,H);
 const checks=[...core.checks,...docs.checks,...publication.checks];
 return {...core,schema:"p196-independent-fourteen-thirteen-width-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,current_sections:{source_api_and_failure:core.checks_passed,documentary:docs.checks_passed,publication:publication.checks_passed}};
}
