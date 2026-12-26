function reviewTwoNineWidthRepair(input,H) {
  const checks=[],findings=[];
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>{const p=H.pin(s);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
  const records=input.records;
  for(const [name,r] of Object.entries(records)){const p=pin(r.content);check("complete actual input pin "+name,eq(p,r.pin)&&(!r.reported_git||r.reported_git===p.git_blob));}
  const old=records.baseline_source.content,source=records.source.content,audit=records.audit.content,oldAudit=records.baseline_audit.content;
  const prior=JSON.parse(records.baseline_peer.content),result=JSON.parse(records.saved_failure.content);
  check("actual prior genuine source status",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.checks_failed===0&&prior.blockers.length===0&&prior.native_acceptance===false);
  check("actual prior source/audit origins",prior.reviewed_commit===records.baseline_source.commit&&prior.source.commit===records.baseline_source.commit&&prior.audit.commit===records.baseline_audit.commit);
  check("actual prior full2 preserved",prior.endpoints.length===2&&Object.values(prior.explicit_argument_counts).every(n=>n===11));
  for(const role of ["source","audit"]){const rec=records["baseline_"+role],p=prior[role];check("actual baseline report full pin "+role,p.bytes===rec.pin.bytes&&p.sha256===rec.pin.sha256&&(p.git_blob_sha1||p.git_blob)===rec.pin.git_blob);}
  check("current paired source/audit origins equal",records.source.commit===records.audit.commit);
  check("entire audit byte-exact",audit===oldAudit);
  function decls(s){const matches=[...s.matchAll(/^(?:private\s+)?(?:def|theorem|lemma)\s+([A-Za-z0-9_']+)/gm)];return matches.map((m,i)=>{let end=i+1<matches.length?matches[i+1].index:s.length;const tail=s.slice(m.index,end),pr=tail.search(/^#print axioms |^end /m);if(pr>=0)end=m.index+pr;const text=s.slice(m.index,end),split=text.indexOf(":=");return {name:m[1],start:m.index,end,text,header:text.slice(0,split),body:text.slice(split)};});}
  const bd=decls(old),cd=decls(source);
  check("all21 declaration identities retained",bd.length===21&&eq(bd.map(x=>x.name),cd.map(x=>x.name)));
  const changed=[];
  for(let i=0;i<bd.length;i++){const b=bd[i],c=cd[i];check("complete declaration header "+b.name,b.header===c.header);const same=b.body===c.body;if(!same)changed.push(b.name);check("body unchanged except measured private width lemma "+b.name,same||b.name==="nongrowing_two_nine_affine_upper_profile");}
  check("exact single changed private declaration",eq(changed,["nongrowing_two_nine_affine_upper_profile"]));
  const before=bd.find(x=>x.name===changed[0]),after=cd.find(x=>x.name===changed[0]);
  check("whole source full forward replacement exact",Boolean(before&&after)&&old.slice(0,before.start)+after.text+old.slice(before.end)===source);
  check("whole source full inverse replacement exact",Boolean(before&&after)&&source.slice(0,after.start)+before.text+source.slice(after.end)===old);
  const statements=s=>[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>{const start=m.index+m[0].length,stop=s.indexOf(":=",start);return {name:m[1],raw:s.slice(start,stop),trim:s.slice(start,stop).trim()};});
  const oldPub=statements(old),pub=statements(source);
  check("all complete public source types preserved",eq(oldPub,pub));
  const module=prior.module,endpoints=pub.map(p=>module+"."+p.name);
  check("same exact full2 public names",eq(endpoints,prior.endpoints));
  const examples=[...audit.matchAll(/^example\b/gm)],rawPublic={},rawExpanded={},fullPublic={},fullExpanded={};
  check("full2 imported examples",examples.length===2);
  for(let i=0;i<pub.length;i++){const f=endpoints[i],m=examples[i],start=m.index+m[0].length,stop=audit.indexOf(":=",start);rawPublic[f]=pub[i].raw;fullPublic[f]=pub[i].trim;rawExpanded[f]=audit.slice(start,stop);fullExpanded[f]=rawExpanded[f].trim();check("full literal public/audit type "+f,fullPublic[f]===fullExpanded[f]);check("prior exact trimmed type "+f,fullPublic[f]===prior.full_public_types[f]&&fullExpanded[f]===prior.full_expanded_types[f]);}
  for(const [label,re] of [["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["axiom commands",/^#print axioms .+$/gm],["namespace",/^namespace .+$/gm]])check("exact source "+label,eq([...old.matchAll(re)].map(m=>m[0]),[...source.matchAll(re)].map(m=>m[0])));
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),sprints=[...source.matchAll(/^#print axioms (.+)$/gm)],aprints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("all source FQN axiom commands",eq(sprints.map(m=>m[1]),endpoints));
  check("all audit FQN axiom commands",eq(aprints,endpoints));
  check("source prints remain inside namespace",sprints.every(m=>m.index>source.indexOf("namespace "+module)&&m.index<source.lastIndexOf("end "+module)));
  check("sole audit module import",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
  check("no new trust escape",!/^\s*(?:axiom|unsafe|opaque)\b/m.test(source)&&! /\b(?:sorry|admit|native_decide|run_tac)\b/.test(source));
  const args=prior.argument_order||{};
  for(const f of endpoints){const tail=audit.slice(audit.indexOf(":=",examples[endpoints.indexOf(f)].index)+2);const line=tail.split("\n").find(x=>x.includes(f));const expected=args[f];check("full eleven caller application "+f,Boolean(line)&&(!Array.isArray(expected)||line.trim().endsWith(expected.join(" "))));}
  check("actual saved original failure parsed",result.transcript_valid===true&&result.checks_passed===75&&result.checks_failed===0&&result.accepted_module_count===0&&result.accepted_endpoint_count===0);
  check("actual source-rejected original identity",result.identity.run_id===51992277603&&result.identity.job_id===160753048334&&result.identity.run_attempt===1);
  check("only first TwoNine failed",eq(result.partition.failed,[module])&&result.partition.accepted.length===0&&result.partition.unattempted.length===2);
  check("saved first failure source is actual prior bytes",result.stages.length===1&&result.stages[0].source_hashes_before[module]===records.baseline_source.pin.sha256&&result.stages[0].source_hashes_after[module]===records.baseline_source.pin.sha256);
  check("failed original has no accepted object",result.stages[0].object_hashes_after[module]===null&&result.stage_record_bindings[0].status==="FAILED");
  const diagnostic=records.saved_diagnostics.content;
  check("actual two measured error sites",diagnostic.includes(".lean:245:8: error: omega could not prove")&&diagnostic.includes(".lean:248:8: error: omega could not prove")&&(diagnostic.match(/error: omega could not prove/g)||[]).length===2);
  check("failed sorryAx is rejection evidence",result.failed_stage_axiom_diagnostics.length===1&&result.failed_stage_axiom_diagnostics[0].accepted===false&&result.failed_stage_axiom_diagnostics[0].contains_unapproved_axioms===true);
  for(const depth of [2,3]){
    check("explicit normalized low carry equality at depth "+depth,after.text.includes("have hl"+depth+"n : carry (columnSum r L) "+depth+" = 0 := hl"+depth));
    check("explicit zero-one transitivity contradiction at depth "+depth,after.text.includes("have hbad : (0 : Nat) = 1 := hl"+depth+"n.symm.trans hh3"));
  }
  check("exact two equality case eliminations",(after.text.match(/        cases hbad/g)||[]).length===2);
  check("old measured width endings preserved in baseline",before.text.includes("rw [hind] at hh3\n        omega"));
  check("current correction exactly independently extracted frames",input.independent_frames.every(f=>old.includes(f.before)&&source.includes(f.after))&&input.independent_frames.length>0);
  let forward=old;for(const f of input.independent_frames){check("unique independently extracted frame "+f.label,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}check("independent frames forward reconstruct source",forward===source);
  let inverse=source;for(const f of [...input.independent_frames].reverse())inverse=inverse.replace(f.after,f.before);check("independent frames inverse reconstruct baseline",inverse===old);
  const delta=JSON.parse(records.author_delta.content),api=JSON.parse(records.author_api.content),provenance=JSON.parse(records.author_provenance.content);
  check("author exact two forward frames",delta.forward_substitutions.length===2&&delta.forward_substitutions.every((f,i)=>f.before===input.independent_frames[i].before.trimEnd()&&f.after===input.independent_frames[i].after.trimEnd()));
  check("author complete changed declaration matches",delta.old_declaration.text===before.text.trimEnd()&&delta.current_declaration.text===after.text.trimEnd());
  check("author exact source byte delta",delta.source_added_bytes===records.source.pin.bytes-records.baseline_source.pin.bytes&&delta.source_added_bytes===234);
  check("author current paired origins",api.reviewed_commit===records.source.commit&&api.source.commit===records.source.commit&&api.audit.commit===records.audit.commit);
  check("author full public and audit maps exact",eq(api.full_public_types,fullPublic)&&eq(api.full_expanded_types,fullExpanded)&&eq(api.raw_public_types,rawPublic)&&eq(api.raw_expanded_types,rawExpanded));
  check("author full eleven caller maps exact",eq(api.explicit_argument_counts,prior.explicit_argument_counts));
  check("author no premise or native claim",api.source_hypotheses_removed===false&&api.native_acceptance===false);
  check("author exact saved diagnostic text and pin",provenance.diagnostic.content===records.saved_diagnostics.content&&provenance.diagnostic.sha256===records.saved_diagnostics.pin.sha256&&provenance.diagnostic.git_blob===records.saved_diagnostics.pin.git_blob);
  check("author actual failure partition and receipt",eq(provenance.acceptance.partition,result.partition)&&provenance.acceptance.sha256===records.saved_failure.pin.sha256&&provenance.acceptance.accepted_module_count===0);
  check("author rejected failed elaboration axioms",provenance.error_recovery_sorryAx_is_acceptance===false&&provenance.native_acceptance===false);
  check("author narrow reviewer assistance disclosed",provenance.collaborator_feedback.includes("R126")&&provenance.collaborator_feedback.includes("Incoming authored"));
  check("zero prohibited operations",Object.values(input.operations).every(n=>n===0));
  return {checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,module,endpoints,imports,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,full_public_types:fullPublic,full_expanded_types:fullExpanded,explicit_argument_counts:prior.explicit_argument_counts,argument_order:prior.argument_order,changed_declaration:changed,source_forward_inverse_exact:forward===source&&inverse===old,entire_audit_unchanged:audit===oldAudit,declared_source_full_pin:pin(source),declared_audit_full_pin:pin(audit),old_body:before.text,new_body:after.text};
}
