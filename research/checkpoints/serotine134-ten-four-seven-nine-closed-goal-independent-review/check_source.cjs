"use strict";
function stable(x) {
  if (Array.isArray(x)) return "["+x.map(stable).join(",")+"]";
  if (x && typeof x==="object") return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  return JSON.stringify(x);
}
function declarations(text) {
  const starts=[...text.matchAll(/^(private )?(theorem|def)\s+([A-Za-z0-9_']+)/gm)];
  return starts.map((m,i)=>{
    const end=i+1<starts.length?starts[i+1].index:text.length, whole=text.slice(m.index,end);
    const at=whole.indexOf(":=");
    if(at<0) throw Error("Missing declaration body "+m[3]);
    return {name:m[3],private:!!m[1],kind:m[2],header:whole.slice(0,at),whole,
      raw:whole.slice(m[0].length,at),body:whole.slice(at)};
  });
}
function exampleInterfaces(text) {
  const starts=[...text.matchAll(/^example\b/gm)];
  return starts.map((m,i)=>{
    const end=i+1<starts.length?starts[i+1].index:text.indexOf("\n#print",m.index);
    const block=text.slice(m.index,end<0?text.length:end),at=block.indexOf(":= by");
    const call=block.slice(at+5).match(/\bexact\s+([A-Za-z0-9_.']+)\s+([\s\S]*?)\s*$/);
    if(at<0||!call) throw Error("Missing complete imported example");
    return {raw:block.slice("example".length,at),endpoint:call[1],args:call[2].trim().split(/\s+/)};
  });
}
function outerArguments(raw) {
  const names=[];let i=0;
  while(i<raw.length) {
    if(/\s/.test(raw[i])) {i++;continue;}
    if(raw[i]===":") break;
    if(!"({[".includes(raw[i])) throw Error("Unexpected outer binder");
    const close={"(":")","{":"}","[":"]"}[raw[i]],start=++i;let depth=1;
    while(i<raw.length&&depth){if(raw[i]===raw[start-1])depth++;if(raw[i]===close)depth--;if(depth)i++;}
    const binder=raw.slice(start,i),colon=binder.indexOf(":");
    if(colon<0)throw Error("Missing binder type");
    names.push(...binder.slice(0,colon).trim().split(/\s+/));i++;
  }
  return names;
}
function checkSource(input,H) {
  const checks=[],add=(id,ok)=>checks.push({id,ok:!!ok});
  const eq=(a,b)=>stable(a)===stable(b);
  const refs=Object.fromEntries(input.references.map(r=>[r.id,r]));
  const text=id=>{if(!refs[id]||typeof refs[id].text!=="string")throw Error("Missing ordinary input "+id);return refs[id].text;};
  const json=id=>JSON.parse(text(id)),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
  add("unique-complete-ordinary-inputs",Object.keys(refs).length===22&&input.reference_count===22&&input.references.every(r=>r.whole_text===true));
  add("complete-input-byte-total",input.references.reduce((n,r)=>n+H(r.text).bytes,0)===input.reference_bytes);
  for(const r of input.references)add("whole-input-pin:"+r.id,pin(r.text,r));
  const now=text("current_source"),old=text("before_source"),audit=text("original_audit"),api=json("API_BINDINGS.json"),binding=json("ACTUAL_SOURCE_BINDING.json"),
    delta=json("SOURCE_DELTA.json"),prior=json("baseline_genuine"),scope=json("COMPATIBILITY_SCOPE.json"),status=json("SOURCE_STATUS.json");
  const core="7923134036653fd8d2de192f5d6a5fa9530d4eba",auditCommit="6e519f2c3c634e3111ff98ccb027ae71ae438934",beforeCommit="da31eb5af689e2f2bb5d7b8b3c8467bc386f7abe",
    moduleName="P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier",
    target="incoming_ten_four_seven_nine_growing_profile";
  add("fixed-source-identity",input.source_commit===core&&api.source_origin===core&&binding.source_origin===core&&binding.reviewed_commit===core);
  add("original-audit-authority",api.audit_origin===auditCommit&&binding.audit_origin===auditCommit&&prior.audit_origin===auditCommit);
  add("source-whole-pin",pin(now,api.source)&&H(now).bytes===36791&&H(now).git_blob==="5ccd125711da1d1057918afccc9306fb18b3f15d");
  add("original-audit-whole-pin",pin(audit,api.audit)&&H(audit).bytes===8549&&H(audit).git_blob==="0f09dd3b637e28cc13d52a447d79d21edc6e53dc");
  add("baseline-whole-pin",pin(old,delta.baseline)&&pin(old,prior.source)&&H(old).bytes===36801);
  add("source-binding-pin",eq(api.source,binding.source));
  add("audit-binding-pin",eq(api.audit,binding.audit));
  add("audit-copy-is-original",text("audit_copy")===audit);
  add("historical-genuine-whole-pin",pin(text("baseline_genuine"),scope.historical_genuine));
  add("historical-review-exact-scope",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.source_origin===beforeCommit&&prior.module===moduleName&&prior.explicit_imported_types===3&&prior.native_acceptance===false);
  const sourceGit=json("source_commit"),bindGit=json("binding_commit"),authorGit=json("author_commit"),finalGit=json("author_final_commit");
  add("actual-core-tree-parent",sourceGit.sha===core&&sourceGit.tree.sha===binding.source_tree&&sourceGit.parents.length===1&&sourceGit.parents[0].sha===binding.parent);
  add("binding-actual-parent",bindGit.sha==="bcb5fd9ef8049769adbb72d9d919e258c279a1b4"&&bindGit.parents.length===1&&bindGit.parents[0].sha===core);
  add("author-actual-parent",authorGit.sha==="37e7cb42205d4d2cb7db32a0f2be8a332975e07d"&&authorGit.parents.length===1&&authorGit.parents[0].sha===bindGit.sha);
  add("author-final-actual-parent",finalGit.sha===input.author_final&&finalGit.sha==="6eed666863b31d92766ad4272f530985222e6687"&&finalGit.parents.length===1&&finalGit.parents[0].sha===authorGit.sha);
  for(const [id,path,body] of [
    ["core_source_directory",api.source.path,now],
    ["original_audit_directory",api.audit.path,audit],
    ["baseline_source_directory",delta.baseline.path,old]
  ]) {
    const leaf=json(id).find(x=>x.path===path),h=H(body);
    add("actual-path-leaf:"+id,leaf&&leaf.type==="file"&&leaf.sha===h.git_blob&&leaf.size===h.bytes);
  }
  const finalDir=json("listing"),sourceDir=finalDir.find(x=>x.name==="sources"),sourceTree=json("sources_tree");
  add("author-final-source-subtree",sourceDir&&sourceDir.sha===sourceTree.sha&&!sourceTree.truncated);
  for(const [name,body]of [["TenFourSevenNineReturnFrontier.lean.txt",now],["ImportedAudit.lean.txt",audit]]) {
    const leaf=sourceTree.tree.find(x=>x.path===name),h=H(body);
    add("author-final-literal-leaf:"+name,leaf&&leaf.type==="blob"&&leaf.sha===h.git_blob&&leaf.size===h.bytes);
  }
  const beforeFrame="  have hl2 : carry p 2 = 1 := by\n    change (p 1+carry p 1)/10 = 1\n    rw [hp1,hl1]\n    omega\n";
  const afterFrame="  have hl2 : carry p 2 = 1 := by\n    change (p 1+carry p 1)/10 = 1\n    rw [hp1,hl1]\n";
  add("one-exact-deletion-frame",delta.frame_count===1&&delta.frames.length===1&&delta.frames[0].declaration===target&&delta.frames[0].old===beforeFrame&&delta.frames[0].new===afterFrame&&delta.frames[0].deleted_line==="    omega\n");
  add("unique-whole-source-forward",old.split(beforeFrame).length===2&&old.replace(beforeFrame,afterFrame)===now);
  add("unique-whole-source-inverse",now.split(afterFrame).length===2&&now.replace(afterFrame,beforeFrame)===old);
  add("exact-ten-byte-deletion",H(old).bytes-H(now).bytes===10&&delta.source_byte_delta===-10);
  const f=delta.frames[0];
  add("both-frame-pins",pin(beforeFrame,f.old_frame_pin)&&pin(afterFrame,f.new_frame_pin));
  const od=declarations(old),nd=declarations(now),om=Object.fromEntries(od.map(d=>[d.name,d])),nm=Object.fromEntries(nd.map(d=>[d.name,d]));
  add("all-thirty-six-names",nd.length===36&&eq(nd.map(d=>d.name),od.map(d=>d.name)));
  add("private-public-partition",nd.filter(d=>d.private).length===33&&nd.filter(d=>!d.private).length===3);
  for(const d of nd) {
    add("literal-header:"+d.name,d.header===om[d.name].header);
    if(d.name!==target)add("literal-whole-declaration:"+d.name,d.whole===om[d.name].whole);
  }
  add("sole-private-declaration-change",eq(nd.filter(d=>d.whole!==om[d.name].whole).map(d=>d.name),[target]));
  add("recorded-complete-old-declaration",om[target].whole.trimEnd()===f.old_declaration&&pin(f.old_declaration,f.old_declaration_pin));
  add("recorded-complete-new-declaration",nm[target].whole.trimEnd()===f.new_declaration&&pin(f.new_declaration,f.new_declaration_pin));
  const helper=nm.growing_ten_four_second_scalar.whole,changed=nm[target].whole;
  add("fixed-scalar-conclusion-context",helper.includes("x = 14 := by omega")&&helper.includes("(_he : 4 = x%10)")&&changed.includes("have hp1 := growing_ten_four_second_scalar (p 1) a hx1 hab hback1 he1"));
  add("fixed-zero-carry-context",changed.includes("have hl1 : carry p 1 = 0 := by omega")&&changed.includes(afterFrame+"  have hback2"));
  add("parameter-dependent-carries-preserved",changed.includes("rw [hp2,hl2]\n    omega")&&changed.includes("rw [hp3,hl3]\n    omega")&&nm.actual196_one_five_ten_eleven_thirteen_incoming.whole.includes("have hl2 : carry q 2 = a := by"));
  add("earlier-measured-binary-split-preserved",nm.two_eleven_growing_second_scalar.whole===om.two_eleven_growing_second_scalar.whole&&nm.two_eleven_growing_second_scalar.whole.includes("rcases haCases with rfl | rfl"));
  const imports=s=>s.match(/^import .+$/gm)||[],options=s=>s.match(/^set_option .+$/gm)||[],prints=s=>s.match(/^#print axioms .+$/gm)||[];
  add("two-direct-imports-literal",eq(imports(now),imports(old))&&eq(imports(now),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  add("all-strict-options-literal",eq(options(now),options(old))&&options(now).includes("set_option autoImplicit false")&&options(now).includes("set_option Elab.async false"));
  add("source-print-commands-literal",eq(prints(now),prints(old))&&eq(prints(now),api.endpoints.map(e=>"#print axioms "+e)));
  add("audit-print-commands-literal",eq(prints(audit),prints(now)));
  add("no-new-placeholder-or-axiom",!/\b(sorry|admit)\b/.test(now)&&!/^axiom\s/m.test(now));
  add("numeric-three-imported-types",api.explicit_imported_types===3&&binding.explicit_imported_types===3&&api.endpoints.length===3);
  add("exact-three-current-endpoints",eq(api.endpoints,prior.endpoints)&&eq(api.endpoints,binding.endpoints)&&api.module===moduleName);
  const ex=exampleInterfaces(audit);
  add("complete-three-imported-examples",ex.length===3&&eq(ex.map(x=>x.endpoint),api.endpoints));
  const byteSizes=[1259,1682,4586],codeUnits=[1201,1610,4396],counts=[11,9,9];
  for(let i=0;i<api.endpoints.length;i++) {
    const ep=api.endpoints[i],name=ep.slice(moduleName.length+1),d=nm[name],raw=d.raw;
    add("literal-whole-public-proof:"+name,d.whole===om[name].whole);
    add("raw-source-type:"+name,raw===api.raw_public_types[ep]&&raw===prior.raw_public_types[ep]&&raw===binding.raw_public_types[ep]);
    add("raw-imported-type:"+name,ex[i].raw===raw&&api.raw_expanded_types[ep]===raw&&prior.raw_expanded_types[ep]===raw&&binding.raw_expanded_types[ep]===raw);
    add("full-source-type:"+name,api.full_public_types[ep]===raw.trim()&&prior.full_public_types[ep]===raw.trim()&&binding.full_public_types[ep]===raw.trim());
    add("full-imported-type:"+name,api.full_expanded_types[ep]===raw.trim()&&prior.full_expanded_types[ep]===raw.trim()&&binding.full_expanded_types[ep]===raw.trim());
    add("exact-outer-binders:"+name,eq(outerArguments(raw),api.argument_order[ep]));
    add("complete-caller-vector:"+name,eq(ex[i].args,api.argument_order[ep])&&eq(ex[i].args,api.calls[ep].args)&&eq(ex[i].args,prior.imported_callers[ep].args)&&api.calls[ep].name===ep);
    add("explicit-caller-count:"+name,ex[i].args.length===counts[i]&&api.explicit_argument_counts[ep]===counts[i]&&binding.explicit_argument_counts[ep]===counts[i]);
    add("utf8-type-size:"+name,H(raw).bytes===byteSizes[i]&&pin(raw,prior.raw_public_type_pins[ep]));
    add("code-unit-size:"+name,raw.length===codeUnits[i]);
  }
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete-endpoint-keys:"+key,eq(Object.keys(api[key]).sort(),api.endpoints.slice().sort()));
  const author=json("author_report"),receipt=json("PUBLICATION_READBACK.json");
  add("author-counts-attributed-only",author.focused_current_checks.passed===167&&author.focused_current_checks.failed===0&&receipt.returned_reproduction.passed===174&&receipt.returned_reproduction.failed===0);
  add("author-current-source-audit",author.source_origin===core&&author.audit_origin===auditCommit&&receipt.source_origin===core&&receipt.audit_origin===auditCommit);
  add("author-final-source-authority-literal",pin(now,receipt.source)&&pin(audit,receipt.audit)&&receipt.author_commit===authorGit.sha);
  add("native-pending-current-status",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&author.native_acceptance===false&&binding.native_acceptance===false);
  const failed=checks.filter(c=>!c.ok).length;
  return {schema:"p196-independent-current-source-checks-v1",status:failed?"SOURCE_API_REVIEW_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",passed:checks.length-failed,failed,checks,
    derived:{declarations:nd.length,unchanged_declarations:nd.filter(d=>d.whole===om[d.name].whole).length,public_proofs:3,frame_count:1,source_byte_delta:-10,raw_utf8_bytes:byteSizes,raw_utf16_code_units:codeUnits,explicit_argument_counts:counts,source_origin:core,audit_origin:auditCommit,full_maps:4,reference_count:input.reference_count,reference_bytes:input.reference_bytes},
    old_math_suites_executed:0,author_checker_executions:0,lean_executions:0,native_acceptance:false,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0};
}
module.exports={checkSource,stable,declarations,exampleInterfaces,outerArguments};
