function checkAuditNamespaceRevision(I,H,parse,U){
 "use strict";
 const out=[],C=(name,pass)=>out.push({name,pass:!!pass}),before=I.baseline,current=I.current,oldReport=JSON.parse(before.prior_genuine.content),module=oldReport.module;
 const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 for(const [label,r]of [["old source",before.source],["old audit",before.audit],["prior genuine",before.prior_genuine],["current source",current.source],["current audit",current.audit]]){
  C(label+" whole text pin",samePin(H(r.content),r.pin));
  C(label+" complete read",r.complete_read===true);
 }
 C("old paired source origin",before.source.commit===before.pair&&before.audit.commit===before.pair);
 C("current paired source origin",current.source.commit===current.pair&&current.audit.commit===current.pair);
 C("new exact paired snapshot",current.pair!==before.pair&&/^[a-f0-9]{40}$/.test(current.pair));
 C("complete source byte identity",current.source.content===before.source.content);
 C("complete source three-pin identity",samePin(current.source.pin,before.source.pin));
 C("source direct imports preserved",U.same(current.source.content.match(/^import .+$/gm),before.source.content.match(/^import .+$/gm)));
 const open="open DecimalDigits FoldedDecimal Lychrel196";
 C("historical audit lacked required open",!before.audit.content.split("\n").includes(open));
 C("current audit has exactly one required open",current.audit.content.split("\n").filter(x=>x===open).length===1);
 C("sole selected-module audit import",U.same(current.audit.content.match(/^import .+$/gm),["import "+module]));
 C("namespace open precedes every command",current.audit.content.indexOf(open)>current.audit.content.indexOf("import "+module)&&current.audit.content.indexOf(open)<current.audit.content.indexOf("#print axioms")&&current.audit.content.indexOf(open)<current.audit.content.indexOf("example"));
 const preamble=open+"\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 C("exact103-byte preamble is the entire audit delta",H(preamble).bytes===103&&current.audit.content.replace(preamble,"")===before.audit.content&&current.audit.pin.bytes-before.audit.pin.bytes===103);
 C("audit preserves strict settings explicitly",U.same(current.audit.content.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]));
 C("audit no new namespaces or definitions",!/^namespace\b|^(?:private )?(?:theorem|def|axiom)\b/m.test(current.audit.content));
 C("source and audit contain no proof escape",![current.source.content,current.audit.content].some(s=>/\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|\bsorryAx\b/.test(s)));
 const oldDecl=parse(before.source.content),newDecl=parse(current.source.content);
 C("all declaration count unchanged",oldDecl.length===newDecl.length);
 for(let n=0;n<oldDecl.length;n++)C("whole declaration unchanged "+oldDecl[n].name,oldDecl[n].raw===newDecl[n].raw);
 const oldFull=U.fullAudit(before.source.content,before.audit.content,module,parse),full=U.fullAudit(current.source.content,current.audit.content,module,parse);
 C("exact one full endpoint",full.length===1&&oldFull.length===1);
 const f=full[0],o=oldFull[0],ep=oldReport.endpoints[0];
 C("exact public endpoint",f.endpoint===ep&&o.endpoint===ep);
 C("raw public/audit equality",f.raw_public_type===f.raw_audit_type);
 C("unchanged source raw public type",f.raw_public_type===o.raw_public_type);
 C("unchanged audit raw public type",f.raw_audit_type===o.raw_audit_type);
 C("prior full public map exact",oldReport.full_public_types[ep]===f.raw_public_type.trim());
 C("prior full expanded map exact",oldReport.full_expanded_types[ep]===f.raw_audit_type.trim());
 C("prior raw public map exact",oldReport.raw_public_types[ep]===f.raw_public_type);
 C("prior raw expanded map exact",oldReport.raw_expanded_types[ep]===f.raw_audit_type);
 C("full9 exact argument order",U.same(f.arguments,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 C("full9 exact application",f.application.trim().split(/\s+/).join(" ")===[ep,"k","W","d","hk","hcanon","hW","h0","h1","h2"].join(" "));
 C("exact raw209 trimmed203 type",H(f.raw_public_type).bytes===209&&H(f.raw_public_type.trim()).bytes===203);
 C("both axiom commands unchanged",U.same(before.source.content.match(/^#print axioms .+$/gm),current.source.content.match(/^#print axioms .+$/gm))&&U.same(before.audit.content.match(/^#print axioms .+$/gm),current.audit.content.match(/^#print axioms .+$/gm)));
 C("old review actual target preserved",oldReport.reviewed_commit===before.pair&&oldReport.source.sha256===before.source.pin.sha256&&oldReport.audit.sha256===before.audit.pin.sha256);
 C("old mathematical review is historical",oldReport.native_acceptance===false&&oldReport.checks_failed===0&&oldReport.checks_passed===155);
 return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,full};
}

function reviewNamespacePacket(I,H,parse,U){
 const r=checkAuditNamespaceRevision(I,H,parse,U),out=[...r.checks],C=(name,pass)=>out.push({name,pass:!!pass}),same=U.same,docs=I.author_documents,read=path=>JSON.parse(docs[path].content),f=r.full[0],ep=f.endpoint,preamble="open DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob||a.git_blob_sha1)===(b.git_blob||b.git_blob_sha1);
 for(const [path,d]of Object.entries(docs)){
  C("complete current author text "+path,d.complete_read===true&&eq(H(d.content),d.pin)&&d.path_metadata.sha===d.pin.git_blob&&d.path_metadata.size===d.pin.bytes);
 }
 C("all23 exact current author documents",Object.keys(docs).length===23);
 C("actual paired parent",same(I.current.metadata.parents.map(x=>x.sha),["bb23097a25b20e9036560394b29e72b1a7269689"]));
 C("actual one audit modification",I.current.compare.files.length===1&&I.current.compare.files[0].status==="modified"&&I.current.compare.files[0].filename===I.current.audit.path);
 C("actual author document parent",I.author_metadata.docs.sha===I.author_documents_commit&&same(I.author_metadata.docs.parents.map(x=>x.sha),[I.current.pair]));
 C("actual author final parent",I.author_metadata.final.sha===I.author_final&&same(I.author_metadata.final.parents.map(x=>x.sha),[I.author_documents_commit]));
 C("actual22 documentary paths",I.author_comparisons.docs.files.length===22&&I.author_comparisons.docs.files.filter(x=>x.status==="added").length===19&&I.author_comparisons.docs.files.filter(x=>x.status==="modified").length===3&&I.author_comparisons.docs.files.every(x=>!x.filename.includes("/sources/")));
 C("actual receipt-only final",I.author_comparisons.final.files.length===1&&I.author_comparisons.final.files[0].status==="added"&&I.author_comparisons.final.files[0].filename.endsWith("/audit-scope-repair/PUBLICATION_READBACK.json"));
 const api=read("API_BINDINGS.json");
 C("author API current paired origins",api.source_commit===I.current.pair&&api.audit_commit===I.current.pair&&api.paired_source_commit===I.current.pair);
 for(const role of ["source","audit"])C("author API exact "+role,api[role].commit===I.current.pair&&api[role].path===I.current[role].path&&eq(api[role],I.current[role].pin));
 for(const [map,text]of [["raw_public_types",f.raw_public_type],["raw_expanded_types",f.raw_audit_type],["full_public_types",f.raw_public_type.trim()],["full_expanded_types",f.raw_audit_type.trim()]])C("author exact full map "+map,api[map][ep]===text);
 C("author complete nine caller",api.explicit_argument_counts[ep]===9&&same(api.argument_order[ep],f.arguments));
 C("author no native or parse claim",api.native_acceptance===false&&api.lean_parse_verified===false&&api.current_genuine_review===null);
 const delta=read("audit-scope-repair/REPAIR_DELTA.json");
 C("author whole audit frames",delta.full_before===I.baseline.audit.content&&delta.full_after===I.current.audit.content);
 C("author exact insertion frame",delta.inserted_text===preamble&&I.baseline.audit.content.replace(delta.insert_after,delta.insert_after+preamble)===I.current.audit.content);
 C("author complete inverse",I.current.audit.content.replace(preamble,"")===I.baseline.audit.content);
 C("author source/type/application preservation",delta.source_unchanged===true&&delta.public_raw_type===f.raw_public_type&&same(delta.caller_vector,f.arguments)&&delta.public_and_audit_proofs_unchanged===true);
 const assembly=read("SOURCE_ASSEMBLY.json");
 C("author complete source assembly",assembly.pair===I.current.pair&&assembly.source_text===I.current.source.content&&assembly.audit_text===I.current.audit.content);
 C("historical genuine body exact",docs["audit-scope-repair/HISTORICAL_GENUINE_REVIEW.json"].content===I.baseline.prior_genuine.content);
 const scope=read("AUTHOR_SCOPE.json"),prov=read("audit-scope-repair/ROOT_FINDING_AND_PROVENANCE.json");
 C("historical audit defect explicit",scope.finding.kind==="UNQUALIFIED_IMPORTED_AUDIT_NAMES_WITHOUT_OPEN"&&scope.finding.observed_native_failure===false&&scope.finding.old_native_activation===false);
 C("old core remains blocked",scope.old_core_status==="BLOCKED_UNACTIVATED"&&scope.blocked_old_core==="9093f9df732218b877df58b87b0ce38856af7d6f");
 C("prior review limitation explicit",prov.prior_review_qualification==="HISTORICAL_SOURCE_API_REVIEW_NOT_LEAN_PARSE_EVIDENCE_FOR_OLD_AUDIT"&&prov.current_pair===I.current.pair&&prov.source_reexecution===false);
 const m=read("audit-scope-repair/AUTHOR_INPUTS_MANIFEST.json"),joined=m.ordered_parts.map(x=>docs["audit-scope-repair/"+x.path].content).join("");
 C("complete authored two-part inputs",m.ordered_parts.length===2&&m.ordered_parts.every(x=>eq(x,H(docs["audit-scope-repair/"+x.path].content)))&&eq(m.concatenated_json,H(joined)));
 const a=JSON.parse(joined);C("author inputs exact current source/audit",a.current.commit===I.current.pair&&a.current.source===I.current.source.content&&a.current.audit===I.current.audit.content);
 C("author actual120 static checks attributed only",read("audit-scope-repair/AUTHOR_CHECKS.json").checks_passed===120&&read("audit-scope-repair/AUTHOR_CHECKS.json").checks_failed===0&&I.author_check_attribution.executed_by_reviewer===false);
 const receipt=read("audit-scope-repair/PUBLICATION_READBACK.json");
 C("author22 document receipts exact",receipt.document_readbacks.length===22&&receipt.document_readbacks.every(x=>{const d=Object.values(docs).find(v=>v.path===x.path);return d&&x.full_readback_equal===true&&eq(x.pin,d.pin);}));
 C("author receipt source audit frozen",receipt.source_and_audit_unchanged_after_pair===true&&receipt.native_acceptance===false&&receipt.lean_parse_verified===false);
 const root=JSON.parse(I.root_blocker.content);
 C("Root complete published finding pin",eq(H(I.root_blocker.content),I.root_blocker.pin)&&I.root_blocker.commit==="deb167943d880f65c950ffe3b065405d218f1a63"&&I.root_blocker.unpublished_tree_only===false);
 C("Root actual blocked core identity",root.status==="CONTROL_SOURCE_BLOCKED"&&root.reviewed_commit==="9093f9df732218b877df58b87b0ce38856af7d6f"&&root.activation_allowed===false);
 return {...r,checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}
