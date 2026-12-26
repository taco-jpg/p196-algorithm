function validateRawExtraction(input,H,D){
 const out=[];function ck(id,value){out.push({id,pass:!!value});}
 const f=input.author_files,b=input.author_binding,c=input.actual_commit;
 const s=f[b.subject.filename],old=f["original/RootEightPhaseFortyThreeTwoPhaseFortyEightPullback.lean"];
 const inv=t=>t.replaceAll("phase48SourceResidual","sixPhase48Residual").replaceAll("ffba_phase48_raw_reverse_digits_cons","ffba_twelve_nine_nine_reverse_digits_cons");
 ck("source.sha256",H.sha256(s)===input.expected.source);
 ck("source.git_blob",H.gitBlobOfText(s,H.utf8)===input.expected.blob);
 ck("source.utf8_bytes",H.utf8(s).length===input.expected.bytes);
 ck("old_source.identity",H.sha256(old)===input.expected.prior_source);
 ck("prior_full_peer.identity",H.sha256(f["adopted_peer/phase48_cap_peer.json"])===input.expected.prior_peer);
 ck("prior_full_peer.pass",JSON.parse(f["adopted_peer/phase48_cap_peer.json"]).decision==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
 ck("actual.commit",c.sha===b.commit);ck("actual.tree",c.tree===b.tree);
 ck("actual.sole_parent",JSON.stringify(c.parents)===JSON.stringify([b.parent]));
 ck("author.current_path_set",JSON.stringify(c.files.map(x=>x.path).sort())===JSON.stringify(b.files.map(x=>b.prefix+"/"+x.path).sort()));
 ck("author.all_complete_readbacks",input.readbacks.length===b.files.length&&input.readbacks.every(r=>typeof f[r.path]==="string"));
 for(const e of b.files){const v=f[e.path],cf=c.files.find(x=>x.path===b.prefix+"/"+e.path);
  ck("file."+e.path,typeof v==="string"&&H.sha256(v)===e.sha256&&H.utf8(v).length===e.bytes&&H.gitBlobOfText(v,H.utf8)===e.git_blob&&cf&&cf.blob===e.git_blob&&cf.status==="added");}
 const man=JSON.parse(f["manifest.json"]);
 for(const e of man.files)ck("manifest."+e.path,H.sha256(f[e.path])===e.sha256&&H.utf8(f[e.path]).length===e.bytes);
 const si=H.inspectLeanSource(s),oi=H.inspectLeanSource(old);
 ck("imports.exact",JSON.stringify(si.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond","Lean.PrivateName"]));
 ck("audit.exact",JSON.stringify(si.audits)===JSON.stringify(["UniformCapLeftTailDynamics.PhaseFortyEightThirteenPullbackRaw.phase48_thirteen_actual_pullback"]));
 ck("theorem_count.three",Object.keys(si.declarations).length===3);
 for(const n of ["phase48_thirteen_factor","phase48_thirteen_head_scalar","phase48_thirteen_actual_pullback"]){
  ck("header_inverse."+n,inv(D(s,n,"header"))===D(old,n,"header"));
  ck("complete_body_inverse."+n,inv(D(s,n,"body"))===D(old,n,"body"));}
 for(const n of ["phase48ThirteenResidual","Phase48ThirdPorts","Phase48ThirdSources"])
  ck("definition_inverse."+n,inv(D(s,n,"body"))===D(old,n,"body"));
 ck("residual_copy.exact",inv(D(s,"phase48SourceResidual","body"))===f["original/sixPhase48Residual.lean.txt"].trimEnd());
 const alias=/macro "ffba_phase48_raw_reverse_digits_cons" : term =>[\s\S]*?\)\)/.exec(s);
 ck("private_alias.exact",!!alias&&inv(alias[0])===f["original/private_helper_alias.lean.txt"].trimEnd());
 ck("private_alias.pure_lift",!!alias&&alias[0].includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"));
 ck("private_target.full_definition",f["support/RootEightPhaseFifteenTwelveOneSecond.lean"].includes(input.api.private_helper.definition));
 ck("namespace.distinct",s.includes("namespace PhaseFortyEightThirteenPullbackRaw")&&!s.includes("namespace PhaseFortyThreeTwoPhaseFortyEightPullback"));
 const opts=t=>t.split("\n").filter(l=>l.startsWith("set_option "));
 ck("options.unchanged",JSON.stringify(opts(s))===JSON.stringify(opts(old)));
 ck("no_proof_bypass",!/\b(sorry|admit|axiom|native_decide)\b/.test(H.stripLeanCommentsAndStrings(s)));
 ck("no_physical_wrapper",!H.stripLeanCommentsAndStrings(s).includes("ReturningLeftCap"));
 const core=JSON.parse(f["authority/core607.json"]),closure=JSON.parse(f["accepted_closure.json"]);
 ck("core.identity",H.sha256(f["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("core.count",core.accepted_count===607&&core.pairs.length===607);
 const m=new Map(core.pairs.map((p,i)=>[p.module,{...p,accepted_ordinal:i+1}])),seen=new Set(),front=new Set(),missing=[];
 function visit(n){if(seen.has(n)||front.has(n))return;if(!m.has(n)){if(n.startsWith("P196."))missing.push(n);else front.add(n);return;}seen.add(n);for(const d of m.get(n).imports)visit(d);}
 for(const n of si.imports)visit(n);
 const computed=core.pairs.map((p,i)=>({...p,accepted_ordinal:i+1})).filter(p=>seen.has(p.module));
 ck("closure.no_missing_project",missing.length===0);ck("closure.81",computed.length===81);
 ck("closure.max445",Math.max(...computed.map(p=>p.accepted_ordinal))===445);
 ck("closure.standard_frontier",JSON.stringify([...front].sort())===JSON.stringify(["Lean.PrivateName","Std"]));
 ck("closure.exact",JSON.stringify(computed)===JSON.stringify(closure.pairs));
 for(const p of closure.pairs){
  const exact=m.get(p.module);ck("pair."+p.module,JSON.stringify(exact)===JSON.stringify(p));
  ck("import_frontier."+p.module,p.imports.every(d=>!d.startsWith("P196.")||seen.has(d)));}
 for(const a of input.api.project){
  const pair=m.get(a.module);
  ck("api.reachable."+a.name,seen.has(a.module));
  ck("api.accepted_source."+a.name,pair&&pair.source_sha256===a.source_sha256);
  ck("api.complete_contract."+a.name,a.contract_exact&&a.source_identity_exact&&H.sha256(a.contract)===a.contract_sha256);}
 const direct=m.get(si.imports[0]);
 ck("direct_supplier.full_text",H.sha256(f["support/RootEightPhaseFifteenTwelveOneSecond.lean"])===direct.source_sha256);
 ck("direct_supplier.imports",JSON.stringify(H.inspectLeanSource(f["support/RootEightPhaseFifteenTwelveOneSecond.lean"]).imports)===JSON.stringify(direct.imports));
 ck("native.unexecuted",b.native==="UNEXECUTED"&&b.subject.native==="UNEXECUTED");
 return {schema:"ffba-independent-raw-phase48-delta-validation-v1",scope:"Pure source/API/import/integrity checks only; not Lean verification.",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,result:out.every(x=>x.pass)?"PASS":"FAIL",computed_closure_count:computed.length,maximum_ordinal:445};
}
