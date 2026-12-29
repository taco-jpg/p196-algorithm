"use strict";
function checkSource(I,H){
  "use strict";
  const checks=[];const check=(name,ok,detail=null)=>checks.push({name,passed:!!ok,detail});
  const by=Object.fromEntries(I.refs.map(r=>[r.id,r]));
  const get=id=>{if(!by[id])throw Error("missing input "+id);return by[id].content;};
  const obj=id=>JSON.parse(get(id));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const hits=(s,q)=>s.split(q).length-1;
  const cfg=I.meta.config;
  check("complete unique reference identifiers",Object.keys(by).length===I.refs.length);
  for(const r of I.refs){const p=H(r.content);check("whole pin "+r.id,same(p,r.pin),{origin:r.origin,actual:p});check("ordinary immutable origin "+r.id,/^[0-9a-f]{40}$/.test(r.origin.commit)&&r.origin.path.startsWith("research/checkpoints/"));}
  const source=get("core/sources/NineThreeSixTwelveReturnFrontier.lean.txt"),audit=get("core/sources/ImportedAudit.lean.txt");
  const api=obj("binding/API_BINDINGS.json"),binding=obj("binding/ACTUAL_SOURCE_BINDING.json"),deps=obj("core/DEPENDENCIES.json"),prov=obj("core/HELPER_PROVENANCE.json"),decls=obj("core/DECLARATION_INVENTORY.json"),status=obj("core/SOURCE_STATUS.json"),diagnostic=obj("core/diagnostics/RESULT.json");
  const upper=obj("upper/api"),ug=obj("upper/genuine"),ng=obj("nine3/genuine");
  const core=I.meta.core_metadata,bm=I.meta.binding_metadata;
  check("actual source core identity",core.sha===I.meta.source_commit&&core.parents.length===1&&core.parents[0].sha===cfg.parent);
  check("actual binding sole parent",bm.sha===I.meta.binding_commit&&bm.parents.length===1&&bm.parents[0].sha===core.sha);
  check("source only status",api.status==="SOURCE_ONLY_UNCOMPILED"&&status.status==="SOURCE_ONLY_UNCOMPILED"&&!status.native_acceptance);
  check("strict current source and audit strings",api.source_origin===core.sha&&api.audit_origin===core.sha&&binding.source_origin===core.sha&&binding.audit_origin===core.sha);
  check("current actual source pin",same(H(source),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}));
  check("current original audit pin",same(H(audit),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
  check("actual API binding pin",same(H(get("binding/API_BINDINGS.json")),binding.api_pin));
  check("core readback complete",binding.core_readback_count===11&&binding.core_file_readbacks.length===11&&binding.core_file_readbacks.every(x=>x.commit===core.sha&&x.whole_read));
  for(const row of binding.core_file_readbacks){const rel=row.path.slice(cfg.prefix.length+1);const r=by["core/"+rel];check("actual returned core "+rel,!!r&&H(r.content).git_blob===row.git_blob&&H(r.content).bytes===row.bytes);}
  const imports=[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  check("exact two Lean imports",same(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.TwoFiveThirdUpperBound"]));
  check("sole unaccepted import",same(deps.direct_unaccepted_imports,[upper.module]));
  check("context and donor not imported",!imports.some(x=>/NineThreeSixSixteen|GrowingRestriction/.test(x)));
  check("namespace exact",source.includes("namespace "+cfg.module+"\n")&&source.includes("\nend "+cfg.module+"\n"));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("literal option "+option,source.includes(option)&&audit.includes(option));
  const code=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms .*$/gm,"");
  check("no proof escape or linter disable",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|by_contra)\b/.test(code)&&!/set_option\s+\S*(?:linter|warning)/.test(code));
  const matches=[...source.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)];
  check("29 declarations with 27 private",matches.length===29&&matches.filter(m=>m[0].startsWith("private")).length===27);
  check("complete declaration inventory",decls.declarations.length===29&&same(decls.source_pin,H(source)));
  for(const d of decls.declarations){const chunk=source.slice(d.start,d.end);check("declaration inventory "+d.name,H(chunk).git_blob===d.git_blob&&chunk.startsWith(d.header));}
  check("18 complete literal donors",prov.literal_count===18&&prov.literal_complete_declarations.length===18);
  const donor=get("nine3/source");
  for(const d of prov.literal_complete_declarations){
    const body=donor.slice(d.start,d.end);
    check("literal donor "+d.name,hits(source,body)===1&&H(body).git_blob===d.git_blob&&H(body).bytes===d.bytes&&d.origin.commit===by["nine3/source"].origin.commit);
  }
  check("nine new private and two public",prov.new_private_declarations===9&&prov.new_public_declarations===2);
  check("current donor review reused",ng.status==="SOURCE_API_PASS_NATIVE_PENDING"&&ng.source_origin===by["nine3/source"].origin.commit);
  check("new source author distinct from supplier reviewer",prov.source_author_agent==="/root/native117_retry"&&ug.reviewer_agent!==prov.source_author_agent);
  check("bounded consultation disclosed",prov.consultations.length===1&&!prov.consultations[0].whole_source_review&&!prov.consultations[0].independent_approval&&!prov.consultations[0].tools_or_census);
  const publicMatches=matches.filter(m=>!m[0].startsWith("private"));
  check("two exact public endpoints",same(api.endpoints,publicMatches.map(m=>cfg.module+"."+m[1]))&&api.explicit_imported_types===2&&api.full_type_count===2);
  check("two full examples",hits(audit,"\nexample\n")===2);
  check("audit imports exact candidate",audit.startsWith("import "+cfg.module+"\n"));
  for(const m of publicMatches){
    const e=cfg.module+"."+m[1],start=m.index+m[0].length,raw=source.slice(start,source.indexOf(":= by",start)),trim=raw.trim(),args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
    check("raw source map "+e,api.raw_public_types[e]===raw);
    check("raw audit map "+e,api.raw_expanded_types[e]===raw&&audit.includes("example"+raw+":= by"));
    check("full source and audit maps "+e,api.full_public_types[e]===trim&&api.full_expanded_types[e]===trim);
    check("all nine explicit callers "+e,same(api.argument_order[e],args)&&api.explicit_argument_counts[e]===9&&same(api.calls[e],{name:e,args})&&audit.includes("exact "+e+" "+args.join(" ")+"\n"));
    check("both explicit axiom commands "+e,hits(source,"#print axioms "+e)===1&&hits(audit,"#print axioms "+e)===1);
    check("unabridged width and clock hypotheses "+e,raw.includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)")&&raw.includes("(h3 : columnSum d W 3 = "));
  }
  check("all full raw maps counted",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>Object.keys(api[k]).length===2));
  const first=api.raw_public_types[api.endpoints[0]],second=api.raw_public_types[api.endpoints[1]];
  check("exact raw byte lengths",H(first).bytes===1065&&H(second).bytes===1792);
  for(const s of ["10 ≤ W ∧ 13 ≤ k ∧ k-1 < k","9 ≤ L ∧ L+1 = W ∧ L = W-1","[13,7+9*u,5,9]","[0,1,u,0,0]","[1,u,0,1,1]"])check("intermediate statement "+s,first.includes(s));
  for(const s of ["10 ≤ W ∧ 14 ≤ k ∧ k-1 < k ∧ (k-1)-1 < k-1","Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 ((k-1)-1)) r L","Admissible W (columnSum p W) ∧ Admissible L (columnSum r L)","carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W","nextColumns (columnSum p W) W i = columnSum d W i","nextColumns (columnSum r L) L i = columnSum p W i","[4,11,12,15]","[0,0,1,1,1]","[0,1,1,1,1]","9 ≤ L ∧ L+1 = W ∧ L = W-1","u ≤ 1 ∧ carry (columnSum r L) L = 1","[13,7+9*u,5,9]","[0,1,u,0,0]","[1,u,0,1,1]"])check("full SAME history "+s,second.includes(s));
  check("live u bits retained",!second.includes("u = 0")&&!second.includes("u = 1")&&status.unresolved.includes("Both u=0 and u=1"));
  check("no impossibility or occurrence conclusion",!second.trim().endsWith("False")&&!status.occurrence_claim&&!status.global_p196_conclusion&&!status.strict_return_closed);
  check("supplier API is whole exact body",same(deps.selected_supplier.full_api,upper));
  check("supplier genuine binds current body",ug.status==="SOURCE_API_PASS_NATIVE_PENDING"&&ug.source_origin===by["upper/source"].origin.commit&&ug.audit_origin===by["upper/audit"].origin.commit);
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("supplier current "+k,same(ug[k],upper[k]));
  check("supplier remains native pending",deps.selected_supplier.native_acceptance===false&&deps.selected_supplier.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("supplier origin path agreement",deps.selected_supplier.source.commit===upper.source_origin&&deps.selected_supplier.source.path===upper.source.path&&deps.selected_supplier.audit.commit===upper.audit_origin&&deps.selected_supplier.audit.path===upper.audit.path);
  const ue=upper.endpoints[0],uname=ue.split(".").pop(),ustart=get("upper/source").indexOf("theorem "+uname)+("theorem "+uname).length;
  check("whole consumed supplier header",get("upper/source").slice(ustart,get("upper/source").indexOf(":= by",ustart))===upper.raw_public_types[ue]);
  check("supplier exact seven actual callers",source.includes("TwoFiveThirdUpperBound."+uname+"\n        (k-1) L p hp hL5 hp0 hp1")&&same(deps.selected_supplier.explicit_callers,["(k-1)","L","p","hp","hL5","hp0","hp1"]));
  check("supplier width established in NG branch",source.includes("simpa only [nextWidth,if_pos hng] using hpnext")&&source.includes("have hL5 : 5 ≤ L := by omega"));
  check("NG rejected via actual third 16 versus <=13",source.includes("p 0 = 2 ∧ p 1 = 5 ∧ p 2 = 16")&&source.includes("have hfalse : False := by omega\n      exact hfalse.elim"));
  check("complete growth partition retained",source.includes("by_cases hng : carry (columnSum p L) L = 0")&&source.includes("have hbit := carry_bounded (columnSum p L) L"));
  check("fourth cell complete implication",source.includes("x = 9 ∧ v = 0 ∧ w = 1 ∧ t = 1 ∧ (x+v)/10 = 0"));
  check("new fourth cell splits all three carries",source.includes("rcases hv01 with rfl | rfl <;>\n    rcases hw01 with rfl | rfl <;>\n    rcases ht01 with rfl | rfl"));
  check("NG 12 cell exact port",source.includes("(hn : NgCell x 1 1 12 l h)")&&source.includes("x = 15 ∧ l = 1 ∧ h = 1"));
  check("all five small widths explicitly split",source.includes("L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8")&&source.includes("rcases hcases with rfl | rfl | rfl | rfl | rfl"));
  for(const s of ["(hl2 : carry p 2 = u)","(hl3 : carry p 3 = 0)","(hl4 : carry p 4 = 0)","(hh1 : carry p (L-1) = u)","(hh3 : carry p (L-3) = 1)","(hh4 : carry p (L-4) = 1)"])check("width overlap premise "+s,source.includes(s));
  check("width4 exact zero carry contradiction",source.includes("change (0 : Nat) = 1 at hh4"));
  check("width5 both overlaps present",source.includes("simp only [Nat.reduceSub] at hh1 hh3"));
  check("remaining overlap cases exact",hits(source,"simp only [Nat.reduceSub] at hh3")===2&&hits(source,"simp only [Nat.reduceSub] at hh4")===1);
  check("growth width and low carry use current witness",source.includes("growing_profile_width_nine p L u hL hl2 hl3' hl4 rfl hw1 ht1"));
  check("whole current intermediate called at previous clock",source.includes("actual196_four_eleven_twelve_fifteen_growing_incoming (k-1) W p hp hW hp0 hp1 hp2 hp3"));
  check("closed clock lemmas preserve lower bounds",source.includes("(hclock : 2*W ≤ k+7)")&&source.includes("(hclock : 13 ≤ k-1) : 14 ≤ k"));
  check("diagnostic not promoted to proof",diagnostic.native_proof===false&&diagnostic.execution_count===1&&diagnostic.historical_diagnostics_replayed===0&&diagnostic.ng_one_one_twelve_census_replayed===0);
  check("saved new diagnostic exact scope",diagnostic.result.assignments===152&&diagnostic.result.eligible_count===1&&same(diagnostic.result.eligible,[{x:9,v:0,w:1,t:1,low_fourth:0}])&&diagnostic.result.counterexamples.length===0);
  check("no diagnostic execution in source",!source.includes("new_fourth_cell")&&!source.includes("native_decide"));
  check("no fixed8 change or operation claim",status.fixed8_runtime_change===false&&status.original_parser_archive_native_calls===0&&status.accepted_proof_replays===0);
  const failures=checks.filter(x=>!x.passed);
  return{schema:"p196-source-author-check-results-v1",status:failures.length?"AUTHOR_CHECKS_FAIL":"SOURCE_AUTHOR_CHECKS_PASS_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,failures,scope:"Whole current source structure, literal helper reuse, actual APIs and source bindings. No Lean execution, historical proof replay, diagnostic rerun, original/parser/archive/ref action."};
}
module.exports={checkSource};
