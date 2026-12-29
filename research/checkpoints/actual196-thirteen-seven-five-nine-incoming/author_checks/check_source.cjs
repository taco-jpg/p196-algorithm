"use strict";
function checkSource(I,H){
  const checks=[],check=(name,ok,detail=null)=>checks.push({name,passed:!!ok,detail});
  const by=Object.fromEntries(I.refs.map(r=>[r.id,r]));
  const get=id=>{if(!by[id])throw Error("Missing complete input "+id);return by[id].content;};
  const obj=id=>JSON.parse(get(id)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),hits=(s,q)=>s.split(q).length-1;
  const cfg=I.meta.config;
  check("unique complete reference identifiers",Object.keys(by).length===I.refs.length);
  for(const r of I.refs){
    const pin=H(r.content);check("whole bytes "+r.id,same(pin,r.pin),{origin:r.origin,actual:pin});
    check("immutable ordinary origin "+r.id,r.origin.kind==="git-blob"
      ? /^[0-9a-f]{40}$/.test(r.origin.blob_sha)&&r.origin.blob_sha===pin.git_blob
      : /^[0-9a-f]{40}$/.test(r.origin.commit)&&r.origin.path.startsWith("research/checkpoints/"));
  }
  const source=get("core/sources/ThirteenSevenFiveNineIncoming.lean.txt"),audit=get("core/sources/ImportedAudit.lean.txt");
  const api=obj("binding/API_BINDINGS.json"),binding=obj("binding/ACTUAL_SOURCE_BINDING.json");
  const inventory=obj("core/TYPE_INVENTORY.json"),extension=obj("core/TYPE_EXTENSION.json"),deps=obj("core/DEPENDENCIES.json");
  const prov=obj("core/HELPER_PROVENANCE.json"),decls=obj("core/DECLARATION_INVENTORY.json"),status=obj("core/SOURCE_STATUS.json"),route=obj("core/ROUTE_CORRECTION.json");
  const current=obj("current/dependency-authority"),parentApi=obj("parent/api"),parentGenuine=obj("parent/genuine");
  const upper=obj("upper/api"),upperGenuine=obj("upper/genuine"),diagnostic=obj("core/diagnostics/RESULT.json");
  const core=I.meta.core_metadata,bm=I.meta.binding_metadata,dm=I.meta.dependency_metadata;
  check("actual source identity and sole parent",core.sha===I.meta.source_commit&&core.parents.length===1&&core.parents[0].sha===cfg.parent);
  check("actual API binding sole source parent",bm.sha===I.meta.binding_commit&&bm.parents.length===1&&bm.parents[0].sha===core.sha);
  check("actual dependency child sole binding parent",dm.sha===I.meta.dependency_commit&&dm.parents.length===1&&dm.parents[0].sha===bm.sha);
  check("actual source tree binding",binding.source_tree===core.tree.sha&&binding.source_commit===core.sha&&binding.parent===cfg.parent);
  check("current source and audit origin strings",api.source_origin===core.sha&&api.audit_origin===core.sha&&binding.source_origin===core.sha&&binding.audit_origin===core.sha);
  check("source author not independent approver",binding.source_author_agent==="/root/native117_retry"&&binding.reviewed_commit===null&&binding.independent_review==="PENDING"&&!binding.native_acceptance);
  check("current source pin",same(H(source),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}));
  check("current original audit pin",same(H(audit),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
  check("actual complete API pin",same(H(get("binding/API_BINDINGS.json")),binding.api_pin));
  check("source audit paths exact",api.source.path===cfg.prefix+"/sources/"+cfg.name+".lean.txt"&&api.audit.path===cfg.prefix+"/sources/ImportedAudit.lean.txt");
  check("13 whole source-core readbacks",binding.core_readback_count===13&&binding.core_file_readbacks.length===13&&binding.core_file_readbacks.every(r=>r.whole_read&&r.commit===core.sha));
  for(const r of binding.core_file_readbacks){
    const rel=r.path.slice(cfg.prefix.length+1),pin=H(get("core/"+rel));
    check("actual core readback "+rel,pin.bytes===r.bytes&&pin.sha256===r.sha256&&pin.git_blob===r.git_blob);
  }
  check("historical unbound inventory explicitly precedes binding",inventory.source_origin===null&&inventory.audit_origin===null);
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","calls"])check("inventory preserved "+k,same(inventory[k],api[k]));
  const imports=[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  check("exact two direct imports",same(imports,["P196.Foundations.LychrelDigitSums",parentApi.module]));
  check("exact sole unaccepted direct import",same(deps.direct_unaccepted_imports,[parentApi.module]));
  check("complete parent API in dependency record",same(deps.selected_parent.full_api,parentApi));
  check("parent source and audit literal origin bindings",deps.selected_parent.source.commit===by["parent/source"].origin.commit&&deps.selected_parent.audit.commit===by["parent/audit"].origin.commit&&parentApi.source_origin===by["parent/source"].origin.commit&&parentApi.audit_origin===by["parent/audit"].origin.commit);
  check("current parent genuine actual final body",current.current_parent_genuine.commit===by["parent/genuine"].origin.commit&&current.current_parent_genuine.git_blob===by["parent/genuine"].pin.git_blob&&current.current_parent_genuine.whole_body_read);
  check("current parent genuine same source and audit",parentGenuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&parentGenuine.source_origin===parentApi.source_origin&&parentGenuine.audit_origin===parentApi.audit_origin&&parentGenuine.explicit_imported_types===2);
  check("distinct parent reviewer",parentGenuine.reviewer_agent==="/root"&&parentGenuine.source_author_agent==="/root/native117_retry");
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("parent genuine complete "+k,same(parentGenuine[k],parentApi[k]));
  check("historical parent pending qualified",deps.selected_parent.genuine===null&&current.historical_core_qualification.includes("pending-parent prose")&&current.current_parent_genuine.native_acceptance===false);
  check("current candidate still review and native pending",current.current_source_independent_review==="PENDING"&&!current.current_source_native_acceptance);
  check("transitive upper supplier exact API/genuine",upperGenuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&upperGenuine.source_origin===upper.source_origin&&upperGenuine.audit_origin===upper.audit_origin&&deps.transitive_unaccepted_import.api.git_blob===by["upper/api"].pin.git_blob&&deps.transitive_unaccepted_import.genuine.git_blob===by["upper/genuine"].pin.git_blob);
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("transitive upper full "+k,same(upperGenuine[k],upper[k]));
  check("no transitive native promotion",!deps.transitive_unaccepted_import.native_acceptance&&current.transitive_supplier.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("accepted Foundation ordinary source pin",same(H(get("accepted/foundation-source")),deps.accepted_foundation.source_blob)&&deps.accepted_foundation.proof_replayed===false);
  check("defining first carry exact accepted definition",get("accepted/foundation-source").includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  check("accepted reflection and center clauses present",get("accepted/foundation-source").includes("(∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  check("exact namespace",source.includes("namespace "+cfg.module+"\n")&&source.includes("\nend "+cfg.module+"\n"));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("literal option "+option,source.includes(option)&&audit.includes(option));
  const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms .*$/gm,"");
  check("no proof escape or linter suppression",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|by_contra)\b/.test(stripped)&&!/set_option\s+\S*(?:linter|warning)/.test(stripped));
  const ms=[...source.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)];
  check("20 declarations 18 private two public",ms.length===20&&ms.filter(m=>m[0].startsWith("private")).length===18);
  check("complete declaration inventory",decls.declarations.length===20&&same(decls.source_pin,H(source)));
  for(const d of decls.declarations){const t=source.slice(d.start,d.end);check("whole declaration "+d.name,H(t).git_blob===d.git_blob&&H(t).bytes===d.bytes&&t.startsWith(d.header));}
  check("nine literal donor declarations",prov.literal_count===9&&prov.literal_complete_declarations.length===9);
  for(const d of prov.literal_complete_declarations){const t=get("parent/source").slice(d.start,d.end);check("literal whole helper "+d.name,hits(source,t)===1&&H(t).git_blob===d.git_blob&&H(t).bytes===d.bytes&&d.origin.commit===by["parent/source"].origin.commit);}
  check("nine new private two new public",prov.new_private_declarations===9&&prov.new_public_declarations===2);
  check("current and prior donor authorship explicit",prov.source_author_agent==="/root/native117_retry"&&prov.donor_author.includes("Native117 authored M185"));
  check("bounded V1 correction disclosed",prov.consultation.agent==="V1 /root/v1_minimal_review"&&!prov.consultation.tools&&!prov.consultation.census&&!prov.consultation.source_authoring&&!prov.consultation.whole_review&&!prov.consultation.independent_approval);
  check("prepublication route correction exact",route.stage==="prepublication mathematical derivation"&&!route.published_candidate_defect&&!route.native_or_original_evidence&&route.correct_conclusion.includes("defining equation gives carry p1=1"));
  check("proof corrected to use defining low carry",source.includes("have hl1one : carry p 1 = 1 := by\n      change (p 0+0)/10 = 1\n      rw [hp0]\n    omega"));
  check("growth exclusion includes complete carry partition",source.includes("by_cases hng : carry p L = 0")&&source.includes("have hg : carry p L = 1 := by omega"));
  check("abstract head implication kept separate",source.includes("(h : GrowingHead x a b 13) :\n    x = 12 ∧ a = 0"));
  const pubs=ms.filter(m=>!m[0].startsWith("private"));
  check("two exact endpoint identities",same(api.endpoints,pubs.map(m=>cfg.module+"."+m[1]))&&api.explicit_imported_types===2&&api.full_type_count===2);
  check("audit two complete examples",hits(audit,"\nexample\n")===2&&audit.startsWith("import "+cfg.module+"\n"));
  for(let i=0;i<pubs.length;i++){
    const m=pubs[i],e=cfg.module+"."+m[1],start=m.index+m[0].length,raw=source.slice(start,source.indexOf(":= by",start));
    const args=i===0?["k","W","d","u","hcanon","hW","hu","h0","h1","h2","h3"]:["k","W","d","hcanon","hW","h0","h1","h2","h3"];
    check("full raw source "+e,api.raw_public_types[e]===raw);
    check("full raw audit "+e,api.raw_expanded_types[e]===raw&&audit.includes("example"+raw+":= by"));
    check("both full maps "+e,api.full_public_types[e]===raw.trim()&&api.full_expanded_types[e]===raw.trim());
    check("complete explicit caller order "+e,same(api.argument_order[e],args)&&api.explicit_argument_counts[e]===args.length&&same(api.calls[e],{name:e,args})&&audit.includes("exact "+e+" "+args.join(" ")+"\n"));
    check("source and audit print commands "+e,hits(source,"#print axioms "+e)===1&&hits(audit,"#print axioms "+e)===1);
    check("binding full raw length "+e,binding.raw_type_bytes[e]===H(raw).bytes);
  }
  check("all four complete maps have two entries",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>Object.keys(api[k]).length===2));
  const first=api.raw_public_types[api.endpoints[0]],second=api.raw_public_types[api.endpoints[1]];
  check("exact raw sizes 1153 and 2808",H(first).bytes===1153&&H(second).bytes===2808);
  const pe=extension.parent_endpoint;
  check("old full 1792-byte raw parent preserved",parentApi.raw_public_types[pe]===extension.parent_raw_type&&H(extension.parent_raw_type).bytes===1792&&second.startsWith(extension.parent_raw_type));
  check("complete exact 1016-byte same-witness extension",extension.new_raw_type===second&&second===extension.parent_raw_type+extension.extension+" "&&H(second).bytes-H(extension.parent_raw_type).bytes===1016&&extension.complete_parent_prefix_literal);
  for(const s of ["8 ≤ W ∧ 10 ≤ k ∧ k-1 < k","Canonical (orbit 196 (k-1)) p W","Admissible W (columnSum p W)","carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W","nextColumns (columnSum p W) W i = columnSum d W i","v ≤ 1 ∧ u+v ≤ 1 ∧ v = carry (columnSum p W) 4","[6,13+5*u,12-10*u,4+5*v]","[0,0,1,1-u,v]","[0,1,1-u,0,u]","(W = 8 → u = 0 ∧ v = 0)"])check("complete incoming clause "+s,first.includes(s));
  for(const s of ["10 ≤ ((k-1)-1)","((k-1)-1)-1 < ((k-1)-1)","Canonical (orbit 196 (((k-1)-1)-1)) s L","Admissible L (columnSum s L)","carry (columnSum s L) L = 0 ∧ nextWidth (columnSum s L) L = L","nextColumns (columnSum s L) L i = columnSum r L i","[6,13+5*u,12-10*u,4+5*v]","v = carry (columnSum s L) 4","(L = 8 → u = 0 ∧ v = 0)"])check("appended SAME-history clause "+s,second.includes(s));
  check("exact same-parent public application",source.includes("NineThreeSixTwelveReturnFrontier.actual196_nine_three_six_twelve_return_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
  check("same old r and clock reused",source.includes("((k-1)-1) L r u hr (by omega) hu hr0 hr1 hr2 hr3"));
  check("all parent witness fields returned literally",source.includes("hpcols,hplow,hphigh,hL9,hLW,hLpred,hrnext,hrjoin,hu,hrg,hrcols,hrlow,hrhigh,hdeeper"));
  check("second scalar exact input/output",source.includes("NgCell x 0 1 (7+9*u) l h")&&source.includes("x = 13+5*u ∧ l = 1 ∧ h = 1-u"));
  check("third scalar exact input/output",source.includes("NgCell x 1 (1-u) 5 l h")&&source.includes("x = 12-10*u ∧ l = 1-u ∧ h = 0"));
  check("fourth scalar keeps wrap and correlation",source.includes("NgCell x (1-u) 0 9 l h")&&source.includes("x = 4+5*l ∧ u+l ≤ 1 ∧ h = u"));
  check("three new scalar proofs split all three bits",hits(source,"rcases hu01 with rfl | rfl <;>\n    rcases hl01 with rfl | rfl <;>\n    rcases hh01 with rfl | rfl")===3);
  check("complete low fourth carry is the returned v",source.includes("let v := carry p 4")&&source.includes("v = carry p 4"));
  check("width4 to7 partition complete",source.includes("L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7")&&source.includes("rcases hcases with rfl | rfl | rfl | rfl"));
  for(const s of ["change p 0 = p 3 at hs","change p 1 = p 3 at hs","change p 2 = p 3 at hs","change carry p 3 = u at hh4"])check("exact folded-width overlap "+s,source.includes(s));
  check("width8 central carry overlap unfolds v",source.includes("simpa only [v,h8,Nat.reduceSub] using hh4"));
  check("actual incoming lift uses exact canonical equality",source.includes("actual_predecessor k W d hkpos hcanon hW")&&source.includes("simpa only [nextWidth,if_pos hpng] using hpnext"));
  check("closed Nat clocks isolate previous width",source.includes("(hclock : 2*W ≤ k+7) :\n    9 ≤ k")&&source.includes("(hclock : 9 ≤ k-1) : 10 ≤ k"));
  check("clock applied to actual predecessor",source.includes("canonical_clock_width_upper (k-1) W p hp")&&source.includes("clock_at_width_eight (k-1) W hL8 hclock"));
  check("all three live parameter rows explicit",same(status.live_parameter_rows,[{u:0,v:0,prefix:[6,13,12,4]},{u:0,v:1,prefix:[6,13,12,9]},{u:1,v:0,prefix:[6,18,2,4]}]));
  check("width and clock status exact",status.width_min===8&&status.clock_min===10&&status.incoming_mode==="NONGROWING_ONLY"&&status.boundary==="W=8 forces u=v=0");
  check("no impossibility or occurrence promotion",!status.occurrence_claim&&!status.impossibility_claim&&!status.global_p196_conclusion&&!status.native_acceptance&&!first.trim().endsWith("False")&&!second.trim().endsWith("False"));
  check("one historical exploratory diagnostic qualified",diagnostic.execution_count===1&&!diagnostic.native_proof&&diagnostic.old_diagnostics_replayed===0&&diagnostic.result.assignments===988&&diagnostic.result.eligible===23&&diagnostic.result.counterexamples.length===0);
  check("abstract G evidence not promoted to actual mode",status.diagnostic_qualification.includes("not a live incoming mode")&&route.abstract_diagnostics_preserved&&source.indexOf("private theorem growing_second")<0);
  check("no historical suite or acquired payload action",status.old_scalar_suite_replays===0&&status.original_parser_archive_native_ref_actions===0&&!status.fixed8_runtime_change&&current.old_proof_or_review_replays===0);
  const failures=checks.filter(c=>!c.passed);
  return{schema:"p196-source-author-check-results-v1",status:failures.length?"AUTHOR_CHECKS_FAIL":"SOURCE_AUTHOR_CHECKS_PASS_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,failures,scope:"Complete current source/API identity, literal donor bodies, exact full-history extension, current parent genuine, first-carry correction, all retained ports and compact source-author checks. No Lean, original, parser, archive, native or old diagnostic execution."};
}
module.exports={checkSource};
