"use strict";
module.exports = function checkCurrent(input, H) {
  const rows = [];
  const check = (id, pass, detail) => { rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}); };
  const equal = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const refs = Object.fromEntries(input.refs.map(r=>[r.id,r]));
  const text = id => { if(!refs[id]) throw Error("Missing complete ref: "+id);return refs[id].text; };
  const json = id => JSON.parse(text(id));
  const pinEqual = (a,b) => ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const c=input.candidate, m=input.metadata;
  check("scope:review-id",input.review_id==="C189");
  check("scope:source",c.source==="001e3d9d044aa917c2673ac39f542d70c12907db");
  check("scope:binding",c.final==="c16496baeec056ac3d46daae5593a4ef3009a7ca");
  check("scope:refs",input.refs.length===26 && new Set(input.refs.map(r=>r.id)).size===26);
  for(const r of input.refs){
    const h=H(r.text);
    check("whole:"+r.id,pinEqual(h,r.pin));
    check("actual-leaf:"+r.id,r.actual_git_leaf.type==="blob" && r.actual_git_leaf.sha===h.git_blob);
  }
  check("ancestry:core",m.source_commit.sha===c.source && m.source_commit.tree.sha===c.source_tree);
  check("ancestry:core-parents",equal(m.source_commit.parents.map(p=>p.sha),["bbddd9b077c919f281698cd44860bff03a972071","9c5d0d3322d8f8d7bb59de0d4f5d471375c370ec"]));
  check("ancestry:final",m.final_commit.sha===c.final && m.final_commit.tree.sha===c.final_tree);
  check("ancestry:final-parent",equal(m.final_commit.parents.map(p=>p.sha),[c.source]));
  check("tree:source-prefix",m.source_prefix_tree.sha==="999ad2797cf429684841baaef2bd68f5322956d7" && m.source_prefix_tree.truncated===false);
  check("tree:current-prefix",m.current_prefix_tree.sha===c.subtree && m.current_prefix_tree.truncated===false);
  const currentLeaves=m.current_prefix_tree.tree.filter(x=>x.type==="blob");
  check("tree:twenty-current-leaves",currentLeaves.length===20);
  check("whole:nineteen-relevant-current-files",input.qualification.candidate_whole_ordinary_files===19 && input.refs.filter(r=>r.id.startsWith("current/")).length===19);
  for(const leaf of currentLeaves.filter(x=>!x.path.startsWith("coordination/"))){
    const r=refs["current/"+leaf.path];
    check("current-tree:"+leaf.path,!!r && leaf.sha===r.pin.git_blob && leaf.size===r.pin.bytes);
  }
  check("coordination:metadata-only",input.qualification.coordination_file_metadata_only.path==="coordination/ISSUE505_PREVIOUS_ROOT95_ANCHOR.md" && !refs["current/coordination/ISSUE505_PREVIOUS_ROOT95_ANCHOR.md"]);
  const s=text("origin/source"), a=text("origin/audit");
  const api=json("current/API_BINDINGS.json"), inv=json("current/TYPE_INVENTORY.json");
  const binding=json("current/ACTUAL_SOURCE_BINDING.json");
  check("source:current-copy-literal",s===text("current/sources/TenTwoSevenSixteenIncomingCover.lean.txt"));
  check("audit:current-copy-literal",a===text("current/sources/ImportedAudit.lean.txt"));
  check("source:pin",pinEqual(H(s),{bytes:22418,sha256:"173b954a7d5816eae5e138dd7377193b24de47fe63b297bd0ee88640f93ac436",git_blob:"b154f2e12483099276ae164f7febafaeeee06535"}));
  check("audit:pin",pinEqual(H(a),{bytes:4652,sha256:"1e2dfa181e91f1dfe330ae4ab5aecb0bd5bfc217aee66baa3395ea7251c4cafc",git_blob:"d1b3a643e4bcba6a7379b73507014a58e084c8d2"}));
  check("binding:actual-core",binding.source_commit===c.source && binding.source_tree===c.source_tree);
  check("binding:actual-parents",equal(binding.parents,m.source_commit.parents.map(p=>p.sha)));
  for(const [role,pin] of [["source",H(s)],["audit",H(a)]]){
    check("binding:"+role+"-pin",pinEqual(binding[role],pin));
    check("api:"+role+"-origin",typeof api[role+"_origin"]==="string" && api[role+"_origin"]===c.source);
    check("api:"+role+"-pin",pinEqual(api[role],pin));
    check("binding:"+role+"-path",binding[role].path===api[role].path);
    const relative=api[role].path.slice(c.prefix.length+1), leaf=binding.actual_paths[relative];
    check("binding:"+role+"-actual-leaf",leaf.leaf.sha===pin.git_blob && leaf.leaf.size===pin.bytes && leaf.chain[0].tree===c.source_tree && leaf.chain[leaf.chain.length-1].leaf.sha===pin.git_blob);
    const sourceLeaf=m.source_prefix_tree.tree.find(x=>x.path===relative);
    check("core-tree:"+role,sourceLeaf.sha===pin.git_blob && sourceLeaf.size===pin.bytes);
  }
  const imports=[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  check("source:imports",equal(imports,["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.FiveSmallIncoming"]));
  check("audit:sole-import",equal([...a.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[c.module]));
  const epNames=["actual196_ten_two_seven_sixteen_incoming_cover","actual196_ten_two_seven_sixteen_nongrowing_chain"];
  const endpoints=epNames.map(n=>c.module+"."+n);
  check("api:module",api.module===c.module);
  check("api:endpoints",equal(api.endpoints,endpoints));
  check("api:numeric-imported",api.explicit_imported_types===2 && api.full_type_count===2);
  const publicMatches=[...s.matchAll(/^theorem (\w+)/gm)];
  check("source:exact-two-publics",equal(publicMatches.map(x=>x[1]),epNames));
  const audits=[...a.matchAll(/^example([\s\S]*?):= by\n\s+exact (\S+)([^\n]*)/gm)];
  check("audit:two-complete-examples",audits.length===2);
  const commonArgs=["k","W","d","b","hcanon","hW","hb","h0","h1","h2"];
  const rawTypes={};
  for(let i=0;i<endpoints.length;i++){
    const e=endpoints[i], match=publicMatches[i], raw=s.slice(match.index+match[0].length,s.indexOf(":=",match.index)), args=i?[...commonArgs,"hbranch"]:commonArgs;
    rawTypes[e]=raw;
    check("type:"+i+":source-raw",raw===api.raw_public_types[e]);
    check("type:"+i+":audit-raw",audits[i][1]===raw);
    check("type:"+i+":raw-expanded",api.raw_expanded_types[e]===raw);
    check("type:"+i+":full-public",api.full_public_types[e]===raw.trim());
    check("type:"+i+":full-expanded",api.full_expanded_types[e]===raw.trim());
    check("type:"+i+":bytes",H(raw).bytes===[2352,1531][i]);
    check("type:"+i+":call-endpoint",audits[i][2]===e);
    check("type:"+i+":call-order",equal(audits[i][3].trim().split(/\s+/),args));
    check("type:"+i+":api-order",equal(api.argument_order[e],args));
    check("type:"+i+":api-count",api.explicit_argument_counts[e]===args.length);
    check("type:"+i+":api-calls",api.calls[e].name===e && equal(api.calls[e].args,args));
    for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("inventory:"+i+":"+field,inv[field][e]===api[field][e]);
  }
  for(const field of ["argument_order","explicit_argument_counts","calls","endpoints","source_axiom_commands","audit_axiom_commands"])check("inventory:"+field,equal(inv[field],api[field]));
  for(const [kind,body]of[["source",s],["audit",a]]){
    const prints=[...body.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
    check(kind+":exact-axiom-commands",equal(prints,endpoints));
    check(kind+":no-placeholders",!/\b(sorry|admit|axiom|unsafe)\b/.test(body.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"")));
    check(kind+":no-linter-disable",!/set_option\s+linter\..*\s+false/.test(body));
    check(kind+":strict-autoImplicit",body.includes("set_option autoImplicit false"));
    check(kind+":synchronous-elaboration",body.includes("set_option Elab.async false"));
  }
  const declarations=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];
  check("source:twenty-one-declarations",declarations.length===21);
  check("source:nineteen-private",declarations.filter(x=>x[1]).length===19);
  const donor=json("current/DONOR_INPUTS.json"), helpers=json("current/HELPER_PROVENANCE.json");
  check("donor:actual-complete-source",donor.donor===text("donor/source") && pinEqual(H(donor.donor),helpers.origin));
  check("donor:literal-five-source",donor.five_source===text("accepted/five"));
  check("donor:eighteen-selected",helpers.literal_count===18 && helpers.literal_complete_declarations.length===18);
  check("donor:source-author",helpers.source_author_agent==="/root");
  for(const h of helpers.literal_complete_declarations){
    const body=donor.donor.slice(h.start,h.end);
    check("donor-range:"+h.name,pinEqual(H(body),h));
    check("donor-current-literal:"+h.name,s.includes(body));
    check("donor-private-header:"+h.name,new RegExp("^private (?:theorem|def) "+h.name+"\\b","m").test(body));
  }
  check("donor:excludes-defective-helper",!s.includes("private theorem ten_two_seven_sixteen_forces_nongrowing"));
  check("donor:guarded-raw-literal",rawTypes[endpoints[1]]===donor.old_raw_type);
  const old=json("historical/C188"),correction=json("current/CURRENT_CORRECTION.json"),dep=json("current/DEPENDENCY_BINDINGS.json");
  check("history:original-rejection-final",old.status==="SOURCE_API_BLOCKED" && old.source_origin==="a0e6aff872003411c1b312fb997e92f8dd615d00" && old.independent_source_approved===false);
  check("history:rejection-currently-bound",correction.objection.commit==="9c5d0d3322d8f8d7bb59de0d4f5d471375c370ec" && pinEqual(H(text("historical/C188")),correction.objection));
  check("history:guarded-type-to-old-report",rawTypes[endpoints[1]]===old.raw_public_types[endpoints[1]]);
  const separator="       (carry (columnSum p L) L = 1";
  check("history:complete-common-and-ng-type-literal",rawTypes[endpoints[0]].split(separator)[0]===old.raw_public_types[endpoints[0]].split(separator)[0]);
  check("history:old-donor-approval-superseded",dep.literal_donor.status==="EARLIER_WHOLE_SOURCE_APPROVAL_SUPERSEDED" && correction.old_guarded_approval.includes("superseded"));
  check("history:old-scalar-not-rerun",correction.old_scalar_reruns===0);
  check("history:rejected-scalar-qualified",dep.superseded_complete_source.old_scalar_model_invalid===true);
  const body=(name)=>{const m=declarations.find(x=>x[3]===name);if(!m)throw Error("Missing declaration "+name);const next=declarations.find(x=>x.index>m.index);return s.slice(m.index,next?next.index:s.indexOf("\nend ",m.index));};
  const grow=body("incoming_ten_two_seven_sixteen_growing"),main=body(epNames[0]),guard=body(epNames[1]);
  const includes=(id,part,fragment)=>check(id,part.includes(fragment));
  includes("grow:correct-reflected-emission",grow,"have he1 : 2 = (p 1+0)%10+(9+1)%10 := by\n    simpa only [Nat.reduceSub,h1,hp0,hl1,hh1] using\n      (growing_emission p L 1 ha (by omega) (by omega) hg)");
  check("grow:wrong-first-frame-absent",!grow.includes("change 2 = (p 1+0)%10+(9+u)%10 at he1") && !grow.includes("have hu1 : u = 1"));
  includes("grow:correct-u-location",grow,"let u := carry p (L-2)");
  includes("grow:correct-v-location",grow,"let v := carry p (L-3)");
  includes("grow:head-nine",grow,"have hp0 : p 0 = 9 := by omega");
  includes("grow:low-one-zero",grow,"have hl1 : carry p 1 = 0 := by omega");
  includes("grow:high-one-one",grow,"have hh1 : carry p (L-1) = 1 := by omega");
  includes("grow:second-twelve",grow,"have hp1 : p 1 = 12 := by omega");
  includes("grow:low-two-one",grow,"change (p 1+carry p 1)/10 = 1\n    rw [hp1,hl1]");
  includes("grow:third-emission",grow,"change 7+9*b = (p 2+1)%10+(12+u)%10 at he2");
  includes("grow:output-bit-zero",grow,"have hb0 : b = 0 := by omega");
  includes("grow:third-transition",grow,"have ht2 : u = (p 2+v)/10 := by");
  includes("grow:third-exact-scalar-call",grow,"growing_ten_two_third (p 2) u v\n    (ha.2.2.1 2 (by omega)) hu hv ht2 he2zero");
  includes("grow:low-third-identical-u",grow,"change (p 2+carry p 2)/10 = u\n    rw [hl2]\n    exact hl3raw");
  includes("grow:fourth-emission",grow,"have he3 : nextColumns p L 3 = (p 3+u)%10+(4+9*u+v)%10 := by");
  includes("grow:fourth-lower-three",grow,"have hmin : 3 ≤ (4+9*u+v)%10 := by");
  includes("grow:bit-case-bound",grow,"rcases hu01 with hu0 | hu1 <;>\n      rcases hv01 with hv0 | hv1 <;> omega");
  includes("grow:exclude-four-by-reflection",grow,"have h12 : p 1 = p 2 := by\n        simpa only [h4,Nat.reduceSub] using hs\n      rw [hp1,hp2] at h12\n      omega");
  includes("grow:width-five-center",grow,"have hm := ha.2.2.2.2 2 (by omega) (by omega)\n    rw [hp2] at hm\n    have hu0 : u = 0 := by omega");
  includes("grow:width-five-overlap",grow,"simpa only [v,h5,Nat.reduceSub] using hl2");
  includes("grow:width-five-reflection",grow,"have hp3 : p 3 = 12 := h13.symm.trans hp1");
  includes("grow:width-six-overlap",grow,"simpa only [v,h6,Nat.reduceSub] using hl3");
  includes("grow:width-six-reflection",grow,"have hp3 : p 3 = 4+9*u := h23.symm.trans hp2");
  includes("grow:both-ubit-width-six",grow,"rcases hu01 with hu0 | hu1\n    · simpa only [hp3,hvu,hu0");
  includes("grow:all-witnesses-retained",grow,"refine ⟨hb0,hL5,u,v,hu,hv,rfl,rfl,hfourth,?_,?_,?_,hcase5,hcase6⟩");
  includes("main:same-actual-first-predecessor",main,"actual_predecessor k W d hkpos hcanon hW");
  includes("main:whole-first-join-returned",main,"refine ⟨by omega,p,L,hp,hpa,hL,hpnext,hpjoin,?_⟩");
  includes("main:same-actual-second-predecessor",main,"actual_predecessor (k-1) L p hprevpos hp hL5");
  includes("main:accepted-five-cover-consumed",main,"have hqng := five_one_forces_nongrowing\n      (columnSum q M) M hqa (by omega) eq0 eq1");
  includes("main:second-width-fixed",main,"have hML : M = L := by\n      simpa only [nextWidth,if_pos hqng] using hqnext\n    subst M");
  includes("main:clock-from-same-predecessor",main,"have hclock := canonical_clock_width_upper (k-1) L p hp");
  includes("main:clock-at-least-four",main,"have hk4 : 4 ≤ k := by omega");
  check("main:three-fourth-joins",main.split("rw [← hpjoin 3 (by omega)]").length-1===3);
  includes("main:all-growing-fields-returned",main,"u,v,hu,hv,hue,hve,hpcols,hplow,hphigh,hcaseCurrent5,hcaseCurrent6");
  includes("guard:consumes-correct-cover",guard,"actual196_ten_two_seven_sixteen_incoming_cover k W d b hcanon hW hb h0 h1 h2");
  includes("guard:same-ng-witnesses-returned",guard,"hq,hqa,hqng,hqnext,hqjoin,hqcols,hqlow,hqhigh");
  includes("guard:only-g-arm-discarded-by-guard",guard,"rcases hbranch with hb1 | hsmall <;> omega");
  for(const phrase of [
    "[9,12,4+9*u]","[0,0,1,u]","[1,1,u,v]",
    "(L = 5 → u = 0 ∧ v = 1 ∧ columnSum d W 3 = 7)",
    "(L = 6 → v = u ∧ columnSum d W 3 = 8)",
    "L+1 = W ∧ L = W-1 ∧ L < W","Canonical (orbit 196 ((k-1)-1)) q L"
  ]) includes("type:retained:"+phrase,rawTypes[endpoints[0]],phrase);
  const union=json("accepted/union139");
  check("accepted:exact-union-count",union.provider_count===139 && union.providers.length===139);
  check("accepted:no-unaccepted-imports",dep.unaccepted_imports.length===0 && dep.direct_accepted_providers.length===2 && equal(dep.direct_imports,imports));
  for(const provider of dep.direct_accepted_providers){
    const exact=union.providers.find(p=>p.module===provider.module);
    check("accepted:complete-row:"+provider.module,equal(provider,exact));
    const r=refs[provider.module.endsWith("FiveSmallIncoming")?"accepted/five":"accepted/foundation"];
    check("accepted:whole-source:"+provider.module,pinEqual(provider.source,r.pin));
    check("accepted:no-object-read:"+provider.module,provider.object.body_read_in_this_task===false);
  }
  const foundation=text("accepted/foundation"),five=text("accepted/five");
  for(const name of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","representation_next","numeric196_width_bounds","canonical_exists"])check("foundation:consumed-declaration:"+name,new RegExp("theorem "+name+"\\b").test(foundation));
  includes("foundation:even-middle-condition",foundation,"(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)");
  includes("foundation:reflected-delay-index",foundation,"(q i + carry q (L - 1 - i)) % 10");
  includes("foundation:actual-width-clock",foundation,"K+11 ≤ 4*W ∧ 2*W ≤ K+7");
  includes("five:complete-cover-definition",five,"def FiveSmallIncomingCover (p : Nat → Nat) (L : Nat) : Prop :=");
  includes("five:exact-seven-input-cover",five,"theorem five_small_incoming_cover\n    (p : Nat → Nat) (L : Nat)\n    (ha : Admissible L p) (hL : 2 ≤ L)");
  includes("five:retained-growth-five",five,"nextColumns p L 1 = 5");
  includes("five:retained-growth-four-plus-bit",five,"nextColumns p L 1 = 4 + carry p (L - 2)");
  includes("five:caller-selects-second-one",body("five_one_forces_nongrowing"),"p L ha hL h0 (Or.inr (Or.inl h1))");
  const author=json("current/AUTHOR_REPORT.json"),diag=json("current/diagnostics/NEW_GROWING_CELLS.json");
  check("author:authorship",author.source_author_agent==="/root");
  check("author:separate-count",author.checks_passed===64 && author.checks_failed===0);
  check("diagnostic:attribution-only",diag.assignments===190 && diag.eligible===6 && diag.failures.length===0 && diag.witnesses.length===3);
  check("diagnostic:no-actual-occurrence-claim",diag.witnesses.every(w=>w.actual196_occurrence_asserted===false));
  check("status:source-only",api.status==="SOURCE_ONLY_UNCOMPILED" && author.native_acceptance===false);
  for(const [k,v]of Object.entries(input.qualification).filter(([k,v])=>typeof v==="number"&&k!=="candidate_whole_ordinary_files"))check("operations:"+k,v===0);
  check("reviewer:no-candidate-script-call",input.qualification.candidate_executions===0 && input.qualification.diagnostic_executions===0);
  return {schema:"p196-current-independent-source-checks-v1",review_id:"C189",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows,qualification:"Fresh current-source structural and authority checks; the whole mathematical review is separately documented. No author, diagnostic, historical proof, native, parser, or archive program is executed."};
};
