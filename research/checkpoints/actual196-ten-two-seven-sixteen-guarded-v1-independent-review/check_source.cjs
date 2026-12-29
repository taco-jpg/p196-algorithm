"use strict";
const {H}=require("./hash_runtime.cjs");
const {declarations,extract}=require("./interface_runtime.cjs");
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
function checkSource(inputs,cfg,evidence){
 const checks=[];const C=(id,ok)=>checks.push({id,ok:!!ok});
 const G=id=>{const x=inputs.find(x=>x.id===id);if(!x)throw Error("Missing complete input "+id);return x;};
 C("unique-complete-inputs",new Set(inputs.map(x=>x.id)).size===inputs.length);
 for(const r of inputs){C("whole-input:"+r.id,r.complete===true&&typeof r.content==="string");C("exact-input-pin:"+r.id,same(pin(r),H(r.content)));C("immutable-origin:"+r.id,/^[0-9a-f]{40}$/.test(r.ref)&&typeof r.path==="string");}
 const S=G("current-source"),A=G("current-audit"),s=S.content,a=A.content;
 const old=G("original-source").content,oldAudit=G("original-audit").content;
 const E=extract(s,a,cfg.module),oldE=extract(old,oldAudit,cfg.module),ep=cfg.endpoint;
 const api=JSON.parse(G("current-api").content),binding=JSON.parse(G("current:ACTUAL_SOURCE_BINDING.json").content),corr=JSON.parse(G("current:CORRECTION.json").content);
 const deps=JSON.parse(G("current:DEPENDENCY_BINDINGS.json").content),author=JSON.parse(G("current:AUTHOR_REPORT.json").content);
 C("current-source-pin",same(H(s),cfg.source_pin)&&H(s).bytes===16441);
 C("current-audit-pin",same(H(a),cfg.audit_pin)&&H(a).bytes===2010);
 C("source-audit-authority",S.ref===cfg.current_source&&A.ref===cfg.audit_origin);
 C("current-api-string-origins",api.source_origin===cfg.current_source&&api.audit_origin===cfg.audit_origin);
 C("source-path",api.source.path===S.path&&S.path===cfg.prefix+"/"+cfg.source_file);
 C("audit-path",api.audit.path===A.path&&A.path===cfg.prefix+"/"+cfg.audit_file);
 C("source-api-pins",same(pin(api.source),H(s))&&same(pin(api.audit),H(a)));
 C("actual-binding-current-source",binding.source_commit===cfg.current_source&&binding.source_tree===evidence.current_core.root_tree);
 C("actual-binding-pins",same(pin(binding.source),H(s))&&same(pin(binding.audit),H(a)));
 C("one-full-public-endpoint",same(E.endpoints,[ep]));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){
  C("current-api-map:"+k,same(api[k],E[k]));
  C("unchanged-original-map:"+k,same(oldE[k],E[k]));
 }
 C("full-raw-audit-type-equality",same(E.raw_public_types,E.raw_expanded_types));
 C("exact-1531-byte-rawtype",same(H(E.raw_public_types[ep]),cfg.raw_pin)&&cfg.raw_pin.bytes===1531);
 C("eleven-complete-callers",same(E.argument_order[ep],cfg.callers)&&E.explicit_argument_counts[ep]===11&&same(E.calls[ep].args,cfg.callers));
 C("numeric-one-imported-type",api.explicit_imported_types===1);
 C("one-source-axiom-command",(s.match(/^#print axioms /gm)||[]).length===1&&s.includes("#print axioms actual196_ten_two_seven_sixteen_nongrowing_chain"));
 C("one-audit-axiom-command",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+ep));
 C("direct-import-closure",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),cfg.direct_imports));
 C("audit-import-only-candidate",same([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[cfg.module]));
 C("strict-source-options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 C("no-proof-escape",!/\b(sorry|admit|native_decide|by_contra)\b/.test(s));
 const ds=declarations(s),os=declarations(old);
 C("complete-twenty-one-declarations",ds.length===21&&ds.filter(x=>x.private).length===20&&ds.filter(x=>!x.private).length===1);
 const D=n=>{const x=ds.find(x=>x.name===n);if(!x)throw Error("Missing declaration "+n);return x.text;};
 for(const x of cfg.declarations){
  const d=ds.find(y=>y.name===x.name),o=os.find(y=>y.name===x.name);
  C("whole-declaration:"+x.name,!!d&&same(H(d.text),x.pin)&&d.private===x.private&&d.kind===x.kind);
  C("unchanged-header:"+x.name,!!d&&!!o&&d.text.slice(0,d.text.indexOf(":="))===o.text.slice(0,o.text.indexOf(":=")));
 }
 const changed=ds.filter(d=>d.text!==os.find(x=>x.name===d.name)?.text).map(x=>x.name);
 C("exact-two-private-declarations-changed",same(changed,cfg.changed_declarations)&&same(changed,["incoming_ten_two_seven_sixteen_nongrowing","incoming_five_one_three_eight_nongrowing"]));
 C("nineteen-declarations-literal",ds.filter(d=>d.text===os.find(x=>x.name===d.name)?.text).length===19);
 C("whole-public-proof-literal",D("actual196_ten_two_seven_sixteen_nongrowing_chain")===os.find(x=>x.name==="actual196_ten_two_seven_sixteen_nongrowing_chain").text);
 C("whole-audit-literal",a===oldAudit);
 C("correction-current-pins",corr.old_source===cfg.original_source&&same(corr.old_source_pin,H(old))&&same(corr.new_source_pin,H(s)));
 C("three-exact-arity-frames",corr.source_frames.length===3&&corr.source_frames.every(x=>x.occurrences===1&&x.after===x.before.replace(/ (c[01])$/," _ _ $1")));
 let forward=old,reverse=s;
 for(const [i,f]of corr.source_frames.entries()){
  C("frame-old-occurrence:"+i,forward.split(f.before).length-1===1);
  C("frame-new-occurrence:"+i,reverse.split(f.after).length-1===1);
  forward=forward.replace(f.before,f.after);reverse=reverse.replace(f.after,f.before);
 }
 C("complete-forward-inverse",forward===s&&reverse===old);
 C("exact-twelve-byte-change",H(s).bytes-H(old).bytes===12);
 C("explicit-generic-four-Nat-parameters",D("ng_zero_zero").includes("(x y a b : Nat)"));
 const genericCalls=[...s.matchAll(/:= ng_zero_zero \([^\n]+\n/g)].map(x=>x[0]);
 C("all-three-generic-calls-supply-four-parameters",genericCalls.length===3&&genericCalls.every(x=>/ _ _ c[01]\n$/.test(x)));
 C("old-authored-arity-defect-preserved",corr.reason.includes("declares x,y,a,b explicitly")&&corr.reason.includes("Initial18")&&binding.correction_of===cfg.original_source);
 const donor=G("reviewed-donor-source"),dd=declarations(donor.content);
 for(const h of cfg.literal_helpers){
  const d=ds.find(x=>x.name===h.name),q=dd.find(x=>x.name===h.name);
  C("literal-helper:"+h.name,!!q&&d.text===q.text&&same(H(d.text),h.pin));
 }
 C("twelve-literal-helper-provenance",cfg.literal_helpers.length===12&&deps.literal_helpers.names.length===12&&deps.literal_helpers.complete_bodies_literal===true&&deps.literal_helpers.new_proof_credit===0);
 C("donor-complete-reference-pin",same(pin(deps.literal_helpers.source),H(donor.content))&&deps.literal_helpers.source.path===donor.path);
 const dr=JSON.parse(G("reviewed-donor-genuine").content);
 C("donor-existing-genuine-exact",dr.source_origin===deps.literal_helpers.source.commit&&same(pin(dr.source),H(donor.content))&&same(pin(dr.audit),H(G("reviewed-donor-audit").content)));
 C("donor-status-not-promoted",dr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&deps.literal_helpers.donor_status.includes("SOURCE_REVIEWED_NATIVE_PENDING")&&!cfg.direct_imports.includes(dr.module));
 const union=JSON.parse(G("selected-union").content);
 C("held-selected-context-138",union.provider_count===138&&union.providers.length===138);
 C("two-exact-direct-providers",deps.direct_accepted_providers.length===2&&same(deps.direct_imports,cfg.direct_imports));
 for(const [module,id,kind]of [[cfg.direct_imports[0],"foundation-source","EXISTING_ACCEPTED_KERNEL_KEY"],[cfg.cover_module,"five-cover-blob","ORIGINAL_NATIVE_PASS_WITHOUT_CANONICAL_KEY"]]){
  const row=union.providers.find(x=>x.module===module),record=deps.direct_accepted_providers.find(x=>x.module===module);
  C("accepted-source-pin:"+module,!!row&&same(pin(row.source),H(G(id).content))&&same(pin(record.source),H(G(id).content)));
  C("accepted-provider-kind:"+module,row.acceptance_kind===kind&&record.acceptance_kind===kind);
  C("no-object-body:"+module,record.object.body_read_in_this_task===false);
 }
 C("foundation-import-Std-only",same([...G("foundation-source").content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Std"]));
 const cover=G("five-cover-blob"),cs=declarations(cover.content),ct=cs.find(x=>x.name==="five_small_incoming_cover"),cd=cs.find(x=>x.name==="FiveSmallIncomingCover");
 C("complete-accepted-cover-definition",cd.text===cfg.cover_interface.definition);
 C("complete-accepted-cover-signature",ct.text.slice(0,ct.text.indexOf(":="))===cfg.cover_interface.theorem_header&&same(H(ct.text),cfg.cover_interface.theorem_pin));
 C("cover-six-explicit-arguments",cfg.cover_interface.theorem_header.includes("(p : Nat → Nat) (L : Nat)")&&cfg.cover_interface.theorem_header.includes("(ha : Admissible L p) (hL : 2 ≤ L)")&&cfg.cover_interface.theorem_header.includes("(hhead : nextColumns p L 0 = 5)")&&cfg.cover_interface.theorem_header.includes("(hsecond :"));
 const acceptance=JSON.parse(G("five-cover-acceptance").content);
 C("accepted-cover-authority",acceptance.module===cfg.cover_module&&acceptance.status==="passed"&&acceptance.same_object_preserved===true&&acceptance.source.blob===H(cover.content).git_blob&&acceptance.source.sha256===H(cover.content).sha256&&acceptance.source.bytes===H(cover.content).bytes);
 C("accepted-cover-all-three-receipts",["compile-FiveSmallIncoming.json","official-replay-FiveSmallIncoming.json","imported-type-audit-FiveSmallIncoming.json"].every(k=>acceptance.actual_stage_receipts[k]?.bytes>0));
 C("accepted-cover-no-canonical-key-upgrade",acceptance.canonical_accepted_module_key===null&&deps.direct_accepted_providers[1].accepted_key===null);
 C("exact-accepted-cover-call",D("five_one_forces_nongrowing").includes("Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover\n    p L ha hL h0 (Or.inr (Or.inl h1))"));
 C("both-growing-cover-alternatives-retained",D("five_one_forces_nongrowing").includes("rcases hmode with hng | hg")&&D("five_one_forces_nongrowing").includes("rcases hcases with ⟨_hp,_hl,_hh,he⟩ | ⟨_hp,_hl,_hh,he⟩ <;> omega")&&cd.text.includes("nextColumns p L 1 = 5")&&cd.text.includes("nextColumns p L 1 = 4 + carry p (L - 2)"));
 const force=D("ten_two_seven_sixteen_forces_nongrowing");
 C("terminal-mode-dichotomy",force.includes("by_cases hng : carry p L = 0")&&force.includes("have hg : carry p L = 1"));
 C("physical-fourth-column-in-range",force.includes("(hL : 4 ≤ L)")&&force.includes("growing_emission p L 3 ha (by omega) (by omega) hg"));
 C("first-growing-head-nine",force.includes("have hp0 : p 0 = 9")&&force.includes("have hl1 : carry p 1 = 0")&&force.includes("have hh1 : carry p (L-1) = 1"));
 C("growing-second-twelve",force.includes("1 = (p 1+u)/10")&&force.includes("2 = (p 1+0)%10+(9+u)%10")&&force.includes("have hp1 : p 1 = 12"));
 C("numeric-rewrite-no-closed-goal-tail",force.includes("rw [hp1, hl1]\n    have he2"));
 C("third-growing-upper-twelve",force.includes("Nat.mod_lt (p 2+1)")&&force.includes("have hright : (12+u)%10 ≤ 3")&&force.includes("have hb0 : b = 0"));
 C("essential-guard-used-after-bzero",force.includes("rcases hbranch with hbad | hsmall")&&force.includes("have hsmall : nextColumns p L 3 ≤ 2"));
 C("third-growing-scalar-complete-call",force.includes("growing_ten_two_third (p 2) u v\n      (ha.2.2.1 2 (by omega)) hu hv ht2 he2zero"));
 C("fourth-reflected-summand-lower-three",force.includes("nextColumns p L 3 = (p 3+u)%10+(4+9*u+v)%10")&&force.includes("have hmin : 3 ≤ (4+9*u+v)%10"));
 C("named-let-bound-bit-cases",force.includes("rcases hu01 with hu0 | hu1")&&force.includes("rcases hv01 with hv0 | hv1")&&!force.includes("with rfl | rfl"));
 const scalars=["ng_zero_zero_seven_sixteen","ng_zero_one_one","ng_one_one_three_eight","growing_ten_two_third"];
 C("four-new-scalar-declarations",scalars.every(n=>ds.some(x=>x.name===n&&x.private)));
 C("first-ng-scalar-all-ports",D(scalars[0]).includes("NgCell x 0 0 (7+9*b) l h")&&D(scalars[0]).includes("x = 3+5*b ∧ l = 0 ∧ h = 1-b"));
 C("second-ng-one-all-ports",D(scalars[1]).includes("NgCell x 0 1 1 l h")&&D(scalars[1]).includes("x = 10 ∧ l = 1 ∧ h = 1"));
 C("second-ng-third-all-ports",D(scalars[2]).includes("NgCell x 1 1 (3+5*b) l h")&&D(scalars[2]).includes("x = 11+2*b ∧ l = 1 ∧ h = b"));
 C("growing-scalar-quotient-and-carry",D(scalars[3]).includes("(_hx : x ≤ 18) (hu : u ≤ 1) (hv : v ≤ 1)")&&D(scalars[3]).includes("(_hq : u = (x+v)/10)")&&D(scalars[3]).includes("x = 4+9*u ∧ (x+1)/10 = u"));
 const main=D("actual196_ten_two_seven_sixteen_nongrowing_chain"),raw=E.raw_public_types[ep];
 C("essential-public-guard",raw.includes("(hbranch : b = 1 ∨ columnSum d W 3 ≤ 2)"));
 C("first-SAME-predecessor",main.includes("actual_predecessor k W d hkpos hcanon hW")&&raw.includes("Canonical (orbit 196 (k-1)) p W"));
 C("guard-pointwise-transport",main.includes("rw [hpjoin 3 (by omega)]; exact hsmall"));
 C("first-width-equality-before-profile",main.indexOf("subst L")<main.indexOf("obtain ⟨hpcols")&&main.includes("simpa only [nextWidth, if_pos hpng] using hpnext"));
 C("second-SAME-predecessor",main.includes("actual_predecessor (k-1) W p hprevpos hp hW")&&raw.includes("Canonical (orbit 196 ((k-1)-1)) q W"));
 C("second-width-equality-before-profile",main.indexOf("subst M")<main.indexOf("obtain ⟨hqcols")&&main.includes("simpa only [nextWidth, if_pos hqng] using hqnext"));
 C("both-strict-clocks",raw.includes("k-1 < k ∧ (k-1)-1 < k-1")&&main.includes("actual_positive_clock (k-1) W p hp hW"));
 C("both-complete-joins",(raw.match(/∀ i : Nat, i < W →/g)||[]).length===2&&raw.includes("nextColumns (columnSum p W) W i = columnSum d W i")&&raw.includes("nextColumns (columnSum q W) W i = columnSum p W i"));
 C("both-NG-widths",raw.includes("carry (columnSum p W) W = 0")&&raw.includes("carry (columnSum q W) W = 0")&&raw.includes("nextWidth (columnSum p W) W = W")&&raw.includes("nextWidth (columnSum q W) W = W"));
 C("all-four-correlated-vectors",["[0,0,0,0]","[0,0,0,1-b]","[0,0,1,1]","[0,1,1,b]"].every(x=>raw.includes(x)));
 C("both-exact-prefixes",raw.includes("[5,1,3+5*b]")&&raw.includes("[2,10,11+2*b]"));
 C("complete-final-witness-tuple",main.includes("hpcols,hplow,hphigh,hq,hqa,hqng,hqnext,hqjoin,hqcols,hqlow,hqhigh"));
 C("current-author-count-separate",author.source_checks.passed===21&&author.source_checks.failed===0&&binding.verification.author_current_source_checks===21&&binding.verification.returned_source_checks===21);
 const diag=JSON.parse(G("current:diagnostics/NEW_SCALARS.json").content);
 C("saved-new-diagnostics-not-reexecuted",diag.states===456&&diag.satisfiers===9&&diag.failures.length===0&&diag.old_suites_replayed===0&&G("current:diagnostics/NEW_SCALARS.json").content===G("original:diagnostics/NEW_SCALARS.json").content);
 C("current-source-status-qualified",author.native_acceptance===false&&author.p196_resolved===false&&binding.status==="SOURCE_ONLY_UNCOMPILED");
 C("unguarded-open-case-disclosed",G("current:MATHEMATICS.md").content.includes("growing predecessors for third7 and larger fourth columns are not excluded")&&s.includes("third7/large-fourth case remains open"));
 C("fixed-eight-unchanged",deps.fixed8_scope_unchanged===true);
 for(const [label,m,count]of [["current-core",evidence.current_core,9],["current-binding",evidence.current_binding,12],["original-core",evidence.original_core,8],["original-binding",evidence.original_binding,11]]){
  C("untruncated:"+label,m.records.every(r=>!r.data.truncated));
  C("exact-file-count:"+label,m.entries.filter(x=>x.type==="blob").length===count);
 }
 C("current-core-sole-parent",same(evidence.current_core.records[0].data.parents.map(x=>x.sha),[cfg.original_parent]));
 C("current-binding-sole-parent",same(evidence.current_binding.records[0].data.parents.map(x=>x.sha),[cfg.current_source]));
 const cm=new Map(evidence.current_core.entries.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const bm=new Map(evidence.current_binding.entries.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const [path,x]of cm)C("unchanged-current-core-file:"+path,same(x,bm.get(path)));
 C("exact-three-binding-additions",same([...bm.keys()].filter(x=>!cm.has(x)).sort(),["ACTUAL_SOURCE_BINDING.json","API_BINDINGS.json","PUBLICATION_READBACK.json"]));
 for(const [path,x]of bm){
  const id=path===cfg.source_file?"current-source":path===cfg.audit_file?"current-audit":path==="API_BINDINGS.json"?"current-api":"current:"+path;
  const r=G(id);C("whole-current-Git-leaf:"+path,x.sha===r.git_blob&&x.size===r.bytes&&x.mode==="100644");
 }
 C("source-core-alias-object",cm.get(cfg.source_file).sha===S.git_blob&&S.retrieval_ref===cfg.binding&&S.origin_verified_by_same_git_blob_in_actual_core_tree===true);
 C("audit-core-alias-object",cm.get(cfg.audit_file).sha===A.git_blob&&A.retrieval_ref===cfg.binding&&A.origin_verified_by_same_git_blob_in_actual_core_tree===true);
 const passed=checks.filter(x=>x.ok).length;
 return{schema:"p196-ten-two-guarded-v1-current-source-checks-v1",passed,failed:checks.length-passed,checks,api:E,whole_declarations:21,literal_helpers:12,source_only:true,operations:{lean:0,native:0,original:0,parser:0,archive:0,scalar_diagnostics:0,old_author_suites:0}};
}
module.exports={checkSource};
