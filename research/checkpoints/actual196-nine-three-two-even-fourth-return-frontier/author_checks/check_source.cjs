"use strict";
const {H}=require("./hash_runtime.cjs");
const {extract,declarations}=require("./interface_runtime.cjs");
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const normalize=s=>s.replace(/\s+/g," ").trim();
function checkSource(inputs,cfg,evidence){
 const checks=[];const C=(id,ok)=>checks.push({id,ok:!!ok});
 const G=id=>{const x=inputs.find(x=>x.id===id);if(!x)throw Error("Missing input "+id);return x;};
 const P=id=>JSON.parse(G(id).content);
 const reference=(r,x)=>r.commit===x.ref&&r.path===x.path&&same(pin(r),H(x.content));
 C("unique-complete-inputs",new Set(inputs.map(x=>x.id)).size===inputs.length);
 for(const x of inputs){
  C("whole-input:"+x.id,x.complete===true&&typeof x.content==="string"&&x.content.length>0);
  C("input-pin:"+x.id,same(pin(x),H(x.content)));
  C("input-origin:"+x.id,/^[0-9a-f]{40}$/.test(x.ref)&&(x.path.startsWith("research/checkpoints/")||x.origin_kind==="git-blob"));
 }
 const S=G("core:sources/NineThreeTwoEvenFourthReturnFrontier.lean.txt"),A=G("core:sources/ImportedAudit.lean.txt");
 const src=S.content,aud=A.content,api=P("binding:API_BINDINGS.json"),binding=P("binding:ACTUAL_SOURCE_BINDING.json");
 const deps=P("core:DEPENDENCY_BINDINGS.json"),prov=P("core:PROVENANCE.json"),status=P("binding:SOURCE_STATUS.json");
 const E=extract(src,aud,cfg.module),D=declarations(src),decl=name=>D.find(x=>x.name===name)?.text||"";
 C("exact-current-source-pin",same(H(src),cfg.source_pin));
 C("exact-current-audit-pin",same(H(aud),cfg.audit_pin));
 C("actual-source-audit-origins",S.ref===cfg.source_origin&&A.ref===cfg.audit_origin&&api.source_origin===cfg.source_origin&&api.audit_origin===cfg.audit_origin&&binding.source_origin===cfg.source_origin&&binding.audit_origin===cfg.audit_origin);
 C("actual-binding-origin",G("binding:API_BINDINGS.json").ref===cfg.binding&&G("binding:ACTUAL_SOURCE_BINDING.json").ref===cfg.binding);
 C("complete-source-reference",reference(api.source,S)&&reference(binding.source,S));
 C("complete-audit-reference",reference(api.audit,A)&&reference(binding.audit,A));
 C("two-endpoints",same(E.endpoints,cfg.endpoints));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){
  C("api-map:"+key,same(api[key],E[key]));
  C("binding-map:"+key,same(binding[key],E[key]));
 }
 for(let i=0;i<E.endpoints.length;i++){
  const ep=E.endpoints[i];
  C("raw-size:"+ep,H(E.raw_public_types[ep]).bytes===cfg.raw_bytes[i]);
  C("whole-type-equality:"+ep,E.raw_public_types[ep]===E.raw_expanded_types[ep]);
  C("all-eleven-callers:"+ep,same(E.argument_order[ep],cfg.callers)&&E.explicit_argument_counts[ep]===11);
  C("audit-exact-call:"+ep,E.calls[ep].name===ep&&same(E.calls[ep].args,cfg.callers));
  C("raw-type-pin:"+ep,same(api.raw_type_pins[ep],H(E.raw_public_types[ep])));
  C("source-print:"+ep,src.includes("#print axioms "+ep));
  C("audit-print:"+ep,aud.includes("#print axioms "+ep));
 }
 C("numeric-two-imported-types",api.explicit_imported_types===2&&binding.explicit_imported_types===2);
 C("standard-map-representation",api.source_review_representation==="standard-endpoint-maps-trimmed"&&api.explicit_imported_types_representation==="numeric-count");
 C("exact-direct-imports",same(src.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),cfg.direct_imports));
 C("imported-audit-only-current-module",same(aud.split("\n").filter(x=>x.startsWith("import ")),["import "+cfg.module]));
 C("strict-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>src.includes(x)&&aud.includes(x)));
 C("no-proof-escape",!/^\s*(axiom|opaque)\b/m.test(src)&&!/\b(sorry|admit|native_decide|by_contra|unsafe|implemented_by)\b/.test(src));
 C("twenty-five-complete-declarations",D.length===25&&D.filter(x=>x.private).length===23&&D.filter(x=>!x.private).length===2);
 for(const p of cfg.declaration_pins){const d=D.find(x=>x.name===p.name);C("complete-declaration:"+p.name,!!d&&d.private===p.private&&d.kind===p.kind&&same(H(d.text),pin(p)));}
 const accepted=declarations(G("accepted-donor-source").content),reviewed=declarations(G("reviewed-donor-source").content);
 for(const p of cfg.literal_helpers){
  const origin=p.donor_role==="accepted-helper-donor"?accepted:reviewed,d=D.find(x=>x.name===p.name),old=origin.find(x=>x.name===p.name);
  C("literal-helper-body:"+p.name,!!d&&!!old&&d.text===old.text);
  C("literal-helper-pin:"+p.name,!!d&&same(H(d.text),p.pin));
 }
 C("exact-fifteen-helper-provenance",same(prov.literal_helpers,cfg.literal_helpers)&&prov.literal_helpers.length===15);
 C("new-versus-literal-counts",prov.whole_declarations===25&&prov.new_scalar_lemmas.length===5&&prov.new_profiles===3&&prov.new_public_theorems===2);
 for(const p of prov.new_scalar_lemmas)C("new-scalar-source-pin:"+p.name,same(H(decl(p.name)),pin(p)));
 C("root-route-consultation-disclosed",prov.root_consultation.includes("Root proposed")&&prov.root_consultation.includes("not treated as established"));
 C("prior-author-review-roles-disclosed",prov.prior_participation.includes("V1 authored earlier")&&prov.prior_participation.includes("not an independent review"));
 C("no-new-census-or-old-suite",prov.direct_new_scalar_diagnostics===0&&prov.old_scalar_or_proof_suite_replays===0&&prov.lean_invocations===0);

 const boundSource=G("bound-source"),boundAudit=G("bound-audit"),boundAPI=P("bound-api"),boundG=P("bound-genuine");
 const boundE=extract(boundSource.content,boundAudit.content,cfg.bound_module),boundEp=boundE.endpoints[0];
 C("exact-two-direct-dependencies",same(deps.direct_imports.map(x=>x.module),cfg.direct_imports));
 const bd=deps.direct_imports[1];
 C("bound-full-reference",reference(bd.source,boundSource)&&reference(bd.audit,boundAudit)&&reference(bd.api,G("bound-api"))&&reference(bd.genuine,G("bound-genuine")));
 C("bound-current-genuine",G("bound-genuine").ref===cfg.bound_genuine&&boundG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&boundG.source_origin===boundSource.ref&&boundG.audit_origin===boundAudit.ref);
 C("bound-genuine-source-audit-pins",same(pin(boundG.source),H(boundSource.content))&&same(pin(boundG.audit),H(boundAudit.content)));
 C("bound-full-interface",bd.raw_type===boundE.raw_public_types[boundEp]&&bd.full_type===boundE.full_public_types[boundEp]&&same(bd.callers,["k","W","d","hcanon","hW","h0","h1"]));
 C("bound-all-current-maps",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>same(boundG[k],boundE[k])&&same(boundAPI[k],boundE[k])));
 C("bound-no-fourth-premise",!boundE.raw_public_types[boundEp].includes("h3")&&boundE.raw_public_types[boundEp].includes("columnSum d W 2 ≤ 13"));
 C("bound-status-not-promoted",bd.status==="SOURCE_API_PASS_NATIVE_PENDING"&&bd.native_acceptance===false&&bd.review_replayed===false);
 const union=P("selected-union"),foundation=union.providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 C("held-138-context",union.provider_count===138&&union.ready_provider_count===138&&union.providers.length===138);
 C("foundation-accepted-source-pin",!!foundation&&same(pin(foundation.source),H(G("foundation-source").content))&&foundation.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY");
 C("foundation-blob-origin-honest",G("foundation-source").origin_kind==="git-blob"&&deps.direct_imports[0].source.origin_kind==="git-blob"&&deps.direct_imports[0].source.blob===G("foundation-source").ref);
 C("foundation-import-closure",same(G("foundation-source").content.split("\n").filter(x=>x.startsWith("import ")),["import Std"]));
 const ad=deps.private_helper_donors[0],authority=P("accepted-donor-authority"),acceptedRow=authority.accepted.find(x=>x.module===ad.module);
 C("accepted-donor-references",reference(ad.source,G("accepted-donor-source"))&&reference(ad.accepted_authority,G("accepted-donor-authority")));
 C("accepted-donor-source-pin",!!acceptedRow&&same(pin(acceptedRow.source_origin),H(G("accepted-donor-source").content))&&acceptedRow.accepted_record.source_sha256===G("accepted-donor-source").sha256);
 C("accepted-donor-three-existing-receipts",acceptedRow.accepted_record.stage_receipts.length===3&&acceptedRow.accepted_record.stage_receipts.every(x=>x.status==="PASS"));
 C("accepted-donor-custody-snapshot-qualified",acceptedRow.received_carrier===null&&ad.qualification.includes("pending in the consumed authority snapshot"));
 C("accepted-donor-only-twelve-literal-bodies",ad.body_count===12&&ad.module_imported===false&&ad.proof_replayed===false);
 const rd=deps.private_helper_donors[1],rg=P("reviewed-donor-genuine");
 C("reviewed-donor-complete-references",reference(rd.source,G("reviewed-donor-source"))&&reference(rd.audit,G("reviewed-donor-audit"))&&reference(rd.genuine,G("reviewed-donor-genuine")));
 C("reviewed-donor-current-genuine",G("reviewed-donor-genuine").ref===cfg.reviewed_donor_genuine&&rg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&rg.source_origin===rg.source.commit&&rg.audit_origin===rg.audit.commit&&rg.source.path===G("reviewed-donor-source").path&&rg.audit.path===G("reviewed-donor-audit").path&&same(pin(rg.source),H(G("reviewed-donor-source").content))&&same(pin(rg.audit),H(G("reviewed-donor-audit").content)));
 C("reviewed-donor-no-native-upgrade",rd.body_count===3&&rd.module_imported===false&&rd.native_acceptance===false&&rd.proof_replayed===false);
 const context=deps.application_context,cg=P("context-genuine");
 C("context-complete-references",reference(context.source,G("context-source"))&&reference(context.audit,G("context-audit"))&&reference(context.genuine,G("context-genuine")));
 C("context-current-genuine",G("context-genuine").ref===cfg.context_genuine&&cg.source_origin===G("context-source").ref&&cg.audit_origin===G("context-audit").ref&&cg.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("context-source-pin",same(pin(cg.source),H(G("context-source").content))&&same(pin(cg.audit),H(G("context-audit").content)));
 C("context-exact-current-G-family",G("context-source").content.includes("[9,3+4*u,2+10*u+4*v,2+10*v-u+(4+u)*w]"));
 C("context-SAME-clock-and-bit-scope",context.exact_specialization.includes("SAME actual q at ((k-1)-1)")&&context.exact_specialization.includes("b=w")&&context.module_imported===false&&context.full_parent_attachment_written===false);
 const n1=decl("incoming_nine_three_two_even_fourth_nongrowing"),n2=decl("incoming_four_eleven_ten_even_fourth_nongrowing"),g=decl("incoming_four_eleven_ten_even_fourth_growing");
 C("first-NG-shape",n1.includes("[4,11,10,10+2*b]")&&n1.includes("[0,0,1,1,1]")&&n1.includes("[0,1,1,1,1]"));
 C("first-growth-exclusion-reused",n1.includes("nine_three_forces_nongrowing p L ha hL h0 h1"));
 C("first-correlated-third-fourth-scalar",n1.includes("ng_one_one_two_plus_four _ 0")&&n1.includes("ng_one_one_two_plus_four _ b"));
 C("second-NG-exact-prefix-ports",n2.includes("[2,5,15,4+b]")&&n2.includes("[0,0,0,1,0]")&&n2.includes("[0,0,1,0,1]"));
 C("second-NG-ten-cell-and-even-fourth",n2.includes("ng_zero_one_ten")&&n2.includes("ng_one_zero_ten_plus_two"));
 C("growing-head-and-second-reused",g.includes("growing_head_small _ _ _ 4")&&g.includes("growing_four_eleven_second (p 1) u v"));
 C("growing-third-current-scalar-call",normalize(g).includes("growing_four_eleven_ten_third (p 2) u v t hx2 hu hv ht hback2 he2"));
 C("growing-fourth-current-scalar-call",normalize(g).includes("growing_four_eleven_ten_fourth (p 3) b v t s hx3 hb hv ht hs hback3 he3"));
 C("growing-bit-bindings",["let u := carry p (L-1)","let v := carry p (L-2)","let t := carry p (L-3)","let s := carry p (L-4)"].every(x=>g.includes(x)));
 C("no-let-rfl-split",!g.includes("with rfl"));
 C("correct-growing-column-ports",g.includes("[13,7+9*u,3+9*v,7+2*b+9*t]")&&g.includes("[0,1,u,v,t]")&&g.includes("[1,u,v,t,s]"));
 C("retained-nine-wrap-port",g.includes("(b = 1 → v ≤ t ∧ s ≤ t)")&&decl("growing_four_eleven_ten_fourth").includes("b+v ≤ 1+t ∧ b+s ≤ 1+t"));
 C("physical-L4-L6-reflections",g.includes("have hind : L-1-0 = 3")&&g.includes("have hind : L-1-2 = 3")&&g.includes("rw [hind,hp2,hp3] at hsym"));
 C("physical-L5-parity-carry",g.includes("ha.2.2.2.2 2")&&g.includes("b = 0 ∧ v = 1 ∧ t = u ∧ s = 1")&&g.includes("have hi : L-4 = 1"));
 C("physical-L7-parity-carry",g.includes("ha.2.2.2.2 3")&&g.includes("t = 1 ∧ s = v")&&g.includes("have hi : L-4 = 3"));
 C("physical-L8-carry",g.includes("L = 8 → s = t")&&g.includes("have hi : L-4 = 4"));
 const p1=decl("actual196_four_eleven_ten_even_fourth_growing_incoming"),p2=decl("actual196_nine_three_two_even_fourth_return_frontier");
 C("actual-NG-contradiction-SAME-call",normalize(p1).includes("TwoFiveThirdUpperBound.actual196_two_five_third_le_thirteen (k-1) L p hp hL5 hp0 hp1"));
 C("actual-NG-width-equality-before-bound",p1.indexOf("have hLW : L = W")<p1.indexOf("have hcap")&&p1.includes("have hL5 : 5 ≤ L"));
 C("both-incoming-modes-covered",p1.includes("by_cases hng")&&p1.includes("have hpg : carry (columnSum p L) L = 1")&&p1.includes("carry_bounded (columnSum p L) L"));
 C("complete-intermediate-predecessor",p1.includes("actual_predecessor k W d hkpos hcanon hW")&&p1.includes("hpnext,hpjoin")&&p1.includes("u,v,t,s,hu,hv,ht,hs,hur,hvr,htr,hsr"));
 C("complete-main-NG-predecessor",p2.includes("actual_predecessor k W d hkpos hcanon hW")&&p2.includes("incoming_nine_three_two_even_fourth_nongrowing")&&p2.includes("subst L"));
 C("complete-main-growing-call",normalize(p2).includes("actual196_four_eleven_ten_even_fourth_growing_incoming (k-1) W p b hp hW hb hp0 hp1 hp2 hp3"));
 C("main-two-strict-clocks",E.raw_public_types[cfg.endpoints[1]].includes("k-1 < k ∧ (k-1)-1 < k-1"));
 C("main-two-full-column-joins",E.raw_public_types[cfg.endpoints[1]].split("∀ i : Nat").length===3);
 C("main-exact-width-modes",E.raw_public_types[cfg.endpoints[1]].includes("nextWidth (columnSum p W) W = W")&&E.raw_public_types[cfg.endpoints[1]].includes("M+1 = W ∧ M < W"));
 C("main-all-witnesses-returned",normalize(p2).includes("p,q,M,hp,hpa,hpng,hpnext,hpjoin, hpcols,hplow,hphigh,hq,hqa,hM5,hM6,hqg,hMW,hMlt,hqnext,hqjoin"));
 C("current-status-native-pending",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_review==="PENDING"&&status.native_acceptance===false);
 C("no-fixed-eight-change",status.fixed_next_eight_changed===false&&deps.fixed_next_eight_changed===false&&binding.fixed_next_eight_changed===false);
 C("global-open-and-next-gap",status.global_196_status==="UNDECIDED"&&status.remaining_obligation.includes("SAME head13 growing family")&&status.remaining_obligation.includes("remains open"));
 C("zero-forbidden-operations",Object.values(status.operations).every(x=>x===0)&&status.scalar_diagnostics===0&&status.old_suite_replays===0);

 const coreAPI=P("core:API_BINDINGS.json");
 C("initial-null-core-identity-qualified",coreAPI.source_origin===null&&coreAPI.audit_origin===null&&coreAPI.binding_status==="PENDING_ACTUAL_CORE_IDENTITY");
 C("bound-maps-literal-core",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"].every(k=>same(coreAPI[k],api[k])));
 C("binding-api-file-pin",binding.api_binding_file==="API_BINDINGS.json"&&same(binding.api_binding_pin,H(G("binding:API_BINDINGS.json").content)));
 const core=evidence.core,bound=evidence.binding,parent=evidence.parent;
 C("actual-core-identity",core.commit===cfg.source_origin&&core.root_tree===binding.source_tree&&core.subtree===binding.source_subtree&&core.records[0].data.parents.length===1&&core.records[0].data.parents[0].sha===cfg.parent);
 C("actual-binding-identity",bound.commit===cfg.binding&&bound.records[0].data.parents.length===1&&bound.records[0].data.parents[0].sha===cfg.source_origin);
 C("actual-parent-identity",parent.commit===cfg.parent&&binding.source_parent===cfg.parent);
 const coreLeaves=core.entries.filter(x=>x.type==="blob"),boundLeaves=bound.entries.filter(x=>x.type==="blob");
 C("nine-core-eleven-bound-files",coreLeaves.length===9&&boundLeaves.length===11);
 for(const e of coreLeaves){const input=G("core:"+e.path);C("actual-core-leaf:"+e.path,input.path===cfg.prefix+"/"+e.path&&e.sha===input.git_blob&&e.size===input.bytes&&input.ref===cfg.source_origin);}
 for(const e of boundLeaves){
  const id=["API_BINDINGS.json","SOURCE_STATUS.json","ACTUAL_SOURCE_BINDING.json","ACTUAL_GIT_EVIDENCE.json"].includes(e.path)?"binding:"+e.path:"core:"+e.path;
  const input=G(id);C("actual-bound-leaf:"+e.path,e.sha===input.git_blob&&e.size===input.bytes);
 }
 const additions=boundLeaves.filter(x=>!coreLeaves.some(y=>y.path===x.path)),changes=boundLeaves.filter(x=>coreLeaves.some(y=>y.path===x.path&&y.sha!==x.sha));
 C("exact-two-binding-additions",same(additions.map(x=>x.path).sort(),["ACTUAL_GIT_EVIDENCE.json","ACTUAL_SOURCE_BINDING.json"]));
 C("exact-two-documentary-modifications",same(changes.map(x=>x.path).sort(),["API_BINDINGS.json","SOURCE_STATUS.json"]));
 C("no-binding-deletions",coreLeaves.every(x=>boundLeaves.some(y=>y.path===x.path)));
 for(const r of binding.core_files){const rel=r.path.slice(cfg.prefix.length+1),entry=coreLeaves.find(x=>x.path===rel);C("binding-original-core-pin:"+rel,!!entry&&entry.sha===r.git_blob&&entry.size===r.bytes&&same(pin(r),H(G("core:"+rel).content)));}
 const n=t=>t.tree.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,...(x.size===undefined?{}:{size:x.size})})).sort((a,b)=>a.path.localeCompare(b.path));
 const allowed=["research","checkpoints",cfg.prefix.split("/").pop()];
 for(const [label,a,b]of [["core",parent,core],["binding",core,bound]])for(let i=0;i<3;i++)C(label+":outside-prefix:"+i,same(n(a.records[i+1].data).filter(x=>x.path!==allowed[i]),n(b.records[i+1].data).filter(x=>x.path!==allowed[i])));
 C("complete-untruncated-metadata",[parent,core,bound].every(x=>x.records.every(r=>r.data.truncated!==true)));
 const passed=checks.filter(x=>x.ok).length;
 return{schema:"p196-nine-three-two-even-fourth-author-checks-v1",passed,failed:checks.length-passed,checks,api:E,
 scope:{whole_declarations:D.length,literal_helpers:15,new_scalars:5,new_profiles:3,new_public:2,ordinary_inputs:inputs.length,ordinary_input_bytes:inputs.reduce((n,x)=>n+x.bytes,0),native:0,lean:0,scalar_diagnostics:0,old_suite_replays:0},
 qualification:"Current author source/interface/authority checks only. The new mathematical argument is written in Lean but uncompiled; independent review and native acceptance are pending."};
}
module.exports={checkSource};
