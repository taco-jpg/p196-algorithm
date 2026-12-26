function validate(F,H,D) {
 const c=[]; const ok=(name,pass)=>{c.push({name,pass:!!pass});if(!pass)throw Error(name)};
 const s=F["RootEightPhaseFortyThreeFiveZeroHeadFive.lean"];
 const core=JSON.parse(F["authority/core605.json"]),deps=JSON.parse(F["dependency_bindings.json"]).sources;
 ok("source exact dcbde2db",H.sha256(s)==="dcbde2dbe80bce141e23b443790c9352736cd91170b60d338721abdb1e863737");
 ok("source exact8887B",H.utf8(s).length===8887);
 ok("core605 exact",H.sha256(F["authority/core605.json"])==="f9c771457b7aaf543c5b2cad0375943b38c243889f9934631cfb727b540f9c19");
 ok("605 ordered entries adopted",core.pairs.length===605);
 ok("ten full supplier snapshots",deps.length===10);
 for(const d of deps){
  const t=F[d.path],p=core.pairs.find(x=>x.module===d.module);
  ok(d.module+" source SHA",H.sha256(t)===d.sha256);
  ok(d.module+" source byte size",H.utf8(t).length===d.bytes);
  ok(d.module+" Git blob",H.gitBlobOfText(t,H.utf8)===d.git_blob);
  ok(d.module+" accepted605 tuple exact",JSON.stringify(p)===JSON.stringify(d.accepted605_tuple)&&p.source_sha256===d.sha256);
 }
 const api=JSON.parse(F["api_contracts.json"]);ok("nineteen complete APIs",api.length===19);
 for(const a of api){const d=deps.find(x=>x.module===a.module);ok(a.name+" exact full contract",D(F[d.path],a.name,a.kind==="header"?"header":"body")===a.text);ok(a.name+" accepted defining source",a.source_sha256===d.sha256);}
 const headers=JSON.parse(F["complete_headers.json"]),reg=JSON.parse(F["registry.json"]);
 ok("seven complete own headers",headers.length===7);
 for(const h of headers)ok(h.name+" full own header",D(s,h.name)===h.header);
 ok("source declaration count seven",[...s.matchAll(/^(?:private )?theorem /gm)].length===7);
 ok("four explicit audits",[...s.matchAll(/^#print axioms /gm)].length===4&&reg.endpoints.length===4);
 for(const e of reg.endpoints){const n=e.name.split(".").at(-1);ok(n+" exact public registry",D(s,n)===e.header&&!e.private&&s.includes("#print axioms "+n));}
 ok("registry source pin exact",reg.source.sha256===H.sha256(s)&&reg.source.bytes===H.utf8(s).length&&reg.source.git_blob===H.gitBlobOfText(s,H.utf8));
 const imports=[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
 ok("only two direct accepted imports",JSON.stringify(imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour","P196.UniformCapLeftTailDynamics.ShiftedNinePrefix"]));
 ok("both imports accepted605",imports.every(m=>core.pairs.some(x=>x.module===m)));
 ok("bounded namespace explicit",s.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
 ok("qualified shifted-nine definition",s.includes("ShiftedNinePrefix.word D.reverse p"));
 ok("existing width-free theorem invoked",s.includes("have hreset := ShiftedNinePrefix.source_zero_target_one"));
 ok("no new induction",!/\binduction\b/.test(s));
 ok("no sorry/admit/axiom declaration",!/\b(?:sorry|admit)\b|^axiom /m.test(s));
 ok("limits retained",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 ok("two small arithmetic omega sites",s.match(/\bomega\b/g).length===2);
 const inv=D(s,"five_residual_zero_head_reverse_one","body");
 ok("actual N/W nil cuts",inv.includes("False.elim (hNne rfl)")&&inv.includes("False.elim (hWne rfl)"));
 ok("D/R not asserted nonempty",!inv.includes("D≠[]")&&!inv.includes("R≠[]"));
 ok("whole terminal16 retained",inv.includes("have hF : F=R++[16]")&&inv.includes("=(R++[16]).reverse"));
 ok("source inlet zero exact",inv.includes("(fun x hx => hD x (List.mem_reverse.mp hx)) hD0 htarget"));
 ok("actual terminal drives target inlet1",inv.includes("have hR1 : exitCarry R.reverse 1=1")&&inv.includes("List.reverse_append"));
 const def=JSON.parse(F["complete_definitions.json"])[0];
 ok("complete current definition",D(s,def.name,"body")===def.text);
 ok("literal full accepted605 trace prefix",def.text.includes("FiveZeroHeadFourTrace Q ∧"));
 ok("retained actual zero outlet premise",def.text.includes("exitCarry (Q 43).tail.tail.reverse 0=0"));
 ok("same full previous words returned",def.text.includes("FiveZeroRefinedWords Q ∧ (Q 49).headD 0=5"));
 const parent=F["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeFiveZeroHeadFour.lean"];
 const tuple="obtain ⟨B,C,N,U,W,hCeq,hNword,hB,hC,hN,hCr,h40,h41,h42,h43,\n    hm40,hm42,hrows,hL3,hL8,h45,hFive,hUword,hW,hWne,hWf,hWr,\n    h44,h46,h47,h48,hmap48,hA15,hZrows,h49port⟩ := hwords";
 ok("complete accepted producer extraction literal",s.includes(tuple)&&parent.includes(tuple));
 ok("saved full previous producer",s.includes("have hwordsSaved := hwords")&&s.includes("⟨hwordsSaved,Or.resolve_left hZrows hnot4⟩"));
 ok("same literal Q45 double tail",s.includes("have hWactual : (Q 45).tail.tail=W"));
 ok("two accepted605 actual projections",s.includes("using hzero.2.1")&&s.includes("using hzero.2.2.1"));
 ok("word equality transported without substitution",s.includes("have hsame : W0=W")&&s.includes("simpa only [hsame] using hforced.2.2"));
 ok("phase12 terminal2 explicit",D(s,"returning_phase12_two_second9_five_zero_head_five").includes("hrow12 : Q 12=P++[2]"));
 ok("phase33 second9 explicit",D(s,"returning_phase12_two_second9_five_zero_head_five").includes("h9 : (Q 33).tail.headD 0=9"));
 ok("same complete continuation projections reused",s.includes("ht.1.2.1.2.2.1 ht.2.2.2.2.1")&&parent.includes("ht.1.2.1.2.2.1 ht.2.2.2.2.1"));
 const review=JSON.parse(F["authority/review605.json"]),pass=JSON.parse(F["authority/original605_pass.json"]),receipt=JSON.parse(F["authority/original605_receipt.json"]);
 ok("Root acceptance605 review exact",H.sha256(F["authority/review605.json"])==="239de177881d6321abd171b24b4108387eb934b974ab617b09ff1752bb4b0092");
 ok("genuine original605 receipt exact",H.sha256(F["authority/original605_receipt.json"])==="8c0bc526a5cbf25059d245db123968e684b6bf7b638d936d4efd74d8fb7f3a5f");
 ok("Root full parent peer exact",H.sha256(F["adopted_reviews/head_four_root_peer.json"])==="288074c1ff2c69ca098cf5e01062182f7e51d8cc98696788cb895cb1c3199ba6");
 ok("receipt source matches parent",receipt.source_sha256===H.sha256(parent)&&pass.source_sha256===H.sha256(parent));
 ok("receipt pass metadata adopted",receipt.passed===true&&receipt.steps.length===2&&receipt.steps.every(x=>x.exit_code===0));
 ok("actual execution604 preserved",review.actual_execution_accepted_count===604&&pass.accepted_context.count===604);
 ok("four original audits adopted",Object.keys(pass.axioms).length===4&&review.new_in_module_axiom_audits===4);
 ok("original544 incomplete retained",review.original544_gate_status==="INCOMPLETE"&&review.original544_whole_gate_passed===false);
 ok("no accepted rebuild or replay in original context",pass.accepted_context.accepted_compilations===0&&pass.accepted_context.accepted_replays===0);
 return {schema:"p196-author-source-data-validation/v1",status:"PASS",checks:c,check_count:c.length,compiler_calls:0,checker_calls:0,object_reads:0,acceptance_assessments:0,scalar_enumeration:0};
}
