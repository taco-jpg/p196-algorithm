function buildSelectedExitShape(I) {
const {H,U}=new Function(I.utils+"return {H,U};")();
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ck=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw new Error(name);};
for(const k of ["source","audit","metadata","parent_packet"])ck(k+" parent pin",eq(H.textPin(I[k]),I.pins[k]));
ck("Foundation API pin",eq(H.textPin(I.foundation.api),I.foundation.api_pin));
ck("Foundation actual F domain",I.foundation.api.includes("(hc : Canonical n d L) : Admissible L (columnSum d L)"));
ck("unique source insertion",I.source.split(I.statement_before).length===2);
ck("unique audit insertion",I.audit.split(I.statement_before).length===2);
ck("unique proof replacement",I.source.split(I.proof_before).length===2);
const source=I.source.replace(I.statement_before,I.statement_after).replace(I.proof_before,I.proof_after);
const audit=I.audit.replace(I.statement_before,I.statement_after);
ck("whole source inverse",source.replace(I.statement_after,I.statement_before).replace(I.proof_after,I.proof_before)===I.source);
ck("whole audit inverse",audit.replace(I.statement_after,I.statement_before)===I.audit);
const old=U.signature(I.source,I.scope.endpoint),cur=U.signature(source,I.scope.endpoint);
ck("same full24 caller",cur.names.length===24&&eq(old.names,cur.names)&&cur.binderText===old.binderText);
ck("whole old result retracts",cur.returnType.replace(I.statement_after,I.statement_before)===old.returnType);
for(const p of ["import ","set_option "])ck("unchanged "+p,eq(source.split("\n").filter(x=>x.startsWith(p)),I.source.split("\n").filter(x=>x.startsWith(p))));
ck("one public endpoint",(source.match(/^theorem /gm)||[]).length===1);
ck("one full example",(audit.match(/^example\b/gm)||[]).length===1);
ck("same full axiom query",audit.endsWith(I.audit.slice(I.audit.lastIndexOf("#print axioms"))));
ck("prefix proof literal",I.proof_after.includes(I.retained_prefix_proof));
ck("interval proof literal",I.proof_after.includes(I.retained_nine_proof));
ck("same F6 base",I.retained_nine_proof.includes("exact hSixFrame.2.2.2.2.1"));
ck("same F interval",I.retained_nine_proof.includes("(hMatchedRich.2.2.2.1 i (by omega) hBefore).2.2.2.2"));
ck("same matched stop",source.includes("obtain ⟨matchedStop, hMatchedRich, hMatchedMid⟩ := hDetailed")&&!I.proof_after.includes("obtain"));
ck("same canonical F",I.proof_after.includes("(orbit 196 (t-3)) f U hf"));
ck("full prefix6 exposure",I.statement_after.includes("[18,16,13,5,17,6]")&&I.proof_after.includes("simp only [h0.1, h1.1, h2.1, h3.1, h4.1, hF6]"));
ck("strict room internal",I.proof_after.includes("have hRoomF : 2*matchedStop<U := by omega")&&source.includes("have hUN : U=N+1 := by omega"));
ck("midpoint bound retained",I.statement_after.startsWith("∧ 2*matchedStop≤N ∧"));
ck("shape before cut/run condition",I.proof_after.indexOf("have hBeforeF")<I.proof_after.indexOf("intro hCut runWidth terminal start hRun"));
ck("no center equality",!/\bhCenter\b|N\s*=\s*2\s*\*/.test(I.proof_after));
ck("selected-run condition unchanged",I.statement_after.endsWith("(13≤matchedStop →")&&source.includes("FullProfiledRun (t+6) runWidth 3 terminal start →"));
ck("no new source supplier or placeholders",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|precenter_six_high_exit_u_prefix/.test(I.proof_after));
const meta=JSON.parse(I.metadata),ep=meta.endpoints[0];
ck("parent metadata full24",meta.full_endpoints===1&&ep.arguments===24&&ep.name===I.scope.endpoint);
ep.complete_type="∀ "+cur.binderText.trim()+",\n    "+cur.returnType.trim();
ck("single current complete metadata type",!Object.hasOwn(ep,"full_type")&&ep.complete_type.includes(I.statement_after));
meta.source=H.textPin(source);meta.audit=H.textPin(audit);
meta.status="SOURCE_ONLY; SHAPE_EXPOSURE_PEER_AND_NATIVE_PENDING";
const delta={schema:"p196-selected-exit-shape-delta-v1",source_before:H.textPin(I.source),source_after:H.textPin(source),audit_before:H.textPin(I.audit),audit_after:H.textPin(audit),statement:{before:I.statement_before,after:I.statement_after},proof:{before:I.proof_before,after:I.proof_after},whole_source_inverse:true,whole_audit_inverse:true,old_result_retraction:true,old_binders_unchanged:true,retained_prefix_proof_pin:H.textPin(I.retained_prefix_proof),retained_nine_proof_pin:H.textPin(I.retained_nine_proof)};
const findings=[
"Original twenty-four caller inputs retained.",
"Entire old rich parent and selected-port conclusion retract exactly by deleting four new conjunctions.",
"Same original J/K/M/W and matchedStop retained; no witness reselection.",
"Canonical admissibility uses exact original F at t-3.",
"Retained table gives F prefix [18,16,13,5,17] without center equality.",
"Existing F5=6 branch supplies the sixth prefix coefficient.",
"Initial six-frame gives F6=9; same rich interval gives all later F values before the stop.",
"Literal interval proof moves before conditional cut-thirteen and selected-run block.",
"U=N+1 and 2*matchedStop<=N imply strict 2*matchedStop<U.",
"No midpoint equality, threshold or added first-hit premise for the shape.",
"Old selected k=3 bound and all eight port families unchanged.",
"Source-only delta; no new threshold supplier or earlier producer replay."
];
const report={schema:"p196-selected-exit-shape-author-review-v1",passed:checks.every(x=>x.passed),checks,findings,source:H.textPin(source),audit:H.textPin(audit),parent:I.pins.source,parent_packet:I.history.previous_packet,full_endpoints:1,arguments:[24],scope:I.scope,foundation:{source:I.foundation.source,module:I.foundation.module,api:I.foundation.api_pin},history:I.history,actions:{native:0,host:0,provider_original:0,ref:0,old_producer:0,old_census:0}};
return{source,audit,metadata:U.json(meta),delta:U.json(delta),report:U.json(report)};
}
