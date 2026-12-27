function buildThresholdTenU(I) {
const {H,U}=new Function(I.utils+"return {H,U};")();
const checks=[];function ck(name,v){checks.push({name,passed:!!v});if(!v)throw new Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const k of ["source","audit","metadata","packet"])ck("baseline "+k+" pin",eq(H.textPin(I[k]),I.pins[k]));
const oldName="precenter_six_large_exit",name="precenter_six_high_exit_u_prefix";
const d=U.decl(I.source,oldName),at=d.indexOf(" := by\n"),marker="  have hDLo9 :";
ck("exact inherited declaration",eq(H.textPin(d),I.six_decl_pin));
ck("one prefix cutoff",d.split(marker).length===2);
const originalPrefix=d.slice(at+7,d.indexOf(marker));
let body=originalPrefix;const edits=I.edits;
for(const e of edits){ck("unique forward edit "+e.before,body.split(e.before).length===2);body=body.replace(e.before,e.after);}
let inv=body;
for(const e of edits.slice().reverse()){if(e.after==="")continue;ck("unique inverse edit "+e.after,inv.split(e.after).length===2);inv=inv.replace(e.after,e.before);}
const loc="  let u := nextColumns d (L + 3)\n";
inv=inv.replace(loc,loc+edits.filter(e=>e.after==="").map(e=>e.before).join(""));
ck("exact prefix inverse",inv===originalPrefix);
const oldSig=U.signature(I.source,oldName);
const binders=oldSig.binderText.replace("(hExit : 15 ≤ f cut)","(hExit : 10 ≤ f cut)");
ck("one threshold binder edit",oldSig.binderText.split("(hExit : 15 ≤ f cut)").length===2);
const decl="theorem "+name+binders+":\n    "+I.result+" := by\n"+body+I.tail;
const end="end P196.Direct196Nongrowth.GroupThreePrecenterFuture\n";
ck("exact namespace suffix",I.source.endsWith(end));
const prefix=I.source.slice(0,-end.length),insertion=decl+"\n";
const source=prefix+insertion+end;
ck("whole source inverse",source.slice(0,prefix.length)+end===I.source);
for(const n of I.old_names)ck(n+" old declaration literal",U.decl(source,n)===U.decl(I.source,n));
const sig=U.signature(source,name);
ck("fourteen original names",eq(sig.names,oldSig.names)&&sig.names.length===14);
ck("only threshold changes in binders",sig.binderText===binders);
ck("three weakened bounds",body.includes("hARange : 0 ≤ a cut")&&body.includes("hERange : 10 ≤ e cut")&&body.includes("hDRange : 0 ≤ d cut"));
ck("old lower fives absent",!body.includes("5 ≤ a cut")&&!body.includes("5 ≤ d cut")&&!body.includes("15 ≤ e cut"));
ck("no U-cut barrier",!body.includes("hURange")&&!body.includes("hUCutBack")&&!body.includes("hUBackBand"));
ck("existing D backward band",body.includes("hDBackBand")&&body.includes("hDBack13")&&body.includes("frame_D6"));
ck("existing actual U admissibility",body.includes("have hAdmU : Admissible (L + 3) u"));
ck("four width proofs copied literally",I.width_block===d.slice(d.indexOf("  have hwF :"),d.indexOf("  have hwU :"))&&I.tail.startsWith(I.width_block));
ck("same fourth iterate",I.tail.includes("[iterPairs, hwF, hwA, hwE, hwD]"));
ck("no cascade or placeholders",!/\bsorry\b|\badmit\b|\bnative_decide\b|physical_q1127161715_forward_cascade/.test(decl));
const full_type="∀ "+sig.binderText.trim()+",\n    "+sig.returnType.trim();
const fq="P196.Direct196Nongrowth.GroupThreePrecenterFuture."+name;
const append="example : "+full_type+" := @"+fq+"\n\n#print axioms "+fq+"\n\n";
const audit=I.audit+append;
ck("whole old audit prefix and inverse",audit.startsWith(I.audit)&&audit.slice(0,-append.length)===I.audit);
ck("four literal examples",(audit.match(/^example : /gm)||[]).length===4);
ck("four complete axiom queries",(audit.match(/^#print axioms /gm)||[]).length===4);
const oldMeta=JSON.parse(I.metadata),meta=JSON.parse(I.metadata);
meta.source=H.textPin(source);meta.audit=H.textPin(audit);meta.full_endpoints=4;
meta.endpoints.push({name,fully_qualified_name:fq,arguments:14,argument_names:sig.names,full_type});
ck("old three metadata endpoints literal",eq(meta.endpoints.slice(0,3),oldMeta.endpoints));
const delta={schema:"p196-precenter-threshold-ten-u-delta-v1",baseline:I.pins,current:{source:H.textPin(source),audit:H.textPin(audit)},source_insertion:{before:end,text:insertion},audit_append:append,inherited_prefix:{old:H.textPin(originalPrefix),current:H.textPin(body),edits,exact_inverse:true,cut_before:marker},old_public_declarations_unchanged:true,old_literal_audits_unchanged:true};
const report={schema:"p196-precenter-threshold-ten-u-author-review-v1",passed:checks.every(x=>x.passed),checks,findings:[
"The three frozen fourteen-input endpoints and audits remain literal.",
"A fourth endpoint weakens only Fcut>=15 to Fcut>=10.",
"The inherited proof stops immediately after actual U admissibility.",
"Acut in[0,8] still forces reflected carry0.",
"Ecut in[10,18] still forces the required large-digit carries.",
"Dcut in[0,8] still forces reflected carry0 and the backward-nine band.",
"No retained earlier step requires Acut>=5.",
"No U-cut barrier or later U/R/Q/S proof is used.",
"Same iterPairs4 has widthL+3, admissibility and the literal U prefix9.",
"No new scalar cascade, search, census or actual196 transport.",
"Code/input saved first; no old producer or source-review replay.",
"Source-only; independent review and native elaboration remain pending."
],source:H.textPin(source),audit:H.textPin(audit),full_endpoints:4,arguments:[14,14,14,14],new_endpoint:meta.endpoints[3],prior_reviews:I.prior_reviews,actions:{native:0,host:0,provider_original:0,ref:0,old_producer:0}};
return{source,audit,metadata:U.json(meta),delta:U.json(delta),report:U.json(report)};
}
