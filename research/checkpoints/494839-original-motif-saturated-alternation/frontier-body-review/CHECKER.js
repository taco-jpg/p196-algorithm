function checkSaturatedAlternationBody(I,H) {
 const checks=[], ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=(a,b)=>H.equal(a,b),clean=s=>s.replace(/\s+/g," ").trim();
 const W=JSON.parse(I.work.raw),src=I.source.raw,drv=I.driver.raw,N="P196.OriginalMotifSaturatedAlternation";
 for(const [k,v] of Object.entries(I))if(v&&typeof v.raw==="string"&&v.pin)ck(k+" whole pin",eq(H.textPin(v.raw),v.pin));
 ck("WORK source exact",eq(W.source.pin,I.source.pin)&&W.source.raw===src);
 ck("WORK driver exact",eq(W.driver.pin,I.driver.pin)&&W.driver.raw===drv);
 ck("two exact imports",eq([...src.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),["P196.SaturatedProfile.WholeWordBridge","P196.OriginalMotifScalarBoundaryLift"]));
 const D=H.contractDeclarations(src);
 ck("sixteen declarations",D.length===16);
 ck("seven public declarations",D.filter(d=>!d.private).length===7);
 ck("seven complete type rows",W.public_types.length===7);
 ck("seven complete driver examples",[...drv.matchAll(/^example\b/gm)].length===7);
 ck("no new unsafe proof escape",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(H.maskLean(src)));
 for(const d of D){ck(d.name+" whole declaration extent",src.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck(d.name+" header name",d.full_header.includes(d.name));}
 for(const t of W.public_types){
   ck(t.name+" complete source header",src.includes(t.full_header+" := by"));
   ck(t.name+" complete quantified type",clean(H.typeFromHeader(t.full_header,t.name))===clean(t.complete_type));
   const expected="example : "+t.complete_type+" :=\n  "+N+"."+t.name;
   ck(t.name+" complete imported example",drv.includes(expected));
   ck(t.name+" nontruncated result",t.name!=="scalar_legal_prefix_overflow"||(t.full_header.includes("let W := S + L + S")&&t.full_header.includes("let q := columnSum")&&t.full_header.endsWith("prefix3 (iterPairs q W p).2 = prefix3 q)")));
 }
 const names=W.public_types.map(t=>N+"."+t.name),audits=r=>[...r.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 ck("seven ordered source audits",eq(audits(src),names));ck("seven ordered imported audits",eq(audits(drv),names));
 const X=JSON.parse(I.expansion.raw),V=JSON.parse(I.widthInverse.raw);
 ck("expansion before full pin",eq(H.textPin(X.before.raw),X.before.pin));
 ck("expansion after full pin",eq(H.textPin(X.after.raw),X.after.pin));
 ck("width before full pin",eq(H.textPin(V.before.raw),V.before.pin));
 ck("width after full pin",eq(H.textPin(V.after.raw),V.after.pin));
 ck("whole source lineage",eq(X.after.pin,V.before.pin)&&V.before.raw===X.after.raw&&eq(V.after.pin,I.source.pin)&&V.after.raw===src);
 let b=V.before.raw;for(const r of V.regions){ck("exact unique preventive region",b.split(r.before).length===2);b=b.replace(r.before,r.after);}ck("preventive forward inverse",b===src);
 let a=src;for(const r of [...V.regions].reverse())a=a.replace(r.after,r.before);ck("preventive reverse inverse",a===V.before.raw);
 const old=H.contractDeclarations(X.before.raw);
 ck("twelve earlier declarations",old.length===12);
 for(const d of old){const c=D.find(z=>z.name===d.name);ck(d.name+" retained complete earlier declaration",!!c&&c.full_declaration===d.full_declaration);}
 const prior=H.contractDeclarations(V.before.raw);
 for(const d of prior){const c=D.find(z=>z.name===d.name);ck(d.name+" current header literal",!!c&&c.full_header===d.full_header);if(d.name!=="scalar_legal_saturated_alternates")ck(d.name+" preventive unaffected body",c.full_declaration===d.full_declaration);}
 const P=JSON.parse(I.providers.raw).providers;
 for(const [key,module] of [["whole","P196.SaturatedProfile.WholeWordBridge"],["lift","P196.OriginalMotifScalarBoundaryLift"],["model","P196.SaturatedProfile.PrefixModel"],["certificate","P196.SaturatedProfile.SaturationCertificate"],["theorem","P196.SaturatedProfile.SaturationTheorem"],["foundation","P196.Foundations.LychrelDigitSums"]]){
   const p=P.find(p=>p.module===module);
   ck(module+" exact qualified source",!!p&&eq(p.source,I[key].pin));
   ck(module+" actual qualified object",!!p.object?.git_blob&&(p.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"||p.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"));
 }
 const contractNames={whole:["iterPairs_width_ge","actual_width_overflow_identity","iterPairs_prefix_evolution"],lift:["LegalScalarBoundary","grownMiddle","scalar_legal_path_orbit","scalar_packed_canonical","scalar_packed_outer_column"],theorem:["prefix_certificate","budget_telescope","total"],foundation:["Canonical","value_injective","canonical_admissible","iterPairs_representation","decimalLength_of_canonical"]};
 for(const [k,names] of Object.entries(contractNames)){
   const own=H.contractDeclarations(I[k].raw);
   for(const n of names)ck(k+" complete used supplier "+n,own.some(d=>d.name===n&&d.full_declaration.startsWith(d.full_header)));
 }
 const topics=[
  {name:"Tightness under exact saturation",scope:"The existing prefix inequality and total telescope supply pointwise equality only after literal prefix return and exact saturation; no strengthened certificate is assumed."},
  {name:"Clock zero uses the returned predecessor",scope:"The clock-zero case transports the actual last predecessor through s p = s 0, obtains clock seven from the bounded modulo-eight clock, then uses its literal successor."},
  {name:"Every-phase alternation and seam",scope:"Modulo-p successor indices stay in range for p>0; the last-to-first identity is derived from the supplied endpoint equality, including period one."},
  {name:"Original whole-word specialization",scope:"Admissibility, incoming carry bounds, prefix evolution and cumulative width are those of the qualified original whole-word iteration."},
  {name:"Incoming carry ambiguity is finite and local",scope:"The explicit state (17,5,0) has identical successor for the two inlet bits; its tightness uses existing potential entries. No complete cap return is asserted."},
  {name:"Canonical width and numerical growth",scope:"Both representations are canonical witnesses of the same orbit value; decimal-length uniqueness identifies widths, and consecutive cumulative-width equalities identify the actual selected g."},
  {name:"Returned cap prefix identification",scope:"Digit-value injectivity uses the common exact width before applying the qualified outer-three-column independence for two middle lengths at least three."},
  {name:"Exact complete public types",scope:"All seven source/driver types and ordered audits match, including both result-level let bindings. Source remains uncompiled and outside Native48."}
 ];
 return {schema:"P196_FRONTIER_SATURATED_ALTERNATION_BODY_CHECKS_V1",comparisons:checks.length,topics,findings:checks.filter(x=>!x.ok),checks,counts:{declarations:16,public_types:7,source_audits:7,driver_audits:7},execution:{compiler:0,source:0,imported_driver:0,grid_search:0,original_endpoint:0,native:0,ref_mutations:0}};
}