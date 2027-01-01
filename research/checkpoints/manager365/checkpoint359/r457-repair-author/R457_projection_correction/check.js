"use strict";
return function check(I) {
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
 const obj=k=>JSON.parse(req(k)),helpers=obj("HELPERS");
 const H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl,binderArgs};")();
 const R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const clean=x=>typeof x==="string"?x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd():x;
 const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});};
 const yes=(id,a)=>same(id,Boolean(a),true);
 const manifest=obj("INPUTS");for(const x of manifest.inputs){const a=H.ident(req(x.role));for(const f of ["bytes","sha256","git_blob"])same("identity."+x.role+"."+f,a[f],x.identity[f]);}
 const old=req("ORIGINAL_SOURCE"),source=req("SOURCE"),api=obj("API"),oldApi=obj("ORIGINAL_API"),inv=obj("INVERSE");
 const before="refine ⟨nine, pNine, currentBand.1, ?_, ?_, ?_, ?_⟩",after="refine ⟨nine, pNine, currentBand.1.1, ?_, ?_, ?_, ?_⟩";
 same("source.original_occurrence",old.split(before).length-1,1);same("source.corrected_occurrence",source.split(after).length-1,1);
 same("source.forward",old.replace(before,after),source);same("source.inverse",source.replace(after,before),old);
 same("inverse.source.spans",inv.source.spans,[{before,after,occurrences:1}]);
 same("inverse.source.old",inv.source.before,H.ident(old));same("inverse.source.new",inv.source.after,H.ident(source));
 same("api.source",api.source,H.ident(source));same("api.public",api.public,H.ident(req("PUBLIC")));same("api.full",api.full,H.ident(req("FULL")));
 same("api.own_count",api.declarations.length,12);same("api.imported_count",api.used_contracts.length,254);
 same("api.counts",api.counts,oldApi.counts);same("api.inherited.literal",api.used_contracts,oldApi.used_contracts);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 const preserved=["name","qualified","namespace","kind","header","binders","type","args","arity","opens"];
 for(let i=0;i<api.declarations.length;i++){
  const d=api.declarations[i],o=oldApi.declarations[i],a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);
  a.body=clean(a.body);a.declaration=clean(a.declaration);
  for(const f of fields)same("own."+d.name+"."+f,d[f],a[f]);
  for(const f of preserved)same("preserved."+d.name+"."+f,d[f],o[f]);
  if(d.kind==="def")same("definition."+d.name,d.body,o.body);
  if(d.name!=="actual_prior_eight_earlier_band")same("other.declaration."+d.name,d.declaration,o.declaration);
  else same("target.declaration",o.declaration.replace(before,after),d.declaration);
 }
 for(let i=0;i<api.used_contracts.length;i++)for(const f of fields)same("inherited."+i+"."+f,api.used_contracts[i][f],oldApi.used_contracts[i][f]);
 const restored={...api,source:inv.api.old_source,declarations:inv.api.old_declarations};
 same("api.inverse.object",restored,oldApi);
 same("api.forward.object",{...oldApi,source:inv.api.new_source,declarations:inv.api.new_declarations},api);
 for(const [role,name]of [["FLAT_OWNER","FlatNineAt"],["GROWING_OWNER","GrowingCoupledNineAt"],["COUPLED_OWNER","CoupledNineAt"]]){
  const found=api.used_contracts.filter(x=>x.name===name);same("projection.owner.unique."+name,found.length,1);if(found.length!==1)throw Error("Owner "+name);
  const d=found[0],a=E.apiDecl(req(role),name,H.ident(req(role)).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);
  for(const f of fields.filter(x=>x!=="offset"&&x!=="opens"))same("projection.owner."+name+"."+f,d[f],a[f]);
 }
 const named=n=>{const f=api.used_contracts.filter(x=>x.name===n);if(f.length!==1)throw Error("Expected one "+n);return f[0];};
 same("projection.growing.first",named("GrowingCoupledNineAt").body.split(" ∧")[0].trim(),"CoupledNineAt P h p g i");
 same("projection.coupled.first",named("CoupledNineAt").body.split(" ∧")[0].trim(),"NineBandAt P g i");
 yes("projection.flat.required",named("FlatNineAt").body.startsWith("h i = 9 ∧ p i = 9 ∧ NineBandAt P g i ∧"));
 const publicBlocks=P.blocks(req("PUBLIC")),fullBlocks=P.blocks(req("FULL"));
 same("public.inventory",[publicBlocks.length,publicBlocks.reduce((a,b)=>a+b.args.length,0),publicBlocks.filter(b=>b.proof.includes("Iff.rfl")||b.proof.trim()==="rfl").length],[6,119,2]);
 same("full.inventory",[fullBlocks.length,fullBlocks.reduce((a,b)=>a+b.args.length,0)],[572,6195]);
 same("audit.public.literal_identity",H.ident(req("PUBLIC")),oldApi.public);same("audit.full.literal_identity",H.ident(req("FULL")),oldApi.full);
 same("imports.literal",[...source.matchAll(/^import .+$/gm)].map(m=>m[0]),[...old.matchAll(/^import .+$/gm)].map(m=>m[0]));
 same("queries.literal",[...source.matchAll(/^#print .+$/gm)].map(m=>m[0]),[...old.matchAll(/^#print .+$/gm)].map(m=>m[0]));
 yes("source.no_added_native",!source.includes("native_decide"));yes("source.no_admission",!/(^|\n)\s*(sorry|axiom)\b/.test(source));
 same("history.original_report_checks",obj("ORIGINAL_REPORT").counts.checks,6096);
 same("history.original_report_failed",obj("ORIGINAL_REPORT").counts.failed,0);
 const topics=[
 "Concrete nested-projection type mismatch is corrected at its sole constructor.",
 "GrowingCoupledNineAt first projection is CoupledNineAt, whose first projection is NineBandAt.",
 "FlatNineAt third field is the exact NineBandAt at the same P/g/index.",
 "The same words, width, index and currentBand proof remain.",
 "Only the two-character .1 extension changes mathematical source.",
 "All twelve declaration headers and all definition bodies remain literal.",
 "All public/full audit assertion bytes remain literal.",
 "All 254 imported complete contracts remain literal.",
 "The owner locator changes for all twelve local declarations and offsets are recomputed.",
 "Both source and full API inverse reconstruction are exact.",
 "Original2399 source and original6096 report remain historical.",
 "Original6096 comparisons did not establish constructor type correctness.",
 "The corrected source remains uncompiled.",
 "No native, provider, host, branch, ref or enumeration operation occurred.",
 "R458 must bind the corrected source/API selection explicitly."
 ];
 return {schema:"R457_PROJECTION_CORRECTION_REPORT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY_UNCOMPILED":"FAIL_SOURCE_DATA",selection:{source:H.ident(source),api:H.ident(req("API")),public:H.ident(req("PUBLIC")),full:H.ident(req("FULL"))},counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,own:12,imported:254,total:266,topics:topics.length},topics,checks,failures:checks.filter(x=>!x.pass),execution:{javascript:"source/text/API comparisons",lean_parser:0,lean_compiler:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};