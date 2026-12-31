"use strict";
return function verify(records,H,S,G){
 const m=new Map(records.map(r=>[r.path,r.body]));
 const at=p=>{if(!m.has(p))throw Error("Missing "+p);return m.get(p);};
 const raw=at("sources/P196/Direct196Nongrowth/TwoEntryTenEightFirstExitCore.lean");
 const actual=at("sources/P196/Direct196Nongrowth/TwoEntryActualTenEightFirstExit.lean");
 const full=at("audits/FULL_AUDIT.lean"),api=JSON.parse(at("FULL_API.json"));
 const checks=[],c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 c("raw fixed identity",H.ident(raw).git_blob==="d69310daf476c952e87fba3d1a15b2b35293538a");
 c("Actual fixed identity",H.ident(actual).git_blob==="1454548c70b454a8bdd94738696bb28046a4ba05");
 c("full audit fixed identity",H.ident(full).git_blob==="bea4d99045c73c8d985f80e2a2e90eccc2ae3a12");
 const rd=S.scan(raw),ad=S.scan(actual),pub=[...rd.filter(d=>!d.private),...ad];
 const qs=[...full.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim());
 c("188 requests",qs.length===188,qs.length);c("188 distinct requests",new Set(qs).size===188);
 c("12 public declarations",pub.length===12);c("122 public arguments",pub.reduce((n,d)=>n+d.arity,0)===122);
 c("six new full bodies",pub.filter(d=>d.kind==="def").length===6);
 c("21 private helpers",rd.filter(d=>d.private).length===21);
 for(const d of pub){
  const x=api.new_public.find(x=>x.qualified===d.qualified);
  c(d.name+" full header",x&&x.header===d.header);
  c(d.name+" full body",x&&x.body===d.body);
  c(d.name+" full declaration",x&&x.declaration===d.declaration);
  c(d.name+" ordered inputs",x&&JSON.stringify(x.args)===JSON.stringify(d.args));
  c(d.name+" exact owner",x&&x.owner.git_blob===H.ident(d.namespace.endsWith("ActualTenEightFirstExit")?actual:raw).git_blob);
  c(d.name+" full audit",full.includes(G.section([d])));
  c(d.name+" unique axiom query",qs.filter(x=>x===d.qualified).length===1);
  c(d.name+" result-let supported",!/\blet\b/.test(d.header));
 }
 for(const d of api.additional_imported){
  const s=at(d.namespace.endsWith("CoupledNineBandCore")?"references/CoupledNineCore.lean":"references/GrowingNineCore.lean");
  const x=S.scan(s).find(x=>x.qualified===d.qualified);
  c(d.name+" imported owner",H.ident(s).git_blob===d.owner.git_blob);
  c(d.name+" imported header",x&&x.header===d.header);
  c(d.name+" imported body",x&&x.body===d.body);
  c(d.name+" imported arguments",x&&JSON.stringify(x.args)===JSON.stringify(d.args));
  c(d.name+" imported audit",x&&full.includes(G.section([x])));
 }
 c("four added imports",api.additional_imported.length===4);
 c("31 added arguments",api.additional_imported.reduce((n,d)=>n+d.arity,0)===31);

 const parent=at("references/Parent_FULL_AUDIT.lean"),pa=at("references/ParentActualBoundary.lean");
 const lines=parent.split("\n");let n=0;while(lines[n]?.startsWith("import "))n++;
 c("entire inherited audit body",full.includes(lines.slice(n).join("\n")));
 c("parent audit identity",H.ident(parent).git_blob==="ef937c97a3c0f89056e17545ea94d005ea4927e7");
 c("parent Actual identity",H.ident(pa).git_blob==="e308d15df64d0542264e749520cb86a4d9a4ec87");
 const old=S.scan(pa),oldRoot=old.find(d=>d.name==="retain_same_ten_boundary"),root=ad.find(d=>d.name==="retain_same_ten_eight");
 c("original nine binders literal",oldRoot.binders===root.binders);
 c("original nine input order",JSON.stringify(oldRoot.args)===JSON.stringify(root.args));
 c("original nine arity",root.arity===9);
 for(const[b,a,first]of [["TenBoundaryPhaseAt","TenEightPhaseAt","TenBoundaryPhaseAt t W P w d p g ∧"],["ActualTenBoundaryHistory","ActualTenEightHistory","ActualTenBoundaryHistory t P d p g ∧"]]){
  const x=old.find(d=>d.name===b),y=ad.find(d=>d.name===a);
  c(a+" entire old predicate",y.body.includes(x.body));c(a+" old result first",y.body.startsWith(first));
 }
 c("single parent call",(root.body.match(/retain_same_ten_boundary t P d p g ht old fourth start/g)||[]).length===1);
 c("same original digit field",root.body.includes("coupled digits (boundary q10)"));
 c("pointwise digit input explicit",ad.find(d=>d.name==="enrich_same_ten_eight").header.includes("(digits : Output349Digits d P)"));
 c("room from both actual centers",actual.includes("nine_state_not_at_center P g 4 atCenter full4.1.1"));
 c("room not a new original premise",!root.binders.includes("8 < L"));
 c("four actual admissibility suppliers",(actual.match(/NormalizationBridge\.canonical_admissible _ _ _ h[aruv]/g)||[]).length===4);
 c("same complete maps",actual.includes("mapA, mapR, umap.columns, vmap.columns, rawPorts"));
 c("full SourceGuard preserved",at("references/CoupledNineCore.lean").includes("Direct196History100.SourceGuard g P"));
 c("other third arms literal",["columnSum w W 3 = 1","columnSum w W 3 = 6","columnSum w W 3 = 15","columnSum w W 3 = 18"].every(s=>actual.includes(s)));
 const ed=rd.find(d=>d.name==="EightFirstExitData").body;
 c("supplied exit and before",ed.includes("∀ k, 1 ≤ k →")&&ed.includes("(3 + k)")&&ed.includes("∀ n, n < k"));
 c("corrected short exit alternative",ed.includes("(k = 2 ∧ (u 5 = 16 ∨ u 5 = 18))"));
 c("restored long exit alternatives",ed.includes("(4 ≤ k ∧ (u 5 = 15 ∨ u 5 = 17))"));
 c("no whole-branch False endpoint",!pub.some(d=>d.type==="False"));
 c("no source escape",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(raw+"\n"+actual));
 c("no resource-option change",!/\b(?:maxHeartbeats|maxRecDepth|trustLevel)\b/.test(raw+"\n"+actual));
 const donor=S.scan(at("references/TenNextPrivateDonor.lean"));
 for(const name of ["Cell","actual_ng_cell","actual_back","actual_growing_eq"]){
  const a=donor.find(d=>d.name===name),b=rd.find(d=>d.name===name);c("literal donor "+name,a&&b&&a.declaration===b.declaration);
 }

 const inv=JSON.parse(at("EXACT_SOURCE_DELTA.json"));
 function forward(b,spans){let s=b;for(const x of spans){if(s.slice(x.offset,x.offset+x.before.length)!==x.before)return null;s=s.slice(0,x.offset)+x.after+s.slice(x.offset+x.before.length);}return s;}
 function reverse(b,spans){let s=b;for(const x of [...spans].reverse()){if(s.slice(x.offset,x.offset+x.after.length)!==x.after)return null;s=s.slice(0,x.offset)+x.before+s.slice(x.offset+x.after.length);}return s;}
 for(const [i,key,path,selected,count] of [[0,"raw","history/RejectedRaw.lean",raw,14],[1,"actual","history/RejectedActual.lean",actual,7]]){
  const before=at(path),file=inv.files[i];
  c(key+" exact before identity",H.ident(before).git_blob===file.before.git_blob);
  c(key+" exact after identity",H.ident(selected).git_blob===file.after.git_blob);
  c(key+" complete forward",forward(before,file.spans)===selected);
  c(key+" complete inverse",reverse(selected,file.spans)===before);
  c(key+" exact span count",file.spans.length===count);
 }
 const rejectedRaw=S.scan(at("history/RejectedRaw.lean")),rejectedActual=S.scan(at("history/RejectedActual.lean"));
 c("false private helper removed",!rd.some(d=>d.name==="flat_double_inlet_upper"));
 c("unsupported public exclusion removed",!rd.some(d=>d.name==="eight_entry_not_fifteen"));
 c("false claim absent from selected public types",!pub.some(d=>d.header.includes("u 5 ≠ 15")||d.header.includes("16 ≤ u 5")));
 c("false claim absent from selected predicate bodies",!pub.filter(d=>d.kind==="def").some(d=>/≠ 15|16 ≤ (?:u 5|columnSum u U 5)/.test(d.body)));
 c("rejected theorem query absent",!full.includes("#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_not_fifteen"));
 c("false helper never used",!raw.includes("flat_double_inlet_upper"));
 const restored=rd.find(d=>d.name==="eight_entry_fifteen_open");
 c("restored alternative has explicit15 input",restored.arity===13&&restored.header.includes("(fifteen : u 5 = 15)"));
 c("complete growing predicates at5/6",restored.header.includes("GrowingCoupledNineAt W P q h p g 5")&&restored.header.includes("GrowingCoupledNineAt W P q h p g 6"));
 c("both q6 alternatives retained",restored.header.includes("q 6 = 8")&&restored.header.includes("q 6 = 17"));
 c("full guard used in both band steps",restored.body.includes("nine_band_step P g 4 ag endg guard")&&restored.body.includes("nine_band_step P g 5 ag endg guard"));
 c("full coupled constructors used",(restored.body.match(/growing_nine_at W P q h p g/g)||[]).length===2&&(restored.body.match(/nine_coupled_at P h p g/g)||[]).length===2);
 for(const name of ["EightEntryPorts","EightEntrySystem"]){c(name+" literal input predicate",rd.find(d=>d.name===name).declaration===rejectedRaw.find(d=>d.name===name).declaration);}
 for(const d of rd.filter(d=>d.private)){c(d.name+" unaffected private declaration",d.declaration===rejectedRaw.find(x=>x.name===d.name)?.declaration);}
 for(const d of ad){c(d.name+" unchanged public header",d.header===rejectedActual.find(x=>x.name===d.name)?.header);}
 c("entire selected history definition unchanged",ad.find(d=>d.name==="ActualTenEightHistory").body===rejectedActual.find(d=>d.name==="ActualTenEightHistory").body);
 c("same endpoint proof unchanged",root.body===rejectedActual.find(d=>d.name==="retain_same_ten_eight").body);
 c("actual predicate restores original lower15",ad.find(d=>d.name==="TenEightPhaseAt").body.includes("15 ≤ columnSum u U 5 ∧"));
 c("actual corrected data remains on supplied u",actual.includes("exact ⟨system, urange.1, exitData⟩"));
 c("scalar finding1 literal",H.ident(at("history/ScalarContextCounterexample.json")).git_blob==="923f421f60061bc58e49fb5eca2a2b9b81195304");
 c("scalar finding2 literal",H.ident(at("history/FalsePrivateLemmaCounterexample.json")).git_blob==="a6f679be8fdfb79fed6ed20719a85f71bc0cf9f9");
 c("residual-context inventory literal",H.ident(at("history/ResidualContextInventory.json")).git_blob==="4c37dc5523f8c0f4f389d14487a5a211a506397a");
 c("metadata-only parent correction",H.ident(at("references/OriginalMetadataAddendum.json")).git_blob==="68a087cc6b513958b4727cf4b65bf7cb102de5e0");
 c("effective inherited API712adba",api.inherited.effective_shifted_api==="712adba879f9728753fbec1e9f967d250922f1fa");
 const starts=[...full.matchAll(/^example\b/gm)].map(m=>m.index);let bodies=0,named=0;
 for(let i=0;i<starts.length;i++){
  let b=full.slice(starts[i],i+1<starts.length?starts[i+1]:full.length);const e=b.search(/^(?:#print axioms|open |set_option )/m);if(e>=0)b=b.slice(0,e);
  const s=b.lastIndexOf(":= by"),p=s<0?"":b.slice(s+5).trim();
  if(p==="exact Iff.rfl"||p==="exact rfl"||!p.startsWith("exact "))bodies++;else named++;
 }
 c("188 complete assertions",starts.length===188,starts.length);c("103 full bodies",bodies===103,bodies);c("85 full theorem applications",named===85,named);
 const scopedGlobals=new Set(["carry","EightFifthCases","GrowingCoupledLowExit","GrowingCoupledNineAt"]);
 for(const name of ["EightFifthCases","EightFirstExitData"]){
  const d=rd.find(d=>d.name===name),bound=new Set(d.args);
  for(const m of d.body.matchAll(/∀\s+([A-Za-z_][A-Za-z0-9_]*)\s*,/g))bound.add(m[1]);
  const ids=[...new Set(d.body.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[])];
  const free=ids.filter(x=>!bound.has(x)&&!scopedGlobals.has(x));
  c(name+" complete bound-identifier inventory",free.length===0,free);
  c(name+" SAME v explicit binder",d.arity===8&&d.args.includes("v"));
 }
 const selectedPhase=ad.find(d=>d.name==="TenEightPhaseAt");
 c("SAME v/V exists before new data use",selectedPhase.body.indexOf("∃ v V,")>=0&&selectedPhase.body.indexOf("∃ v V,")<selectedPhase.body.indexOf("EightFirstExitData"));
 c("SAME v/V passed to new data",selectedPhase.body.includes("EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)"));
 const passed=checks.filter(x=>x.pass).length;
 return {schema:"P196_TEN_EIGHT_CORRECTED_EXECUTED_TEXT_DATA_CHECKS_V2",scope:"JavaScript source/identity/type/audit/inverse comparisons only; not Lean parsing, compilation, kernel replay, or axiom verification.",total:checks.length,passed,failed:checks.length-passed,all_passed:passed===checks.length,checks,executions:{javascript_text_data:1,python:0,lean:0,native:0,provider:0,word_search:0}};
};
