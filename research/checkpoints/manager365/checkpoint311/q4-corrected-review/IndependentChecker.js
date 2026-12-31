"use strict";
return function verify(records,H){
 const m=new Map(records.map(r=>[r.path,r]));
 const body=p=>{if(!m.has(p))throw Error("Missing "+p);return m.get(p).body;};
 const checks=[]; const c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 function mask(s){
  let out=s.split(""),b=0,line=false,str=false;
  for(let i=0;i<s.length;i++){
   if(line){if(s[i]==="\n")line=false;else out[i]=" ";continue;}
   if(b){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";b++;i++;}else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";b--;i++;}else if(s[i]!=="\n")out[i]=" ";continue;}
   if(str){if(s[i]==="\\"&&i+1<s.length){out[i]=out[i+1]=" ";i++;}else if(s[i]==='"'){out[i]=" ";str=false;}else if(s[i]!=="\n")out[i]=" ";continue;}
   if(s.slice(i,i+2)==="--"){out[i]=out[i+1]=" ";line=true;i++;}
   else if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";b=1;i++;}
   else if(s[i]==='"'){out[i]=" ";str=true;}
  }
  if(b||str)throw Error("Unterminated bounded lexical input");return out.join("");
 }
 function top(s,needle,start=0){
  let depth=0;const z=mask(s);
  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;
   if("([{".includes(z[i]))depth++;else if(")]}".includes(z[i]))depth--;
   if(depth<0)throw Error("Unbalanced top-level input");
  }return -1;
 }
 function args(b){
  const z=mask(b),a=[];let i=0;
  while(i<z.length){if(/\s/.test(z[i])){i++;continue;}
   if(!"({[".includes(z[i]))throw Error("Unexpected binder: "+z.slice(i,i+25));
   let start=i,depth=0;do{if("({[".includes(z[i]))depth++;else if(")}]".includes(z[i]))depth--;i++;if(i>z.length)throw Error("Unclosed binder");}while(depth);
   const group=z.slice(start+1,i-1),colon=top(group,":");
   if(colon<0)throw Error("Unnamed bounded binder "+group);
   a.push(...group.slice(0,colon).trim().split(/\s+/).filter(Boolean));
  }return a;
 }
 function scan(s){
  const z=mask(s),ns=/^namespace ([^\s]+)$/m.exec(z)?.[1];
  if(!ns)throw Error("No owner namespace");
  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];
  return marks.map((d,i)=>{
   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;
   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));
   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,":=");
   if(pos<0)throw Error("Missing declaration assignment "+d[3]);
   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];
   const rest=header.slice(intro.length),colon=top(rest,":");
   if(colon<0)throw Error("Missing return type "+d[3]);
   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);
   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+"."+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};
  });
 }
 const raw=body("sources/P196/Direct196Nongrowth/TwoEntryTenEightFirstExitCore.lean");
 const actual=body("sources/P196/Direct196Nongrowth/TwoEntryActualTenEightFirstExit.lean");
 const parent=body("references/ParentActualBoundary.lean");
 const full=body("audits/FULL_AUDIT.lean"),oldAudit=body("references/Parent_FULL_AUDIT.lean");
 const api=JSON.parse(body("FULL_API.json")),inv=JSON.parse(body("EXACT_SOURCE_DELTA.json"));
 for(const r of records)c("member identity "+r.path,JSON.stringify(H.ident(r.body))===JSON.stringify(r.identity));
 const rd=scan(raw),ad=scan(actual),pd=scan(parent),pub=[...rd.filter(x=>!x.private),...ad.filter(x=>!x.private)];
 c("raw public count",rd.filter(x=>!x.private).length===8);c("raw private count",rd.filter(x=>x.private).length===21);
 c("actual public count",ad.length===4);c("new public arguments",pub.reduce((n,x)=>n+x.arity,0)===122);
 function auditText(d){
  const call=d.qualified+(d.args.length?" "+d.args.join(" "):"");
  return (d.kind==="def" ? "example"+(d.binders?" "+d.binders:"")+" :\n    "+call+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl" : d.header.replace(/^theorem\s+[A-Za-z_][A-Za-z_0-9\x27]*/, "example")+" := by\n  exact "+call) + "\n\n#print axioms "+d.qualified;
 }
 const queries=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim());
 const qs=queries(full);
 for(const d of pub){
  const a=api.new_public.find(a=>a.qualified===d.qualified);
  c(d.name+" exact header",a&&a.header===d.header);c(d.name+" exact full body",a&&a.body===d.body);
  c(d.name+" exact ordered binders",a&&a.binders===d.binders&&JSON.stringify(a.args)===JSON.stringify(d.args));
  c(d.name+" complete result type",a&&a.type===d.type);
  c(d.name+" owner identity",a&&a.owner.git_blob===H.ident(d.namespace.endsWith("ActualTenEightFirstExit")?actual:raw).git_blob);
  c(d.name+" full literal audit expression",full.includes(auditText(d)));
  c(d.name+" unique axiom query",qs.filter(q=>q===d.qualified).length===1);
  c(d.name+" no result-let boundary ambiguity",!/\blet\b/.test(d.header));
 }
 for(const a of api.additional_imported){
  const path=a.namespace.endsWith(".TwoEntryCoupledNineBandCore")?"references/CoupledNineCore.lean":"references/GrowingNineCore.lean";
  const owner=body(path),d=scan(owner).find(d=>d.qualified===a.qualified);
  c(a.name+" exact imported source",H.ident(owner).git_blob===a.owner.git_blob);
  c(a.name+" exact imported header",d&&d.header===a.header);
  c(a.name+" exact imported body",d&&d.body===a.body);
  c(a.name+" exact imported ordered inputs",d&&JSON.stringify(d.args)===JSON.stringify(a.args));
  c(a.name+" full imported audit",d&&full.includes(auditText(d)));
 }
 for(const d of rd.filter(x=>x.private)){
  const a=api.private_helpers.find(a=>a.name===d.name);
  c("private "+d.name+" exact header",a&&a.header===d.header);
  c("private "+d.name+" exact body",a&&a.body===d.body);
 }
 const oldImports=[...oldAudit.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[0]);
 const fullImports=[...full.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[0]);
 let oldBody=oldAudit;while(oldBody.startsWith("import "))oldBody=oldBody.slice(oldBody.indexOf("\n")+1);
 c("whole inherited audit body literal",full.includes(oldBody));
 c("all parent imports retained",oldImports.every(x=>fullImports.includes(x)));
 c("full import uniqueness",new Set(fullImports).size===fullImports.length);
 c("new source modules imported",fullImports.includes("import P196.Direct196Nongrowth.TwoEntryTenEightFirstExitCore")&&fullImports.includes("import P196.Direct196Nongrowth.TwoEntryActualTenEightFirstExit"));
 const expectedQueries=[...queries(oldAudit),...api.additional_imported.map(d=>d.qualified),...pub.map(d=>d.qualified)];
 c("188 exact query sequence",qs.length===188&&JSON.stringify(qs)===JSON.stringify(expectedQueries));
 c("188 unique queries",new Set(qs).size===188);
 const examples=[...full.matchAll(/^example\b/gm)].map(m=>m.index);
 let arity=0,bodies=0,calls=0;
 for(let i=0;i<examples.length;i++){
  const chunk=full.slice(examples[i],i+1<examples.length?examples[i+1]:full.length),colon=top(chunk,":",7);
  if(colon<0)throw Error("Missing audit colon");
  arity+=args(chunk.slice(7,colon).trim()).length;
  const print=chunk.search(/^(?:#print axioms|open |set_option )/m),statement=print<0?chunk:chunk.slice(0,print);
  const z=mask(statement),assignment=z.lastIndexOf(":= by"),proof=assignment<0?"":z.slice(assignment+5).trim();
  if(proof==="exact Iff.rfl"||proof==="exact rfl"||!proof.startsWith("exact "))bodies++;else calls++;
 }
 c("188 complete imported assertions",examples.length===188);
 c("1425 explicit ordered inputs",arity===1425,arity);
 c("103 full definition assertions",bodies===103,bodies);
 c("85 named theorem applications",calls===85,calls);
 const oldRoot=pd.find(x=>x.name==="retain_same_ten_boundary"),root=ad.find(x=>x.name==="retain_same_ten_eight");
 c("original nine binders exactly retained",oldRoot.binders===root.binders);
 c("original nine input names/order",JSON.stringify(root.args)===JSON.stringify(["t","P","d","p","g","ht","old","fourth","start"]));
 c("parent called exactly once",(root.body.match(/retain_same_ten_boundary t P d p g ht old fourth start/g)||[]).length===1);
 for(const [oldName,newName,first]of[
  ["TenBoundaryPhaseAt","TenEightPhaseAt","TenBoundaryPhaseAt t W P w d p g ∧"],
  ["ActualTenBoundaryHistory","ActualTenEightHistory","ActualTenBoundaryHistory t P d p g ∧"]]){
  const a=pd.find(d=>d.name===oldName),b=ad.find(d=>d.name===newName);
  c(newName+" complete old result first",b.body.startsWith(first));
  c(newName+" complete old expanded body retained",b.body.includes(a.body));
 }
 c("same supplied Output349Digits",root.body.includes("coupled digits (boundary q10)"));
 c("no extra original width/prefix caller premise",!root.binders.includes("8 < L")&&!root.binders.includes("Output349Digits")&&!root.binders.includes("q8"));
 c("actual center room extraction",actual.includes("have atCenter : P = 2 * 4 + 1 ∨ P = 2 * 4 + 2 := by omega")&&actual.includes("nine_state_not_at_center P g 4 atCenter full4.1.1"));
 c("same canonical witnesses a/r/u/v",(actual.match(/NormalizationBridge\.canonical_admissible _ _ _ h[aruv]/g)||[]).length===4);
 c("same complete incoming maps",actual.includes("mapA, mapR, umap.columns, vmap.columns, rawPorts"));
 c("explicit wordPrefix owner open",actual.includes("SevenColumnProjection"));
 c("whole source has no proof escape",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(mask(raw+"\n"+actual)));
 c("no resource suppression",!/(?:maxHeartbeats|maxRecDepth|linter\.unusedVariables\s+false)/.test(raw+"\n"+actual));
 for(const f of inv.files){
  const prior=records.find(r=>r.identity.git_blob===f.before.git_blob);
  const selected=m.get(f.path);if(!prior||!selected)throw Error("Missing inverse body "+f.path);
  let fw=prior.body,rv=selected.body,fwOk=true,rvOk=true;
  for(const p of f.spans){
   if(fw.slice(p.offset,p.offset+p.before.length)!==p.before){fwOk=false;break;}
   fw=fw.slice(0,p.offset)+p.after+fw.slice(p.offset+p.before.length);
  }
  for(const p of [...f.spans].reverse()){
   if(rv.slice(p.offset,p.offset+p.after.length)!==p.after){rvOk=false;break;}
   rv=rv.slice(0,p.offset)+p.before+rv.slice(p.offset+p.after.length);
  }
  c(f.path+" original identity",H.ident(prior.body).git_blob===f.before.git_blob);
  c(f.path+" corrected identity",H.ident(selected.body).git_blob===f.after.git_blob);
  c(f.path+" whole staged forward",fwOk&&fw===selected.body);
  c(f.path+" whole staged reverse",rvOk&&rv===prior.body);
 }
 const donor=scan(body("references/TenNextPrivateDonor.lean"));
 for(const name of ["Cell","actual_ng_cell","actual_back","actual_growing_eq"]){
  const d=rd.find(d=>d.name===name),o=donor.find(d=>d.name===name);
  c("unchanged private donor "+name,d&&o&&d.declaration===o.declaration);
 }
 c("original rejected source retained",api.correction?.rejected_raw?.git_blob==="894745331b29aec0d917f9c56176100df143416e");
 c("false scalar helper absent",!/\bflat_double_inlet_upper\b/.test(mask(raw)));
 c("unsupported not-fifteen declaration absent",!/\beight_entry_not_fifteen\b/.test(mask(raw)));
 c("unconditional lower16 and not15 removed from Actual",!/(?:columnSum u U 5 ≠ 15|16 ≤ columnSum u U 5)/.test(mask(actual)));
 const cases=rd.find(d=>d.name==="EightFifthCases"),data=rd.find(d=>d.name==="EightFirstExitData"),open=rd.find(d=>d.name==="eight_entry_fifteen_open");
 c("EightFifthCases binds SAME v",JSON.stringify(cases.args)===JSON.stringify(["W","P","u","v","q","h","p","g"]));
 c("EightFirstExitData binds SAME v",JSON.stringify(data.args)===JSON.stringify(["W","P","u","v","q","h","p","g"]));
 c("u15 complete reflected v field",cases.body.includes("carry v (W - 6) = 0"));
 c("u15 retained as first alternative",cases.body.startsWith("(u 5 = 15 ∧ q 5 = 1"));
 c("u15 both complete nine states",cases.body.includes("GrowingCoupledNineAt W P q h p g 5")&&cases.body.includes("GrowingCoupledNineAt W P q h p g 6"));
 c("open theorem has13 inputs",open.arity===13&&open.args.includes("v")&&open.args[12]==="fifteen");
 c("open theorem retains both q6 branches",open.type.includes("(q 6 = 8 ∧ carry q 7 = 0 ∧ carry q (W - 6) = 0)")&&open.type.includes("(q 6 = 17 ∧ carry q 7 = 1 ∧ carry q (W - 6) = 1)"));
 c("complete predicate retains original lower15",data.body.startsWith("15 ≤ u 5 ∧ EightFifthCases W P u v q h p g"));
 c("first exit retains u15 andu17",data.body.includes("(4 ≤ k ∧ (u 5 = 15 ∨ u 5 = 17))"));
 c("actual exact SAME v supplied",actual.includes("EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)"));
 c("corrected open theorem uses full guard twice",(open.body.match(/nine_band_step/g)||[]).length===2);
 c("no free membership or new age",!open.binders.includes("Mem")&&!open.binders.includes("110"));
 const rejected=scan(body("history/RejectedRaw.lean"));
 for(const d of rd.filter(d=>d.private)){
  const old=rejected.find(x=>x.name===d.name);
  c("retained helper literal "+d.name,old&&old.declaration===d.declaration);
 }
 const oldFifth=rejected.find(x=>x.name==="eight_entry_fifth_cases").body;
 const newFifth=rd.find(x=>x.name==="eight_entry_fifth_cases").body;
 const oldTail=oldFifth.slice(oldFifth.indexOf("  have wp := ctx.1"));
 const ni=newFifth.indexOf("    have wp := ctx.1");
 const newTail=ni<0?"":newFifth.slice(ni).split("\n").map(l=>l.startsWith("  ")?l.slice(2):l).join("\n");
 c("u16/u17/u18 proof tail literal modulo added branch indentation",newTail===oldTail);


 for(const f of inv.files){
  const prior=records.find(r=>r.identity.git_blob===f.before.git_blob);
  const rawFile=f.path.endsWith("FirstExitCore.lean"),n=rawFile?9:5;
  let middle=prior.body;
  for(const p of f.spans.slice(0,n))middle=middle.slice(0,p.offset)+p.after+middle.slice(p.offset+p.before.length);
  const mid=body(rawFile?"history/IntermediateRaw.lean":"history/IntermediateActual.lean");
  c(f.path+" exact intermediate scope-defective body",middle===mid);
  c(f.path+" final cumulative correction span count",f.spans.length===(rawFile?14:7));
 }
 for(const [path,ds,count,totalArgs]of[
  ["audits/RAW_FULL.lean",rd.filter(d=>!d.private),8,91],
  ["audits/ACTUAL_FULL.lean",ad,4,31],
  ["audits/NEW_PUBLIC.lean",pub,12,122]]){
  const a=body(path),queriesHere=queries(a);
  c(path+" exact query order",JSON.stringify(queriesHere)===JSON.stringify(ds.map(d=>d.qualified)));
  c(path+" exact expected query and argument count",queriesHere.length===count&&ds.reduce((n,d)=>n+d.arity,0)===totalArgs);
  for(const d of ds)c(path+" full assertion "+d.name,a.includes(auditText(d)));
 }
 c("additional imported audit remains byte literal",H.ident(body("audits/ADDITIONAL_IMPORTED.lean")).git_blob==="505162ca1dd58c93645694ace9df092615c5de37");
 c("tactic-local unused names are outside default linter scope",body("references/Lean419UnusedVariables.lean").includes("register_builtin_option linter.unusedVariables.analyzeTactics : Bool := {\n  defValue := false"));
 return {schema:"P196_Q310_EIGHT_CORRECTION_INDEPENDENT_TEXT_REVIEW_V1",status:"DATA_COMPARISONS_ONLY_MATHEMATICAL_FINDINGS_SEPARATE",
  total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
  boundary:"No Lean parser, elaborator, kernel, axiom execution, enumeration, native or provider action.",
  source_scope:{raw:H.ident(raw),actual:H.ident(actual),full_audit:H.ident(full)},
  extracted:{new_public:pub.map(({name,kind,header,binders,args,arity,type})=>({name,kind,header,binders,args,arity,type})),example_count:examples.length,argument_count:arity,full_body_count:bodies}};
};