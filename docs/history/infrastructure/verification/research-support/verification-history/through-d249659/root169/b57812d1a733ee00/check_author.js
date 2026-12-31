return function checkR3018(I) {
 const H=new Function(I.hash_library)(),P=new Function(I.lean_parser)(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=P.norm;
 const add=(name,ok,detail=null)=>checks.push({name,passed:!!ok,...(detail===null?{}:{detail})});
 const signature=(s,n)=>P.decl(s,"theorem",n).split(":=")[0].replace(new RegExp("^theorem "+n+"\\b"),"").trim();
 const S=I.selected,plan=JSON.parse(S.plan.content),old=JSON.parse(I.frozen_W_plan);
 for(const [key,x]of Object.entries(S))add("exact selected bytes "+key,eq(H.pin(x.content),x.pin));
 for(const key of ["core","thin"]){
  const src=S[key+"Source"].content,full=S[key+"Audit"].content,imp=S[key+"ImportedAudit"].content;
  const C=JSON.parse(S[key+"Contracts"].content),row=plan.targets.find(r=>r.module===C.module);
  add(key+" source/audits match contract",eq(C.source,H.pin(src))&&eq(C.audit,H.pin(full))&&eq(C.imported_audit,H.pin(imp)));
  add(key+" source/audits match target",row&&eq(row.source,C.source)&&eq(row.audit,C.audit)&&eq(row.imported_audit,C.imported_audit));
  add(key+" exact public counts",(src.match(/^theorem /gm)||[]).length===C.full_theorems&&(src.match(/^def /gm)||[]).length===C.predicate_bodies);
  add(key+" source-only no object",row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===null);
  add(key+" no proof holes/axioms/native_decide",!/^\s*(?:axiom|opaque)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(src));
  const examples=P.examples(full);
  add(key+" complete full audit example count",examples.length===C.full_theorems+C.predicate_bodies);
  C.theorems.forEach((t,j)=>{
   add(key+" full theorem "+t.name,norm(signature(src,t.name))===norm(t.type)&&norm(examples[j].split(":=")[0])===norm(t.type));
   add(key+" full endpoint invocation "+t.name,examples[j].includes("_root_."+t.qualified_name+" "+t.args));
   add(key+" source/import/full axiom endpoint "+t.name,[src,full,imp].every(x=>x.includes("#print axioms "+t.qualified_name)));
  });
  C.definitions.forEach((d,j)=>{
   add(key+" literal predicate "+d.name,norm(P.body(P.decl(src,"def",d.name).split("\n/--")[0].trimEnd()))===norm(d.body));
   add(key+" expanded predicate audit "+d.name,norm(examples[C.full_theorems+j])===norm(d.parameters+" :\n"+d.name+" "+d.args+" =\n("+d.body+") := rfl"));
   add(key+" definition axiom endpoint "+d.name,[src,full,imp].every(x=>x.includes("#print axioms "+d.qualified_name)));
  });
  add(key+" actual import headers",eq(src.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),row.imports));
 }
 add("124 original supplier count",Object.keys(plan.providers).length===124);
 for(const [m,r]of Object.entries(old.providers))add("literal accepted row "+m,eq(plan.providers[m],r));
 for(const [m,r]of Object.entries(old.pending_providers))add("literal prior pending row "+m,eq(plan.pending_providers[m],r));
 const wRow=plan.pending_providers[old.targets[0].module];
 add("frozen W original target literal",eq(wRow.original_target_row,old.targets[0]));
 add("frozen W complete peer bound",wRow.source_peer.map==="68ec51110e76827298184f530ecd917e4b535a4a"&&wRow.source_peer.checks===1244&&wRow.source_peer.findings===0);
 const all={...plan.providers,...plan.pending_providers,...Object.fromEntries(plan.targets.map(x=>[x.module,x]))};
 add("128 nodes/197 project edges",Object.keys(all).length===128&&plan.node_count===128&&plan.project_import_edges===197);
 for(const [m,r]of Object.entries(all))add("graph imports "+m,eq(plan.graph[m],r.imports));
 const active=new Set(),done=new Set(),order=[];let acyclic=true,missing=[];
 function visit(m){if(plan.standard_roots.includes(m)||done.has(m))return;if(active.has(m)){acyclic=false;return;}if(!all[m]){missing.push(m);return;}active.add(m);for(const d of all[m].imports)visit(d);active.delete(m);done.add(m);order.push(m);}
 for(const t of plan.targets)visit(t.module);
 add("complete acyclic reachable graph",acyclic&&missing.length===0&&done.size===128&&eq(order,plan.topological_order));
 for(const [m,c]of Object.entries(plan.minimal_target_closures)){
  const seen=new Set();function walk(x){if(plan.standard_roots.includes(x)||seen.has(x))return;seen.add(x);for(const d of all[x].imports)walk(d);}walk(m);
  add("minimal closure "+m,seen.size===c.node_count&&eq(order.filter(x=>seen.has(x)),c.modules));
 }
 for(const r of I.api_refs){
  add("whole consulted supplier pin "+r.module,eq(H.pin(r.content),r.pin));
  const row=all[r.module];
  add("consulted supplier selected identity "+r.module,row&&row.source.git_blob===r.pin.git_blob&&row.source.sha256===r.pin.sha256&&row.source.bytes===r.pin.bytes);
  add("consulted supplier full import header "+r.module,eq(r.content.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),row.imports));
  for(const a of r.apis){
   const d=P.decl(r.content.replace(/^private (theorem|def) /gm,"$1 "),a.kind,a.name).split("\n/--")[0].split("\n-- Existing declaration")[0].trimEnd();
   add("whole API declaration "+r.module+"."+a.name,d===a.body);
  }
 }
 const core=S.coreSource.content,thin=S.thinSource.content,inv=JSON.parse(S.inverse.content);
 const renamed=inv.accepted_ten_inner.original.replace(/\b(r|R|d|n|t|z)\b/g,x=>inv.accepted_ten_inner.substitutions[x]).replace(/\bFiveNineEarlierAt\b/g,"_root_.Direct196Overflow.BTenEighteenZeroNineReturn.FiveNineEarlierAt");
 add("accepted Ten inner exact instantiated body",renamed===inv.accepted_ten_inner.selected&&core.includes(renamed));
 add("whole original W shared body retained",inv.frozen_W_inner.original===inv.frozen_W_inner.selected&&thin.includes(inv.frozen_W_inner.original));
 add("whole original135915 86 fields retained",inv.original135915_inner.fields.length===86&&inv.original135915_inner.fields.every(x=>thin.includes(x)));
 add("whole outer predicate inverse",norm(P.body(P.decl(thin,"def","ThirteenFiveNineFifteenAZeroAt"))).replace(norm("TwelveSecondThirteenNineThreeZeroAt (t-3) W a u w ∧ (a=0 → u=0)"),norm("TwelveSecondThirteenNineEarlierAt (t-3) W a u w"))===norm(inv.thin_definition_inverse.original));
 const draft=I.core_author_draft;
 add("single author namespace qualification inverse after explicit tactic inverse",core.replace("    apply Classical.byContradiction\n    intro small","    by_contra small").replace("_root_.Direct196Overflow.BTenEighteenZeroNineReturn.FiveNineEarlierAt","FiveNineEarlierAt")===draft);
 add("proper LastRows private namespace",core.includes("let supplier := `P196.Actual196TwoFourteenOuterLastRows")&&core.includes("let space := `Actual196TwoFourteenOuterAncestry"));
 add("explicit Lean import for private constructor",core.startsWith("import Lean\n")&&core.includes("Lean.mkPrivateNameCore"));
 const aliases=[...core.matchAll(/reuseR3018(Ten|Last)\[([A-Za-z0-9_]+)\]/g)];
 for(const [,which,name]of aliases){const ref=I.api_refs.find(r=>r.key===(which==="Ten"?"ten":"lastRows"));add("private alias exact declared API "+which+"."+name,ref.apis.some(a=>a.name===name&&a.private));}
 add("accepted head-one public API reused",core.includes("actual_head_one_growing_predecessor (t-1) K aRow"));
 add("accepted Ten history called once",(core.match(/previous_ten_eighteen_zero_or_nine\n/g)||[]).length===1&&core.includes("have originalC := bodyC"));
 add("same C chosen once",core.includes("cRow,H,bodyC")&&core.includes("originalC,"));
 add("head-one let carry normalized before width",core.indexOf("change carry qb J=1 at oneB")<core.indexOf("have sameB"));
 add("current core has only width/canonical/prefix hypotheses",signature(core,"previous_three_zero_eighteen_six_ten").includes("(room : 5≤n)")&&!signature(core,"previous_three_zero_eighteen_six_ten").includes("109"));
 add("new R bound projection preserves full history",core.includes("(previous_three_zero_eighteen_six_ten t n d room can head).2.2.2.2.1"));
 add("same frozen R passed to new core",thin.includes("(t-2) R z (by omega) canR selectedHead"));
 add("thin consumes original supplied history",thin.includes("have refined := refine_twelve_same_rows (t-3) W a u w continuation"));
 add("thin final same tuple retained",thin.includes("retained,refined,selected"));
 add("a1 growing alternative retained",thin.includes("a=1 ∧ R+1=K")&&thin.includes("p≤j"));
 add("u0 is only conditional on a0",thin.includes("(a=0 → u=0)")&&!thin.includes("u=0 ∧ a=0"));
 add("no selected caller/future premise",JSON.parse(S.thinContracts.content).theorems.every(t=>!t.type.includes("selectedPort")&&!t.type.includes("109≤")&&!t.type.includes("687")));
 const names=I.binding_names,oldFields=inv.original135915_inner.fields;
 add("thin original86 binding cardinality",names.oldNames.length===86);
 for(const [i,name]of [[1,"kbit"],[31,"oldAdZ"],[80,"oldSixthW"],[84,"oldReverseZ"]])add("old physical binding "+name,names.oldNames[i]===name&&oldFields[i]===I.expected_old_bindings[name]);
 add("W shared and NG binding counts",names.shared2.length===36&&names.ng2.length===22);
 for(const [i,name]of [[3,"adQ"],[28,"sixthQ"],[29,"reverseQ6"],[31,"adR"]])add("same W binding "+name,names.shared2[i]===name);
 add("same R sixth and reverse bindings",names.ng2[20]==="sixthR"&&names.ng2[21]==="reverseR6");
 const D=JSON.parse(S.diagnostic.content);
 add("new diagnostic checks all pass",D.failed===0&&D.checks.every(x=>x.pass));
 add("new R/A/C profiles exact",eq(D.rNG[0].q,[1,10,8,13,4])&&D.rNG.length===1&&D.rG.length===0&&D.aG.length===4&&D.cExtensions.length===2);
 function validNg(x,target){return x.q.every((d,i)=>Math.floor((d+x.low[i])/10)===x.low[i+1]&&Math.floor((d+x.far[i+1])/10)===x.far[i]&&(d+x.low[i])%10+(d+x.far[i+1])%10===target[i]);}
 for(const [i,x]of D.rNG.entries())add("saved original NG equations R "+i,validNg(x,[3,0,18,6,10]));
 for(const [i,x]of D.cExtensions.entries())add("saved original NG equations C "+i,validNg(x,[10,18,9,3,1+9*x.v]));
 for(const [i,x]of D.aG.entries())add("saved original G equations A "+i,x.q.every((d,j)=>Math.floor((d+x.low[j])/10)===x.low[j+1]&&Math.floor((d+x.far[j+1])/10)===x.far[j]&&(j===0?1+d%10:(d+x.low[j])%10+(x.q[j-1]+x.far[j])%10)===[1,10,8,13,4][j]));
 add("unfiltered new sixth bound",D.baseSixth.length===24&&D.baseSixth.every(x=>x.r<=9));
 add("same-history u1 absent but both v retained",D.sixth.length===216&&D.sixth.every(x=>x.u===0)&&new Set(D.sixth.map(x=>x.v)).size===2);
 add("no occurrence claim",I.qualification.includes("not actual occurrences")&&I.native_actions===0&&I.accepted_provider_replays===0);

 const AR=I.audit_boundary_repair;
 add("A0-AUDIT-02 exact removed helper",AR.removed_helper.startsWith("\n\nprivate theorem refine_twelve_same_rows")&&AR.original_body===AR.selected_body+AR.removed_helper);
 add("A0-AUDIT-02 full audit forward",AR.original_audit.replace(AR.original_body,AR.selected_body)===S.thinAudit.content);
 add("A0-AUDIT-02 full audit inverse",S.thinAudit.content.replace(AR.selected_body,AR.original_body)===AR.original_audit);
 add("A0-AUDIT-02 no declaration nested in selected audits",![S.coreAudit.content,S.thinAudit.content].some(x=>/^private theorem /m.test(x)));
 add("A0-AUDIT-02 source predicate exact",P.body(P.decl(thin,"def","TwelveSecondThirteenNineThreeZeroAt"))===AR.selected_body);
 for(const modifier of ["private","protected","noncomputable","unsafe"]){
  const fixture="def First : Prop := True\n\n"+modifier+" theorem next : True := by trivial\n\ndef Last : Prop := True\n";
  add("bounded declaration fixture "+modifier,P.decl(fixture,"def","First")==="def First : Prop := True");
 }
 const helperFixture="private theorem first : True := by trivial\n\nprotected theorem second : True := by trivial\nend N\n";
 add("private/protected theorem declaration boundary",P.decl(helperFixture,"theorem","first")==="private theorem first : True := by trivial");
 add("definition inverse remains literal",S.inverse.content===AR.original_inverse&&!S.inverse.content.includes("private theorem"));
 const priorPlan=JSON.parse(AR.prior_tactic_plan),planInverse=JSON.parse(S.plan.content);planInverse.targets[1].audit=priorPlan.targets[1].audit;
 add("only thin audit changed since tactic plan",JSON.stringify(planInverse)===JSON.stringify(priorPlan));
 const oldTC=JSON.parse(AR.original_thin_contract),tc=JSON.parse(S.thinContracts.content),tci=JSON.parse(S.thinContracts.content);
 tci.source=oldTC.source;tci.audit=oldTC.audit;tci.definitions[0].body=oldTC.definitions[0].body;
 add("thin contract exact source/audit/body inverse",JSON.stringify(tci)===JSON.stringify(oldTC));
 const oldCC=JSON.parse(AR.original_core_contract),cci=JSON.parse(S.coreContracts.content);cci.source=oldCC.source;
 add("core contract source pin only",JSON.stringify(cci)===JSON.stringify(oldCC));
 return {schema:"p196-r3018-author-checks-v1",qualification:"AUTHOR_SOURCE_API_CONSISTENCY_ONLY; Lean/native not run",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks};
};