
function verifyHighBoundaryIndependent(files,H,U) {
 const checks=[],test=(name,ok)=>checks.push({name,pass:!!ok}),read=n=>JSON.parse(files[n]);
 const src=files["candidate/source/NormalSixteenMatchedReturnHighBoundary.lean"],audit=files["candidate/source/NormalSixteenMatchedReturnHighBoundaryAudit.lean"],old=files["candidate/prior/UNCHANGED_303C_SOURCE.lean.txt"],parent=files["parent/source.lean"],parentAudit=files["parent/FullTypeAudit.lean"];
 const ds=U.decls(src),da=U.decls(audit),oldD=U.decls(old),ps=U.decls(parent),pa=U.decls(parentAudit);
 const correction=read("candidate/SOURCE_CORRECTION.json"),span=correction.replacements[0],scope=read("candidate/SOURCE_SCOPE.json"),types=read("candidate/PUBLIC_TYPES.json"),construction=read("prior/CONSTRUCTION.json"),templates=read("prior/LITERAL_TEMPLATES.json");
 const fp=(s,x)=>{const p=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===x[k]);};
 test("current-source-pin",fp(src,scope.source));test("complete-audit-pin",fp(audit,scope.audit));test("preserved-old-source-pin",fp(old,correction.prior_source));
 test("one-forward-span",old.split(span.before).length===2&&old.replace(span.before,span.after)===src);
 test("one-whole-inverse",src.split(span.after).length===2&&src.replace(span.after,span.before)===old);
 test("single-proof-transparent-transport",span.after==="  refine ⟨qlNext,blNext,cValue,cZero,cOne,?_⟩\n  simpa only [Nat.add_assoc] using bNext\n");
 test("twentyone-declarations",ds.length===21&&oldD.length===21);
 for(const d of ds){const prior=oldD.find(x=>x.name===d.name);test("header:"+d.name,prior?.header===d.header);if(d.name!=="future_entry_high_carry_transition")test("other-body:"+d.name,prior?.block===d.block);}
 test("sixteen-private",ds.filter(x=>x.private).length===16);
 test("four-public-theorems",ds.filter(x=>!x.private&&x.kind==="theorem").length===4);
 test("one-import",JSON.stringify([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(["NormalSixteenMatchedReturnPositiveNext"]));
 test("audit-import",audit.startsWith("import NormalSixteenMatchedReturnHighBoundary\n"));
 test("no-forbidden-proof-terms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
 test("four-axiom-queries-source",(src.match(/^#print axioms /gm)||[]).length===4);
 test("four-axiom-queries-audit",(audit.match(/^#print axioms /gm)||[]).length===4);
 for(const name of ["row_bit","row_high","row_low","row_ng","row_grow"])test("checked-private-copy:"+name,ds.find(x=>x.name===name)?.block===ps.find(x=>x.name===name)?.block);
 test("definition-template",ds.find(x=>x.name==="HighMatchedBoundary").body.trim()===templates.HighMatchedBoundary.body);
 for(const [i,t]of types.public_interfaces.entries()){
  const d=ds.find(x=>x.name===t.name),a=da.find(x=>x.name==="literal_"+t.name),st=U.telescope(d.header),at=U.telescope(a.header);
  test("complete-source-type:"+t.name,d.header===t.complete_source_type);
  test("complete-literal-type:"+t.name,a.header===t.complete_literal_type);
  test("args:"+t.name,H.canon(st.args)===H.canon(t.args)&&H.canon(at.args)===H.canon(t.args)&&t.arity===[20,10,24,51][i]);
  test("balanced-types:"+t.name,U.balanced(d.header)&&U.balanced(a.header));
  test("literal-application:"+t.name,U.compact(a.body).includes("("+t.name+" "+t.args.join(" ")+")"));
  if(i<3)test("full-generic-literal-expansion:"+t.name,U.expandAliases(d.header.replace(/^theorem /,"theorem literal_"),templates)===a.header);
 }
 const ca=ds.find(x=>x.name==="same_u26_nine_one_nine_upper_matched_high_boundary"),cp=ps.find(x=>x.name===construction.actual_parent.source_name),cla=da.find(x=>x.name==="literal_"+ca.name),clp=pa.find(x=>x.name===construction.actual_parent.literal_name);
 const a=U.telescope(ca.header),p=U.telescope(cp.header),l=U.telescope(cla.header),pl=U.telescope(clp.header);
 test("unchanged-full51-telescope",a.telescope===p.telescope);
 test("unchanged-full-literal51-telescope",l.telescope===pl.telescope);
 const prefix="("+p.result+") ∧\n",literalPrefix="("+pl.result+") ∧\n";
 test("entire-source-parent-first-conjunct",a.result.startsWith(prefix));
 test("entire-literal-parent-first-conjunct",l.result.startsWith(literalPrefix));
 test("new-appendix-literal-expansion",U.expandAliases(a.result.slice(prefix.length),templates)===l.result.slice(literalPrefix.length));
 test("same51-parent-call",U.compact(ca.body).includes("P196.Research.NormalSixteenMatchedReturnPositiveNext."+cp.name+" "+a.args.join(" ")));
 test("eight-retained-guards",ca.body.includes("intro q30 u31 q32 u33 q34 q35 u37 u39"));
 test("same-parent-witness",ca.body.includes("obtain ⟨j,base,after,returned,next,run,later⟩ := previous.2 q30 u31 q32 u33 q34 q35 u37 u39"));
 test("generic24-on-same-j-base",U.compact(ca.body).includes("same_matched_return_high_boundary A P U V W L j base hP hU hT hR hQ hB hWV hLW hGrowP hPU hcU hcT hcR hcQ hcB returned"));
 test("all-parent-witness-fields-returned",ca.body.includes("exact ⟨j,base,after,returned,next,boundary.1,boundary.2,run,later⟩"));
 test("previous-entire-result-retained",ca.body.includes("refine ⟨previous,?_⟩"));
 const bind=read("prior/DEPENDENCY_BINDINGS.json"),run=read("parent/LEAN_VERIFICATION.json"),parentRecord=read("parent/CHECKED_COMPONENT.json");
 test("checked-parent-source",fp(parent,bind.parent_checked.source));
 test("checked-parent-audit",fp(parentAudit,bind.parent_checked.audit));
 test("checked-parent-report",fp(files["parent/LEAN_VERIFICATION.json"],bind.parent_checked.native_report));
 test("parent-three-saved-stages",run.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&run.stages.length===3&&run.stages.every(x=>x.returncode===0&&!x.timed_out));
 test("parent-object-exact",H.canon(run.generated_objects.NormalSixteenMatchedReturnPositiveNext)===H.canon(bind.parent_checked.object));
 test("parent-authority-status",parentRecord.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
 test("parent-readback-binding",read("parent/SOURCE_READBACK.json").candidate.commit===bind.parent_checked.commit);
 test("prior120-authenticated-not-executed",read("prior/AUTHOR_DATA_REPORT.json").passed===120&&read("prior/AUTHOR_DATA_REPORT.json").failed===0&&read("prior/AUTHOR_DATA_REPORT.json").records.every(x=>x.pass));
 const cr=read("candidate/CURRENT_DELTA_CHECKS.json");test("current11-authenticated-not-executed",cr.check_count===11&&cr.failed===0&&cr.records.every(x=>x.pass));
 test("uncompiled-no-object",!scope.compiled&&!scope.native_acceptance&&scope.new_object===null&&scope.current_native_executions===0);
 test("no-finite-or-canonical-claim",scope.current_finite_sweeps===0&&!scope.canonical_pool_admission&&!scope.full_original196_endpoint_compiled&&scope.P196==="UNDECIDED");
 test("source-claim-not-native",scope.claim_is_not_native_authority&&scope.current_source_claim.fence===6&&scope.current_source_claim.agentNumber===468);
 test("new-Q-carry-one-distinct-from-low-zero-frame",templates.HighMatchedBoundary.body.includes("carry (Q U L) (i + 1) = 1"));
 test("no-runtime-equivalence-inference",run.whole5145_runtime_equivalence_claimed===false);
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_CURRENT_INDEPENDENT_SOURCE_DATA":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,author_suites_executed:0,native_executions:0,finite_sweeps:0};
}
