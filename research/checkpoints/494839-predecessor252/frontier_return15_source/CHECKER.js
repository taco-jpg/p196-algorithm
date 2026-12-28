function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal76FifthThreeReturnThreeFifteenExcluded."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"terminal76-three-fifteen-excluded-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}

function checkFifteen(api,H) {
 const r=checkProfile(api,H), own=api.whole_sources.filter(w=>w.status==="NOT_INVOKED");
 const A=own.find(w=>w.module.endsWith("ExcludedActual")).source_text;
 const P=own.find(w=>w.module.endsWith("ExcludedAlgebra")).source_text;
 const extra=[
  ["two-new-subjects",own.length===2],
  ["six-exact-audit-selectors",api.prints.length===6],
  ["source-width-seven",A.includes("(hw : 7≤width)")],
  ["same-source-actual-seventh",A.includes("let z := (rows.getD base []).getD 6 0")],
  ["original-coefficient-bound",A.includes("have zb : z≤18 := caps_getD_bound width rows hc base")],
  ["actual-phase0-cut7",A.includes("0 (by decide) 7 (by decide) hw 6 (by decide)")],
  ["actual-phase1-cut6",A.includes("1 (by decide) 6 (by decide) hw6 6 (by decide)")],
  ["actual-phase2-cut6",A.includes("2 (by decide) 6 (by decide) hw6 6 (by decide)")],
  ["exactly-three-physical-transports",(A.match(/:= caps_forward_prefix /g)||[]).length===3],
  ["phase1-cut5-zero-same-word",A.includes("exact ha.symm.trans fifteen.2.1")],
  ["phase1-recursion-same-cut",A.includes("rec1.symm.trans h1zero")],
  ["phase3-recursion-same-cut",A.includes("rec3.symm.trans h3zero")],
  ["existing-phase2-whole-supplier",A.includes("fifth_step2 18 l c2.val (by decide) (by decide) lb.2 c2b")],
  ["pure-lower-bound",P.includes("have kl : 5≤k := by omega")],
  ["pure-middle-bound",P.includes(": 10≤l ∧ l≤18")],
  ["explicit-final-quotient",P.includes("have qe : (l+e)/10=1 := by omega")],
  ["modulo240-entry",A.includes("(rows.getD ((base+80)%240) []).take 6")],
  ["same-rows-nextbase-application",A.includes("width rows hc (nextBase base)")],
  ["no-query-or-unsafe-escape",own.every(w=>!/\b(sorry|admit|unsafe|native_decide|run_meta|axiom)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")))]
 ];
 r.checks.push(...extra.map(([id,pass])=>({id,pass})));
 r.passed=r.checks.filter(x=>x.pass).length;r.failed=r.checks.filter(x=>!x.pass).length;r.status=r.failed?"FAIL":"PASS";return r;
}
