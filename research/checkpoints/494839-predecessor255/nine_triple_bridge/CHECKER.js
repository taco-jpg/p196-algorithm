function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal9TwelveThirdProfile."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"terminal9-twelve-third-profile-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}

function checkThirdBridge(api,H){
 const result=checkProfile(api,H),s=api.whole_sources.find(x=>x.status==="NOT_INVOKED").source_text;
 const extra=[
  ["two-actual-inlets",s.includes("a=highCarryAt (rows.getD (base+9) [])")&&s.includes("b=highCarryAt (rows.getD (base+10) [])")],
  ["retained-five-branch",s.includes("(t=9 ∧ a=1 ∧ r=0 ∧ n=5)")],
  ["distinct-six-branches",s.includes("(t=10 ∧ a=0 ∧ r=1 ∧ n=6)")&&s.includes("(t=14 ∧ a=1 ∧ r=10 ∧ n=6)")],
  ["same-width",s.includes("(hw : 3≤width)")],
  ["separate-source-carry",s.includes("have a_cut : a.val=highCarryAt")],
  ["future-provider",s.includes("caps_phase11_17_future_profile width rows hc base hb hw n q11")],
  ["same-middle-caller",s.includes("Terminal5TenMiddle.caps_phase5_ten_middle_profile width rows hc base hb hw k hk hentry")],
  ["no-query-code",!/JSON.parse|eval\(|new Function|native_decide/.test(s)],
  ["six-audits",api.prints.length===6],
  ["historical-actual-rows",s.includes("q9,q10,q11")],
  ["actual-high11-zero",s.includes("profile,rec9.trans qa,faa.symm.trans fa0")]
 ];
 for(const [id,pass] of extra)result.checks.push({id,pass});
 result.passed=result.checks.filter(x=>x.pass).length;
 result.failed=result.checks.filter(x=>!x.pass).length;
 result.status=result.failed?"FAIL":"PASS";
 return result;
}
