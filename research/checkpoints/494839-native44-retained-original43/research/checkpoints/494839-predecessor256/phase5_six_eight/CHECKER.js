function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal5SixEightFourth."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"terminal5-six-eight-fourth-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}

function checkSixEight(api,H){
 const result=checkProfile(api,H),alg=api.whole_sources.find(x=>x.module.endsWith("Terminal5SixEightFourthAlgebra")).source_text,act=api.whole_sources.find(x=>x.module.endsWith("Terminal5SixEightFourthActual")).source_text;
 const checks=[
 ["phase8-crop",act.includes("8 (by decide) 4 (by decide) hw 3 (by decide)")],
 ["separate-six-inlets",[5,6,7,8].every(s=>act.includes("(base+"+s+") []) (scalarCarry (base+"+s+")) 4"))&&[9,10].every(s=>act.includes("(base+"+s+") []) (scalarCarry (base+"+s+")) 3"))],
 ["current-phase9-repair",api.whole_sources.find(x=>x.module.endsWith("Terminal9TwelveThirdProfile")).pin.git_blob==="8e27bf2e1536605a8523e38985a15693409368e0"],
 ["two-arithmetic-gates",alg.includes("theorem six_gate")&&alg.includes("theorem eight_gate")],
 ["no-gate-physical-calls",!alg.slice(alg.indexOf("theorem six_gate"),alg.indexOf("theorem six_fourth_cover")).includes("step ")],
 ["exact-third-pair",act.includes("(k : Nat)")||act.includes("(k x : Nat) (hk : k=6 ∨ k=8)")],
 ["same-bridge-word",act.includes("caps_phase9_512_third_profile width rows hc base hb hw3 pair9")],
 ["six-input-finite-bound",alg.includes("∀ x : Fin 10, ∀ a b c d : Fin 2")],
 ["source-width-four",act.includes("(hw : 4≤width)")],
 ["same-cut-recursion",act.includes("rec5.symm.trans h5zero")&&act.includes("rec7.symm.trans h7")]
 ];
 for(const [id,pass] of checks)result.checks.push({id,pass});
 result.passed=result.checks.filter(x=>x.pass).length;result.failed=result.checks.filter(x=>!x.pass).length;result.status=result.failed?"FAIL":"PASS";return result;
}
