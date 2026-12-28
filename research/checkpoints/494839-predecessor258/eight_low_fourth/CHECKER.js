function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>w.source_text.match(/^namespace (.+)$/m)[1]+"."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"phase5-eight-low-fourth-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}
function checkEightLowFourth(api,H,reuse){
 const result=checkProfile(api,H),alg=api.whole_sources.find(x=>x.module.endsWith(".Terminal5EightLowFourthAlgebra")),act=api.whole_sources.find(x=>x.module.endsWith(".Terminal5EightLowFourthActual"));
 const checks=[
 ["fourth5-actual-exclusion",act.source_text.includes("theorem caps_phase5_71085_excluded")],
 ["fourth1-actual-inlet",act.source_text.includes("theorem caps_phase5_71081_inlet_one")],
 ["three-same-actual-edges",[6,7,8].every(s=>act.source_text.includes("edgeB width (base+"+s+")"))],
 ["source-cut7-recurrence",act.source_text.includes("(rec7.symm.trans cut7)")],
 ["target-cut9-recurrence",act.source_text.includes("(rec9.symm.trans cut9)")],
 ["middle-cut8-recurrence",act.source_text.includes("rw [ld8,hd8,lo8,cell8,rec8] at c8")],
 ["actual-phase8-crop",act.source_text.includes("moving_cell width (base+8) _ _ e8 g8 m8 3 i4")],
 ["width4-retained",act.source_text.includes("width_four_excluded rows hc base hb q8fixed")],
 ["three-genuine-tail-values",[14,2,8].every(t=>act.source_text.includes("have bad : (1 : Nat)="+t+" := tail"))],
 ["symbolic-bound-twelve-to-six",alg.source_text.includes("(hv : v≤12)")&&alg.source_text.includes("u≤6")],
 ["no-finite-diagnostic",!alg.source_text.includes("Fin ")&&!act.source_text.includes("Fin ")],
 ["remaining-seven-values",act.source_text.includes("x=1 ∨ x=2 ∨ x=3 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9")]
 ];
 for(const h of reuse){const r=api.own.find(x=>x.module===act.module&&x.name===h.name);checks.push(["reused-helper:"+h.name,!!r&&r.full===h.text]);}
 for(const [id,pass] of checks)result.checks.push({id,pass});
 result.passed=result.checks.filter(x=>x.pass).length;result.failed=result.checks.filter(x=>!x.pass).length;result.status=result.failed?"FAIL":"PASS";return result;
}
