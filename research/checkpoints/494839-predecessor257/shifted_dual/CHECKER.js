function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>w.source_text.match(/^namespace (.+)$/m)[1]+"."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"phase5-six-four-dual-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}
function checkSixFourDual(api,H,reuse){
 const result=checkProfile(api,H),generic=api.whole_sources.find(x=>x.module.endsWith(".ShiftedColumnDualTrap")),act=api.whole_sources.find(x=>x.module.endsWith(".Terminal5SixFourDualExcluded"));
 const checks=[
 ["same-shifted-state",generic.source_text.includes("open ShiftedColumnTrap")&&!generic.source_text.includes("def actualState")],
 ["accepted-dual-propagator",generic.source_text.includes("column_dual_trap")],
 ["source-exit-equality",generic.source_text.includes("endB.trans exitB.symm")],
 ["nonmoving-target-cut",generic.source_text.includes("highCarryAt C (scalarCarry ((t+1)%240)) i=0")],
 ["same-actual-ports",act.source_text.includes("(ba.symm.trans b0) (ca.symm.trans c0)")],
 ["three-real-bases",[6,86,166].every(t=>act.source_text.includes("shifted_no_dual_trap width "+t))],
 ["width-four",act.source_text.includes("(hw : 4≤width)")],
 ["reduced-four-values",act.source_text.includes("x=0 ∨ x=1 ∨ x=5 ∨ x=6")],
 ["no-new-finite-query",!generic.source_text.includes("Fin 2")&&!act.source_text.includes("Fin 2")]
 ];
 for(const h of reuse){const r=api.own.find(x=>x.module===generic.module&&x.name===h.name);checks.push(["reused-helper:"+h.name,!!r&&r.full===h.text&&JSON.stringify(r.full_pin)===JSON.stringify(h.pin)]);}
 for(const [id,pass] of checks)result.checks.push({id,pass});
 result.passed=result.checks.filter(x=>x.pass).length;result.failed=result.checks.filter(x=>!x.pass).length;result.status=result.failed?"FAIL":"PASS";return result;
}
