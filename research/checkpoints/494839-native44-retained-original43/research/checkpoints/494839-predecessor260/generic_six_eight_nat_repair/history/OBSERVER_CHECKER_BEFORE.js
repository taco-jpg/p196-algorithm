function checkGateRepair(oldApi,newApi,before,after,inverse,originals,H){
const checks=[];const add=(n,p)=>checks.push({name:n,pass:!!p});
add("whole before pin",JSON.stringify(H.pin(before.text))===JSON.stringify(before.pin));
add("whole after pin",JSON.stringify(H.pin(after.text))===JSON.stringify(after.pin));
const reg=inverse.value.regions[0];
add("one region",inverse.value.regions.length===1);
add("whole forward",before.text.replace(reg.before_full,reg.after_full)===after.text);
add("whole reverse",after.text.replace(reg.after_full,reg.before_full)===before.text);
for(const r of oldApi.own){const n=newApi.own.find(x=>x.qualified_name===r.qualified_name&&x.module===r.module);add("type unchanged "+r.name,!!n&&n.type===r.type&&n.type_pin.git_blob===r.type_pin.git_blob);if(r.name!=="eight_gate")add("full unchanged "+r.name,!!n&&n.full===r.full&&n.full_pin.git_blob===r.full_pin.git_blob);}
add("all17 declarations",newApi.own.length===17&&oldApi.own.length===17);
add("called14 byte exact",newApi.called.length===14&&JSON.stringify(newApi.called)===JSON.stringify(oldApi.called));
for(const s of newApi.whole_sources)add("whole source "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
for(const r of [...newApi.own,...newApi.called]){
 const s=newApi.whole_sources.find(x=>x.module===r.module);
 add("source span "+r.qualified_name,!!s&&s.pin.git_blob===r.source.git_blob&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
 add("byte interval "+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
 add("type body assembly "+r.qualified_name,r.type+r.separator+r.body===r.full);
 for(const k of ["full","type","body"])add(k+" pin "+r.qualified_name,H.pin(r[k]).git_blob===r[k+"_pin"].git_blob);
}
const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));
add("imports unchanged",JSON.stringify(lines(before.text,/^import /))===JSON.stringify(lines(after.text,/^import /)));
add("options unchanged",JSON.stringify(lines(before.text,/^set_option /))===JSON.stringify(lines(after.text,/^set_option /)));
add("all12 selectors unchanged",newApi.prints.length===12&&JSON.stringify(newApi.prints)===JSON.stringify(oldApi.prints));
add("actual9d2 whole exact",newApi.whole_sources.find(s=>s.module.endsWith("FourthActual")).pin.git_blob==="9d2f6440e8ac29a22e636735dcaf1e6932278234");
const g=newApi.own.find(r=>r.name==="eight_gate");
for(const s of ["rcases x with ⟨x,hx⟩","rcases a with ⟨a,ha⟩","rcases b with ⟨b,hb⟩","rcases c with ⟨c,hc⟩","rcases d with ⟨d,hd⟩"])add("explicit input "+s,g.body.includes(s));
add("all10 source values",/x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨\s*x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9/.test(g.body));
for(const v of ["a","b","c","d"])add("both "+v+" values",g.body.includes(v+"=0 ∨ "+v+"=1"));
add("closed proof after all input elimination",g.body.includes("rcases dd with rfl | rfl <;>\n    unfold EightProfile <;>\n    decide"));
add("no admission or extra evaluation",!/^\s*(sorry|admit|axiom)\b/m.test(after.text)&&!/#eval|native_decide/.test(after.text));
const result=JSON.parse(originals["RESULT.json"].text);
add("failed source exact",originals["SOURCE.lean.txt"].pin.git_blob===before.pin.git_blob&&result.source.git_blob===before.pin.git_blob);
add("one consumed failed original",result.status==="FAILURE"&&result.compiler_invocations===1&&result.returncode===1);
add("no accepted partial module",result.object===null&&result.adoptable_object===false&&result.standard_axioms_only===false);
add("stdout pinned",result.stdout.git_blob===originals["STDOUT.txt"].pin.git_blob&&H.pin(originals["STDOUT.txt"].text).git_blob===result.stdout.git_blob);
add("stderr pinned",result.stderr.git_blob===originals["STDERR.txt"].pin.git_blob&&H.pin(originals["STDERR.txt"].text).git_blob===result.stderr.git_blob);
add("first six audit outputs clean",result.printed_axioms.slice(0,6).every(x=>!x.axioms.includes("sorryAx")));
add("eight gate rejected",result.printed_axioms.find(x=>x.declaration.endsWith(".eight_gate")).axioms.includes("sorryAx"));
add("observed free proof variables",originals["STDOUT.txt"].text.includes("expected type must not contain free variables")&&originals["STDOUT.txt"].text.includes("↑⟨0, hx⟩"));
add("explicit Nat goal inserted",g.body.includes("  change x+a≤9 →\\n    let p := 2*x+a\\n    let q := (p+1)%10+7+(p+b)/10\\n    let r := q%10+(q+c)%10\\n    let t := (r+1)%10+7+(r+d)/10\\n    (q+c)/10=1 →\\n    (t=9 ∨ t=10 ∨ t=14) →\\n    EightProfile x a c p q r t".replace(/\\\\n/g,"\\n")));
add("whole body changes only Nat goal",after.text.replace("  change x+a≤9 →\\n    let p := 2*x+a\\n    let q := (p+1)%10+7+(p+b)/10\\n    let r := q%10+(q+c)%10\\n    let t := (r+1)%10+7+(r+d)/10\\n    (q+c)/10=1 →\\n    (t=9 ∨ t=10 ∨ t=14) →\\n    EightProfile x a c p q r t\\n".replace(/\\\\n/g,"\\n"),"")===before.text);
return {schema:"six-eight-fin-projection-repair-static-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,no_finite_gate_execution:true,no_query_or_predicate_replay:true,no_native_invocation:true};
}
