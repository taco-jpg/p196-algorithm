function checkEightSixFifth(api,helperReuse,H){
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});
 add("own29",api.own.length===29);add("called23",api.called.length===23);add("whole9",api.whole_sources.length===9);add("prints9",api.prints.length===9);
 for(const s of api.whole_sources)add("whole source "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called]){
  const s=api.whole_sources.find(s=>s.module===r.module);
  add("source identity "+r.qualified_name,!!s&&s.pin.git_blob===r.source.git_blob);
  add("source span "+r.qualified_name,!!s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  add("UTF8 span "+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  add("type/body assembly "+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of["full","type","body"])add(k+" hash "+r.qualified_name,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 for(const p of api.prints)add("audit name "+p.selector,api.own.some(r=>r.module===p.module&&r.qualified_name===p.selector));
 const a=api.whole_sources.find(s=>s.module==="P196.W20ScalarT240.Terminal5EightSixFifthAlgebra").source_text;
 const b=api.whole_sources.find(s=>s.module==="P196.W20ScalarT240.Terminal5EightSixFifthActual").source_text;
 add("Std-only pure source",a.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import Std");
 add("exact two Actual imports",b.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.W20ScalarT240.Terminal5EightSixFifthAlgebra\nimport P196.W20ScalarT240.Terminal5SixEightFourthActual");
 for(const s of[a,b])add("no admission/native evaluation",!/^\s*(sorry|admit|axiom)\b/m.test(s)&&!/#eval|native_decide/.test(s));
 add("coefficient alternatives exact",a.includes("(x=0 ∧ u=a ∧ v=3+a) ∨")&&a.includes("(x=6 ∧ u=12+a ∧ v=6+a)"));
 add("input profile retains actual second inlet",a.includes("(x=4 ∧ a=1 ∧ u=9 ∧ v=2+b)"));
 add("three zero cuts explicit",a.includes("(cut5 : (x+a)/10=0) (cut7 : (v+c)/10=0) (cut9 : (p+e)/10=0)"));
 add("true moving coefficient formula",a.includes("(fp : p=w%10+2+(w+d)/10)"));
 add("finite quotient bounds explicit",a.includes("have q0b : (u+1)/10≤1")&&a.includes("have q1b : (u+b)/10≤1"));
 const main=api.own.find(r=>r.name==="caps_phase5_71086_fifth_profile");
 add("same caps/base width5 contract",main.type.includes("(hc : capsB width rows=true)")&&main.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")&&main.type.includes("(hw : 5≤width)"));
 add("exact entry",main.type.includes("(hentry : (rows.getD (base+5) []).take 4=[7,10,8,6])"));
 add("actual H5cut5",main.type.includes("(highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 5)"));
 add("actual H6cut5",main.type.includes("(highCarryAt (rows.getD (base+6) []) (scalarCarry (base+6)) 5)"));
 add("actual Q6 and Q7 fifths",main.type.includes("((rows.getD (base+6) []).getD 4 0) ((rows.getD (base+7) []).getD 4 0)"));
 add("generic profile same exact branch",main.body.includes("caps_phase5_six_eight_fourth_profile width rows hc base hb hw4 8 6"));
 add("same actual carry equalities used",main.body.includes("(aa.symm.trans a0) (ca.symm.trans c0) (ea.symm.trans e0)"));
 add("phase8 crop index",b.includes("moving_cell width (base+8) _ _ e8 g8 m8 3 i4"));
 add("edge recurrence joins",b.includes("(rec5.symm.trans cut5) (rec7.symm.trans cut7) (rec9.symm.trans cut9)"));
 add("physical low port sequence",b.includes("(norm [7,10,8,6] l).2=0")&&b.includes("(norm [15,0,17,12] l).2=1")&&b.includes("(norm [10,6,8,11] l).2=1")&&b.includes("(norm [1,13,17,2] l).2=0"));
 add("helper reuse11",helperReuse.records.length===11);
 for(const r of helperReuse.records)add("helper full exact "+r.name,api.own.some(x=>x.name===r.name&&x.full_pin.git_blob===r.full_pin.git_blob));
 const generic=api.whole_sources.find(s=>s.module.endsWith("SixEightFourthActual"));add("current accepted generic8eec",generic.pin.git_blob==="8eec0fa71c5fd6459853279b8ba18e9cd68490bb");
 return{schema:"eight-six-fifth-static-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,no_mathematical_predicate_execution:true,no_native_invocation:true,no_query_or_graph_replay:true};
}
