function reviewSelected16(I,H,extract){
 const checks=[];function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
 const S=I.sources,D={};for(const[k,s]of Object.entries(S)){ck("source.pin."+k,H.pin(s.text).git_blob===s.pin.git_blob);ck("source.sha."+k,H.pin(s.text).sha256===s.pin.sha256);D[k]=extract(s.text,s.module,s.path,ck);}
 ck("schedule.exact",S.schedule.pin.git_blob==="be5e89b12ea845ca2f24f7ee6cb81d2b38dcecf8");
 ck("composition.exact",S.selected16.pin.git_blob==="52aeedd06a95770e8224dcfc1f129ec3a970f1ac");
 const own=[...D.schedule,...D.selected16],called=[];
 const names={guards:["gateOne","gateTwo"],support:["caps_gate_one","caps_gate_two"],early:["gateThree","caps_gate_three"],row:["projectedInlet","RowFacts","caps_three_column_row_facts","CorrelatedFiveRows"],earlierActual:["caps_preimage171_earlier_codes_excluded"],cover:["CaseFacts","sourcePrefix","targetPrefix","caseCarry","caseLow","caseA","caseD","caseX","caseY"],future:["futureCodeDomain","caps_case_future_code_mem","caps_original_selected220_future_code_cover"],phase27:["caps_phase20_low_twelve_phase27_prefix"],spec:["capsB"],joint:["highCarry"],delta:["extendedCellB"]};
 for(const[k,ns]of Object.entries(names))for(const n of ns){const r=D[k].find(x=>x.name===n);ck("called.exists."+k+"."+n,!!r);called.push(r);}
 for(const r of [...own,...called]){const s=Object.values(S).find(x=>x.module===r.module),i=s.text.indexOf(r.full);ck("interval.start."+r.qualified_name,i>=0&&H.pin(s.text.slice(0,i)).bytes===r.start_byte);ck("interval.end."+r.qualified_name,i>=0&&H.pin(s.text.slice(0,i+r.full.length)).bytes===r.end_byte);ck("type.body."+r.qualified_name,r.type+r.separator+r.body===r.full);ck("full.hash."+r.qualified_name,H.pin(r.full).git_blob===r.full_pin.git_blob);ck("type.hash."+r.qualified_name,H.pin(r.type).git_blob===r.type_pin.git_blob);ck("body.hash."+r.qualified_name,H.pin(r.body).git_blob===r.body_pin.git_blob);}
 const get=(k,n)=>D[k].find(x=>x.name===n),norm=x=>x.replace(/\s+/g," ").trim();
 const bits=get("schedule","packed_code_bits");ck("packed.exact.type",norm(bits.type)==="theorem packed_code_bits (c22 c23 c24 code : Nat) (h22 : c22≤1) (h23 : c23≤1) (h24 : c24≤1) (hcode : code=c22+2*c23+4*c24) : c22=code%2 ∧ c23=(code/2)%2 ∧ c24=(code/4)%2");
 ck("packed.omega.only",norm(bits.body)==="by omega");
 const gates=get("schedule","ActualGates");for(const[d,gate]of [[13,"gateOne"],[14,"gateTwo"],[15,"gateThree"]])ck("actual.gate.depth."+d,gates.body.includes(gate+" required (Q.take "+d+") (highCarry (b+s) Q "+d+")=true"));
 const actual=get("schedule","caps_actual_gates");for(const gate of ["one","two","three"])ck("same.source.gate."+gate,actual.body.includes("caps_gate_"+gate+" width rows hc b hb s hs hw15 required hcarry"));
 const schedule=get("schedule","caps_packed_future_gates");for(const s of [22,23,24]){ck("row.facts."+s,schedule.body.includes("caps_three_column_row_facts width rows hc b hb "+s+" (by decide) 12 hw15"));ck("row.bound."+s,schedule.body.includes("rw [f"+s+".projected_eq]"));ck("row.gate."+s,schedule.body.includes("caps_actual_gates width rows hc b hb "+s+" (by decide) hw15"));}
 ck("bit.order",schedule.body.includes("code.val bound22 bound23 bound24 hcode"));
 ck("schedule.no.later.assumptions",!/\(h27|\(h36/.test(schedule.type));
 const domain=get("selected16","selectedFutureCodeDomain");ck("selected.domain.exact",norm(domain.body)==="if i.val=0 then [2,3,4,5] else futureCodeDomain i");
 const member=get("selected16","caps_case_selected_code_mem");ck("case0.exact.carry.theorem",member.body.includes("caps_preimage171_earlier_codes_excluded\n      width rows hc b hb hw15 facts0 h27 h36"));ck("case0.same.index",member.body.includes("have ieq : i=(0 : Fin 4) := Fin.ext hi"));ck("other.cases.reused",member.body.includes("caps_case_future_code_mem width rows hc b hb hw15 h27 h36 i facts"));for(const s of [22,23,24])ck("member.bound.same.row."+s,member.body.includes("rw [←f"+s+".projected_eq] at b"+s));
 const cur=get("selected16","caps_original_selected16_actual_cover"),prior=get("future","caps_original_selected220_future_code_cover");
 const binder=x=>x.slice(x.indexOf("\n    (width"),x.indexOf(") :\n    15≤width")+1);
 ck("original15.binders.byte.exact",binder(cur.type)===binder(prior.type));
 ck("whole.public.type.only.domain.change",norm(cur.type.replace("caps_original_selected16_actual_cover","caps_original_selected220_future_code_cover").replaceAll("selectedFutureCodeDomain","futureCodeDomain"))===norm(prior.type));
 ck("same.original.call",cur.body.includes("caps_original_selected220_future_code_cover width rows hc b hb hw12\n      h20 hA hB hC hD h18 hN h21 h36 hw15 hV hK hxy"));
 ck("phase27.derived",cur.body.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb (by omega) h20 hA hB hC hD h18 hN h21).1"));
 ck("same.actual.objects.returned",cur.body.includes("refine ⟨i,code,facts,?_,code_eq,correlated⟩"));
 ck("no.closing.rw.hazard",cur.body.includes("rewrite [code_eq]\n  exact member"));
 for(const k of ["schedule","selected16"]){ck("no.proof.escape."+k,!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(S[k].text));ck("implicit.disabled."+k,S[k].text.includes("set_option autoImplicit false"));ck("no.new.module.macro."+k,!/\b(?:macro|elab)\b/.test(S[k].text));}
 const prints={};for(const k of ["schedule","selected16"]){prints[k]=[...S[k].text.matchAll(/^#print axioms (\S+)/gm)].map(x=>S[k].text.match(/^namespace (\S+)/m)[1]+"."+x[1]);}ck("print.count",prints.schedule.length===3&&prints.selected16.length===2);
 return {schema:"p196-selected16-schedule-composition-independent-comparison-v1",status:"SOURCE_MATH_API_PEER_PASS_NATIVE_UNVERIFIED",checks,counts:{checks:checks.length,own:own.length,called:called.length,source_files:Object.keys(S).length,prints:5},own,called,source_files:Object.values(S).map(({text,...s})=>s),prints,qualification:"Independent review applies to be5e and52ae only. Previously authored earlier171 suppliers and existing finite proofs are exact called dependencies, not self-reviewed or native-promoted here."};
}
