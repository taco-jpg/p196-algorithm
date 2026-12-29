function compareLEightGrowingM437(inputWrapper,U) {
 const observations=[];
 function observe(name,fn){try{const detail=fn();observations.push({name,pass:detail===true,detail:detail===true?"exact":detail});}catch(e){observations.push({name,pass:false,error:String(e)});}}
 const norm=s=>s.replace(/\s+/g," ").trim();
 const input=JSON.parse(inputWrapper.body),w=role=>input.pool[input.roles[role]],j=role=>JSON.parse(w(role).body);
 const source=w("source").body,audit=w("audit").body,map=j("map"),manual=j("manual");
 const D=Function(w("parser").body+";return parseDH16Declaration;")();
 const A=Function(w("audit_parser").body+";return parseZeroSixteenAudits437;")();
 const names=["growing_l_4489_fifth_le_eleven","l_eight_growing_m_ports","l_eight_prefixes_growing_m_parents","growing_zero_second_regression"];
 const arities=[6,6,12,0],decls=names.map(n=>D(source,n)),audits=A(audit);
 observe("complete input identity",()=>JSON.stringify(U.rawIdentity(U.utf8Encode(inputWrapper.body,33554432)))===JSON.stringify(inputWrapper.record));
 observe("all17 complete role bodies",()=>Object.keys(input.pool).length===17 && Object.values(input.pool).every(x=>JSON.stringify(U.rawIdentity(U.utf8Encode(x.body,33554432)))===JSON.stringify(x.record)));
 observe("fixed selected pair",()=>input.roles.source==="1a15f0d71c3c8b630bcfba84c22e669762b29a02"&&input.roles.audit==="58cf95a78cc4393e00d703c0d7995a4ad0c3951e");
 observe("canonical provider import",()=>source.startsWith("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n")&&w("prefix_provider").body.includes("import P196.Foundations.LychrelDigitSums")&&input.roles.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2");
 observe("only one source import",()=>[...source.matchAll(/^import /gm)].length===1);
 for(let i=0;i<names.length;i++){
  observe("full arity "+names[i],()=>decls[i].args.length===arities[i]);
  observe("literal full audit "+names[i],()=>audits.length===4&&norm(audits[i].header)===norm(decls[i].header)&&norm(audits[i].result)===norm(decls[i].result)&&norm(audits[i].proof)===norm("by exact "+names[i]+(decls[i].args.length?" "+decls[i].args.join(" "):"")));
 }
 observe("map public interfaces",()=>map.interfaces.every((x,i)=>x.name===names[i]&&norm(x.header)===norm(decls[i].header)&&norm(x.result)===norm(decls[i].result)));
 observe("public solver-free assemblies",()=>decls.every(d=>!(/\b(?:omega|native_decide|by_contra)\b/.test(d.proof))));
 observe("six literal helper copies",()=>map.donors.length===6&&map.donors.every(x=>D(source,x.name).declaration===D(w("donor").body,x.name).declaration&&x.declaration===D(source,x.name).declaration));
 const scalarNames=["scalar_growing_four_outer","scalar_four_after_thirteen","scalar_eight_after_zero_nine","scalar_nine_after_eight_seventeen","scalar_fourteen_after_eight_seventeen","scalar_after_one_ten_le_eleven","scalar_high_not_le_eleven","scalar_fourteen_after_six_fifteen","scalar_sixteen_after_six_fifteen","scalar_high_after_six_fifteen","scalar_width_six","regression_index_cases","regression_no_center"];
 observe("all13 isolated helpers max5 Nat",()=>scalarNames.every(n=>{const d=D(source,n),g=/^\(([^:]+): Nat\)/.exec(d.header);return !!g&&g[1].trim().split(/\s+/).length<=5;}));
 observe("all predecessor coefficient bounds",()=>scalarNames.filter(n=>/\(x(?:\s|:)|\(u x /.test(D(source,n).header)).every(n=>D(source,n).header.includes("x ≤ 18")));
 const bits={scalar_growing_four_outer:["c","b"],scalar_four_after_thirteen:["c","b","z"],scalar_eight_after_zero_nine:["c","b","z","p"],scalar_nine_after_eight_seventeen:["c","b","z","r"],scalar_fourteen_after_eight_seventeen:["c","b","z","r"],scalar_after_one_ten_le_eleven:["c","b","s"],scalar_fourteen_after_six_fifteen:["c","b","z","s"],scalar_sixteen_after_six_fifteen:["c","b","z","s"],scalar_high_after_six_fifteen:["c","b","s"]};
 observe("all named carry bounds",()=>Object.entries(bits).every(([name,bs])=>bs.every(b=>D(source,name).header.includes(b+" ≤ 1"))));
 observe("raw bound has no fifth selector",()=>decls[0].args.join(",")==="q,N,hq,hN,hGrow,hWord"&&norm(decls[0].result)==="nextColumns q N 4 ≤ 11"&&!decls[0].header.includes("nextColumns q N 4")&&decls[0].header.includes("5 ≤ N"));
 observe("three initial phases retained",()=>[["q 1 = 0","q 2 = 8"],["q 1 = 0","q 2 = 17"],["q 1 = 9","q 2 = 17"]].every(([a,b])=>norm(decls[1].result).includes(a+" ∧ "+b)));
 observe("both tail14 phases and free endpoint",()=>norm(decls[1].result).includes("q 3 = 6 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0")&&norm(decls[1].result).includes("q 3 = 15 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1")&&norm(decls[1].result).includes("q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0")&&norm(decls[1].result).includes("q 4 = 17 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1")&&decls[1].result.includes("backCarry q N 5 ≤ 1"));
 observe("tail16 complete ports",()=>norm(decls[1].result).includes("nextColumns q N 4 = 16 ∧ q 3 = 6 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧ backCarry q N 3 = 0 ∧ backCarry q N 4 = 1 ∧ backCarry q N 5 = 1"));
 observe("canonical clock and growth conditional",()=>decls[2].args.join(",")==="n,t,hn,ht,m,l,Q,K,hm,hl,hK,hWord"&&decls[2].header.includes("1 ≤ t")&&norm(decls[2].result).includes("carry (columnSum m Q) Q = 1 → Q + 1 = K"));
 observe("canonical full map and exact raw transport",()=>norm(decls[2].result).includes("∀ a, a < K → nextColumns (columnSum m Q) Q a = columnSum l K a")&&norm(decls[2].result).includes(norm(decls[1].result.replace(/\bq\b/g,"(columnSum m Q)").replace(/\bN\b/g,"Q").replaceAll("nextColumns (columnSum m Q) Q","columnSum l K"))));
 observe("raw boundary domains",()=>decls[0].header.includes("5 ≤ N")&&decls[1].header.includes("5 ≤ N")&&norm(decls[2].result).startsWith("6 ≤ K ∧ 5 ≤ Q"));
 observe("fixed width10 regression",()=>norm(decls[3].result).includes("| 0 => 13 | 1 => 0 | 2 => 8 | 3 => 6 | 4 => 8 | 5 => 8 | 6 => 6 | 7 => 8 | 8 => 0 | 9 => 13 | _ => 0")&&norm(decls[3].result).includes("Admissible 10 q ∧ carry q 10 = 1 ∧ q 1 = 0")&&norm(decls[3].result).endsWith("nextColumns q 10 4 = 14"));
 function strip(s){let r="",depth=0,line=false;for(let i=0;i<s.length;i++){if(line){if(s[i]==="\n"){line=false;r+="\n";}continue;}if(s.slice(i,i+2)==="/-"){depth++;i++;continue;}if(depth&&s.slice(i,i+2)==="-/"){depth--;i++;continue;}if(depth)continue;if(s.slice(i,i+2)==="--"){line=true;i++;continue;}r+=s[i];}return r;}
 function balanced(s){const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of strip(s)){if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;}
 observe("complete source and audit delimiters",()=>balanced(source)&&balanced(audit));
 observe("no unproved/code-execution placeholders",()=>!(/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(strip(source)+"\n"+strip(audit))));
 observe("all four full axiom-query targets",()=>names.every(n=>audit.includes("#print axioms "+input.module+"."+n)));
 const inv=j("inverse"),bodyMap=new Map(inv.bodies.map(x=>[x.record.computed_git_blob,x.body]));
 function apply(s,ps){for(const x of [...ps].sort((a,b)=>b.offset-a.offset)){if(s.slice(x.offset,x.offset+x.before_text.length)!==x.before_text)throw Error("inverse span");s=s.slice(0,x.offset)+x.after_text+s.slice(x.offset+x.before_text.length);}return s;}
 observe("complete creation/layout inverse shape",()=>inv.counts.pairs===2&&inv.counts.stages===4&&inv.counts.positions===5&&inv.counts.whole_bodies===5&&inv.pairs.every(x=>x.before.exists===false&&x.after.exists===true));
 observe("all forward/reverse text stages",()=>inv.stages.every(st=>{const ps=inv.positions.filter(x=>x.stage===st.stage),old=bodyMap.get(st.before),now=bodyMap.get(st.after);if(apply(old,ps)!==now)return false;let delta=0;const rev=[...ps].sort((a,b)=>a.offset-b.offset).map(x=>{const v={offset:x.offset+delta,before_text:x.after_text,after_text:x.before_text};delta+=x.after_text.length-x.before_text.length;return v;});return apply(now,rev)===old;}));
 observe("selected pair equals inverse finals",()=>inv.pairs[0].after.record.computed_git_blob===input.roles.source&&inv.pairs[1].after.record.computed_git_blob===input.roles.audit);
 observe("layout refinement changes no proof tokens",()=>norm(w("initial_source").body)===norm(source)&&norm(w("initial_audit").body)===norm(audit));
 observe("complete manual/interface status",()=>manual.topics.length===19&&manual.helper_assessments.length===13&&input.assurance_boundary.native==="Not invoked; new module uncompiled."&&map.classification.necessary_only===true);
 return {schema:"p196-l-eight-growing-m-author-comparison-v1",input:inputWrapper.record,source:w("source").record,audit:w("audit").record,observations,total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,status:observations.every(x=>x.pass)?"PASS":"FAIL",native:0,inverse_or_rank_calculations:0,ancestor_replay:0,qualification:"Bounded source/data/API observations; Lean proof checking and regression execution are not performed."};
}