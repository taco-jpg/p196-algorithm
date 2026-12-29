function compareM2247LowN437(inputWrapper,U) {
 const observations=[];
 function check(name,fn){try{const v=fn();observations.push({name,pass:v===true,detail:v===true?"exact":v});}catch(e){observations.push({name,pass:false,error:String(e)});}}
 const norm=s=>s.replace(/\s+/g," ").trim(),input=JSON.parse(inputWrapper.body);
 const w=role=>input.pool[input.roles[role]],j=role=>JSON.parse(w(role).body);
 const source=w("source").body,audit=w("audit").body,map=j("map"),manual=j("manual"),first=j("first");
 const D=Function(w("parser").body+";return parseDH16Declaration;")(),A=Function(w("audit_parser").body+";return parseZeroSixteenAudits437;")();
 const names=["m_2247_low_n_ports","m_2247_low_n_parents"],ds=names.map(n=>D(source,n)),as=A(audit);
 const ng=D(source,"nongrowing_2247_ports"),gr=D(source,"growing_2247_ports");
 check("input whole identity",()=>JSON.stringify(U.rawIdentity(U.utf8Encode(inputWrapper.body,33554432)))===JSON.stringify(inputWrapper.record));
 check("all15 complete bodies",()=>Object.keys(input.pool).length===15&&Object.values(input.pool).every(x=>JSON.stringify(U.rawIdentity(U.utf8Encode(x.body,33554432)))===JSON.stringify(x.record)));
 check("exact selected pair",()=>input.roles.source==="2684428a88ce6f656b5feffe1e293248c9ac46e2"&&input.roles.audit==="09294fa3a9997498479577e316fc8b98047f9dfc");
 check("single canonical-provider import",()=>source.startsWith("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n")&&[...source.matchAll(/^import /gm)].length===1&&w("prefix_provider").body.includes("import P196.Foundations.LychrelDigitSums"));
 check("raw5 unchanged phase-free arguments",()=>ds[0].args.join(",")==="q,N,hq,hN,hWord"&&ds[0].header.includes("5 ≤ N"));
 check("canonical12 supplied witness arguments",()=>ds[1].args.join(",")==="n,t,hn,ht,r,m,N,K,hr,hm,hK,hWord"));
 for(let i=0;i<2;i++)check("full imported audit "+names[i],()=>as.length===2&&norm(as[i].header)===norm(ds[i].header)&&norm(as[i].result)===norm(ds[i].result)&&norm(as[i].proof)===norm("by exact "+names[i]+" "+ds[i].args.join(" ")));
 check("full API map",()=>map.interfaces.every((x,i)=>x.name===names[i]&&norm(x.header)===norm(ds[i].header)&&norm(x.result)===norm(ds[i].result)));
 check("nine literal declarations",()=>map.copied_declarations.length===9&&map.copied_declarations.every(x=>D(source,x.name).declaration===x.declaration&&D(input.pool[x.donor.computed_git_blob].body,x.name).declaration===x.declaration));
 const scalars=["scalar_nongrowing_seven","scalar_nongrowing_low_tail","scalar_growing_two_outer","scalar_two_after_eleven","scalar_four_after_zero_nine","scalar_seven_after_four_thirteen","scalar_reflected_windows","scalar_growing_low_tail"];
 check("eight bounded coefficient helpers max5 Nat",()=>scalars.every(n=>{const d=D(source,n),m=/^\(([^:]+): Nat\)/.exec(d.header);return !!m&&m[1].trim().split(/\s+/).length<=5&&d.header.includes("x ≤ 18");}));
 const bits={scalar_nongrowing_seven:["c","b"],scalar_nongrowing_low_tail:["c","b"],scalar_growing_two_outer:["c","b"],scalar_two_after_eleven:["c","b","z"],scalar_four_after_zero_nine:["c","b","z","p"],scalar_seven_after_four_thirteen:["c","b","z","r"],scalar_reflected_windows:["b","z"],scalar_growing_low_tail:["c","b","s"]};
 check("explicit named carry bounds",()=>Object.entries(bits).every(([n,bs])=>bs.every(b=>D(source,n).header.includes(b+" ≤ 1"))));
 check("existing even inverse exact10 interface",()=>D(w("prefix_provider").body,"even_no_overflow_inverse").args.length===10&&map.provider.even_inverse===D(w("prefix_provider").body,"even_no_overflow_inverse").declaration);
 check("three existing even-inverse applications",()=>D(source,"even_nongrowing_ports").proof.includes("DecimalPrefixObstruction.even_no_overflow_inverse")&&[...ng.proof.matchAll(/even_nongrowing_ports/g)].length===3&&["q N 0 1","q N 1 1","q N 2 2"].every(s=>norm(ng.proof).includes(s)));
 check("even reflected-index transport",()=>D(source,"even_nongrowing_ports").proof.includes("N - 1 - i = N - (i + 1)")&&D(source,"even_nongrowing_ports").result.includes("backCarry q N (i + 1) = 0"));
 check("nongrowing common prefix and ports",()=>norm(ng.result).startsWith("q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 3 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 ∧ backCarry q N 4 = 1"));
 check("all four nongrowing tails",()=>[[7,13,1,1],[8,14,1,0],[9,9,0,1],[9,14,1,1]].every(([y,x,c,b])=>norm(ng.result).includes("nextColumns q N 4 = "+y+" ∧ q 4 = "+x+" ∧ carry q 5 = "+c+" ∧ backCarry q N 5 = "+b)));
 check("growing zero and nine initial phases",()=>norm(gr.result).startsWith("q 0 = 11 ∧ carry q 1 = 1")&&[[0,4],[0,13],[9,13]].every(([x,y])=>norm(gr.result).includes("q 1 = "+x+" ∧ q 2 = "+y)));
 check("growing fourth correlated phases",()=>norm(gr.result).includes("q 3 = 3 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0")&&norm(gr.result).includes("q 3 = 12 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1"));
 check("growing fifth formulas and free reflected5",()=>norm(gr.result).includes("q 4 = nextColumns q N 4 - 3 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0")&&norm(gr.result).includes("q 4 = nextColumns q N 4 + 6 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1")&&norm(gr.result).endsWith("backCarry q N 5 ≤ 1"));
 check("both reflected windows passed",()=>gr.proof.includes("hDiv4 hWindowLow hWindowHigh hEq4")&&norm(D(source,"scalar_reflected_windows").result)==="10 * b ≤ x + 1 ∧ x < 10 * (b + 1)");
 check("raw complete two-mode result",()=>norm(ds[0].result)==="(carry q N = 0 ∧ "+norm(ng.result)+") ∨ (carry q N = 1 ∧ "+norm(gr.result)+")");
 check("canonical t1 and exact supplied clocks",()=>ds[1].header.includes("1 ≤ t")&&ds[1].header.includes("Canonical (orbit n (t - 1)) r N")&&ds[1].header.includes("Canonical (orbit n t) m K")&&ds[1].proof.includes("one_step_clock t ht"));
 check("canonical widths and full map",()=>norm(ds[1].result).startsWith("6 ≤ K ∧ 5 ≤ N ∧ nextWidth (columnSum r N) N = K")&&norm(ds[1].result).includes("∀ a, a < K → nextColumns (columnSum r N) N a = columnSum m K a")&&norm(ds[1].result).includes("carry (columnSum r N) N = 0 ∧ N = K")&&norm(ds[1].result).includes("carry (columnSum r N) N = 1 ∧ N + 1 = K"));
 const conv=s=>s.replace(/\bq\b/g,"(columnSum r N)").replaceAll("nextColumns (columnSum r N) N","columnSum m K");
 check("both complete canonical profiles",()=>norm(ds[1].result).includes(norm(conv(ng.result)))&&norm(ds[1].result).includes(norm(conv(gr.result))));
 check("public assemblies solver-free",()=>ds.every(x=>!(/\b(?:omega|native_decide|by_contra)\b/.test(x.proof))));
 function strip(s){let r="",d=0,line=false;for(let i=0;i<s.length;i++){if(line){if(s[i]==="\n"){line=false;r+="\n";}continue;}if(s.slice(i,i+2)==="/-"){d++;i++;continue;}if(d&&s.slice(i,i+2)==="-/"){d--;i++;continue;}if(d)continue;if(s.slice(i,i+2)==="--"){line=true;i++;continue;}r+=s[i];}return r;}
 function balanced(s){const st=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of strip(s)){if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==pairs[c])return false;}return st.length===0;}
 check("whole source/audit delimiters",()=>balanced(source)&&balanced(audit));
 check("no unproved or native placeholders",()=>!(/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(strip(source)+"\n"+strip(audit))));
 check("full axiom queries",()=>names.every(n=>audit.includes("#print axioms "+input.module+"."+n)));
 const inv=j("inverse"),bodies=new Map(inv.bodies.map(x=>[x.record.computed_git_blob,x.body]));
 check("complete creation inverse2/2/2/3",()=>inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.whole_bodies===3&&inv.pairs.every(x=>!x.before.exists&&x.after.exists));
 check("all creation forward/reverse spans",()=>inv.stages.every(st=>{const ps=inv.positions.filter(x=>x.stage===st.stage);return ps.length===1&&ps[0].offset===0&&ps[0].before_text===""&&bodies.get(st.before)===""&&ps[0].after_text===bodies.get(st.after);}));
 check("inverse final selected files",()=>inv.pairs[0].after.record.computed_git_blob===input.roles.source&&inv.pairs[1].after.record.computed_git_blob===input.roles.audit);
 check("first pair and complete manual status",()=>first.source.body===source&&first.audit.body===audit&&manual.topics.length===17&&input.status==="SOURCE_ONLY_UNCOMPILED"&&input.source_changes===0);
 return {schema:"p196-m2247-low-n-source-comparison-v1",input:inputWrapper.record,source:w("source").record,audit:w("audit").record,observations,total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,status:observations.every(x=>x.pass)?"PASS":"FAIL",native:0,inverse_or_rank:0,ancestor_replay:0,qualification:"Bounded source/API/data comparison; no Lean, row search, rank propagation or earlier checker was executed."};
}