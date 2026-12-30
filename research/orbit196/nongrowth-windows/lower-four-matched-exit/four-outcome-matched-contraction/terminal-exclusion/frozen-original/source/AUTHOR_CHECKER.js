function source262ContractChecks(U,s,a,defs,parent){
 const sd=U.literalDeclaration(s,"same_selected_zero_six_four_outcome_interior"),ad=U.literalDeclaration(a,"literal_same_selected_zero_six_four_outcome_interior"),sb=U.binders(sd.header),ab=U.binders(ad.header),pb=U.binders(parent.header);
 const eq=(x,y)=>JSON.stringify(U.canonicalAst(x))===JSON.stringify(U.canonicalAst(y)),rows=[],add=(name,pass)=>rows.push({name,pass});
 add("exact24 original caller and literal inputs",sb.length===24&&ab.length===24&&pb.length===24);
 for(let i=0;i<24;i++){add("same caller "+sb[i].name,sb[i].name===pb[i].name&&eq(sb[i].type,pb[i].type));add("full literal input "+sb[i].name,sb[i].name===ab[i].name&&eq(U.expand(sb[i].type,defs),ab[i].type));}
 const result=U.parseLean(sd.result);
 add("entire259 result retained as first conjunct",result.k==="op"&&result.op==="∧"&&eq(result.a,U.parseLean(parent.result)));
 add("complete literal result equality",eq(U.expand(result,defs),U.parseLean(ad.result)));
 add("literal exact24 direct application",a.includes("    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit eighteen upperPort"));
 add("new same-guard room conclusion exact",eq(result.b,U.parseLean("P (finish+1)=0 → nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=6 → (((finish+1)+1)+1)+1<W")));
 add("no extra public terminal premise",!sb.some(x=>["terminal","width","uLow","tLow","rLow","further"].includes(x.name)));
 return rows;
}
function source262StructureChecks(s,old,a,delta,source259,peer259,admission228,source228Sha,peer258,source258RepairSha){
 const rows=[],add=(name,pass)=>rows.push({name,pass});
 function blocks(text){const ms=[...text.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return Object.fromEntries(ms.map((m,i)=>{const end=ms[i+1]?.index??text.indexOf("#check",m.index);return[m[1],text.slice(m.index,end<0?text.length:end).trim()];}));}
 const ob=blocks(old),nb=blocks(s),ref=blocks(source259);
 add("current16 declarations unchanged in number",Object.keys(ob).length===16&&Object.keys(nb).length===16);
 for(const[name,text]of Object.entries(ob)){add("prefreeze header exact "+name,text.slice(0,text.indexOf(":="))===nb[name]?.slice(0,nb[name].indexOf(":=")));if(!["terminal_two_rows","terminal_head_cases"].includes(name))add("other prefreeze declaration exact "+name,text===nb[name]);}
 for(const name of ["row_bit","row_high","row_low","row_ng"])add("exact zero-credit row helper "+name,nb[name]===ref[name]);
 add("accepted228 public head-low supplier used",s.includes("have headLow := head_ten_next_three_low_zero P U W L"));
 add("actual head-one uses Foundation growing outer equation",s.includes("next_column_overflow_outer P W hP.1 grow"));
 add("zero-case uses actual Q growth",s.includes("head_eight_cannot_grow (carry Q (L-1)) bit row"));
 add("ten-case uses existing258 global smallness at0",s.includes("same_two_nongrowing_small_ports B (L+1) 0 hB")&&s.includes("exact ports.1.1 bThree"));
 add("actual reflected and symmetry indices derived",s.includes("have indices := terminal_row_indices L n width")&&s.includes("have uSymmetric : U n=U 1"));
 add("no broad omega in generic terminal proof",!/\bomega\b/.test(nb.terminal_low100_zero_or_ten_impossible));
 add("no omega in public composition",!/\bomega\b/.test(nb.same_selected_zero_six_four_outcome_interior));
 add("both finite head chains explicitly normalized",!/\bomega\b/.test(nb.terminal_two_rows)&&!/\bomega\b/.test(nb.terminal_head_cases));
 add("qualified NormalizationBridge call",s.includes("NormalizationBridge.admissible_next Q L hQ"));
 add("source sole259 import",(s.match(/^import .+$/gm)||[]).join("\n")==="import OneEightLow111FourOutcomeMatchedContractionCore");
 add("audit sole262 import",(a.match(/^import .+$/gm)||[]).join("\n")==="import OneEightLow111FourOutcomeTerminalExclusionCore");
 add("exact two source outputs",(s.match(/^#(?:check|print axioms) .+$/gm)||[]).join("\n")==="#check same_selected_zero_six_four_outcome_interior\n#print axioms same_selected_zero_six_four_outcome_interior");
 add("exact two audit outputs",(a.match(/^#(?:check|print axioms) .+$/gm)||[]).join("\n")==="#check literal_same_selected_zero_six_four_outcome_interior\n#print axioms literal_same_selected_zero_six_four_outcome_interior");
 add("no unsafe placeholder or unsupported tactic",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 const source259Sha="cb724494307bda611bcf78eca211e344bbdd4ace";
 add("source259 current source peer binds unchanged parent",peer259.includes(source259Sha));
 add("actual228 admission binds exact supplier source",admission228.includes(source228Sha));
 add("current258repair genuine peer binds exact source",peer258.includes(source258RepairSha));
 let forward=old;for(const g of delta.groups){add("unique exact prefreeze forward "+g.label,forward.split(g.before).length-1===1);forward=forward.replace(g.before,g.after);}add("whole prefreeze forward",forward===s);
 let inverse=s;for(const g of [...delta.groups].reverse()){add("unique exact prefreeze inverse "+g.label,inverse.split(g.after).length-1===1);inverse=inverse.replace(g.after,g.before);}add("whole prefreeze inverse",inverse===old);
 return rows;
}
function source262TwoHeadCells(){
 return[0,10].map(u=>{
  const t1=(u+1)%10+u%10,r1=t1%10+t1%10,uInner=Math.floor((u+1)/10),tInner=Math.floor(t1/10),rInner=Math.floor(r1/10);
  const t0=1+(1+uInner)%10,r0=t0%10+(t0+tInner)%10,q0=r0%10+(r0+rInner)%10;
  return{u,t1,r1,uInner,tInner,rInner,t0,r0,q0,b0_if_growing:q0===12?q0+1-10*Math.floor(q0/10):null,q8_terminal_carries:q0===8?[0,1].map(c=>Math.floor((q0+c)/10)):null};
 });
}
