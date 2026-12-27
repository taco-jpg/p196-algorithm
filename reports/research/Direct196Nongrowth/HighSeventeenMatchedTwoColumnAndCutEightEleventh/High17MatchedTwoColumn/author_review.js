function reviewHigh17MatchedTwoColumn(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[];const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 for(const x of input.files)U.exactPin(x.raw,x.pin,x.role);
 const by=role=>input.files.find(x=>x.role===role).raw;
 const src=by("source"),audit=by("audit"),meta=JSON.parse(by("metadata")),prior=by("helper_parent"),data=JSON.parse(by("local_data"));
 const name="high_seventeen_double_zero_matched_two_column",s=U.signature(src,name);
 const names=["m","k","j","c","b","f","N","i","hm","hk","hj","hc","hb","hi","hRoom","hMG","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF","hMPrev","hLow","hBack","hF","hNext"];
 ok(JSON.stringify(s.names)===JSON.stringify(names),"complete original thirty inputs");
 ok(meta.endpoints[0].header===s.header,"whole public header metadata");
 ok(audit.includes(name+" "+names.join(" ")),"fully applied imported30 audit");
 ok(JSON.stringify(src.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),"Foundation-only context");
 ok(!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(src.replace(/^#print axioms.*$/gm,"")),"no proof escape or unbound contradiction tactic");
 for(const n of["back_bit","growing_balance","nongrowing_balance"])ok(U.decl(src,n)===U.decl(prior,n),"literal private "+n);
 for(const n of["hMNext","hKNext","hJNext","hCNext","hBNext"])ok(src.includes("+9 at "+n)&&!src.includes("[Nat.add_assoc] at "+n),"complete explicit next-column constraint "+n);
 for(const n of["hKJ","hJC","hCB","hBF"]){ok(src.includes("rw ["+n+" i (by omega)]"),"same map at i "+n);ok(src.includes("rw ["+n+" (i+1) (by omega)]"),"same map at i+1 "+n);}
 ok(src.includes("rw [hMK i (by omega)]")&&src.includes("rw [hMK (i+1) hRoom,hSuccPred]"),"same growing map both columns");
 ok(src.includes("k i=9 ∨ k i=12 ∨ k i=13 ∨ k i=14"),"all four intermediate K cases retained");
 ok(src.includes("(k i=14 → m i=8 ∨ m i=17)"),"new fourteen case not discarded");
 ok(s.binderText.includes("m (i-1)=6 ∨ m (i-1)=15"),"both older phases retained");
 ok(s.returnType.startsWith("f (i+1)=9 ∧"),"next eighteen is excluded only in the stated matched domain");
 const fixed=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const a=r=>fixed(r.k,[13,8])&&fixed(r.j,[6,18])&&fixed(r.c,[14,16])&&[7,16].includes(r.mi)&&[1,10].includes(r.mn)&&fixed(r.lowNext,[1,0,1,1])&&fixed(r.backNext,[0,1,1,1])&&fixed(r.backSecond,[1,0,1,0]);
 const b=r=>fixed(r.k,[14,13])&&fixed(r.j,[9,8])&&fixed(r.c,[9,17])&&[8,17].includes(r.mi)&&[5,14].includes(r.mn)&&fixed(r.lowNext,[1,1,0,1])&&fixed(r.backNext,[1,0,1,1])&&fixed(r.backSecond,[1,0,0,0]);
 ok(data.status==="DATA_ONLY"&&data.rows.length===32,"preserved bounded local data qualified");
 ok(data.rows.every(r=>fixed(r.f,[0,9])&&fixed(r.b,[9,14])&&(a(r)||b(r))),"every preserved local row matches the full branch contract");
 ok(data.rows.some(a)&&data.rows.some(b),"both result branches remain nonempty in the relaxation");
 ok(data.rows.some(r=>r.mp===6)&&data.rows.some(r=>r.mp===15),"both original M phases remain in the relaxation");
 ok(!src.includes("decide"),"symbolic Lean equations rather than generated lookup proof");
 return {schema:"p196-high17-matched-two-column-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:7,findings_detail:["All thirty original physical inputs are explicit.","Both adjacent positions use the same five maps and clocks.","All four intermediate K values are considered, including14.","The following F18 value is excluded using the older growing relation.","Two exact correlated branches remain.","The local32 records are supporting data only; no finite or actual word is asserted.","All mathematical claims still require native Lean compilation."],source:H.textPin(src),audit:H.textPin(audit),local_record_count:data.rows.length,local_branch_counts:{thirteen:data.rows.filter(a).length,fourteen:data.rows.filter(b).length},native:0,global_conclusion:false};
}
