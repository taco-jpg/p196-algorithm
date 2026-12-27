function reviewTripleNineSmallFollowing(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[];const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 for(const f of input.files)U.exactPin(f.raw,f.pin,f.role);
 const by=r=>input.files.find(f=>f.role===r).raw,src=by("source"),audit=by("audit"),parent=by("helper_parent"),meta=JSON.parse(by("metadata"));
 const name="three_growing_nine_small_following",s=U.signature(src,name),names=["f","a","e","d","L","i","hf","ha","he","hi","hRoom","hFG","hAG","hEG","hFA","hAE","hED","hFPrev","hAPrev","hEPrev","hFLow","hALow","hELow","hFi","hDi","hSmall"];
 ok(JSON.stringify(s.names)===JSON.stringify(names),"exact complete26 callers");
 ok(audit.includes(name+" "+names.join(" ")),"full imported26 application");
 ok(meta.endpoints[0].header===s.header,"whole public statement bound");
 ok(src.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums","Foundation-only import");
 for(const n of["back_bit","growing_balance","column_constraints"])ok(U.decl(src,n)===U.decl(parent,n),"literal helper "+n);
 for(const q of["F","A","E"])ok(src.includes("+9 at h"+q+"Next")&&!src.includes("[Nat.add_assoc] at h"+q+"Next"),"explicit complete next-bound type "+q);
 for(const n of["hFA","hAE","hED"])ok(src.includes("rw ["+n+" i (by omega)]")&&src.includes("rw ["+n+" (i+1) (by omega),hSuccPred]"),"same growing map both positions "+n);
 ok(!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(src.replace(/^#print axioms.*$/gm,"")),"no escape or unbound contradiction tactic");
 const rows=[],inside=x=>0<=x&&x<=18;
 for(let fn=0;fn<=18;fn++)for(let fb2=0;fb2<=1;fb2++)for(let ab2=0;ab2<=1;ab2++)for(let eb2=0;eb2<=1;eb2++){
  const fb1=Math.floor((fn+fb2)/10),fb0=Math.floor((9+fb1)/10),ai=9+fb0,an=fn%10+9+fb1-10*fb0;if(!inside(ai)||!inside(an))continue;
  const al1=Math.floor(ai/10),ab1=Math.floor((an+ab2)/10),ab0=Math.floor((ai+ab1)/10),ei=ai%10+ab0,en=(an+al1)%10+ai+ab1-10*ab0;if(!inside(ei)||!inside(en))continue;
  const el1=Math.floor(ei/10),eb1=Math.floor((en+eb2)/10),eb0=Math.floor((ei+eb1)/10),di=ei%10+8+eb0,dn=(en+el1)%10+ei+eb1-10*eb0;if(di!==9||dn<0||dn>1)continue;
  rows.push({fn,ai,ei,an,en,dn,fb0,fb1,fb2,ab0,ab1,ab2,eb0,eb1,eb2});
 }
 ok(JSON.stringify([...new Set(rows.map(r=>r.fn))].sort((a,b)=>a-b))==="[0,1,9]","exact local following values");
 const contract=r=>r.fn===0?r.ai===9&&r.ei===10&&r.an===9&&r.en===9&&r.dn===r.eb1&&r.fb0===0&&r.ab0===1&&r.ab1===1:r.fn===1?r.ai===9&&r.ei===10&&r.an===10&&r.en===0&&r.dn===1&&r.fb0===0&&r.ab0===1&&r.ab1===1:r.ai===10&&r.ei===1&&r.an===9&&r.en===0&&r.dn===1&&r.fb0===1&&r.ab0===1&&r.ab1===0;
 ok(rows.every(contract),"every local row satisfies complete correlated public return");
 ok([0,1,9].every(n=>rows.some(r=>r.fn===n)),"all three alternatives retained");
 return {schema:"p196-three-growing-nine-small-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:6,findings_detail:["All26 point inputs and three SAME maps are explicit.","The statement is symbolic in i and L.","Only accepted Foundation is imported.","Every successor carry atom is written as i+2 in the proof constraints.","The three branches retain exact A/E/D and reflected correlations.","The local relaxation is supporting data only; native compilation remains pending."],source:H.textPin(src),audit:H.textPin(audit),local_data:{status:"DATA_ONLY",candidate_assignments:152,records:rows},native:0,global_conclusion:false};
}
