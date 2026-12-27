function reviewFiniteRay(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")(),checks=[];
 const ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
 for(const [name,item]of Object.entries(input.artifacts))U.exactPin(item.raw,item.pin,name);
 const s=input.artifacts.source.raw,a=input.artifacts.audit.raw,m=JSON.parse(input.artifacts.metadata.raw),g=U.signature(s,"growing_matched_nine_ray_impossible");
 ck("fourteen exact public names",JSON.stringify(g.names)===JSON.stringify(["m","k","N","i","hm","hk","hGrow","hMap","hi","hM","hK","hLow","hBackM","hBackK"]));
 ck("False conclusion",g.returnType.trim()==="False");
 ck("original exact public header",g.header.trim()===input.statement.trim());
 ck("Foundation-only import",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ck("no proof placeholders",! /\b(sorry|admit|native_decide)\b/.test(s+"\n"+a));
 ck("no new axioms or opaque implementation",! /^\s*(axiom|constant|opaque|unsafe)\b/m.test(s));
 ck("same global map explicit",g.header.includes("∀ r, r < N → nextColumns m N r = k r"));
 ck("all helpers literal",input.helpers.every(h=>s.includes(h)));
 ck("audit imports exact module",a.startsWith("import "+m.module+"\n"));
 ck("audit applies every argument",a.includes(m.module+".growing_matched_nine_ray_impossible "+g.names.join(" ")));
 ck("source metadata exact",JSON.stringify(m.source)===JSON.stringify(H.textPin(s)));
 ck("audit metadata exact",JSON.stringify(m.audit)===JSON.stringify(H.textPin(a)));
 ck("walk preserves both SAME words",s.includes("m (i + n) = 9 ∧ carry m (i + 1 + n) = 0")&&s.includes("backCarry k (N + 1) (i + 1 + n) = 1"));
 ck("strict interior map used",s.includes("hMap (i + 1 + n) hr"));
 ck("finite terminal carry closes",s.includes("have hFinal := (hWalk (N - (i + 1)) (by omega)).2.2.1")&&s.includes("have hTerminal : backCarry m N N = 0"));
 ck("existing walk donor retained",input.artifacts.donor.raw.includes("have hWalk : ∀ n, 7 + n ≤ L"));
 ck("donor is not a new import",!s.match(/^import .*ShortCarryBridge$/m));
 return{schema:"p196-growing-nine-ray-author-review-v1",status:"SOURCE_REVIEW_ONLY_UNCOMPILED",checks,source:H.textPin(s),audit:H.textPin(a),full_arguments:14,mathematical_review:["Initial reflected equations force both next reflected carries1; lowM stays0.","The SAME map is used only at strictly interior indices.","Growing balance identifies K with the bounded M output.","K reflected carry1 forces K9; M<=18 removes the spurious M19 solution.","The next reflected M/K carries stay1 and lowM stays0.","The finite terminal reflected M carry is definitionally0."],donor_reexecution:false,old_DATA_reexecution:false,native:0};
}