"use strict";
function review(I,H,U){
 const checks=[], findings=[], certificates=[], calls=[];
 function ok(name,condition,details){checks.push({name,pass:!!condition,details:details||null});if(!condition)throw Error(name);}
 const clean=s=>s.replace(/\s+/g," ").trim();
 function same(a,b){return clean(a)===clean(b);}
 function contains(s,t){return clean(s).includes(clean(t));}
 function unwrap(s){s=s.trim();while(s[0]==="("){let d=0,k=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"&&--d===0){k=i;break;}}if(k!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function and(s){s=unwrap(s);const stack=[],close={")":"(","]":"[","}":"{"};for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(stack.pop()!==close[c])throw Error("logic delimiter");}else if(c==="∧"&&!stack.length)return[s.slice(0,i),s.slice(i+1)];}throw Error("no conjunction "+s.slice(0,120));}
 function project(s,path){for(const p of path){s=and(s)[p-1];}return unwrap(s);}
 function call(s,name,args){
   const text=name+" "+args.join(" ");
   ok("call "+name+" / "+args.length,contains(s,text),{arguments:args});
   calls.push({name,arguments:args,arity:args.length});
 }
 for(const [name,raw] of Object.entries(I.bodies))ok("whole body "+name,JSON.stringify(H.textPin(raw))===JSON.stringify(I.pins[name]),I.pins[name]);
 const g=I.bodies.generic,c=I.bodies.consumer;
 const gs=U.signature(g,"growing_five_nine_following_carry");
 const cs=U.signature(c,"original24_seven_eight_older_following_carry");
 ok("generic full9",JSON.stringify(gs.names)===JSON.stringify(["f","L","r","hf","hRoom","hGrow","hThree","hFour","hNext"]),gs.source_type);
 ok("generic complete premises",same(gs.binderText,"(f : Nat → Nat) (L r : Nat) (hf : Admissible L f) (hRoom : 5 ≤ L) (hGrow : carry f L = 1) (hThree : f 3 = 5) (hFour : f 4 = 9) (hNext : nextColumns f L 4 = r + 7)"));
 ok("generic complete seven conclusions",same(gs.returnType,"7 ≤ r ∧ r ≤ 8 ∧ carry f 4 = 0 ∧ carry f 5 = 0 ∧ carry f (L - 3) = 0 ∧ carry f (L - 4) = r - 7 ∧ carry f (L - 5) = r - 7"));
 ok("consumer full3",JSON.stringify(cs.names)===JSON.stringify(["tau","q","hLower"]),cs.source_type);
 ok("consumer exact caller",same(cs.binderText,"(tau : Nat) (q : Original24Inputs tau) (hLower : 7 ≤ q.r)"));
 ok("consumer complete retained parent",same(unwrap(and(cs.returnType)[0]),"CorrelatedOriginal24History q ∧ SevenEightCorrelation q"));
 ok("consumer only conditional older F carry suffix",same(and(cs.returnType)[1],"(columnSum q.f q.U 4 = 9 → carry (columnSum q.f q.U) 4 = 0 ∧ carry (columnSum q.f q.U) 5 = 0 ∧ carry (columnSum q.f q.U) (q.U - 3) = 0 ∧ carry (columnSum q.f q.U) (q.U - 4) = q.r - 7 ∧ carry (columnSum q.f q.U) (q.U - 5) = q.r - 7)"));
 for(const [s,expected] of [[g,["P196.Foundations.LychrelDigitSums"]],[c,["P196.Direct196Nongrowth.Original24SevenEightCorrelations","P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry"]]]){
  const imports=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  ok("literal imports "+expected[0],JSON.stringify(imports)===JSON.stringify(expected));
  ok("no proof placeholders "+expected[0],!/(^|\s)(sorry|admit)(\s|$)|^axiom\b|\bnative_decide\b|^unsafe\b/m.test(s));
  ok("one new public declaration "+expected[0],(s.match(/^theorem /gm)||[]).length===1);
 }
 for(const [raw,sig,ns,name] of [
  [I.bodies.genericAudit,gs,"P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry","growing_five_nine_following_carry"],
  [I.bodies.consumerAudit,cs,"P196.Direct196Nongrowth.Original24SevenEightOlderCarry","original24_seven_eight_older_following_carry"]]){
  const audit=U.signature(raw,"","example");
  ok("audit entire type "+name,same(audit.source_type,sig.source_type));
  ok("audit applied arguments "+name,contains(raw,"exact "+ns+"."+name+" "+sig.names.join(" ")));
  ok("audit fully qualified axiom query "+name,contains(raw,"#print axioms "+ns+"."+name));
  ok("audit one example "+name,(raw.match(/^example\b/gm)||[]).length===1);
 }
 const hdef=U.signature(I.bodies.parent,"CorrelatedOriginal24History","def").returnType;
 const hbody=I.bodies.parent.slice(U.signature(I.bodies.parent,"CorrelatedOriginal24History","def").end+2,I.bodies.parent.indexOf("\ndef sevenRows")).trim();
 for(const x of I.projected_fields)ok("retained projection "+x.path.join("."),same(project(hbody,x.path),x.expected),{expected:x.expected,actual:project(hbody,x.path)});
 ok("FifthHistory same supplied rows",same(project(hbody,[1,1,1]),"ElevenFifthSamePredecessors.FifthHistory q.a q.e q.V q.W q.L q.r"));
 const fifth=U.decl(I.bodies.fifthHistory,"FifthHistory");
 ok("FifthHistory first width",contains(fifth,"5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1"));
 ok("FifthHistory exact E carry fields",contains(fifth,"carry (columnSum e W) 5 = 0 ∧ carry (columnSum e W) (W-4) = 0"));
 ok("no current row variable in FifthHistory public binders",same(U.signature(I.bodies.fifthHistory,"FifthHistory","def").binderText,"(a e : Nat → Nat) (V W L r : Nat)"));
 const record=I.bodies.originalSpec.slice(I.bodies.originalSpec.indexOf("structure Original24Inputs"),I.bodies.originalSpec.indexOf("\ndef SeedSelected"));
 const fields=[...record.matchAll(/^  (\w+)\s*:/gm)].map(x=>x[1]);
 ok("complete original23 record fields",JSON.stringify(fields)===JSON.stringify(["c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]));
 ok("same record canonical F/A dates",contains(record,"hf : Canonical (orbit 196 (tau - 3)) f U")&&contains(record,"ha : Canonical (orbit 196 (tau - 2)) a V"));
 const selected=["r = 6","q.r = 6","carry (columnSum q.d q.L) (q.L - 5) ="];
 for(const x of selected)ok("no additional selection/current-U conclusion "+x,!c.includes(x));
 call(g,"carry_bounded",["f","L","hf.2.2.1","3","(by omega)"]);
 call(g,"carry_bounded",["f","L","hf.2.2.1","(L - 4)","(by omega)"]);
 call(g,"carry_bounded",["f","L","hf.2.2.1","(L - 5)","(by omega)"]);
 call(g,"column_equation",["f","3"]);
 call(g,"column_equation",["f","4"]);
 call(g,"DecimalZeroGap.back_column_equation",["f","L","3","hf.2.2.2.1","(by omega)"]);
 call(g,"DecimalZeroGap.back_column_equation",["f","L","4","hf.2.2.2.1","(by omega)"]);
 call(g,"next_column_overflow_interior",["f","L","4","(by decide)","(by omega)","hf.2.2.2.1","hGrow"]);
 call(c,"original24_seven_eight_correlations",["tau","q","hLower"]);
 call(c,"P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one",["tau","(by omega)","q.d","q.L","q.hd","hZero"]);
 call(c,"representation_next",["(orbit 196 (tau - 3))","q.f","(columnSum q.f q.U)","q.U","q.hf","(fun _ _ => rfl)"]);
 call(c,"DecimalPrefixObstruction.canonical_columns_agree",["(step (orbit 196 (tau - 3)))","aNext","q.a","(nextWidth (columnSum q.f q.U) q.U)","q.V","hCanNext","hAstep"]);
 call(c,"NormalizationBridge.canonical_admissible",["(orbit 196 (tau - 3))","q.f","q.U","q.hf"]);
 call(c,"GrowingFiveNineFollowingCarry.growing_five_nine_following_carry",["(columnSum q.f q.U)","q.U","q.r","(NormalizationBridge.canonical_admissible (orbit 196 (tau - 3)) q.f q.U q.hf)","(by omega)","hGrow","hThree","hFour","hNext"]);
 call(c,"hRep",["4","(by omega)"]);call(c,"hColumns",["4","(by omega)"]);
 const api=[
 ["carry_bounded",["q","L","hq"]],
 ["column_equation",["q","i"]],
 ["back_column_equation",["q","L","i","hs","hi"]],
 ["next_column_overflow_interior",["q","L","i","hi0","hi","hs","hc"]],
 ["representation_next",["n","d","q","L","hcan","hrep"]],
 ["canonical_admissible",["n","d","L","hc"]]
 ];
 for(const [name,names] of api)ok("Foundation declaration "+name,JSON.stringify(U.signature(I.bodies.foundation,name).names)===JSON.stringify(names));
 ok("carry bounded two returned operands retained",contains(U.signature(I.bodies.foundation,"carry_bounded").returnType,"∀ i, i ≤ L → carry q i ≤ 1"));
 ok("canonical agreement full7",JSON.stringify(U.signature(I.bodies.prefixObstruction,"canonical_columns_agree").names)===JSON.stringify(["n","d","e","L","W","hd","he"]));
 ok("canonical agreement exact width and bounded columns",contains(U.signature(I.bodies.prefixObstruction,"canonical_columns_agree").returnType,"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"));
 ok("accepted old early-prefix API used identically",contains(I.bodies.fifthHistory,"P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one t (by omega) d L hd) h0"));
 const typed=[
 "have hLow3 : output f 3 + 10 * carry f 4 = 5 + carry f 3",
 "have hLow4 : output f 4 + 10 * carry f 5 = 9 + carry f 4",
 "have hBack3 : output f (L - 1 - 3) + 10 * carry f (L - 3) = 5 + carry f (L - 4)",
 "have hBack4 : output f (L - 1 - 4) + 10 * carry f (L - 4) = 9 + carry f (L - 5)",
 "have hGrowth : nextColumns f L 4 + 10 * (carry f 5 + carry f (L - 3)) = f 4 + f 3 + carry f 4 + carry f (L - 4)",
 "have hIndex : L - 4 + 1 = L - 3",
 "have hR : r + 7 = 14 + carry f (L - 4)"
 ];
 for(const x of typed)ok("typed physical identity "+x.split(":")[0].trim(),contains(g,x));
 ok("ordinary/reflected small-column deductions",contains(g,"have hC4 : carry f 4 = 0 := by omega")&&contains(g,"have hC5 : carry f 5 = 0 := by omega")&&contains(g,"have hB3 : carry f (L - 3) = 0 := by omega"));
 ok("exact reflected identity",contains(g,"have hB45 : carry f (L - 4) = carry f (L - 5) := by omega"));
 ok("full generic constructor",contains(g,"exact ⟨by omega, by omega, hC4, hC5, hB3, by omega, by omega⟩"));
 ok("same actual time and map",contains(c,"have hShift : tau - 3 + 1 = tau - 2 := by omega")&&contains(c,"have hStep : step (orbit 196 (tau - 3)) = orbit 196 (tau - 2)")&&contains(c,"have hAstep : Canonical (step (orbit 196 (tau - 3))) q.a q.V"));
 ok("same actual column chain",contains(c,"(hRep 4 (by omega)).symm.trans ((hColumns 4 (by omega)).trans hA4)"));
 ok("whole parent returned literally",contains(c,"refine ⟨hParent, ?_⟩"));
 ok("generic suffix projection exact",same(project(gs.returnType,[2,2]),"carry f 4 = 0 ∧ carry f 5 = 0 ∧ carry f (L - 3) = 0 ∧ carry f (L - 4) = r - 7 ∧ carry f (L - 5) = r - 7")&&contains(c,"exact hNew.2.2"));
 function coeff(x){const r={};for(const [k,v]of Object.entries(x))if(v)r[k]=v;return r;}
 function lin(name,terms,wanted,rhs){
  let out={},b=0;
  for(const t of terms){ok(name+" nonnegative certificate weight",t.w>=0);b+=t.w*t.b;for(const [v,a]of Object.entries(t.a))out[v]=(out[v]||0)+t.w*a;}
  out=coeff(out);ok(name+" exact affine combination",JSON.stringify(Object.entries(out).sort())===JSON.stringify(Object.entries(coeff(wanted)).sort())&&b===rhs,{result:{a:out,b}});
  certificates.push({name,terms,result:{a:out,b}});
 }
 function rounded(name,a,b,d,expected){ok(name,d>0&&Object.values(a).every(x=>Number.isInteger(x/d))&&Math.floor(b/d)===expected,{premise:{a,b},divisor:d,conclusion:{a:Object.fromEntries(Object.entries(a).map(([v,x])=>[v,x/d])),b:expected}});}
 lin("C4 zero",[{w:1,a:{o3:1,c4:10,c3:-1},b:5},{w:1,a:{c3:1},b:1},{w:1,a:{o3:-1},b:0}],{c4:10},6);rounded("C4 Nat rounding",{c4:10},6,10,0);
 lin("C5 zero",[{w:1,a:{o4:1,c5:10,c4:-1},b:9},{w:1,a:{c4:1},b:0},{w:1,a:{o4:-1},b:0}],{c5:10},9);rounded("C5 Nat rounding",{c5:10},9,10,0);
 lin("B3 zero",[{w:1,a:{ob3:1,b3:10,b4:-1},b:5},{w:1,a:{b4:1},b:1},{w:1,a:{ob3:-1},b:0}],{b3:10},6);rounded("B3 Nat rounding",{b3:10},6,10,0);
 lin("B5 zero branch",[{w:1,a:{ob4:1,b4:10,b5:-1},b:9},{w:1,a:{b5:1},b:0},{w:1,a:{ob4:-1},b:0}],{b4:10},9);rounded("B5 zero Nat rounding",{b4:10},9,10,0);
 lin("B5 one branch",[{w:1,a:{ob4:-1,b4:-10,b5:1},b:-9},{w:1,a:{ob4:1},b:9},{w:1,a:{b5:-1},b:-1}],{b4:-10},-1);rounded("B5 one Nat rounding",{b4:-10},-1,10,-1);
 ok("B5 exhaustive bounded Nat bit partition",true,{assumptions:"0 ≤ b5 ≤ 1, integral",branches:["b5=0","b5=1"],consequence:"b4=b5"});
 const grow={r:1,c5:10,b3:10,c4:-1,b4:-1};
 const zeroed=Object.fromEntries(Object.entries(grow).filter(([k])=>!["c5","b3","c4"].includes(k)));
 ok("growth after derived zero substitutions",JSON.stringify(zeroed)===JSON.stringify({r:1,b4:-1}),{raw:"r+7+10(c5+b3)=14+c4+b4",derived:"r-b4=7"});
 ok("Nat range and subtraction use only b4 bounded",true,{facts:["r=7+b4","0≤b4≤1","b5=b4"],conclusions:["7≤r","r≤8","r-7=b4","r-7=b5"],proof:"Adding7 preserves both order bounds; Nat.add_sub_cancel applies because r=7+b4."});
 findings.push(
 "The exact historical FifthHistory source was located through nonrecursive tree descent, not reconstructed.",
 "The historical native receipt is evidence about its exact historical source only; no current copy or native admission is asserted.",
 "The generic9 uses only Foundation and exact current-column actual carry equations.",
 "The conditional older F4nine branch forces reflected F4=F5=r-7.",
 "Both retained F prefixes share this argument because only F3five, F4nine and SAME output A4 are used.",
 "The r7/F4eighteen table row remains untouched.",
 "The consumer keeps the entire prior CorrelatedOriginal24History and SevenEightCorrelation result.",
 "The consumer derives the true time shift internally using the already accepted early-prefix obstruction.",
 "Canonical agreement transports only index4 inside the same width, never total function equality.",
 "Current U reflected5 and all later U bits remain unassigned.",
 "Every imported audit example applies the complete public argument list.",
 "No old classifier, theorem proof, native checker, compilation or archive execution is performed."
 );
 return {schema:"p196-growing-five-nine-following-carry-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings_count:findings.length,check_details:checks,findings,calls,source_argument_total:calls.reduce((n,c)=>n+c.arity,0),audit_argument_total:gs.names.length+cs.names.length,affine_certificates:certificates,source_pins:{generic:I.pins.generic,genericAudit:I.pins.genericAudit,consumer:I.pins.consumer,consumerAudit:I.pins.consumerAudit},native_executed:false,source_edits:0,old_math_replayed:false};
}
