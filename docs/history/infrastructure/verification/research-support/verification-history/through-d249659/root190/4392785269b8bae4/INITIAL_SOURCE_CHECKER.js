function reviewCZeroSource(I) {
const H=new Function(I.hash_utility.body)(),decl=new Function("return "+I.declaration_utility.body)();
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pid=p=>p.git_blob??p.blob;
function need(id,pass,detail=null){checks.push({id,pass:!!pass,detail:pass?null:detail});}
function exact(id,x){const p=H.pin(x.body);need("identity:"+id,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===pid(x.pin),{expected:x.pin,actual:p});}
for(const key of ["source","full","imported","saved_cells","hash_utility","declaration_utility"])exact(key,I[key]);
const S=I.source.body,F=I.full.body,A=I.imported.body;
const mod="P196.Direct196Overflow.BFourteenThirteenSixNineZeroExclusion";
const ns="Direct196Overflow.BFourteenThirteenSixNineZeroExclusion";
const name="actual_fourteen_thirteen_six_nine_zero_impossible",end=ns+"."+name;
const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
const expectedHeader="theorem actual_fourteen_thirteen_six_nine_zero_impossible\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 5=[14,13,6,9,0]) : False";
const publicDecl=decl(S,name),header=publicDecl.slice(0,publicDecl.indexOf(" := by"));
need("literal-public-contract",header===expectedHeader);
need("one-public-theorem",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[name]));
need("no-public-definitions",!/^def\s/m.test(S));
need("no-unchecked-proof-command",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
need("known-tactics-only",!/\bby_contra\b/.test(S)&&!/\bprefix\b/.test(S));
need("elaboration-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
need("source-imports",eq(imports(S),["Lean","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","P196.Actual196TwoFourteenPZeroAOneTenNineOneExclusion"]));
need("audit-imports",eq(imports(F),[mod])&&eq(imports(A),[mod]));
need("stage-query-contract",eq([queries(S).length,0,queries(A).length,queries(F).length],[0,0,1,1])&&eq(queries(A),[end])&&eq(queries(F),[end]));
const examples=[...F.matchAll(/^example([\s\S]*?) :=\n  ([^\n]+)/gm)];
need("full-one-example",examples.length===1);
need("literal-full-header",examples[0]?.[1]===expectedHeader.slice(("theorem "+name).length));
need("full-ordered-call",examples[0]?.[2]===end+" t n d room can head");
need("no-public-clock-or-mode-premise",!/(?:100|102|109)\s*≤|\bcarry\b/.test(header));
const byModule=new Map(I.suppliers.map(x=>[x.module,x]));
need("supplier-unique-modules",byModule.size===I.suppliers.length);
for(const x of I.suppliers)exact("supplier:"+x.module,x);
for(const x of I.apis){exact("api:"+x.module+"."+x.name,x);need("whole-defining-api:"+x.name,byModule.has(x.module)&&decl(byModule.get(x.module).body,x.name)===x.body);}
need("complete-used-api-set",I.apis.length===17&&I.suppliers.length===8);
const macros=[
["reuseCZeroParent","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",["ng_step","previous_context"]],
["reuseCZeroTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["growing_emission","ng_cell"]],
["reuseCZeroSixteen","P196.Actual196TwoFourteenPZeroAOneSixteenNine","Actual196TwoFourteenPZeroAOne",["growing_second_below_head_impossible"]]];
for(const [macro,module,namespace,names]of macros){
const start=S.indexOf('macro "'+macro+'["'),stop=S.indexOf("\n\n",start),part=S.slice(start,stop);
need("private-module:"+macro,start>=0&&part.includes("let supplier := "+String.fromCharCode(96)+module)&&part.includes("let space := "+String.fromCharCode(96)+namespace));
need("private-namespace:"+macro,byModule.get(module)?.body.includes("namespace "+namespace));
const uses=[...S.matchAll(new RegExp(macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);
need("private-call-set:"+macro,eq([...new Set(uses)].sort(),[...names].sort()));
for(const n of names)need("private-definition:"+macro+":"+n,/^private theorem /.test(decl(byModule.get(module).body,n)));
}
const expectedSteps=[[0,0,0,14],[1,0,0,13],[2,0,1,6],[0,0,0,16],[2,0,1,3],[3,1,1,10],[0,0,0,8],[1,0,0,4],[2,0,0,11],[3,0,1,14],[0,0,0,4],[1,0,0,2],[2,0,0,5],[3,0,1,17]];
const actualSteps=[...S.matchAll(/reuseCZeroParent\[ng_step\] q n (\d+) (\d+) (\d+) (\d+)/g)].map(x=>x.slice(1).map(Number));
need("all-fourteen-ng-step-arguments",eq(actualSteps,expectedSteps));
for(let i=0;i<actualSteps.length;i++){const [index,lo,hi,v]=actualSteps[i];need("ng-step-guards:"+i,index<=3&&lo<2&&hi<2&&1<=v&&v<=17&&v!==9);}
const first=decl(S,"previous_fourteen_thirteen_six_nine_zero");
need("first-same-actual-map",first.includes("reuseCZeroParent[previous_context] t n d")&&first.includes("have width : K=n")&&first.includes("subst K")&&first.includes("refine ⟨e,canE,?_⟩"));
need("joint-nine-zero-physical-cells",first.includes("reuseCZeroTen[ng_cell] q n 3 1 0 9")&&first.includes("reuseCZeroTen[ng_cell] q n 4 (carry q 4) 0 0")&&first.includes("have q3 : q 3=4")&&first.includes("have q4 : q 4=0"));
const g=decl(S,"previous_seven_six_thirteen_four_zero");
need("accepted-seven-six-actual-mode",g.includes("actual_seven_six_growing_predecessor t n 13 4 d")&&g.includes("⟨e,K,canE,_next,maps,one,width,first,_tail⟩"));
need("growing-source-width",g.includes("(room : 7≤n)")&&g.includes("K+1=n"));
need("growing-typed-source-bounds",[1,2,3].every(i=>g.includes("have bound"+i+" : q "+i+"≤18")));
need("growing-emission-indices",eq([...g.matchAll(/reuseCZeroTen\[growing_emission\] q K (\d+)/g)].map(x=>+x[1]),[1,2,3,4]));
need("growing-reverse-indices",eq([...g.matchAll(/folded_carry_transition q K (\d+)/g)].map(x=>+x[1]),[1,2,3]));
need("growing-low-normalizations",g.includes("rw [out1,q0,low1]")&&g.includes("rw [out2,q1,low2,far2]")&&g.includes("rw [out3,q2,low3]"));
need("growing-fifth-retained",g.includes("0=(q 4+carry q 4)%10+(q 3+carry q (K-4))%10")&&g.includes("have q3 : q 3=10"));
const n16=decl(S,"previous_sixteen_nine_three_ten");
need("neutral-nine-sixteen-retained",n16.includes("reuseCZeroTen[ng_cell] q n 1 0 0 9")&&n16.includes("have q1 : q 1=4")&&n16.includes("have far2 : carry q (n-2)=1"));
for(const [n,v,u,p]of [["previous_eight_four_eleven_fourteen",8,4,"[11,14]"],["previous_four_two_five_seventeen",4,2,"[5,17]"]]){
const b=decl(S,n);
need("accepted-mode-exclusion:"+n,b.includes("short_forward_nongrowing "+v+" ["+u+",")&&b.includes(v+" "+u+" "+p+" s (by decide) (by decide) (by decide) h"));
need("same-ng-width:"+n,b.includes("have width : K=n")&&b.includes("subst K")&&b.includes("refine ⟨e,canE,?_⟩"));
}
need("width-five-reflection",publicDecl.includes("show n-1-0=4")&&publicDecl.includes("q0,q4] at reflected"));
need("width-six-reflection",publicDecl.includes("show n-1-1=4")&&publicDecl.includes("q1,q4] at reflected"));
need("one-width-decrement",publicDecl.includes("have roomK : 6≤K")&&publicDecl.includes("previous_seven_six_thirteen_four_zero (t-1) n e1"));
const expectedClockCalls=[
"previous_fourteen_thirteen_six_nine_zero t n d large can head",
"previous_seven_six_thirteen_four_zero (t-1) n e1 large can1 head1",
"previous_sixteen_nine_three_ten (t-1-1) K e2 roomK can2 head2",
"previous_eight_four_eleven_fourteen (t-1-1-1) K e3 roomK can3 head3",
"previous_four_two_five_seventeen (t-1-1-1-1) K e4 roomK can4 head4",
"actual_two_one_two_eighteen_nongrowing_step (t-1-1-1-1-1) K e5"];
for(let i=0;i<expectedClockCalls.length;i++)need("same-clock-and-witness:"+i,publicDecl.includes(expectedClockCalls[i]));
need("terminal-canonical-witness",publicDecl.includes("⟨e6,J,can6,sameWidth,_next6,_maps6,_zero6,_current6,head6,_relation6⟩")&&publicDecl.includes("(t-1-1-1-1-1-1) J e6 (by omega) can6 head6"));
need("terminal-cap-reuse",publicDecl.includes("exact one_zero_eleven_eight_growing_history_impossible\n    (t-1-1-1-1-1-1) J e6 (by omega)"));
const step=I.apis.find(x=>x.name==="SameNongrowingFourStep").body;
need("terminal-step-conjunct-order",step.includes("Canonical (orbit 196 (t-1)) e K ∧ K = L ∧")&&step.includes("wordPrefix (columnSum d L) 4 = p ∧\n    wordPrefix (columnSum e K) 4 = s ∧\n    NoOverflow p"));
const C=JSON.parse(I.saved_cells.body);
need("saved-diagnostic-source",eq(C.source,I.source.pin)&&C.status==="FINITE_SCALAR_DIAGNOSTICS_NOT_LEAN_VERIFICATION"&&C.provider_replays===0&&C.native_actions===0);
need("saved-one-joint-fixture",C.joint_ng_nine_then_zero.length===1);
const z=C.joint_ng_nine_then_zero[0];
need("saved-ng-fourth-equation",Math.floor((z.q3+1)/10)===z.low4&&Math.floor((z.q3+z.far4)/10)===0&&(z.q3+1)%10+(z.q3+z.far4)%10===9);
need("saved-ng-fifth-equation",Math.floor((z.q4+z.low4)/10)===z.low5&&Math.floor((z.q4+z.far5)/10)===z.far4&&(z.q4+z.low4)%10+(z.q4+z.far5)%10===0);
need("saved-one-growing-fixture",C.same_growing_7_6_13_4_0.length===1);
const a=C.same_growing_7_6_13_4_0[0],q=a.source,f=a.far,l=[0];for(let i=0;i<q.length;i++)l.push(Math.floor((q[i]+l[i])/10));
need("saved-growing-reverse",q.every((v,i)=>f[i]===Math.floor((v+f[i+1])/10)));
need("saved-growing-head",eq([1+q[0]%10,...q.slice(1).map((v,i)=>(v+l[i+1])%10+(q[i]+f[i+1])%10)],[7,6,13,4,0]));
need("saved-growing-first-four",eq(q.slice(0,4),[16,9,3,10]));
need("no-actions",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0&&I.fresh_profile_enumerations===0);
return {schema:"p196-czero-independent-source-api-checks-v1",source:I.source.pin,full:I.full.pin,imported:I.imported.pin,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:"Complete new source/audits, exact defining API bodies, ordered same-witness/clock/carry interfaces and direct validation of two supplied fixtures. No finite-profile enumeration, accepted proof replay, Lean/native action or object acquisition."};
}