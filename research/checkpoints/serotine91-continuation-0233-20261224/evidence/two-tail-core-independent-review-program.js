(function review(p,hash){
const f=Object.fromEntries(Object.entries(p.files).map(([k,v])=>[k,typeof v==="string"?v:v.content])),checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),bytes=s=>unescape(encodeURIComponent(s)).length;
for(const[k,v]of Object.entries(p.files))if(typeof v==="object"){add("Exact bytes "+k,bytes(v.content)===v.bytes);add("Exact SHA256 "+k,hash(v.content)===v.sha256);}
const s=f["Q1127161716TwoTailExclusion.lean.txt"],a=f["ImportedAudit.lean.txt"],parent=f["context/FourTailStep.accepted.lean.txt"],name="growth_two_nongrowths_two_tail_impossible",full="P196.Direct196Nongrowth.Q1127161716TwoTailExclusion."+name;
add("Source5286/e2473fad",bytes(s)===5286&&hash(s)==="e2473fad4503ce837e684437db6f8aa258d4fb49a9c1e51a843f73df845ca3c6");
add("Audit1176/14019453",bytes(a)===1176&&hash(a)==="140194530717b1a3893e52342a8f0bcc5dffd18d045fe740ad59f13efb79add8");
const i=s.indexOf("theorem "+name),j=s.indexOf(" := by",i),ai=a.indexOf("example"),aj=a.indexOf(" := by",ai),h=s.slice(i+("theorem "+name).length,j);
add("Complete public type matches full audit",h===a.slice(ai+7,aj));
add("All exact audit arguments",a.includes("exact "+full+" q L i hq hi0 hi hg hs0 hz0 hprev hqLow hqBackPrev hsLow hsBack hzLow hzBack hsmall"));
add("One public endpoint audit",a.split("#print axioms "+full).length-1===1);
add("Foundation-only import",JSON.stringify([...s.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
const block=(t,n)=>{let x=t.indexOf("private theorem "+n),z=t.slice(x),k=z.slice(1).search(/\n(?:private theorem|theorem|def)\s/);return(k<0?z:z.slice(0,k+1)).trim();};
for(const n of ["back_equation","growth_equation","nongrowth_equation"])add("Exact accepted helper "+n,block(s,n)===block(parent,n));
add("No incomplete or unsafe proof constructs",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b/.test(s));
for(const[n,t]of [
["Strict interior","(hi : i<L)"],["Positive index","(hi0 : 1≤i)"],["Previous coefficient two","(hprev : q (i-1)=2)"],["Actual q-low0","(hqLow : carry q i=0)"],["Actual q reflected previous0","(hqBackPrev : carry q (L-(i-1))=0)"],["Actual S-low1","(hsLow : carry (nextColumns q L) i=1)"],["Actual S reflected0","(hsBack : carry (nextColumns q L) (L+1-i)=0)"],["Actual Z-low0","(hzLow : carry (nextColumns (nextColumns q L) (L+1)) i=0)"],["Actual Z reflected0","(hzBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i)=0)"],["Actual W-small","(hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i≤9)"]
])add(n+" retained",h.includes(t));
add("No free public carry parameters",!/\b(alpha|beta|gamma|eta|theta|phi)\b/.test(h));
for(const[n,t]of [
["Admissible S from actual q","NormalizationBridge.admissible_next q L hq"],["Admissible Z from actual S","NormalizationBridge.admissible_next s M hs"],["Delayed lower bound from actual growth","delayed_two_lower (q i) (carry q (L-i)) (s i) sBalance"],["Explicit S9 wrap split","by_cases hsNine : s=9"],["Wrap reflected cut0","have hbetaZero : beta=0 := by omega"],["Wrap low1","have hdOne : d=1 := by omega"],["Wrap Z9","have hzNine : z=9 := by omega"],["Nonwrap S<=8","have hsEight : s≤8 := by omega"],["Nonwrap Z>=5","have hzFive : 5≤z := by omega"],["W-small forces Z<=4","have hzFour : z≤4 := by omega"],["Actual S cuts applied","(s i) (carry s (M-(i+1))) (carry s (i+1))"],["Actual Z cuts applied","(z i) (carry z (M-(i+1))) (carry z (i+1)) (w i)"]
])add(n,s.includes(t));
add("Native pending explicit",p.native_runs===0);
return{status:checks.every(x=>x.pass)?"PASS_SOURCE_API_REVIEW_NATIVE_PENDING":"FAIL",checks,native_executions:0,assignment_searches:0};
})