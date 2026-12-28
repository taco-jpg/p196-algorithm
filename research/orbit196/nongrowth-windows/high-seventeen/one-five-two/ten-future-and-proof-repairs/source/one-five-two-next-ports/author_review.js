function reviewOneFiveTwoNextPorts(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
 const checks=[],findings=[],ck=(name,ok,detail)=>{if(!ok)throw Error(name+" "+JSON.stringify(detail));checks.push({name,pass:true,...(detail?{detail}: {})});};
 for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" complete bytes",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 const s=input.files.source.raw,a=input.files.audit.raw,mod=input.module;
 for(const[n,arity]of[["ten_zero_nine_ten_ports",25],["low_one_three_high_small_profiles",23]]){
  const z=U.signature(s,n);ck(n+" full arity",z.names.length===arity);
  ck(n+" complete imported example",a.includes("example"+z.binderText+" : "+z.returnType+" := by\n  exact "+mod+"."+n+" "+z.names.join(" ")));
  ck(n+" full source query",s.includes("#print axioms "+n));ck(n+" full audit query",a.includes("#print axioms "+mod+"."+n));
  ck(n+" exact same four point maps",["nextColumns k L i=j i","nextColumns j L i=c i","nextColumns c L i=b i","nextColumns b L i=f i"].every(x=>z.binderText.includes(x)));
  ck(n+" all four admissibilities",["hk : Admissible L k","hj : Admissible L j","hc : Admissible L c","hb : Admissible L b"].every(x=>z.binderText.includes(x)));
  ck(n+" no finite-data or guard premise",!z.binderText.includes("Guard")&&!z.binderText.includes("List")&&!z.binderText.includes("%"));
 }
 ck("Foundation only",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
 for(const n of["back_bit","nongrowing_balance","column_constraints"])ck("literal existing primitive "+n,U.decl(s,n)===U.decl(input.files.parent.raw,n));
 const p=U.signature(s,"ten_zero_nine_ten_ports"),q=U.signature(s,"low_one_three_high_small_profiles");
 ck("first exact currentK10/J0",p.binderText.includes("hKTen : k i=10")&&p.binderText.includes("hJZero : j i=0"));
 ck("first lower0011",p.binderText.includes("carry k i=0 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=1"));
 ck("first current backs1000",p.binderText.includes("backCarry k L i=1 ∧ backCarry j L i=0 ∧\n      backCarry c L i=0 ∧ backCarry b L i=0"));
 ck("first two F modes retained",p.binderText.includes("hF : f i=9 ∨ f i=10"));
 ck("first exact nextbackB correlation",p.returnType.endsWith("backCarry b L (i+1)+9=f i"));
 ck("first ten output fields",T.split(p.returnType,"∧").length===10);
 ck("second exactKbound",q.binderText.includes("hKBound : k i≤9"));
 ck("second lower1000",q.binderText.includes("carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=0"));
 ck("second currentbacks0111",q.binderText.includes("backCarry k L i=0 ∧ backCarry j L i=1 ∧\n      backCarry c L i=1 ∧ backCarry b L i=1"));
 ck("second common output11",q.returnType.startsWith("f i≤11 ∧"));
 ck("complete four K branches",["k i=4 ∧ j i=9","k i=6 ∧ j i=14","k i=8 ∧ (j i=17 ∨ j i=18)","k i=9 ∧ j i=9"].every(x=>q.returnType.includes(x)));
 function walk(k,low,back,nextBack){
  const values=[k],nextLow=[];
  for(let t=0;t<4;t++){
   const x=values[t];if(x<0||x>18)return null;
   if(Math.floor((x+nextBack[t])/10)!==back[t])return null;
   const n=Math.floor((x+low[t])/10);if(n<0||n>1)return null;nextLow.push(n);
   const y=2*x+low[t]+nextBack[t]-10*(n+back[t]);if(y<0)return null;values.push(y);
  }
  return {values,next_low:nextLow,next_back:nextBack};
 }
 const masks=Array.from({length:16},(_,m)=>Array.from({length:4},(_,i)=>(m>>i)&1));
 const first=[],second=[];let firstScanned=0,secondScanned=0;
 for(const next of masks){firstScanned++;const r=walk(10,[0,0,1,1],[1,0,0,0],next);if(!r||r.values[1]!==0||![9,10].includes(r.values[4]))continue;
  const[k,j,c,b,f]=r.values;ck("first complete row "+f,c===1&&b===4&&r.next_low.join("")==="1000"&&r.next_back.slice(0,3).join("")==="011"&&r.next_back[3]+9===f,r);first.push(r);}
 ck("first complete two rows",first.length===2&&first.map(r=>r.values[4]).sort((a,b)=>a-b).join(",")==="9,10");
 for(let k=0;k<=9;k++)for(const next of masks){secondScanned++;const r=walk(k,[1,0,0,0],[0,1,1,1],next);if(!r)continue;
  const[kk,j,c,b,f]=r.values;
  const row4=kk===4&&j===9&&c===9&&b===9&&f===9;
  const row6=kk===6&&j===14&&c===9&&b===9&&f===9;
  const row8=kk===8&&(j===17||j===18)&&14<=c&&c<=17&&9<=b&&b<=15;
  const row9=kk===9&&j===9&&c===9&&b===9&&f===9;
  ck("second complete row "+[kk,...next].join(","),f<=11&&(row4||row6||row8||row9),r);second.push(r);}
 ck("second nonempty complete sixteen rows",second.length===16);
 ck("second K cases exact",Array.from(new Set(second.map(r=>r.values[0]))).sort((a,b)=>a-b).join(",")==="4,6,8,9");
 ck("second all nonnine outputs requireKeight",second.every(r=>r.values[4]===9||r.values[0]===8));
 ck("scan domains complete",firstScanned===16&&secondScanned===160);
 ck("no next reflected bit erased",second.some(r=>r.next_back.join("")==="1111")&&first.some(r=>r.next_back[3]===0)&&first.some(r=>r.next_back[3]===1));
 findings.push("Full25 gives C1/B4, nextlow1000, nextbackKJC011, and exact nextbackB+9=F.");
 findings.push("Both F9 and F10 remain; the B next reflected carry is respectively0 and1, not assumed globally zero.");
 findings.push("Full23 with K<=9/low1000/back0111 gives F<=11 and exactly four K alternatives4/6/8/9.");
 findings.push("K4/6/9 force F9 with C=B9; every nonnine F value is restricted to K8 and J17/18.");
 findings.push("The complete local arithmetic scan covers fixed K10 times16 reflected-bit tuples for25 and K0..9 times16 tuples for23.");
 findings.push("Every next reflected bit is explicitly scanned; the next low bits and output coefficients are uniquely determined by the actual inequalities and nongrowing map equations.");
 findings.push("These are new isolated local scalar checks, not reruns of any held multi-column producer or accepted theorem.");
 findings.push("The full Lean statements preserve the SAME four functions, widths, maps and admissibilities; no unproved orbit membership or guard is assumed.");
 findings.push("Source/interface/arithmetic evidence only; independent387 and native compilation remain pending.");
 return JSON.stringify({schema:"p196-root370-one-five-two-next-ports-author-v1",status:"SOURCE_ONLY_UNCOMPILED",source:input.files.source.pin,audit:input.files.audit.pin,checks:checks.length,findings:findings.length,details:checks,observations:findings,full_arguments:[25,23],complete_current_rows:first,complete_following_rows:second,scanned_local_domains:[firstScanned,secondScanned],native:0,old_producer_replays:0,P196:"UNDECIDED"},null,2)+"\n";
}
