const H=new Function(input.hashSource)();
const P=new Function(input.parser+";return {declaration,privatePart,argumentsOf,compact};")();
const checks=[];function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
const rebuilt=new Function("input",input.builder)(input.buildInput);
for(const k of["source","audit","metadata"])check("whole construction "+k,JSON.stringify(rebuilt[k])===JSON.stringify(input.build[k]));
const s=input.build.source,a=input.build.audit,p=P.declaration(s,"theorem physical_three_twelve_first_non_nine"),au=P.declaration(a,"example");
check("full10 exact source and audit",p.args.length===10&&JSON.stringify(p.groups)===JSON.stringify(au.groups)&&p.result===au.result);
check("full10 audit application",a.includes("physical_three_twelve_first_non_nine "+p.args.join(" ")+"\n"));
check("complete inherited finite search",P.privatePart(s,"first_nonzero_upto").split("\ndef phaseBase")[0].trim()===P.privatePart(input.buildInput.firstNonzeroSource,"first_nonzero_upto"));
check("no proof escape",!/\bsorry\b|\badmit\b|^\s*(?:private\s+)?axiom\s|\bnative_decide\b/m.test(s));
check("sole exact matched-offset import",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.GrowingMatchedOffset"]));
check("even N center scope",p.result.endsWith("(∀ h, N=2*h → j≤h)"));
check("actual reflected K5",s.includes("hReflection.symm.trans hK5"));
check("actual M-to-K induction",s.includes("(hMK (7+n) (by omega)).trans (hBefore (7+n) (by omega) (by omega))"));
check("all phases through exit",s.includes("have hPhases : ∀ n, 7+n≤j →"));

const initial=[];for(const q of[3,12])for(const low of[0,1])for(const inner of[0,1]){const next=Math.floor((q+low)/10),back=Math.floor((q+inner)/10);initial.push({q,low,inner,next,back});}
check("all initial matched ports",initial.every(r=>r.q===3+9*r.next&&r.next===r.back));
check("closed two-phase transition",[3,6].every(base=>[3,6].includes(9-base)&&1<=9-base&&9-base<=8));
const examples=[];
for(const cfg of input.examples){
 const N=cfg.N,m=Array(N).fill(0);
 for(const[i,v]of cfg.half){m[i]=v;m[N-1-i]=v;}
 const low=[0],digits=[];
 for(let i=0;i<N;i++){digits.push((m[i]+low[i])%10);low.push(Math.floor((m[i]+low[i])/10));}
 const normalized=digits.concat([low[N]]),k=normalized.map((x,i)=>x+normalized[N-i]);
 const adm=(q,L)=>L>0&&q[0]>0&&q.every((v,i)=>Number.isInteger(v)&&0<=v&&v<=18&&v===q[L-1-i]&&(i!==L-1-i||v%2===0));
 check("actual generic hypotheses "+cfg.name,adm(m,N)&&adm(k,N+1)&&N>=13&&low[N]===1&&k[5]===12&&[3,12].includes(m[6]));
 let j=7;while(j<=N-5&&k[j]===9)j++;
 let base=3;const phases=[];
 for(let n=0;7+n<=j;n++){const holds=m[6+n]===base+9*low[7+n]&&low[N-(6+n)]===low[7+n];phases.push({n,base,holds});base=9-base;}
 const result=7<=j&&j<=N-5&&k[j]!==9&&k.slice(7,j).every(v=>v===9)&&phases.every(x=>x.holds)&&(N%2!==0||j<=N/2);
 check("whole concrete phase result "+cfg.name,result);
 examples.push({name:cfg.name,N,m,k,low,j,phases,result,actual196:false});
}
check("immediate and delayed exits",examples.some(x=>x.j===7)&&examples.some(x=>x.j>7));
check("even center equality retained",examples.some(x=>x.N%2===0&&x.j===x.N/2));

const findings=["Whole full10 source/audit and all three construction outputs are exact.","The finite search helper is reused literally; its proof is not reclassified.","Initial M6=3/12 gives both matched carry values internally.","The inherited matched-offset14 supplies each3/6 phase advance on the actual M-to-K map.","The Lean induction retains every phase through the first non-nine exit.","Center parity is used for K of width N+1, so the extra bound concerns even N and retains equality.","Three hand-constructed ordinary-row examples illustrate immediate/delayed exits and center equality; no actual196 occurrence or width search is asserted.","Native compilation, replay, and full imported audit remain pending."];
return {schema:"p196-matched-nine-phase-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),passed:checks.length,findings,checks,full_arguments:10,complete_public_header:p.groups.join("\n")+":\n"+p.result,complete_literal_audit:au.groups.join("\n")+":\n"+au.result,initial_states:initial,examples,qualification:"Source/API checks and concrete illustrations supplement uncompiled formal induction; no universal result is admitted by these computations."};
