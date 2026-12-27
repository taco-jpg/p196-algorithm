function checkLocalWitness(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit,F=I.module+"."+I.name,mark="theorem "+I.name,at=S.indexOf(mark),raw=S.slice(at+mark.length,S.indexOf(":=",at)),ex=A.slice(A.indexOf("example")+7,A.indexOf(":=",A.indexOf("example")));
 add("source8330 exact",H(S).bytes===8330&&H(S).git_blob===I.source_pin.git_blob);
 add("audit2803 exact",H(A).bytes===2803&&H(A).git_blob===I.audit_pin.git_blob);
 add("one exact public theorem",same([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[I.name]));
 add("full2289 type literal",raw===I.raw_type&&ex===raw&&H(raw).bytes===2289);
 add("zero callers closed witness",raw.startsWith("\n    : ∃")&&A.includes("exact "+F+"\n"));
 add("five full existential words",raw.includes("∃ p g f e h : Nat → Nat,"));
 add("all39 complete fields",(raw.match(/ ∧\n/g)||[]).length+1===39);
 add("Foundation-only imports",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 add("no unresolved or untrusted command",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|run_tac|unsafe|implemented_by)\b/.test(s)));
 add("strict options",[S,A].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
 add("one exact source/audit axiom print",[S,A].every(s=>same(s.match(/^#print axioms .+$/gm),["#print axioms "+F])));
 add("no orbit196 assertion",!/\borbit\b/.test(raw)&&I.asserts_orbit196_occurrence===false);
 add("five finite canonical proofs",[0,1,2,3,4].every(i=>S.includes("private theorem canonical"+i+" : Canonical")));
 add("five accepted step-value transports",(S.match(/step_eq_word_value \d+/g)||[]).length===5);
 add("no reverse or decimalLength evaluation",(S.slice(S.indexOf("namespace ")).match(/\b(reverse10|reverseAux|decimalLength)\b/g)||[]).length===0);
 add("full accepted Foundation pin",H(I.foundation_source).git_blob===I.foundation_pin.git_blob&&H(I.foundation_source).bytes===218799);
 add("accepted interface present",I.foundation_source.includes("theorem step_eq_word_value (n : Nat) (d q : Nat → Nat) (L : Nat)")&&I.foundation_source.includes("Lychrel196.step n = value q L"));
 const vars=["p","g","f","e","h"],defs=["digitsP","digitsG","digitsF","digitsE","digitsH"];
 for(let k=0;k<5;k++){
  const r=I.rows[k],L=r.width,d=r.digits,q=d.map((x,i)=>x+d[L-1-i]),c=[0];
  for(const x of q)c.push(Math.floor((x+c.at(-1))/10));
  const value=d.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
  const reverse=BigInt(r.n.split("").reverse().join(""));
  const qvalue=q.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
  add("explicit canonical numeral "+k,d.length===L&&L>0&&d.every(x=>Number.isInteger(x)&&0<=x&&x<=9)&&d.at(-1)>0&&value.toString()===r.n);
  add("all central/exterior columns "+k,same(q,r.columns)&&q.every((x,i)=>x===q[L-1-i]&&(i!==L-1-i||x%2===0)));
  add("entire carry trace "+k,same(c,r.carry));
  add("low/high ports "+k,same(c.slice(0,5),r.low)&&same([0,1,2,3,4].map(i=>c[L-i]),r.high));
  add("exact numeric reverse-add "+k,(value+reverse).toString()===r.step&&qvalue.toString()===r.step&&reverse.toString()===r.reverse);
  const def="private def "+defs[k]+" : Nat → Nat\n"+d.map((x,i)=>"  | "+i+" => "+x).join("\n")+"\n  | _ => 0\n";
  add("full literal digit definition "+k,S.includes(def)&&S.includes("Canonical "+r.n+" "+defs[k]+" "+L));
  add("full raw row fields "+k,raw.includes("Canonical "+r.n+" "+vars[k]+" "+L)&&raw.includes("= ["+q.join(",")+"]")&&raw.includes("= ["+c.join(",")+"]")&&raw.includes("step "+r.n+" = "+r.step));
  if(k<4){
   const nd=q.map((x,i)=>(x+c[i])%10);if(c.at(-1)!==0)nd.push(c.at(-1));
   const nq=nd.map((x,i)=>x+nd[nd.length-1-i]);
   add("complete next-row value/width/map "+k,r.step===I.rows[k+1].n&&nd.length===I.rows[k+1].width&&same(nd,I.rows[k+1].digits)&&same(nq,I.rows[k+1].columns));
  }
 }
 add("primary seed has displayed immediate predecessor",I.rows[0].step==="7112441017"&&I.rows[1].n==="7112441017"&&I.rows[0].n==="4106765003");
 add("growing predecessor of exact F",[1,0,1].every((v,i)=>I.rows[i+1].carry.at(-1)===v)&&same(I.rows[2].columns.slice(0,4),[5,7,3,4])&&same(I.rows[2].high,[0,0,0,0,1]));
 add("critical F central columns included",same(I.rows[2].columns.slice(4,7),[11,16,11])&&same(I.rows[2].carry.slice(5,8),[1,1,1]));
 add("exact surviving E ports",same(I.rows[3].columns.slice(0,4),[10,14,6,9])&&same(I.rows[3].low,[0,1,1,0,0])&&same(I.rows[3].high,[1,1,0,0,0]));
 add("exact H1 ports",same(I.rows[4].columns.slice(0,4),[1,6,11,15])&&same(I.rows[4].low,[0,0,0,1,1])&&same(I.rows[4].high,[0,0,1,1,1]));
 add("explicit local-only status",I.native_acceptance===false&&I.asserts_orbit196_occurrence===false&&I.witness_record.primary_seed!=="196");
 return{checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,asserts_orbit196_occurrence:false};
}