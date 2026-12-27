"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];
function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
function span(s,n){const i=s.indexOf("private theorem "+n);if(i<0)throw Error(n);const t=s.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));return(m?t.slice(0,m.index+1):t).trimEnd()+"\n";}
for(const[k,s]of Object.entries(input.bodies))ck("complete input "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]),pin(s));
const s=input.bodies.source,a=input.bodies.audit,f=input.bodies.foundation;
const rebuilt=input.fragments.prelude+input.fragments.copies+"\n"+input.fragments.helpers+input.fragments.header+input.fragments.body_a+input.fragments.body_b+input.fragments.room+input.names.map(n=>"#print axioms "+n+"\n").join("")+"end "+input.module+"\n";
ck("complete source reconstruction",rebuilt===s);
const ds=input.names.map(n=>P.decl(s,"theorem "+n));
const chunks=a.split(/\n(?=example )/).filter(c=>c.startsWith("example "));
ck("two public endpoints",(s.match(/^theorem /gm)||[]).length===2);
ck("two complete audit examples",chunks.length===2);
for(let i=0;i<2;i++){
 const d=ds[i],e=P.decl(chunks[i],"example");
 ck("complete arity "+i,d.names.length===input.arities[i],d.names);
 ck("literal expanded audit domain "+i,P.compact(d.domain)===P.compact(e.domain));
 ck("literal expanded audit result "+i,P.compact(d.result)===P.compact(e.result));
 ck("complete exact supplier application "+i,P.compact(e.body)===P.compact("by exact "+input.module+"."+input.names[i]+" "+d.names.join(" ")));
 ck("source axiom query "+i,s.includes("#print axioms "+input.names[i]));
 ck("audit axiom query "+i,a.includes("#print axioms "+input.module+"."+input.names[i]));
}
for(const n of input.copied_helpers)ck("literal whole reviewed helper "+n,span(s,n)===span(input.bodies.reviewed_parent,n));
ck("Foundation-only import",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("audit imports only current module",a.match(/^import .+$/gm).join("\n")==="import "+input.module);
for(const t of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000","open DecimalDigits FoldedDecimal DecimalZeroGap"])ck("fixed source/audit setting "+t,s.includes(t)&&a.includes(t));
ck("no proof holes or custom axioms",!/(^|\n)\s*(axiom|opaque)\s|\b(sorry|admit|native_decide|unsafe)\b/.test(s+a));
ck("no resource or nonconstructive execution extension",!s.includes("maxHeartbeats 0")&&!s.includes("maxRecDepth 0")&&!s.includes("#eval"));
for(const n of ["next_zero_no_overflow","simultaneous_zero_carries","simultaneous_zero_interval","column_equation","back_column_equation","carry_bounded","output_bounded"]){
 ck("actual Foundation public API "+n,new RegExp("(?:theorem|def) "+n+"\\b").test(f));
}
ck("actual Admissible center parity",f.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
ck("first exit uses actual reflected F6",s.includes("have hReflection := hf.2.2.2.1 6")&&s.includes("have hRight : f (P-7)=7"));
ck("finite induction has no selected-Q assumption",!ds[0].domain.includes("selected")&&!ds[0].domain.includes("Mirrored"));
ck("finite induction preserves whole earlier zero interval",s.includes("induction n generalizing a with")&&s.includes("∀ i, a ≤ i → i < j → q i=0"));
ck("two initial zeros exclude seven/eight",s.includes("have hNotSeven : j≠7")&&s.includes("have hNotEight : j≠8"));
ck("accepted interval theorem used directly",s.includes("simultaneous_zero_interval b P 7 (j-7) hb"));
ck("accepted carry theorem used directly",s.includes("simultaneous_zero_carries b P i hb hi hZeros.1 hZeros.2"));
ck("closed carry interval retained",ds[0].result.includes("∀ i, 7 ≤ i → i ≤ j → carry b i=1 ∧ backCarry b P i=1"));
ck("exit relation retains reflected inner carry",ds[0].result.includes("f j+20=2*b j+1+backCarry b P (j+1)"));
ck("odd-center alternative retained",ds[0].result.includes("∀ h, P=2*h+1 → j ≤ h"));
ck("room theorem keeps both M8 alternatives",ds[1].domain.includes("m 8=9 ∨ m 8=18"));
ck("room theorem has no hidden g bit premise",!ds[1].domain.includes("g ≤")&&!ds[1].domain.includes("g≤"));
ck("no actual196 conclusion asserted",!ds.some(d=>d.result.includes("orbit 196")));
const exits=[];
for(let b=0;b<=18;b++)for(let inner=0;inner<=1;inner++)for(let next=0;next<=1;next++)for(let out=0;out<=18;out++){
 if(Math.floor((b+1)/10)!==next||Math.floor((b+inner)/10)!==1)continue;
 if(out+10*(next+1)!==2*b+1+inner||out===0)continue;
 exits.push({b,inner,next,out});
}
ck("nonzero exit actual balance is nonempty",exits.length===18,{count:exits.length});
ck("all nonzero exit states satisfy exact conclusion",exits.every(x=>x.b>=10&&x.next===1&&x.out+20===2*x.b+1+x.inner));
ck("both reflected exit bits survive",new Set(exits.map(x=>x.inner)).size===2);
const reflection=[];
for(let N=13;N<=17;N++)for(let g=0;g<=1;g++)for(const m8 of [9,18]){
 const prescribed=new Map([[5,6+9*g],[6,0],[7,0],[8,m8]]);
 let compatible=true;
 for(const[i,x]of prescribed){
  const r=N-1-i;
  if(prescribed.has(r)&&prescribed.get(r)!==x)compatible=false;
  if(r===i&&x%2!==0)compatible=false;
 }
 reflection.push({N,g,m8,compatible});
}
ck("all narrow prescribed reflection states excluded",reflection.filter(x=>x.N<17).every(x=>!x.compatible));
ck("width17 retains only even center18",reflection.filter(x=>x.compatible).every(x=>x.N===17&&x.m8===18));
ck("both g states survive the bare width17 reflection",reflection.filter(x=>x.compatible).length===2);
function carries(q){const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;}
function out(q,c){return q.map((x,i)=>(x+c[i])%10);}
function folded(d){return d.map((x,i)=>x+d[d.length-1-i]);}
function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
function number(ds){let n=0n,p=1n;for(const x of ds){n+=BigInt(x)*p;p*=10n;}return n;}
function reverse(n){return BigInt(n.toString().split("").reverse().join(""));}
const models=[];
for(const spec of input.model_specs){
 const L=spec.width,B=Array(L).fill(9),head=[9,8,6,12,18,2,13];
 for(let i=0;i<head.length;i++){B[i]=head[i];B[L-1-i]=head[i];}
 B[7]=B[L-8]=9;B[8]=B[L-9]=9;
 if(spec.center!==null){const h=Math.floor((L-1)/2);B[h]=B[L-1-h]=spec.center;}
 const c=carries(B),digits=out(B,c),F=folded(digits);
 const tag="model "+L+"/"+spec.center;
 ck(tag+" full symmetric admissibility",admissible(B)&&admissible(F));
 ck(tag+" actual nongrowth and width",c[L]===0&&digits[L-1]>0);
 ck(tag+" exact current local premises",B[7]===9&&F[6]===7&&F[7]===0&&F[8]===0);
 let j=7;while(j<L&&F[j]===0)j++;
 ck(tag+" first nonzero bounds",j>=9&&j<=L-7&&F[j]!==0);
 ck(tag+" complete earlier F-zero/B-nine interval",Array.from({length:j-7},(_,r)=>7+r).every(i=>F[i]===0&&B[i]===9));
 ck(tag+" closed actual carry interval",Array.from({length:j-6},(_,r)=>7+r).every(i=>c[i]===1&&c[L-i]===1));
 ck(tag+" exact exit coefficient/balance",B[j]>=10&&c[j+1]===1&&F[j]+20===2*B[j]+1+c[L-j-1]);
 ck(tag+" odd-center alternative",L%2===0||j<=Math.floor(L/2));
 const original=Array(L).fill(0);
 for(let i=0;i<Math.floor(L/2);i++){original[i]=Math.min(B[i],9);original[L-1-i]=B[i]-original[i];}
 original[0]=8;original[L-1]=1;
 if(L%2===1)original[Math.floor(L/2)]=B[Math.floor(L/2)]/2;
 ck(tag+" full actual folded realization",original.every(x=>Number.isInteger(x)&&0<=x&&x<=9)&&original[L-1]>0&&JSON.stringify(folded(original))===JSON.stringify(B));
 const n=number(original),step=n+reverse(n);
 ck(tag+" numeric reverse-add agrees with normalization",step===number(digits)&&JSON.stringify(folded(step.toString().split("").reverse().map(Number)))===JSON.stringify(F));
 models.push({width:L,center:spec.center,input_integer:n.toString(),next_integer:step.toString(),input_digits:original,B,F,low_carries_B:c,first_nonzero:j,exit:{B:B[j],F:F[j],reflected_inner:c[L-j-1]}});
}
ck("constructive examples include an even-width cross-center zero interval",models.some(m=>m.width%2===0&&m.first_nonzero>m.width/2));
ck("constructive examples include odd-width center exit",models.some(m=>m.width%2===1&&m.first_nonzero===Math.floor(m.width/2)));
ck("constructive examples include distinct exit distances",new Set(models.map(m=>m.first_nonzero)).size>=4);
const findings=[
"The source has two complete public endpoints of arity 12 and 9; the audit repeats both full types literally.",
"Five entire private Foundation consequence helpers are copied from the reviewed full30/full48 source.",
"The first nonzero witness is bounded by actual F symmetry at index6, not by a selected-Q certificate.",
"The finite search proof uses ordinary Nat induction and retains every earlier F-zero position.",
"Foundation next_zero_no_overflow, simultaneous_zero_interval and simultaneous_zero_carries are reused directly.",
"B7=9 selects the whole-nine alternative; no scalar zero-run table is rederived.",
"Actual lower and reflected B carries equal1 on the closed interval through the new exit.",
"The exit has B coefficient at least10 and retains the next reflected carry as an unconstrained actual bit.",
"An odd-width B center cannot lie strictly inside the nine interval.",
"The separate reflected-room endpoint derives N>=17 and retains M8=18 at N=17.",
"Both generalized g states remain possible in the bare width17 reflected frame.",
"The finite local exit balance has18 states and retains both reflected inner bits.",
"Constructed complete folded B/F words satisfy every generic12 premise and conclusion.",
"Each constructed B/F example is independently realized by decimal digits and one ordinary numeric reverse-add step.",
"The examples are arbitrary integer histories, not occurrences in the196 orbit or full older M/K/J/C histories.",
"The existing original selected-Q witness and all unhandled M7 departures remain outside these two generic conclusions.",
"The source and audit are uncompiled; author DATA checks do not establish Lean or native acceptance."
];
const report={schema:"p196-source-author-data-v1",module:input.module,status:"SOURCE_ONLY_UNCOMPILED",passed:checks.length,findings_count:findings.length,checks,findings,input_pins:input.pins,source_pin:pin(s),audit_pin:pin(a),exit_balance_states:exits,reflection_states:reflection,complete_constructive_models:models,limitations:input.limitations};
return JSON.stringify(report,null,2)+"\n";
