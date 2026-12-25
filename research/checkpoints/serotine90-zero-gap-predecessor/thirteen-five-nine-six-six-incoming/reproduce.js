function residualSixLocal(input) {
 const start=()=>[{coeff:[],cuts:[0],reflected:[0],low:0,high:0}];
 function ngStep(front,y) {const out=[];for(const s of front)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){const u=Math.floor((x+s.low)/10);if(s.high!==Math.floor((x+z)/10)||y!==(x+s.low)%10+(x+z)%10)continue;out.push({coeff:[...s.coeff,x],cuts:[...s.cuts,u],reflected:[...s.reflected,z],low:u,high:z});}return out;}
 function gOuter(y) {const out=[];for(let x=1;x<=18;x++)for(let z=0;z<=1;z++){const u=Math.floor(x/10);if(Math.floor((x+z)/10)!==1||x%10+1!==y)continue;out.push({coeff:[x],cuts:[0,u],reflected:[1,z],prev:x,low:u,high:z});}return out;}
 function gStep(front,y) {const out=[];for(const s of front)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){const u=Math.floor((x+s.low)/10);if(s.high!==Math.floor((x+z)/10)||y!==(x+s.low)%10+(s.prev+s.high)%10)continue;out.push({coeff:[...s.coeff,x],cuts:[...s.cuts,u],reflected:[...s.reflected,z],prev:x,low:u,high:z});}return out;}
 function edge(a){const cuts=[0],digits=[];for(const x of a){const y=x+cuts[cuts.length-1];digits.push(y%10);cuts.push(Math.floor(y/10));}const clock=cuts[a.length];if(clock)digits.push(clock);return {cuts,clock,width:digits.length,digits,next:digits.map((x,i)=>x+digits[digits.length-1-i])};}
 const pairs=input.rPrefixes.map(p=>{let ng=start(),g=gOuter(p[0]);for(let i=0;i<p.length;i++){ng=ngStep(ng,p[i]);if(i)g=gStep(g,p[i]);}return {target:p,ng,g};});
 const rows=[input.s];const edges=[];for(let i=0;i<5;i++){const e=edge(rows[i]);edges.push(e);rows.push(e.next);}
 const value=a=>a.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
 const num=value(input.seedDigits),rev=n=>BigInt(String(n).split("").reverse().join(""));
 const numbers=[num];for(let i=0;i<6;i++){const n=numbers[i];numbers.push(n+rev(n));}
 return {pairs,rows,edges,seedDigits:input.seedDigits,numbers:numbers.map(n=>({value:String(n),mod11:Number(n%11n),mod3:Number(n%3n)})),rowValues:rows.map(r=>({value:String(value(r)),mod11:Number(value(r)%11n),mod3:Number(value(r)%3n)}))};
}

function verifySixSixDraft(input) {
 const r=residualSixLocal(input.control), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=[];const add=(name,pass,detail)=>{check.push({name,pass,detail});if(!pass)throw Error(name);};
 const edge=a=>{const cuts=[0],digits=[];for(const x of a){const y=x+cuts[cuts.length-1];digits.push(y%10);cuts.push(Math.floor(y/10));}const clock=cuts[cuts.length-1];if(clock)digits.push(clock);return {cuts,digits,clock,width:digits.length,next:digits.map((x,i)=>x+digits[digits.length-1-i])};};
 const edges=r.rows.map(edge),[s,t,h,q,a,b]=r.rows,[se,te,he,qe,ae,be]=edges;
 const [S,R,H,Q,A,B]=r.rows.map(x=>x.length);
 const value=d=>d.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
 const reverse=n=>BigInt(String(n).split("").reverse().join(""));
 const adm=d=>d.length>0&&d[0]>0&&d.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===d[d.length-1-i]&&(2*i+1!==d.length||x%2===0));
 const canon=(n,d)=>d.length>0&&d[d.length-1]>0&&d.every(x=>Number.isInteger(x)&&0<=x&&x<=9)&&value(d)===BigInt(n);
 const aEntry=ae.clock===0&&ae.width===A&&eq(a.slice(0,3),[6,12,14])&&eq(ae.cuts.slice(1,4),[0,1,1])&&eq([ae.cuts[A-1],ae.cuts[A-2],ae.cuts[A-3]],[1,1,0])&&ae.next[3]===9&&a[3]===9&&ae.cuts[4]===1&&ae.cuts[A-4]===0;
 const qEntry=qe.clock===0&&qe.width===Q&&eq(q.slice(0,3),[3,6,7])&&eq(qe.cuts.slice(1,5),[0,0,0,0])&&eq([qe.cuts[Q-1],qe.cuts[Q-2],qe.cuts[Q-3]],[0,0,0])&&qe.next[3]===9&&q[3]===4&&qe.cuts[Q-4]===1;
 const hEntry=he.clock===1&&he.width===H+1&&h[0]===12&&he.cuts[1]===1&&h[1]===12&&he.cuts[2]===1&&he.cuts[H-1]===1&&h[2]===4&&he.cuts[3]===0&&he.cuts[H-2]===0&&he.next[3]===4;
 const retained=aEntry&&qEntry&&hEntry&&te.clock===0&&R===H&&A===Q&&Q===H+1&&ae.next[3]===9&&a[3]===9&&q[3]===4&&ae.cuts[4]===1&&ae.cuts[A-4]===0&&qe.cuts[4]===0&&qe.cuts[Q-4]===1;
 const rProfile=te.clock===0&&eq(t.slice(0,4),[6,6,2,0])&&eq(te.cuts.slice(1,5),[0,0,0,0])&&eq([te.cuts[R-1],te.cuts[R-2],te.cuts[R-3],te.cuts[R-4]],[0,0,0,0]);
 const incoming=se.clock===0&&S===R&&eq(s.slice(0,4),[3,3,1,0])&&eq(se.cuts.slice(1,5),[0,0,0,0])&&eq([se.cuts[S-1],se.cuts[S-2],se.cuts[S-3],se.cuts[S-4]],[0,0,0,0])&&t[2]===2&&t[3]===0;
 for(const f of input.fields){const d=f.data;let ok=false;
  switch(f.kind){
   case "admissible":ok=adm(r.rows[d.row]);break;
   case "clock":ok=edges[d.row].clock===d.value;break;
   case "width":ok=edges[d.row].width===d.value;break;
   case "join":ok=eq(edges[d.row].next,r.rows[d.row+1]);break;
   case "coefficient":ok=r.rows[d.row][d.column]===d.value;break;
   case "retained_profile":ok=retained;break;
   case "r_profile":ok=rProfile;break;
   case "incoming_profile":ok=incoming;break;
   case "row_value":ok=value(r.rows[d.row])===BigInt(d.value);break;
   case "row_mod11":ok=value(r.rows[d.row])%11n===0n;break;
   case "row_mod3":ok=value(r.rows[d.row])%3n===BigInt(d.value);break;
   case "seed_canonical":ok=canon(r.numbers[0].value,r.seedDigits);break;
   case "output_canonical":ok=canon(d.value,edges[d.row].digits)&&edges[d.row].digits.length===d.width;break;
   case "seed_pair":ok=eq(r.seedDigits.map((x,i)=>x+r.seedDigits[r.seedDigits.length-1-i]),s);break;
   case "numeric_step":ok=BigInt(d.from)+reverse(BigInt(d.from))===BigInt(d.to);break;
   case "seed_mod11":ok=BigInt(r.numbers[0].value)%11n===0n;break;
   case "seed_mod3":ok=BigInt(r.numbers[0].value)%3n===BigInt(d.value);break;
   case "nonpalindrome":ok=reverse(BigInt(d.value))!==BigInt(d.value);break;
   default:throw Error("Unknown field "+f.kind);
  }
  add("closed field "+f.field,ok,{statement:f.statement,kind:f.kind});
 }
 const states=input.previousFrontiers.flatMap(v=>v.r).filter(x=>x.coeff[1]===6);
 const unique=[...new Map(states.map(x=>[JSON.stringify([x.coeff,x.cuts,x.reflected]),x])).values()];
 add("The prior six r1=6 alternatives reduce to four exact correlated r states",states.length===6&&unique.length===4,unique);
 add("All four prefixes are retained",unique.every(x=>input.control.rPrefixes.some(p=>eq(p,x.coeff)))&&input.control.rPrefixes.length===4);
 add("Each of the four NG incoming fronts has exactly one scalar state",r.pairs.every(p=>p.ng.length===1),r.pairs.map(p=>({target:p.target,count:p.ng.length})));
 add("The growing 6/6/2/0 branch has empty local fourth front",r.pairs[0].g.length===0);
 const gs=r.pairs.slice(1).flatMap(p=>p.g.map(s=>({target:p.target,state:s})));
 add("Each remaining growing front has twelve states",r.pairs.slice(1).every(p=>p.g.length===12),r.pairs.slice(1).map(p=>({target:p.target,count:p.g.length})));
 add("All growing states satisfy the exact first-three correlation",gs.every(({state:s})=>s.coeff[0]===15&&s.cuts[1]===1&&
  ((s.coeff[1]===0&&s.cuts[2]===0&&s.reflected[1]===0&&
    ((s.coeff[2]===6&&s.cuts[3]===0&&s.reflected[2]===0)||
     (s.coeff[2]===15&&s.cuts[3]===1&&s.reflected[2]===1)))||
   (s.coeff[1]===9&&s.cuts[2]===1&&s.reflected[1]===1&&s.coeff[2]===15&&s.cuts[3]===1&&s.reflected[2]===1))));
 add("All growing states satisfy the fourth coefficient/cut equation",gs.every(({target:p,state:s})=>s.coeff[3]+6===p[3]+9*s.reflected[3]&&s.cuts[4]===s.reflected[3]));
 add("Every physical row is the pair row of its corresponding canonical numeral",r.numbers.slice(0,6).every((n,i)=>{const d=String(n.value).split("").reverse().map(Number);return eq(d.map((x,k)=>x+d[d.length-1-k]),r.rows[i]);}));
 add("All seven numerals retain original196 necessary mod11/non3 restrictions",r.numbers.every(n=>n.mod11===0&&n.mod3!==0));
 add("All seven numerals are nonpalindromes",r.numbers.every(n=>reverse(BigInt(n.value))!==BigInt(n.value)));
 add("The physical ancestry widths and clocks are exactly14/14/14/15/15/15 and0/0/1/0/0/1",eq(r.rows.map(v=>v.length),[14,14,14,15,15,15])&&eq(edges.map(e=>e.clock),[0,0,1,0,0,1]));
 add("Exactly101 literal cells are supplied",r.rows.reduce((n,a)=>n+a.length,0)+r.seedDigits.length===101);
 return {schema:"p196-six-six-residual-full-computational-review-v1",status:"ALL_PASS_NATIVE_PENDING",check_count:check.length,checks:check,input,computed:{rows:r.rows,edges,numbers:r.numbers,rowValues:r.rowValues,local_pairs:r.pairs,retained_profile_components:{aEntry,qEntry,hEntry,retained,rProfile,incoming}},actual196_membership_asserted:false,whole_target_census_count:0,proof_execution_count:0};
}
