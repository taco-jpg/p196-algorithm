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