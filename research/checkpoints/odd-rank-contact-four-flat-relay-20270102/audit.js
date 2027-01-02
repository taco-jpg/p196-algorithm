// Exact finite-state carry certificate and original integer tests.
function audit(){
 const check=(b,m)=>{if(!b)throw Error(m)};
 const inv={F:new Map,G:new Map};
 for(const mode of ["F","G"])for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let z=0;z<(mode==="F"?1:10);z++)for(let q=0;q<=18;q++)for(let H=0;H<2;H++){
   if(Math.floor((q+H)/10)!==h)continue;
   const d=(q+l)%10,e=(q+H)%10,t=mode==="F"?d+e:z+d,st=20*l+10*h+z,n=20*Math.floor((q+l)/10)+10*H+(mode==="G"?e:0),key=st*19+t;
   if(!inv[mode].has(key))inv[mode].set(key,[]);inv[mode].get(key).push([q,n])
 }
 function model(k){
   const cal="G"+"F".repeat(k+1)+"G";
   const initial=cal.split("").map(x=>x==="G"?11:0).join(",")+"|0";
   function advance(S,t,outer,only=null){const T=new Set;for(const key of S){
     const a=key.split("|")[0].split(",").map(Number),b=[];
     function rec(i,q){if(i<0){if((!outer||q>0)&&(only===null||q===only))T.add(b.join(",")+"|"+(q===18?1:0));return}
       for(const [p,n] of inv[cal[i]].get(a[i]*19+q)??[]){b[i]=n;rec(i-1,p)}
     }rec(cal.length-1,t)
   }return T}
   function accept(key){const [s,last]=key.split("|"),a=s.split(",").map(Number);if(last!=="1")return false;
     const g=a[0];if(g%10!==9||Math.floor(g/20)!==Math.floor(g/10)%2)return false;
     for(let i=1;i<=k;i++)if(a[i]!==30)return false;
     if(a[k+1]!==10)return false;const v=a[k+2];
     return Math.floor(v/10)%2===1&&v%10+6+Math.floor(v/20)===9
   }
   return {cal,initial,advance,accept}
 }
 const closure=[];
 for(let k=0;k<=2;k++){
   const {initial,advance,accept,cal}=model(k);let S=new Set([initial]);
   for(const [i,t] of [8,10,4].entries())S=advance(S,t,i===0);
   const seen=new Map,counts=[];let repeat;
   for(let r=1;;r++){
     check(![...S].some(accept),"unexpected accepting predecessor");counts.push(S.size);
     const key=[...S].sort().join(";");if(seen.has(key)){repeat=[seen.get(key),r];break}seen.set(key,r);S=advance(S,9,false);
     check(r<100,"repeat not established");
   }closure.push({cal,counts,repeat});
 }
 check(JSON.stringify(closure.map(x=>x.repeat))==="[[11,12],[33,35],[1,2]]","unexpected exact repeats");
 const prefix=[10,9,16,13,11,14,16,18,12,13,11,18,18,17,11,17,9,16,12,10,13,17,14,9];
 const cycle=[15,16,18,18,16,15,9,14,18,9,9,18,14,9];
 const suffix=[15,16,18];
 const prefixStates=["31,0,0,0,10,27|0","30,0,10,10,20,2|0","37,10,20,20,10,2|0","34,20,10,0,30,18|0","32,0,30,10,20,21|0","35,10,20,30,0,18|0","37,30,10,20,10,32|0","39,30,20,10,20,37|1","33,20,10,30,0,21|0","34,0,30,20,10,18|0","32,10,20,0,30,32|0","39,30,10,10,30,37|1","39,30,30,30,20,32|1","38,30,20,20,10,26|0","32,30,0,0,20,13|0","38,20,10,10,10,26|0","30,0,30,30,20,2|0","37,10,20,20,0,18|0","33,20,10,0,10,32|0","31,0,10,0,20,37|0","34,10,20,10,0,21|0","38,30,0,30,10,7|0","35,20,10,20,20,13|0","30,0,30,0,10,37|0"];
 const cycleStates=["36,10,20,10,30,21|0","37,30,10,30,20,7|0","39,30,30,30,10,13|1","39,30,30,30,20,26|1","37,30,20,30,10,2|0","36,20,10,20,30,18|0","30,0,30,0,20,32|0","35,10,20,10,10,37|0","39,20,0,30,30,32|1","30,20,0,20,30,26|0","30,10,0,10,30,13|0","39,10,0,30,30,37|1","35,20,10,20,20,32|0","30,0,30,0,10,37|0"];
 const {initial,advance,accept}=model(3);
 function trace(start,qs,states,first){let s=start;for(let i=0;i<qs.length;i++){
   const t=first&&i<3?[8,10,4][i]:9;
   check(advance(new Set([s]),t,first&&i===0,qs[i]).has(states[i]),"invalid pump edge");s=states[i]
 }return s}
 const entry=trace(initial,prefix,prefixStates,true);
 check(trace(entry,cycle,cycleStates,false)===entry,"nonreturning pump");
 check(accept(trace(entry,suffix,cycleStates.slice(0,3),false)),"invalid true center");
 const rev=n=>BigInt([...String(n)].reverse().join(""));
 function stock(n){const s=String(n),m=s.length>>1,p=s.length%2;let j=0;if(p&&s[m]!=="9")return 0;while(j<m&&s[m-1-j]==="9"&&s[m+p+j]==="9")j++;return 2*j+p}
 function realize(q){let a=q.map(x=>Math.min(9,x)),b=q.map((x,i)=>x-a[i]);for(let u=0;u<=9;u++)for(let v=0;v<=2;v++){
   a[1]=9-u;b[1]=u;a[2]=9-v;b[2]=7+v;
   const n=BigInt(a.join("")+b.slice().reverse().join(""));if(n%11n===0n)return n;
 }throw Error("no residue correction")}
 let controls=0,outer=[];
 for(let j=0;j<=80;j++){
   const q=[...prefix,...Array.from({length:j},()=>cycle).flat(),...suffix],r=25+14*j;
   let n=realize(q);const startWidth=String(n).length;
   check(n%11n===0n,"source not divisible by 11");
   const diffs=[];
   for(let t=0;t<=7;t++){
     const s=String(n),diff=[...s].findIndex((d,i)=>d!==s[s.length-1-i]);
     check(diff>=0,"palindrome");diffs.push(diff);
     check(s.length===startWidth+[0,1,1,1,1,1,2,2][t],"width");
     check(stock(n)===[2,1,1,1,1,0,0,2*r][t],"stock");
     if(t===7)check(s==="904"+"9".repeat(2*r)+"508","literal result");
     else {n+=rev(n);controls++}
   }
   check(diffs.every(i=>i<5),"missing fixed exterior safety witness");if(j===0)outer=diffs;
   else check(JSON.stringify(outer)===JSON.stringify(diffs),"outer mismatch changed")
 }
 return {closure,pump:{entry,r:"25+14*j",cycleLength:cycle.length,outerMismatchIndices:outer,physicalIntegerTransitions:controls,sourceDivisibleBy11:true}}
}
console.log(JSON.stringify(audit(),null,2));
