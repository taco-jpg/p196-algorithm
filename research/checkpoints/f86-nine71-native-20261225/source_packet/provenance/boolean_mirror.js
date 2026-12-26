((input) => {
const mod10 = x => x % 10;
const low = p => { const a=[0]; for(let i=0;i<7;i++)a.push(Math.floor((p[i]+a[i])/10));return a; };
const high = (p,a) => {const h=Array(8);let k=a;for(let i=7;i>=0;i--){k=Math.floor((p[i]+k)/10);h[i]=k;}return h;};
const g8=(p,a)=>{const l=low(p),h=high(p,a);return p.map((v,i)=>mod10(v+l[i])+(i===0?1:mod10(p[i-1]+h[i])));};
const ng8=(p,a)=>{const l=low(p),h=high(p,a);return p.map((v,i)=>mod10(v+l[i])+mod10(v+(i===7?a:h[i+1])));};
const port=(p,a)=>Math.floor((p[8]+a)/10);
const g9=(p,a)=>{const h=p.slice(0,8),r=port(p,a);return [...g8(h,r),mod10(p[8]+Math.floor((h[7]+low(h)[7])/10))+mod10(h[7]+r)];};
const ng9=(p,a)=>{const h=p.slice(0,8),r=port(p,a);return [...ng8(h,r),mod10(p[8]+Math.floor((h[7]+low(h)[7])/10))+mod10(p[8]+a)];};
const F=[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10],[18,16,13,5,2,9]];
const P=[[10,6,9,1,17,10]],J=[[9,16,11,9,7,3],[9,16,11,9,7,12]],target=[1,7,15,10,9,9];
const checks=[],bad=[];
for(const [name,prefixes,depth,forbidden]of[["one",P,1,input.one_bad],["two",J,2,input.two_bad],["third",F,3,input.third_bad]]) {
 const triples=new Set(forbidden.map(t=>t.join(","))),pairs=new Set(forbidden.map(t=>t.slice(0,2).join(",")));
 let outer=0,guarded=0,inner=0,compatible=0;
 for(let fam=0;fam<prefixes.length;fam++)for(let x=0;x<19;x++)for(let y=0;y<19;y++)for(let mask=0;mask<2**depth;mask++){
   outer++;const ports=Array.from({length:depth},(_,k)=>(mask>>k)&1);
   let q=[...prefixes[fam],x,y];for(const b of ports)q=g8(q,b);
   if(!pairs.has(q.slice(6,8).join(","))||(depth===3&&!target.every((v,i)=>q[i]===v)))continue;
   guarded++;
   for(let z=0;z<19;z++)for(let m=0;m<2**depth;m++){
     inner++;let p=[...prefixes[fam],x,y,z],ok=true;
     for(let k=0;k<depth;k++){const b=(m>>k)&1;if(port(p,b)!==ports[k])ok=false;p=g9(p,b);}
     if(!ok)continue;compatible++;
     if(triples.has(p.slice(6,9).join(",")))bad.push({name,fam,x,y,z,mask,m,result:p});
   }
 }
 checks.push({name,outer,guarded,inner,compatible});
}
const future=new Set(input.future.map(t=>t.join(",")));let futureCases=0,small=0;
for(const [x,y]of input.pairs)for(let z=0;z<19;z++)for(let m=0;m<64;m++){
 futureCases++;let p=[1,7,15,10,9,9,x,y,z];
 for(let k=0;k<6;k++)p=k===3?g9(p,(m>>k)&1):ng9(p,(m>>k)&1);
 if(p.every(v=>v<=9)){small++;if(!future.has([x,y,z].join(",")))bad.push({name:"future",x,y,z,m,result:p});}
}
const excluded=new Set([...input.one_bad,...input.two_bad,...input.third_bad].map(t=>t.join(",")));
const retained=input.future.filter(t=>!excluded.has(t.join(",")));
return {schema:1,status:bad.length===0&&JSON.stringify(retained)===JSON.stringify(input.joint)?"PASS_PURE_JS_BOOLEAN_MIRROR_ONLY":"FAIL",guarded_certificates:checks,future:{cases:futureCases,small_assignments:small},exact_joint_filter:JSON.stringify(retained)===JSON.stringify(input.joint),counterexamples:bad,native_or_Lean_execution:false,accepted_endpoint_claim:false};
})