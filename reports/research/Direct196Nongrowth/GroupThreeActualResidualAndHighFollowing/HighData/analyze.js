function highExitExtension(input){
 const H=new Function(input.hash_source)();
 for(const d of input.dependencies){const p=H.textPin(d.raw);if(p.git_blob!==d.pin.git_blob||p.sha256!==d.pin.sha256||p.bytes!==d.pin.bytes)throw Error("dependency "+d.role);}
 if(JSON.stringify(input.high)!==JSON.stringify([14,15,16,17])||input.width!==9||input.depth!==10)throw Error("scope");
 function frame(q,e){
  const n=q.length,l=Array(n+1).fill(0),b=Array(n+1).fill(0);b[n]=e;
  for(let i=0;i<n;i++){if(q[i]<0||q[i]>18||!Number.isInteger(q[i]))throw Error("coefficient");l[i+1]=Math.floor((q[i]+l[i])/10);}
  for(let i=n-1;i>=0;i--)b[i]=Math.floor((q[i]+b[i+1])/10);
  const c=b[0],out=q.map((v,i)=>(v+l[i])%10+(c===0?(v+b[i+1])%10:i===0?1:(q[i-1]+b[i])%10));
  return{q,l,b,c,out};
 }
 function guard(a,s,t){const r=a%5;return r===0||(r===1&&2*s+t<=5)||(r===2&&s===0&&t<=1)||(r===4&&(s===2||(s===1&&t>=1)));}
 const cases=[];let total=0;
 for(const high of input.high)for(let x=0;x<=18;x++){
  const first=[18,16,13,5,17,6,9,high,x],ports=new Map(),clocks=new Set(),failed=Array(9).fill(0);
  let surviving=0,otherClock=0;
  for(let mask=0;mask<1024;mask++){
   let q=first;const rows=[];
   for(let j=0;j<10;j++){const f=frame(q,(mask>>>j)&1);rows.push(f);q=f.out;}
   total++;clocks.add(rows.map(r=>r.c).join(""));
   if(rows.slice(7).some(r=>r.c!==0)){otherClock++;continue;}
   const S=rows[7],T=rows[8];let pass=true;
   for(let i=0;i<9;i++)if(!guard(S.q[i],S.l[i]+S.b[i+1],T.l[i]+T.b[i+1])){failed[i]++;pass=false;}
   if(pass){surviving++;const key=JSON.stringify(rows.map(r=>[r.q[8],r.b[8],r.b[9],r.l[8],r.l[9]]));if(!ports.has(key))ports.set(key,{mask,port:JSON.parse(key),rows});}
  }
  cases.push({F7:high,F8:x,assignments:1024,surviving,other_clock:otherClock,clock_sets:[...clocks].sort(),failed_guards:failed,unique_ports:ports.size,representative_limit:12,representatives:[...ports.values()].slice(0,12)});
 }
 return{schema:"p196-high-seventh-ninth-prefix-extension-v1",status:"DATA_ONLY_NECESSARY_OVERAPPROXIMATION",scope:{F7:input.high,F8:[0,18],prefix_width:9,stages:10,assignments:total},dependencies:input.dependencies.map(d=>({role:d.role,pin:d.pin})),previous_data_read_only:input.previous_data,summary:input.high.map(h=>({F7:h,allowed_F8:cases.filter(c=>c.F7===h&&(c.surviving||c.other_clock)).map(c=>c.F8),surviving_assignments:cases.filter(c=>c.F7===h).reduce((s,c)=>s+c.surviving,0),other_clocks:cases.filter(c=>c.F7===h).reduce((s,c)=>s+c.other_clock,0)})),cases,qualification:"Exact finite necessary prefix arithmetic only. Independent reflected boundary choices overapproximate a physical whole word. No actual196 occurrence, finite symmetric realization, or Lean acceptance. Old cut7/cut8 census producer was not invoked.",native:0};
}