/* Bounded finite search; run search119100Controls({maxWidth:12,maxWitnesses:3}). No global exclusion follows from bounded failure. */
function search119100Controls(options={maxWidth:12,maxWitnesses:3}) {
  const maxWidth=options.maxWidth??12, maxWitnesses=options.maxWitnesses??3;
  const branches=[
    {name:"000",head:[1,8],clock:[0,0,0,1,0,0,1,0,0,0]},
    {name:"010a",head:[7,4],clock:[0,1,0,1,0,0,1,0,0,0]},
    {name:"010b",head:[7,8],clock:[0,1,0,1,0,0,1,0,0,0]}
  ];
  function next(q) {let c=0;const d=[],carry=[0];for(let i=0;i<q.length;i++){const a=q[i]+c;d.push(a%10);c=Math.floor(a/10);carry.push(c);}if(c)d.push(c);const p=d.map((x,i)=>x+d[d.length-1-i]);return {d,q:p,carry,growth:c};}
  const pal=d=>d.every((x,i)=>x===d[d.length-1-i]);
  function realize(q) {
    const L=q.length,m=Math.floor(L/2);let states=new Map([[0,[]]]);
    for(let i=0;i<m;i++){
      const j=L-1-i,a=q[i],updated=new Map(),lo=Math.max(0,a-9),hi=Math.min(9,a-(i===0?1:0));
      for(const [r,ds] of states)for(let x=lo;x<=hi;x++){
        const y=a-x,rr=((r+(i%2?-x:x)+(j%2?-y:y))%11+11)%11;
        if(!updated.has(rr))updated.set(rr,[...ds,[x,y]]);
      }
      states=updated;
    }
    const center=L%2?q[m]/2:0,centerResidue=L%2?(m%2?-center:center):0;
    const r=(((-centerResidue)%11)+11)%11,pairs=states.get(r);if(!pairs)return null;
    const d=Array(L);for(let i=0;i<m;i++){d[i]=pairs[i][0];d[L-1-i]=pairs[i][1];}if(L%2)d[m]=center;
    return d;
  }
  const num=d=>d.reduceRight((a,x)=>10n*a+BigInt(x),0n);
  const tests=[],witnesses=[];
  const expectedHeads={1:[[2,16],[14,8],[14,17]],2:[[5,13],[5,13],[5,13]],3:[[11,7],[11,7],[11,7]],4:[[2,9],[2,9],[2,9]],5:[[5,9],[5,9],[5,9]],6:[[11,9],[11,9],[11,9]]};
  for(let L=4;L<=maxWidth;L++){
    for(let bi=0;bi<branches.length;bi++){
      const branch=branches[bi],q=Array(L).fill(0),counts={width:L,branch:branch.name,profiles:0,nonzero3:0,matchedSix:0,firstPalindrome10:0,modularRealizable:0};
      q[0]=q[L-1]=branch.head[0];q[1]=q[L-2]=branch.head[1];
      function inspect(){
        counts.profiles++;
        let digitSum=0;for(let i=0;i<Math.floor(L/2);i++)digitSum+=q[i];if(L%2)digitSum+=q[Math.floor(L/2)]/2;
        if(digitSum%3===0)return;counts.nonzero3++;
        let cur=q;const rows=[],clocks=[];for(let t=0;t<10;t++){
          const s=next(cur);if(s.growth!==branch.clock[t])return;
          const head=expectedHeads[t+1]?.[bi];if(head&&(s.q[0]!==head[0]||s.q[1]!==head[1]))return;
          if(t<9&&pal(s.d))return;
          if(t===5)counts.matchedSix++;
          if(t===9&&!pal(s.d))return;
          rows.push(s);clocks.push(s.growth);cur=s.q;
        }
        counts.firstPalindrome10++;
        const d0=realize(q);if(!d0)return;counts.modularRealizable++;
        const numbers=[num(d0),...rows.map(r=>num(r.d))],digits=[d0,...rows.map(r=>r.d)];
        for(let i=0;i<10;i++){const rev=BigInt(numbers[i].toString().split("").reverse().join(""));if(numbers[i]+rev!==numbers[i+1])throw Error("independent integer transition failed");}
        if(numbers.some(n=>n%11n!==0n||n%3n===0n))throw Error("modular witness failed");
        const rowData=digits.map((d,t)=>({t,n:numbers[t].toString(),width:d.length,digits_little_endian:d,pairs:d.map((x,i)=>x+d[d.length-1-i]),palindrome:pal(d),mod11:Number(numbers[t]%11n),mod3:Number(numbers[t]%3n)}));
        witnesses.push({branch:branch.name,seed:numbers[0].toString(),clock:clocks.join(""),rows:rowData,carry_rows:rows.map(r=>r.carry)});
      }
      function generate(i){
        if(witnesses.length>=maxWitnesses)return;
        if(i>=Math.ceil(L/2)){inspect();return;}
        const center=i===L-1-i;
        for(let a=0;a<=18;a+=center?2:1){q[i]=q[L-1-i]=a;generate(i+1);if(witnesses.length>=maxWitnesses)return;}
      }
      generate(2);tests.push(counts);
      if(witnesses.length>=maxWitnesses)return {status:"FOUND_COMPUTATIONAL_NOT_LEAN_VERIFIED",options,tests,witnesses};
    }
  }
  return {status:witnesses.length?"FOUND_COMPUTATIONAL_NOT_LEAN_VERIFIED":"NO_WITNESS_WITHIN_ENUMERATED_PROFILES",options,tests,witnesses};
}
