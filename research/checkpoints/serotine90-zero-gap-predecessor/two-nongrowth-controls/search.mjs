/* Reproducible finite paired-carry search and complete numeric controls. Computational evidence; Lean source accompanies the checkpoint. */
function computeTwoNongrowthControls(){
  const targets=[
    {marker:4, half:[4,9,15,4,4,14,11,12,0,13,13,3,3,13,13,3], preferredCenter:"1,1"},
    {marker:7, half:[4,9,15,9,9,9,3,0,0,0,0,0,0,0,0,0], preferredCenter:"0,0"}
  ];
  const reverse=n=>BigInt(String(n).split("").reverse().join(""));
  const row=n=>{const digits=String(n).split("").reverse().map(Number);return {n:String(n),width:digits.length,mod11:String(n%11n),mod9:String(n%9n),pal:n===reverse(n),digits,columns:digits.map((d,i)=>d+digits[digits.length-1-i])};};
  const output=[];
  for(const target of targets){
    let states=new Map([["0,0",{a:0,b:0,count:1n,half:[],ports:[[0,0]]}]]);
    for(let i=0;i<target.half.length;i++){
      const next=new Map();
      for(const s of states.values())for(let x=(i===0?1:0);x<=18;x++)for(let d=0;d<=1;d++){
        const c=Math.floor((x+s.a)/10);
        if(Math.floor((x+d)/10)!==s.b||(x+s.a)%10+(x+d)%10!==target.half[i])continue;
        const key=c+","+d, old=next.get(key);
        if(old)old.count+=s.count;
        else next.set(key,{a:c,b:d,count:s.count,half:[...s.half,x],ports:[...s.ports,[c,d]]});
      }
      states=next;
    }
    const finals=[...states.values()].filter(s=>s.a===s.b);
    const s=states.get(target.preferredCenter);
    if(!s||s.a!==s.b)throw new Error("No selected complete paired predecessor");
    let residues=new Map([[0,[]]]);
    for(let i=0;i<s.half.length;i++){
      const next=new Map(),x=s.half[i],sgn=i%2===0?1:-1;
      for(const [old,pairs]of residues)for(let low=Math.max(0,x-9);low<=Math.min(9,x);low++){
        const high=x-low;
        if(i===0&&(low!==1||high===0))continue;
        const r=((old+sgn*(2*low-x))%11+11)%11;
        if(!next.has(r))next.set(r,[...pairs,[low,high]]);
      }
      residues=next;
    }
    const pairs=residues.get(0);if(!pairs)throw new Error("No nonzero-unit 11-divisible realization");
    const ds=[...pairs.map(p=>p[0]),...pairs.map(p=>p[1]).reverse()];
    let n=BigInt([...ds].reverse().join("")),rows=[];
    for(let i=0;i<=8;i++){rows.push({i,...row(n)});n+=reverse(n);}
    const targetFull=[...target.half,...target.half.slice().reverse()];
    if(rows[0].mod11!=="0"||rows[0].digits[0]!==1)throw new Error("Seed requirements");
    if(JSON.stringify(rows[1].columns)!==JSON.stringify(targetFull))throw new Error("First image paired word");
    if(JSON.stringify(rows.slice(0,8).map(r=>r.pal))!==JSON.stringify(Array(8).fill(false))||!rows[8].pal)throw new Error("First palindrome");
    output.push({marker:target.marker,preferredCenter:target.preferredCenter,
      targetInverseHalf:target.half,completePairedStates:finals.map(z=>({a:z.a,b:z.b,count:String(z.count),half:z.half,ports:z.ports})),
      seed:rows[0].n,chosenHalf:s.half,rows,firstPalindrome:8,
      interpretation:"Computational witness only; fixed paired words, not predecessors of the previous literal seeds; no original196 orbit claim."});
  }
  return output;
}
console.log(JSON.stringify(computeTwoNongrowthControls(), null, 2));
