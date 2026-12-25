function nongrowthPredecessor(target) {
  const n=target.length;
  if(n%2!==0)throw Error("This fixed control has even width");
  let states=[{a:0,b:0,path:[],count:1}];
  const layers=[];
  for(let i=0;i<n/2;i++){
    const next=new Map(),edges=[];
    for(const s of states)for(let x=i===0?1:0;x<=18;x++)for(let highIn=0;highIn<=1;highIn++){
      if(Math.floor((x+highIn)/10)!==s.b)continue;
      const lowOut=Math.floor((x+s.a)/10);
      const lo=x+s.a-10*lowOut,hi=x+highIn-10*s.b;
      if(lo+hi!==target[i])continue;
      const key=lowOut+","+highIn;
      edges.push({from:[s.a,s.b],to:[lowOut,highIn],x,lo,hi});
      if(next.has(key))next.get(key).count+=s.count;
      else next.set(key,{a:lowOut,b:highIn,path:[...s.path,x],count:s.count});
    }
    layers.push({i,target:target[i],states:states.map(s=>({a:s.a,b:s.b,count:s.count})),edges});
    states=[...next.values()];
  }
  const terminals=states.filter(s=>s.a===s.b);
  const witnesses=terminals.map(s=>{const p=[...s.path,...s.path.slice().reverse()];let carry=0;const digits=[];for(const x of p){const y=x+carry;digits.push(y%10);carry=Math.floor(y/10);}const actual=digits.map((x,i)=>x+digits[n-1-i]);return {p,terminalCarry:carry,actual,equals:JSON.stringify(actual)===JSON.stringify(target),state:[s.a,s.b],representedPaths:s.count};});
  return {status:"COMPUTATIONAL_ONLY",target,n,layers,terminals:states,witnesses};
}

function growthPredecessor(target) {
  const n=target.length-1,m=Math.floor(n/2);
  if(n%2!==1||target[0]!==9)throw Error("Fixed control is even target with outer9");
  let states=[0,1].map(h=>({a:1,b:h,z:8+h,path:[18],count:1}));
  const layers=[];
  for(let i=1;i<m;i++){
    const next=new Map(),edges=[];
    for(const s of states)for(let x=0;x<=18;x++)for(let highIn=0;highIn<=1;highIn++){
      if(Math.floor((x+highIn)/10)!==s.b)continue;
      const lowOut=Math.floor((x+s.a)/10),lo=x+s.a-10*lowOut,hi=x+highIn-10*s.b;
      if(lo+s.z!==target[i])continue;
      const key=[lowOut,highIn,hi].join(",");
      edges.push({from:[s.a,s.b,s.z],to:[lowOut,highIn,hi],x,lo,hi});
      if(next.has(key))next.get(key).count+=s.count;
      else next.set(key,{a:lowOut,b:highIn,z:hi,path:[...s.path,x],count:s.count});
    }
    layers.push({i,target:target[i],states:states.map(s=>({a:s.a,b:s.b,z:s.z,count:s.count})),edges});
    states=[...next.values()];
  }
  const witnesses=[];
  for(const s of states)for(let centre=0;centre<=18;centre+=2){
    if(Math.floor((centre+s.a)/10)!==s.b||centre+s.a-10*s.b+s.z!==target[m])continue;
    const p=[...s.path,centre,...s.path.slice().reverse()];
    let carry=0;const digits=[];for(const x of p){const y=x+carry;digits.push(y%10);carry=Math.floor(y/10);}
    if(carry)digits.push(carry);
    const actual=digits.map((x,i)=>x+digits[digits.length-1-i]);
    witnesses.push({p,terminalCarry:carry,actual,equals:JSON.stringify(actual)===JSON.stringify(target),state:[s.a,s.b,s.z],centre,representedPaths:s.count});
  }
  return {status:"COMPUTATIONAL_ONLY",target,predecessorWidth:n,layers,terminalStates:states,witnesses};
}

const q = [9,9,10,9,9,9,4,8,7,5,9,13,2,2,13,9,5,7,8,4,9,9,9,10,9,9];
console.log(JSON.stringify({nongrowth:nongrowthPredecessor(q),growth:growthPredecessor(q)},null,2));
