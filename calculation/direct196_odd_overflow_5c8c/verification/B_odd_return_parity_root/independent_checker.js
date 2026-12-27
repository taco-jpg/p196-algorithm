function checkOddReturn(paritySource) {
  const match=paritySource.match(/def oddVectors : List \(List Nat\) :=\s*([\s\S]*?)\n\ndef evenStates/);
  if(!match)throw Error("missing original odd vectors");
  const vectors=JSON.parse(match[1].trim()),A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const state=(o,l,h,d)=>({overflow:o,low:l,high:h,delay:d,started:true});
  const decode=v=>[state(0,v[10],v[11],-1),state(0,v[8],v[9],-1),state(0,v[6],v[7],-1),state(1,v[3],v[4],v[5]),state(1,v[0],v[1],v[2])];
  const word=ss=>ss.map(s=>A[4*(s.delay+1)+2*s.low+s.high]).join("");
  function choices(s,y){const out=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){
    if(!s.started&&x===0)continue;
    if(Math.floor((x+b)/10)!==s.high)continue;
    const emitted=s.overflow===0?(x+s.low)%10+(x+b)%10:(x+s.low)%10+Math.max(s.delay,0);
    if(emitted!==y)continue;
    out.push({x,state:state(s.overflow,Math.floor((x+s.low)/10),b,s.overflow===0?-1:(x+b)%10)});
  }return out;}
  function product(ss,y){const out=[];function walk(k,required,xs,ts){
    if(k===ss.length){out.push({inputs:xs,states:ts});return;}
    for(const z of choices(ss[k],required))walk(k+1,z.x,[...xs,z.x],[...ts,z.state]);
  }walk(0,y,[],[]);return out;}
  const prefix=[state(0,0,0,-1),state(0,1,1,-1),state(0,0,0,-1),state(1,0,1,6)];
  const tails=[state(1,0,0,5),state(1,0,1,6),state(1,1,0,4),state(1,1,1,5)];
  const paths=[];
  for(let i=0;i<vectors.length;i++){const s=decode(vectors[i]);
    for(const a of product(s,11))for(const b of product(a.states,11)){
      const continuations=[];
      for(const y of [0,11])for(const c of product(b.states,y)){
        const u=b.states[3],v=b.states[4];
        const profile=JSON.stringify(b.states.slice(0,4))===JSON.stringify(prefix)&&tails.some(t=>JSON.stringify(t)===JSON.stringify(v))&&u.low===0&&u.high===1&&u.delay===6&&y===11&&JSON.stringify(c.inputs)===JSON.stringify([5,12,6,10,v.high===0?5:14]);
        continuations.push({y,inputs:c.inputs,states:c.states,word:word(c.states),profile});
      }
      paths.push({start_index:i,start_word:word(s),firstInputs:a.inputs,firstWord:word(a.states),returnInputs:b.inputs,returnState:b.states,returnWord:word(b.states),continuations});
    }
  }
  return paths;
}
