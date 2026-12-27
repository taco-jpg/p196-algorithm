function makeResidualGraph() {
  const div=(x,n)=>Math.floor(x/n), bits=[0,1];
  const decode=u=>[div(u,4864),div(u,2432)%2,div(u,1216)%2,div(u%1216,64),div(u%1216,32)%2,div(u%1216,16)%2,div(u%1216,8)%2,div(u%1216,4)%2,div(u%1216,2)%2,u%2];
  const encode=s=>4864*s[0]+2432*s[1]+1216*s[2]+64*s[3]+32*s[4]+16*s[5]+8*s[6]+4*s[7]+2*s[8]+s[9];
  const bounded=s=>s.length===10 && s.every(x=>Number.isSafeInteger(x)&&x>=0) && s[0]<=18&&s[3]<=18&&[1,2,4,5,6,7,8,9].every(i=>s[i]<=1);
  const p4=s=>(s[3]+s[4])%10+(s[3]+s[5])%10;
  const p5=(s,t)=>(p4(t)+t[6])%10+(p4(s)+t[7])%10;
  const equations=(s,t,d)=>{const q4=p4(s),q5=p5(s,t);return [
    t[1]===div(s[0]+s[1],10),
    s[2]===div(s[0]+t[2],10),
    s[3]===(t[0]+t[1])%10+(s[0]+t[2])%10,
    t[4]===div(s[3]+s[4],10),
    s[5]===div(t[3]+t[5],10),
    t[6]===div(q4+s[6],10),
    s[7]===div(q4+t[7],10),
    t[8]===div(q5+s[8],10),
    s[9]===div(q5+t[9],10),
    ((q5+s[8])%10+(q5+t[9])%10)%9===d
  ];};
  const terminal=s=>s[5]===0&&s[8]===0&&s[9]===0&&(
    (s[0]===4&&s[2]===0&&s[3]===5&&s[4]===0&&s[7]===1)||
    (s[0]===9&&s[1]===0&&s[2]===1&&s[3]===0&&s[4]===1&&s[7]===0)||
    (s[0]===13&&s[2]===1&&s[3]===5&&s[4]===0&&s[7]===1));
  const cache=new Map();
  const successors=(u,d)=>{
    const key=u*10+d;if(cache.has(key))return cache.get(key);
    const s=decode(u),out=[],q4=p4(s),l2=div(s[0]+s[1],10),l3=div(s[3]+s[4],10),l4=div(q4+s[6],10);
    for(const h2 of bits)if(s[2]===div(s[0]+h2,10))
    for(let a2=0;a2<19;a2++)if(s[3]===(a2+l2)%10+(s[0]+h2)%10)
    for(let a3=0;a3<19;a3++)for(const h3 of bits)if(s[5]===div(a3+h3,10)){
      const r4=(a3+l3)%10+(a3+h3)%10;
      for(const h4 of bits)if(s[7]===div(q4+h4,10)){
        const r5=(r4+l4)%10+(q4+h4)%10,l5=div(r5+s[8],10);
        for(const h5 of bits)if(s[9]===div(r5+h5,10)&&((r5+s[8])%10+(r5+h5)%10)%9===d){
          const t=[a2,l2,h2,a3,l3,h3,l4,h4,l5,h5];
          if(!bounded(t)||!equations(s,t,d).every(Boolean))throw Error("Invalid successor");
          out.push(encode(t));
        }
      }
    }
    cache.set(key,out);return out;
  };
  return {decode,encode,bounded,p4,p5,equations,terminal,successors,cache};
}