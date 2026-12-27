function boundedOddReturn(vectors, options={}) {
 const growth=[0,0,0,1,1],alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const caps={candidatePairs:1000000,records:100000,...options};
 const stats={rowCalls:0,candidatePairs:0,productCalls:0};
 const decode=v=>[[0,v[10],v[11],-1,true],[0,v[8],v[9],-1,true],[0,v[6],v[7],-1,true],[1,v[3],v[4],v[5],true],[1,v[0],v[1],v[2],true]];
 const key=ss=>ss.map((s,r)=>{if(s[0]!==growth[r]||s[4]!==true||s[1]>1||s[2]>1)throw Error("state invariant");let c=4*(s[3]+1)+2*s[1]+s[2];if(c<0||c>63)throw Error("codec");return alphabet[c];}).join("");
 function choices(s,y){stats.rowCalls++;const a=[];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){
   if(++stats.candidatePairs>caps.candidatePairs)throw Error("candidate-pair cap");
   const t=[s[0],Math.floor((x+s[1])/10),b,s[0]===0?-1:(x+b)%10,true];
   const transition=(s[4]||x>0)&&Math.floor((x+b)/10)===s[2];
   const emitted=s[0]===0?(x+s[1])%10+(x+b)%10:(x+s[1])%10+Math.max(0,s[3]);
   if(transition&&emitted===y)a.push([x,t]);
  }return a;
 }
 function product(ss,y){stats.productCalls++;if(ss.length===0)return[[[],[]]];const out=[];
  for(const[x,t]of choices(ss[0],y))for(const[xs,ts]of product(ss.slice(1),x)){
   out.push([[x,...xs],[t,...ts]]);if(out.length>caps.records)throw Error("record cap");
  }return out;
 }
 const starts=vectors.map(decode),paths=[],endpoints=new Map();
 for(let j=0;j<starts.length;j++){
  for(const a of product(starts[j],11))for(const b of product(a[1],11)){
   const p={startIndex:j,start:starts[j],firstInputs:a[0],firstState:a[1],secondInputs:b[0],returnState:b[1],returnKey:key(b[1])};
   paths.push(p);if(paths.length>caps.records)throw Error("global record cap");
   if(!endpoints.has(p.returnKey))endpoints.set(p.returnKey,{key:p.returnKey,state:b[1],pathIndices:[]});
   endpoints.get(p.returnKey).pathIndices.push(paths.length-1);
  }
 }
 return{caps,stats,starts,paths,endpoints:[...endpoints.values()],complete:true};
}
