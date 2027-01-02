function numericFiveMapModel(M) {
 const flat=(l,h)=>({overflow:0,low:l,high:h,delay:-1,started:true});
 const tables=[[],[],[],[],[]],bases=[40,4,4,4,40];
 for(let i=0;i<5;i++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)
   if(i===0||i===4)for(let d=0;d<10;d++)tables[i].push({overflow:1,low:l,high:h,delay:d,started:true});
   else tables[i].push(flat(l,h));
 const codeOne=s=>s.overflow?s.low*20+s.high*10+s.delay:s.low*2+s.high;
 const encode=ss=>ss.reduce((n,s,i)=>n*bases[i]+codeOne(s),0);
 function decode(id){const ss=new Array(5);for(let i=4;i>=0;i--){ss[i]=tables[i][id%bases[i]];id=Math.floor(id/bases[i]);}return ss;}
 const initials=[];
 for(const hv of [0,1])for(const profile of ["I","II","III"])for(let q=0;q<2;q++)for(let hq=0;hq<2;hq++){
   const qi={I:[5,14],II:[6,15],III:[8,17]}[profile][q];
   const ss=[{overflow:1,low:q,high:hq,delay:(qi+hq)%10,started:true},
      profile==="III"?flat(1,0):flat(1,1),
      profile==="I"?flat(0,0):profile==="II"?flat(0,1):flat(1,1),
      profile==="I"?flat(1,1):profile==="II"?flat(1,0):flat(0,0),
      {overflow:1,low:profile==="I"?0:1,high:hv,delay:(profile==="I"?8:7)+hv,started:true}];
   initials.push({profile,q15:qi,hq,hv,id:encode(ss)});
 }
 const cache=new Map();
 function inverse(s,y){const k=(s.overflow?"G":"F")+codeOne(s)+":"+y;
  if(cache.has(k))return cache.get(k);const rows=[];
  for(let input=0;input<=18;input++)for(let high=0;high<=1;high++)
   if(M.trans(s,input,high)&&M.emit(s,input,high)===y)rows.push({input,high,next:M.next(s,input,high)});
  cache.set(k,rows);return rows;
 }
 function out(id,y){const ss=decode(id),rows=[];
  function rec(i,target,next,inputs,highs){
   if(i<0){rows.push({to:encode(next),inputs,highs});return;}
   for(const e of inverse(ss[i],target))rec(i-1,e.input,[e.next,...next],[e.input,...inputs],[e.high,...highs]);
  }rec(4,y,[],[],[]);return rows;
 }
 function layer(ids,y){const dest=new Set(),edges=[];
  for(const from of ids)for(const e of out(from,y)){dest.add(e.to);edges.push({from,...e});}
  return{symbol:y,from:[...ids],to:[...dest].sort((a,b)=>a-b),edges};
 }
 return{initials,encode,decode,out,layer,bases};
}