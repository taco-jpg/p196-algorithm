function findZeroTwoCycle(factory, growth, seeds, limit=2000000) {
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", F=factory(), cache=new Map();
 let nodes=0,checked=0; const mid=[],ins1=[],ins2=[];
 const decode=(c,g)=>({overflow:g,low:Math.floor((c%4)/2),high:c%2,delay:Math.floor(c/4)-1,started:true});
 const code=s=>4*(s.delay+1)+2*s.low+s.high;
 function pairs(g,c,y,z) {
  const key=g+","+c+","+y+","+z;
  if(!cache.has(key)) {
   const ans=[];
   for(const a of F.choices(decode(c,g),y))
    for(const b of F.choices(a.state,z))
     if(code(b.state)===c) ans.push({m:code(a.state),x:a.x,z:b.x});
   cache.set(key,ans);
  }
  return cache.get(key);
 }
 for(const word of seeds) {
  function visit(r,y,z) {
   if(++nodes>limit)throw Error("NODE_CAP");
   if(r===growth.length)return true;
   for(const p of pairs(growth[r],A.indexOf(word[r]),y,z)) {
    mid[r]=A[p.m];ins1[r]=A[p.x];ins2[r]=A[p.z];
    if(visit(r+1,p.x,p.z))return true;
   }
   return false;
  }
  try {
   if(visit(0,0,0)) return {status:"FOUND_LOCAL_TWO_CYCLE",checked,returnStates:seeds.length,nodes,cache_entries:cache.size,
    found:{before:word,middle:mid.join(""),first_inputs:ins1.join(""),second_inputs:ins2.join("")}};
  } catch(e) {if(e.message!=="NODE_CAP")throw e;return {status:"NODE_CAP",checked,returnStates:seeds.length,nodes,cache_entries:cache.size};}
  checked++;
 }
 return {status:"COMPLETE_NO_LITERAL_TWO_CYCLE",checked,returnStates:seeds.length,nodes,cache_entries:cache.size,found:null};
}