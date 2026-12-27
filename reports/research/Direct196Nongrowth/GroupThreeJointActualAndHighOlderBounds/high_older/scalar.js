function auditHighOlderFollowing(input){
 const out=[];const ranges={14:new Set(),15:new Set(),16:new Set(),17:new Set()};
 for(const c8 of input.C8)for(const bc9 of input.bits)for(const bb9 of input.bits){
  const bc8=Math.floor((c8+bc9)/10),lc9=Math.floor(c8/10);
  const b8=2*c8+bc9-10*(lc9+bc8);
  const bb8=Math.floor((b8+bb9)/10),lb9=Math.floor((b8+1)/10);
  const f7=14+2*bc8+bb8,f8=2*b8+1+bb9-10*(lb9+bb8);
  if(b8<0||b8>18||f8<0||f8>18)throw Error("coefficient bounds");
  if((f7===14||f7===16)&&f8<1)throw Error("positive bound failed");
  if(f7===17&&f8>16)throw Error("upper bound failed");
  ranges[f7].add(f8);out.push({c8,bc9,bc8,lc9,b8,bb9,bb8,lb9,f7,f8});
 }
 return{schema:"p196-high-older-following-scalar-v1",status:"DATA_ONLY_LOCAL_EQUATIONS",cases:out.length,records:out,ranges:Object.fromEntries(Object.entries(ranges).map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])),new_excluded_pairs:[[14,0],[16,0],[17,17],[17,18]],old_first9_replayed:false,native:0};
}