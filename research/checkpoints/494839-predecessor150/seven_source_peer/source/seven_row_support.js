function makeSevenRowSupport(sixOutdegree) {
 const cache=new Map();let examined=0,positive=0,negative=0,inherited=0;
 function lookup(code) {
  if(cache.has(code))return cache.get(code).supported;
  if(!Number.isInteger(code)||code<0||code>=8192000)throw Error("seven code range");
  const b=Math.floor(code/1000),digits=code%1000,d=Math.floor(digits/100),e=Math.floor(digits/10)%10,f=digits%10;
  const projection=100*(2*(b>>3)+((b>>1)&1))+10*d+e;
  if(!sixOutdegree[projection]){cache.set(code,{code,projection6:projection,supported:false,reason:"previous_six_zero",examined:0});negative++;inherited++;return false;}
  const L=(b>>12)&1,H=(b>>11)&1,l=(b>>10)&1,h=(b>>9)&1,a=(b>>8)&1,B=(b>>7)&1,j=(b>>6)&1,G=(b>>5)&1,uLow=(b>>4)&1,K=(b>>3)&1,vLow=(b>>2)&1,P=(b>>1)&1,X=b&1;
  let tested=0;
  for(let q=0;q<19;q++)for(let hm=0;hm<64;hm++){
   tested++;examined++;const Hn=hm>>5,hn=(hm>>4)&1,bn=(hm>>3)&1,gn=(hm>>2)&1,kn=(hm>>1)&1,pn=hm&1;
   if(Math.floor((q+Hn)/10)!==H)continue;
   const R=(q+L)%10+(q+Hn)%10;if(Math.floor((R+hn)/10)!==h)continue;
   const S=(R+l)%10+d;if(Math.floor((S+bn)/10)!==B)continue;
   const T=(S+a)%10+(S+bn)%10;if(Math.floor((T+gn)/10)!==G)continue;
   const U=(T+j)%10+e;if(Math.floor((U+kn)/10)!==K)continue;
   const V=(U+uLow)%10+(U+kn)%10;if(Math.floor((V+pn)/10)!==P)continue;
   const W=(V+vLow)%10+f;
   for(let wn=0;wn<2;wn++)if(Math.floor((W+wn)/10)===X){
    cache.set(code,{code,projection6:projection,supported:true,witness:{q,high_next_mask:2*hm+wn,values:[R,S,T,U,V,W]},examined:tested});positive++;return true;
   }
  }
  if(tested!==1216)throw Error("negative completeness");
  cache.set(code,{code,projection6:projection,supported:false,reason:"exhaustive_seven_zero",examined:tested});negative++;return false;
 }
 return {lookup,report:()=>({schema:"P196.seven-row-on-demand-support.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",state_encoding:"1000*(4096LQ+2048HQ+1024LR+512HR+256LS+128HS+64LT+32HT+16LU+8HU+4LV+2HV+HW)+100*dR+10*dT+dV",high_next_mask:"Q..W bits6..0",records:[...cache.values()].sort((a,b)=>a.code-b.code),counts:{queries:cache.size,positive,negative,inherited_six_zero:inherited,new_seven_zero:negative-inherited,examined_six_bit_assignments:examined},scope:"Only requested seven-row interior boundary states. Supported states retain one exact witness; new negative states check all19*64 six-bit assignments and both final carry choices.",Lean_invocations:0})};
}
