function fiveRowLocalCellCensus(prior){
 const oldBad=new Set(prior.contexts[0].rejected),oldThree=new Set(prior.knownForbidden.map(v=>10*(Math.floor(v/10)>>2)+v%10));
 if(prior.contexts.some(c=>JSON.stringify(c.rejected)!==JSON.stringify(prior.contexts[0].rejected)))throw Error("old context mismatch");
 const outdegree=new Uint32Array(102400),witness=new Int32Array(102400);witness.fill(-1);let cells=0;
 for(let q=0;q<19;q++)for(let lm=0;lm<32;lm++)for(let hm=0;hm<32;hm++){
  const L=lm>>4,l=(lm>>3)&1,a=(lm>>2)&1,f=(lm>>1)&1,j=lm&1,Hn=hm>>4,hn=(hm>>3)&1,bn=(hm>>2)&1,gn=(hm>>1)&1,kn=hm&1;
  const H=Math.floor((q+Hn)/10),R=(q+L)%10+(q+Hn)%10,h=Math.floor((R+hn)/10);
  for(let d=0;d<10;d++){
   const S=(R+l)%10+d,b=Math.floor((S+bn)/10),T=(S+a)%10+(S+bn)%10,g=Math.floor((T+gn)/10);
   for(let e=0;e<10;e++){
    const U=(T+f)%10+e,k=Math.floor((U+kn)/10),v=100*(512*L+256*H+128*l+64*h+32*a+16*b+8*f+4*g+2*j+k)+10*d+e;
    if(v<0||v>=102400)throw Error("range");outdegree[v]++;if(witness[v]===-1)witness[v]=1024*q+32*lm+hm;cells++;
   }
  }
 }
 const rejected=[],novel=[],inherited=[],inheritedPositive=[];
 for(let v=0;v<102400;v++){
  const bits=Math.floor(v/100),d=Math.floor(v%100/10),e=v%10,old=oldBad.has(10*(bits>>2)+d)||oldThree.has(10*(bits&63)+e);
  if(old)inherited.push(v);if(old&&outdegree[v])inheritedPositive.push(v);
  if(!outdegree[v]){rejected.push(v);if(!old)novel.push(v);}
 }
 return{schema:"P196.clockzero-five-row-cell-support.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",state_count:102400,cell_count:cells,state_encoding:"100*(512LQ+256HQ+128LR+64HR+32LS+16HS+8LT+4HT+2LU+HU)+10*dR+dT",witness_encoding:"1024*q+32*low_mask+high_next_mask; mask bits descend Q,R,S,T,U; dR,dT decoded from state",row_clocks:[0,1,0,1,0],previous_high_digits:["R","T"],outdegree:Array.from(outdegree),witness:Array.from(witness),rejected,novel,inherited,inherited_positive:inheritedPositive,counts:{supported:102400-rejected.length,rejected:rejected.length,novel:novel.length,inherited:inherited.length,inherited_positive:inheritedPositive.length},qualification:"One interior common physical column only; no scalar endpoint, no suffix reachability, no complete cap. Novel excludes inherited four-row Q..T and three-row S..U obstructions. No original transition model or saved temporal selector replay.",Lean_invocations:0};
}