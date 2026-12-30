function sixRowLocalCellCensus(five) {
 if(five.state_count!==102400||five.outdegree.length!==102400)throw Error("prior schema");
 const count=new Uint32Array(204800),witness=new Int32Array(204800);witness.fill(-1);let cells=0;
 for(let q=0;q<19;q++)for(let lm=0;lm<32;lm++)for(let hm=0;hm<64;hm++){
  const L=lm>>4,l=(lm>>3)&1,a=(lm>>2)&1,f=(lm>>1)&1,j=lm&1;
  const Hn=hm>>5,hn=(hm>>4)&1,bn=(hm>>3)&1,gn=(hm>>2)&1,kn=(hm>>1)&1,pn=hm&1;
  const H=Math.floor((q+Hn)/10),R=(q+L)%10+(q+Hn)%10,h=Math.floor((R+hn)/10);
  for(let d=0;d<10;d++){
   const S=(R+l)%10+d,b=Math.floor((S+bn)/10),T=(S+a)%10+(S+bn)%10,g=Math.floor((T+gn)/10);
   for(let e=0;e<10;e++){
    const U=(T+f)%10+e,k=Math.floor((U+kn)/10),V=(U+j)%10+(U+kn)%10,p=Math.floor((V+pn)/10);
    const code=100*(1024*L+512*H+256*l+128*h+64*a+32*b+16*f+8*g+4*j+2*k+p)+10*d+e;
    if(code<0||code>=204800)throw Error("range");count[code]++;if(witness[code]===-1)witness[code]=2048*q+64*lm+hm;cells++;
   }
  }
 }
 const oldInherited=new Set(five.inherited),rejected=[],novelOverFive=[],novelBeyondPrior=[],inheritedPositive=[];
 for(let v=0;v<204800;v++){
  const base=100*(Math.floor(v/100)>>1)+v%100,inherited=!five.outdegree[base]||oldInherited.has(base);
  if(!count[v]){rejected.push(v);if(five.outdegree[base])novelOverFive.push(v);if(!inherited)novelBeyondPrior.push(v);}
  if(inherited&&count[v])inheritedPositive.push(v);
 }
 for(let v=0;v<102400;v++){const w=200*Math.floor(v/100)+v%100;if(count[w]+count[w+100]!==2*five.outdegree[v])throw Error("projection "+v);}
 return {schema:"P196.clockzero-six-row-cell-support.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",state_count:204800,cell_count:cells,state_encoding:"100*(1024LQ+512HQ+256LR+128HR+64LS+32HS+16LT+8HT+4LU+2HU+HV)+10*dR+dT",witness_encoding:"2048*q+64*low_mask+high_next_mask; low Q..U,high Q..V",row_clocks:[0,1,0,1,0,1],outdegree:Array.from(count),witness:Array.from(witness),rejected,novel_over_five:novelOverFive,novel_beyond_prior:novelBeyondPrior,inherited_positive:inheritedPositive,counts:{supported:204800-rejected.length,rejected:rejected.length,novel_over_five:novelOverFive.length,novel_beyond_prior:novelBeyondPrior.length,inherited_positive:inheritedPositive.length},projection_checks:102400,projection_statement:"Sum over HV equals twice the saved five-cell outdegree for every retained five-state; no five-cell enumeration replay.",scope:"One common physical interior column, with U/V at k-1. No scalar endpoint, temporal exclusion, or complete cap asserted.",Lean_invocations:0,prior_model_replays:0};
}