function auditHighMatchedAdjacent(input){
 const records=[],ranges={14:new Set(),15:new Set(),16:new Set(),17:new Set()};let checked=0;
 const row=(a,b,l8,b10)=>{const l9=Math.floor((a+l8)/10),l10=Math.floor((b+l9)/10),b9=Math.floor((b+b10)/10),b8=Math.floor((a+b9)/10);return{a,b,l8,l9,l10,b8,b9,b10};};
 const ng=x=>[2*x.a+x.l8+x.b9-10*(x.l9+x.b8),2*x.b+x.l9+x.b10-10*(x.l10+x.b9)];
 const compact=x=>[x.a,x.b,x.l8,x.l9,x.l10,x.b8,x.b9,x.b10];
 for(const s of input.bits)for(const m8 of input.coefficients)for(const m9 of input.coefficients)for(let mask=0;mask<32;mask++){
  checked++;const bits=Array.from({length:5},(_,i)=>(mask>>i)&1),M=row(m8,m9,s,bits[0]),m7=3+9*s;
  const k8=m8+m7+s+M.b8-10*(M.l9+s),k9=m9+m8+M.l9+M.b9-10*(M.l10+M.b8);
  if(k8<0||k8>18||k9<0||k9>18)throw Error("K bounds");
  const K=row(k8,k9,0,bits[1]);if(K.b8!==1)continue;
  const [j8,j9]=ng(K),J=row(j8,j9,1,bits[2]);if(J.b8!==0)continue;
  const [c8,c9]=ng(J),C=row(c8,c9,0,bits[3]);
  const [b8,b9]=ng(C),B=row(b8,b9,1,bits[4]);
  const [f8,f9]=ng(B),f7=14+2*C.b8+B.b8;
  for(const x of[J,C,B])if(x.a<0||x.a>18||x.b<0||x.b>18)throw Error("row bounds");
  if(f8<0||f8>18||f9<0||f9>18)throw Error("F bounds");
  if(!(f7 in ranges))throw Error("high exit");
  if(k8+s>13||c8<1||c8>16)throw Error("matched coarse bound");
  if(f7===14&&f8<5)throw Error("fourteen lower bound");
  if(f7===16&&f8<1)throw Error("sixteen lower bound");
  if(f7===17&&f8>8)throw Error("seventeen coarse upper bound");
  ranges[f7].add(f8);records.push({s,m7,M:compact(M),K:compact(K),J:compact(J),C:compact(C),B:compact(B),F:[f7,f8,f9]});
 }
 return{schema:"p196-high-matched-adjacent-v1",status:"DATA_ONLY_NECESSARY_LOCAL_EQUATIONS",assignments:checked,retained:records.length,record_row_order:["value8","value9","low8","low9","low10","back8","back9","back10"],ranges:Object.fromEntries(Object.entries(ranges).map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])),records,old_producer_runs:0,native:0};
}