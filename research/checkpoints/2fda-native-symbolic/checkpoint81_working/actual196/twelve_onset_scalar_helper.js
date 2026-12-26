function(){
 const alphabet=new Set([0,5,9,14]);let examined=0;const valid=[];
 const edge=(s,w)=>s==="quiet"?(w===0?"quiet":w===5?"rise":null):s==="rise"?(w===10?"fall":w===15?"hold":null):s==="fall"?(w===5?"quiet":null):s==="hold"?(w===9?"hold":w===15?"fall":null):null;
 for(let a0=0;a0<=1;a0++)for(let q1=0;q1<=18;q1++)for(let q2=0;q2<=18;q2++)for(let h1=0;h1<=1;h1++)for(let h2=0;h2<=1;h2++){
  examined++;const a1=Math.floor((5+a0)/10),b1=Math.floor((q1+1)/10),b2=Math.floor((q2+b1)/10);
  if(Math.floor((q1+h1)/10)!==1||Math.floor((q2+h2)/10)!==h1)continue;
  const p1=2*q1+1+h1-10*(b1+1),p2=2*q2+b1+h2-10*(b2+h1);
  if(!alphabet.has(p1)||!alphabet.has(p2))continue;
  const a2=Math.floor((p1+a1)/10),a3=Math.floor((p2+a2)/10);
  const w0=5+9+a0+a1-10*(a0+a1),w1=p1+5+a1+a2-10*(a1+a2),w2=p2+p1+a2+a3-10*(a2+a3);
  const s=edge("quiet",w0),t=edge(s,w1),u=edge(t,w2);if(!s||!t||!u)continue;
  valid.push({a0,a1,a2,a3,q1,q2,h1,h2,b1,b2,p1,p2,w0,w1,w2,s,t,u});
 }
 if(examined!==2888||valid.length!==2||valid.some(x=>x.q1!==16||x.p1!==14||x.u!=="quiet"||!((x.q2===9&&x.p2===0)||(x.q2===14&&x.p2===9))))throw Error("Scalar conclusion mismatch");
 return {schema:"p196.actual196-a0-onset12.scalar-data.v1",examined_assignments:examined,valid_assignments:valid.length,complete_valid_rows:valid,proposition:"Under the same three grammar edges and folded carry equations, onset q=12,p=5 forces next q=16,p=14, then (q,p)=(9,0) or (14,9), returning the grammar to quiet.",not_a_Lean_proof:true,whole_onset12_excluded:false,decimal196_resolved:false};
}
