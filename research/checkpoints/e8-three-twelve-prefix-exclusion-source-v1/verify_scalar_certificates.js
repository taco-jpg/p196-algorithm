function secondHigh(q,t) {
  return Math.floor((q[1]+Math.floor((q[2]+Math.floor((q[3]+t)/10))/10))/10);
}
function nextQuad(u,q,t) {
  const [a,b,c,d]=q, l0=u%2, l1=Math.floor((a+l0)/10), l2=Math.floor((b+l1)/10), l3=Math.floor((c+l2)/10);
  const h3=Math.floor((d+t)/10),h2=Math.floor((c+h3)/10),h1=Math.floor((b+h2)/10),h0=Math.floor((a+h1)/10);
  return u%2===0?[(a+l0)%10+h0%10,(b+l1)%10+(a+h1)%10,(c+l2)%10+(b+h2)%10,(d+l3)%10+(c+h3)%10]:
  [(a+l0)%10+(a+h1)%10,(b+l1)%10+(b+h2)%10,(c+l2)%10+(c+h3)%10,(d+l3)%10+(d+t)%10];
}
function port9(q,t) { const h=secondHigh(q,t); return q[0]<=3&&h===0||4<=q[0]&&q[0]<=7&&h===1; }
function port11(q,t) { const h=secondHigh(q,t); return (q[0]===1||q[0]===3)&&h===0||(q[0]===5||q[0]===7)&&h===1; }
function port13(q,t) { const h=secondHigh(q,t); return q[0]===3&&h===0||q[0]===7&&h===1; }
function shape9(q) { return q[0]===3&&3<=q[1]&&q[1]<=8&&q[2]===q[1]+6&&q[3]===18; }
function verify() {
  const shapes=[], filters=[];
  for(let large=0;large<2;large++)for(let b=0;b<19;b++)for(let s=0;s<2;s++)for(let t=0;t<2;t++){
    const a=large?12:3,q=nextQuad(8,[a,b,18,18],s),premise=port9(q,t);
    const result=!premise||shape9(q);
    if(!result)throw Error("row9 shape");
    shapes.push({large:Boolean(large),a,b,s,t,q9:q,port9:premise,shape9:shape9(q),result:"PASS"});
  }
  for(let x=3;x<=8;x++)for(let mask=0;mask<32;mask++){
    const ts=Array.from({length:5},(_,j)=>(mask>>j)&1);
    const q9=[3,x,x+6,18],q10=nextQuad(9,q9,ts[0]),q11=nextQuad(10,q10,ts[1]),q12=nextQuad(11,q11,ts[2]),q13=nextQuad(12,q12,ts[3]);
    const p11=port11(q11,ts[2]),p13=port13(q13,ts[4]),choice=[4,6,7].includes(x);
    if(p11&&p13&&!choice)throw Error("row9 filter");
    filters.push({x,ts,q9,q10,q11,q12,q13,port11:p11,port13:p13,surviving_choice:choice,result:"PASS"});
  }
  return {shapes,filters};
}
return verify();
