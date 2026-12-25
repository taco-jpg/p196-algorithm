function lowSeventhRowsFiniteReview() {
  const rows320 = [];
  for (let x=0;x<10;x++) for (let e=0;e<2;e++)
  for (let c=0;c<2;c++) for (let d=0;d<2;d++)
  for (let v=0;v<2;v++) for (let f=0;f<2;f++) {
    const C=(x+1)%10+9, D=C%10+(C+c)%10;
    const E=(D+1)%10+(D+d)%10, F=(E+1)%10+(9+e)%10;
    const Q=F%10+(F+f)%10;
    const pre=Math.floor((C+c)/10)===1 && Math.floor((D+d)/10)===0 &&
      Math.floor((E+v)/10)===e && Math.floor((F+f)/10)===e;
    const zero=e===0 && E===9 && F===9 && Q===18 && d===0 && v===0 && f===0 &&
      ((x===2&&C===12&&D===4&&c===0)||(x===4&&C===14&&D===9&&c===1)||
       (x===9&&C===9&&D===9&&c===1));
    const one=e===1&&x===4&&C===14&&D===8&&E===18&&F===9&&Q===9&&c===0&&d===1&&f===1;
    rows320.push({x,e,c,d,v,f,C,D,E,F,Q,pre,con:zero||one});
  }
  const rows16=[];
  for(let e=0;e<2;e++)for(let q=0;q<2;q++)for(let s=0;s<2;s++)for(let t=0;t<2;t++){
    const Q5=3*e,Q6=e===0?18:9,i=Math.floor((Q6+q)/10);
    const S5=1+3*e,S6=Q6%10+(Q5+i)%10,j=Math.floor((S6+s)/10);
    const T5=(S5+1)%10+(S5+j)%10,T6=S6%10+(S6+s)%10,k=Math.floor((T6+t)/10);
    const U5=T5%10+(T5+k)%10,U6=(T6+Math.floor(T5/10))%10+(T6+t)%10;
    const pre=U5<=9&&U6<=9;
    const zero=e===0&&s===1&&t===1&&i===1&&j===1&&k===1&&S5===1&&T5===4&&U5===9&&S6===9&&T6===9&&U6===9;
    const one=e===1&&q===0&&s===0&&t===0&&i===0&&j===1&&k===0&&S5===4&&T5===10&&U5===0&&S6===12&&T6===4&&U6===9;
    rows16.push({e,q,s,t,Q5,Q6,i,S5,S6,j,T5,T6,k,U5,U6,pre,con:zero||one});
  }
  return {status:"COMPUTED_ARITHMETIC_ONLY",rows320,rows16,
    compatible320:rows320.filter(r=>r.pre),compatible16:rows16.filter(r=>r.pre),
    bad320:rows320.filter(r=>r.pre&&!r.con),bad16:rows16.filter(r=>r.pre&&!r.con)};
}
