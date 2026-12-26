function checkNewCells() {
  const cell=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
  const specs=[
    {name:"ng_eleven",zs:[0],ante:(x,a,b,z)=>cell(x,0,0,11,a,b),claim:(x,a,b,z)=>x===5&&a===0&&b===1},
    {name:"ng_affine_six",zs:[0,1],ante:(x,a,b,z)=>cell(x,0,1,6+9*z,a,b),claim:(x,a,b,z)=>x===13+4*z&&a===1&&b===z},
    {name:"ng_fifteen",zs:[0,1],ante:(x,a,b,z)=>cell(x,1,z,15,a,b),claim:(x,a,b,z)=>x===7+10*z&&a===z&&b===0},
    {name:"ng_nine_with_wrap",zs:[0,1],ante:(x,a,b,z)=>cell(x,z,0,9,a,b),claim:(x,a,b,z)=>x===4+5*a&&a<=z&&b===1-z}
  ];
  let assignments=0;const cases=[],failures=[];
  for(const s of specs){let tested=0;const antecedents=[];for(const z of s.zs)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
    tested++;assignments++;if(s.ante(x,a,b,z)){const c={x,a,b,z};antecedents.push(c);if(!s.claim(x,a,b,z))failures.push({name:s.name,...c});}
  }cases.push({name:s.name,assignments:tested,antecedents});}
  return {schema:"p196-new-four-cell-scalar-diagnostic-v1",scope:"Only four newly authored NgCell implications; no whole-row or history search.",native_acceptance:false,assignments,cases,failures};
}
