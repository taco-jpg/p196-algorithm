return function chosenCells() {
 const rows=[
  ["11536.0",5,0,0,11,0,1],["11536.1",12,0,1,5,1,1],
  ["11536.2",11,1,1,3,1,0],["11536.3",2,1,0,6,0,0],
  ["41417.93.3",9,0,1,9,0,1],["41417.93.4",11,0,1,3,1,1],
  ["41417.39.3",11,0,1,3,1,1],["41417.39.4",14,1,1,9,1,0],
  ["41417.314.3",11,0,1,3,1,1],["41417.314.4",16,1,1,14,1,1]
 ];
 const checks=rows.map(([name,x,l,h,y,a,b])=>({name,tuple:[x,l,h,y,a,b],pass:x<=18&&a<2&&b<2&&a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b}));
 return {schema:"p196.root194.chosen-new-joins.v1",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,scope:"Ten selected consumer joins. No inverse enumeration, accepted certificate re-execution, arbitrary orbit occurrence, or Lean acceptance."};
};