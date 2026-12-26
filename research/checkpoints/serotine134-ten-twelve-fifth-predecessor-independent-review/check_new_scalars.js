function checkNewScalars(){
 const N=Array.from({length:19},(_,i)=>i),B=[0,1],results=[];
 const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const run=(name,rows,pre,post)=>{const failures=[],satisfying=[];for(const v of rows){if(pre(v)){satisfying.push(v);if(!post(v))failures.push(v);}}results.push({name,tested:rows.length,matched:satisfying.length,satisfying_assignments:satisfying,failures});};
 const tri=N.flatMap(x=>B.flatMap(a=>B.flatMap(b=>B.map(c=>({x,a,b,c})))));
 run("growing_selected_third_scalar",tri,v=>v.a===Math.floor((v.x+1)/10)&&v.b===Math.floor((v.x+v.c)/10)&&(v.x+1)%10+(18+v.b)%10===10,v=>v.x===1+9*v.b&&v.a===v.b);
 const four=N.flatMap(x=>B.flatMap(a=>B.flatMap(b=>B.flatMap(c=>B.map(f=>({x,a,b,c,f}))))));
 run("growing_selected_fourth_scalar",four,v=>v.a===Math.floor((v.x+v.b)/10)&&v.c===Math.floor((v.x+v.f)/10)&&(v.x+v.b)%10+(1+9*v.b+v.c)%10===10,v=>v.x===9+9*v.c&&v.a===v.c&&v.b<=v.c&&v.f<=v.c);
 const rows=N.flatMap(x=>B.flatMap(a=>B.map(b=>({x,a,b}))));
 run("ng_0_0_eighteen",rows,v=>ng(v.x,0,0,18,v.a,v.b),v=>v.x===9&&v.a===0&&v.b===0);
 run("ng_0_1_eighteen_impossible",rows,v=>ng(v.x,0,1,18,v.a,v.b),v=>false);
 return {scope:"Only four new scalar implications in source2d95; no old scalar predicate, orbit, archive or native replay",results,tested:results.reduce((n,x)=>n+x.tested,0),matched:results.reduce((n,x)=>n+x.matched,0),failures:results.flatMap(x=>x.failures.map(v=>({name:x.name,...v}))),native_acceptance:false};
}
