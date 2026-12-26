(() => {
  const bits=[0,1], cells=[], results=[];
  const ng=(x,lo,hi,y,l,h)=>x<=18&&l<=1&&h<=1&&l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
  function test(name, rows, premise, conclusion){
    let checked=0, antecedents=0;const failures=[];
    for(const row of rows){checked++;if(premise(...row)){antecedents++;if(!conclusion(...row))failures.push(row);}}
    results.push({name,checked,antecedents,failures});
  }
  const prod=(...xs)=>xs.reduce((r,ys)=>r.flatMap(x=>ys.map(y=>[...x,y])),[[]]);
  const xs=Array.from({length:19},(_,i)=>i);
  test("ng_fifteen",prod(xs,bits,bits),(x,l,h)=>ng(x,0,0,15,l,h),(x,l,h)=>x===7&&l===0&&h===1);
  test("ng_fifteen_second",prod(xs,bits,bits,bits),(x,l,h,a)=>ng(x,0,1,2+9*a,l,h),(x,l,h,a)=>x===11+4*a&&l===1&&h===a);
  test("ng_fifteen_third",prod(xs,bits,bits,bits,bits),(x,l,h,a,c)=>ng(x,1,a,7+9*c,l,h),(x,l,h,a,c)=>x===3+10*a+4*c&&l===a&&h===c);
  test("ng_seven",prod(xs,bits,bits),(x,l,h)=>ng(x,0,0,7,l,h),(x,l,h)=>x===3&&l===0&&h===1);
  test("ng_seven_second",prod(xs,bits,bits,bits),(x,l,h,a)=>ng(x,0,1,11+4*a,l,h),(x,l,h,a)=>x===15+2*a&&l===1&&h===1);
  test("ng_seven_third",prod(xs,bits,bits,bits,bits),(x,l,h,a,c)=>ng(x,1,1,3+10*a+4*c,l,h),(x,l,h,a,c)=>x===11+5*a+2*c&&l===1&&h===0);
  test("ng_three_large_second",prod(xs,bits,bits,bits),(x,l,h,a)=>ng(x,0,1,15+2*a,l,h),(x,l,h,a)=>x===17+a&&l===1&&h===1);
  test("growing_head_seven",prod(xs,bits,bits),(x,l,h)=>7+10*l===x+1&&1===Math.floor((x+h)/10),(x,l,h)=>x===16&&l===1);
  test("growing_three_large_second_impossible",prod(xs,bits,bits),(x,h,a)=>(x+1)%10+(12+h)%10===15+2*a,()=>false);
  test("growing_seven_second",prod(xs,bits,bits,bits,bits),
    (x,l,b,e,a)=>l===Math.floor((x+1)/10)&&b===Math.floor((x+e)/10)&&(x+1)%10+(16+b)%10===11+4*a,
    (x,l,b,e,a)=>x===4+4*a+9*b&&l===b);
  test("growing_seven_third",prod(xs,bits,bits,bits,bits,bits,bits),
    (x,b,d,e,h,a,c)=>d===Math.floor((x+b)/10)&&e===Math.floor((x+h)/10)&&(x+b)%10+(4+4*a+9*b+e)%10===3+10*a+4*c,
    (x,b,d,e,h,a,c)=>{
      cells.push({a,c,b,d,e,h,x});
      return (a===0&&c===0&&b===1&&d===1&&e===0&&h===0&&x===9)||
        (a===0&&c===1&&d===e&&x===3+9*d)||
        (a===1&&c===0&&d===e&&x===5+9*d)||
        (a===1&&c===1&&d===e&&x===9+9*d&&b<=d&&h<=d);
    });
  return {scope:"Only new scalar implications for the FifteenTwoSeven continuation; not a native proof or occurrence claim.",
    checks:results.reduce((s,x)=>s+x.checked,0),antecedents:results.reduce((s,x)=>s+x.antecedents,0),
    failed:results.reduce((s,x)=>s+x.failures.length,0),results,growing_third_solutions:cells,
    nine_corner:{x:9,b:1,d:1,e:0,h:0,a:0,c:0}};
})()
