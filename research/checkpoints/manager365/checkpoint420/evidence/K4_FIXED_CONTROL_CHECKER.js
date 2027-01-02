function fixedControl() {
  const left=[14,0,18,17,9,...Array(9).fill(9)];
  const columns0=[...left,4,...left.slice().reverse()];
  const digits0=Array(columns0.length).fill(0);
  for(let i=0;i<14;i++){digits0[i]=Math.floor(columns0[i]/2);digits0[28-i]=columns0[i]-digits0[i];}
  digits0[14]=2;
  function val(ds){let v=0n,p=1n;for(const d of ds){v+=BigInt(d)*p;p*=10n;}return v;}
  function rev(v){return BigInt(v.toString().split("").reverse().join(""));}
  function row(ds,index) {
    const width=ds.length,columns=ds.map((d,i)=>d+ds[width-1-i]),carry=[0];
    for(const q of columns)carry.push(Math.floor((q+carry[carry.length-1])/10));
    const output=columns.map((q,i)=>(q+carry[i])%10),ending=carry[width];
    const nextDigits=ending===0?output:[...output,ending],v=val(ds);
    return {index,clock_label:104+index,width,digits:ds,columns,ordinary:carry,
      reflected:Array.from({length:width+1},(_,i)=>carry[width-i]),
      ending,value:v.toString(),digit_mass:ds.reduce((a,b)=>a+b,0),
      palindrome:v===rev(v),center:width%2?{kind:"odd",index:(width-1)/2,coefficient:columns[(width-1)/2]}:{kind:"even",left:width/2-1,right:width/2,coefficients:[columns[width/2-1],columns[width/2]]},
      numeric_step:(v+rev(v)).toString(),next_digits:nextDigits,
      next_value:val(nextDigits).toString()};
  }
  const rows=[];let digits=digits0;
  for(let i=0;i<8;i++){const r=row(digits,i);rows.push(r);digits=r.next_digits;}
  const checks=[];
  const C=(name,ok)=>checks.push({name,ok:!!ok});
  C("fixed.P.width29",rows[0].width===29);
  C("fixed.P.columns",JSON.stringify(rows[0].columns)===JSON.stringify(columns0));
  for(let i=0;i<rows.length;i++){const r=rows[i];
    C("row"+i+".digits",r.digits.every(x=>x>=0&&x<10)&&r.digits[r.width-1]>0);
    C("row"+i+".coefficients",r.columns.every(x=>x<=18));
    C("row"+i+".symmetric",r.columns.every((x,j)=>x===r.columns[r.width-1-j]));
    C("row"+i+".trueCenter",r.width%2?r.center.coefficient%2===0:r.center.coefficients[0]===r.center.coefficients[1]);
    C("row"+i+".numericMap",r.numeric_step===r.next_value);
    C("row"+i+".clockWidthLower",r.clock_label+11<=4*r.width);
    C("row"+i+".clockWidthUpper",2*r.width<=r.clock_label+7);
    if(i<7)C("edge"+i+".sameNext",r.next_value===rows[i+1].value);
  }
  C("growthSequence",JSON.stringify(rows.slice(0,7).map(x=>x.ending))==="[1,0,1,0,0,0,0]");
  C("widthSequence",JSON.stringify(rows.map(x=>x.width))==="[29,30,30,31,31,31,31,31]");
  C("firstRelativePalindrome",rows.slice(0,7).every(x=>!x.palindrome)&&rows[7].palindrome);
  C("E.firstHigh4",rows[3].columns.findIndex(x=>x>=10)===4&&rows[3].columns[4]===12);
  C("D.allSmall",rows[6].columns.every(x=>x<=9));
  C("P.mass141",rows[0].digit_mass===141);
  C("P.seedPhaseMismatch",rows[0].digit_mass%9===6&&[7,5,1,2,4,8][104%6]===1);
  return {schema:"GK4.fixed.full-physical-control.v1",scope:"Exactly one fixed algebraic candidate, width29. Eight rows/seven steps; no width sweep, alternative candidate, orbit membership or native execution.",rows,total:checks.length,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok),checks,actual196_premises_not_supplied:["orbit196 identity at clock104 (in fact excluded by the exact mass phase)","original orbit196 history at clocks0..103","global original first-hit hypothesis through110"],limitations:"Clock labels and verified numeric width inequalities are necessary conditions only. The row is not an actual196 counterexample. Existing seed-specific mass phase rejects it."};
}