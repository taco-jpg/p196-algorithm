function checkFiveNineUpperScalars(){
 const result={ng7:{tested:0,antecedents:0,failures:[]},ng8:{tested:0,antecedents:0,failures:[]},grow:{tested:0,antecedents:0,failures:[]}};
 for(const t of [7,8])for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){
  const r=result["ng"+t];r.tested++;
  if(l===Math.floor((x+a)/10)&&1===Math.floor((x+h)/10)&&t+10*(l+1)===2*x+a+h){r.antecedents++;if(!(l===1&&x===(t===7?13:14-a)&&h===(t===7?1-a:a)))r.failures.push({x,a,l,h});}
 }
 for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let a=0;a<=1;a++)for(let h=0;h<=1;h++)for(let j=0;j<=1;j++)for(let z=0;z<=1;z++){
  const r=result.grow;r.tested++;
  if(l===Math.floor((x+a)/10)&&h===Math.floor((x+j)/10)&&(x+a)%10+(4+9*a+h)%10===7+z){r.antecedents++;if(!(x===3+z+9*l&&h===l))r.failures.push({x,l,a,h,j,z});}
 }
 return result;
}
