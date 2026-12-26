function checkNewSevenSixElevenScalar(){
 const result={schema:"p196-seven-six-eleven-new-scalar-diagnostic-v1",bounds:{x:[0,18],l:[0,1],h:[0,1],b:[0,1]},predicate:"l = floor((x+1)/10), 0 = floor((x+h)/10), ((x+1)%10)+9 = 11+5*b",conclusion:"x = 1+5*b and l = 0",assignments:0,antecedents:0,failures:[],solutions:[],old_scalar_or_native_invocations:0};
 for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let b=0;b<=1;b++){
  result.assignments++;
  if(l===Math.floor((x+1)/10)&&0===Math.floor((x+h)/10)&&(x+1)%10+9===11+5*b){
   result.antecedents++;result.solutions.push({x,l,h,b});
   if(x!==1+5*b||l!==0)result.failures.push({x,l,h,b});
  }
 }
 return result;
}

if(typeof module!=="undefined")module.exports={checkNewSevenSixElevenScalar};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(checkNewSevenSixElevenScalar(),null,2));
