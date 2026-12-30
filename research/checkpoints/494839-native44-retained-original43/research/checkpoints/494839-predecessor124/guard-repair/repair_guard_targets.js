function repairGuardTargets(source){
 const changes=[];const out=source.replace(/(^  have guard(\d+)[^\n]* = true := by\n)([\s\S]*?)(?=^  have )/gm,(whole,head,phase,body)=>{
  const at=body.indexOf("change "),end=body.indexOf(" = true\n",at);if(at<0||end<0)return whole;
  const expr=body.slice(at+7,end);let depth=0,found=false;for(let j=0;j<expr.length;j++){if(expr[j]==="(")depth++;if(expr[j]===")")depth--;if(expr.slice(j,j+2)==="&&"&&depth===0)found=true;}
  if(!found)return whole;const before=body.slice(at,end+8),after="change ("+expr+") = true\n";changes.push({phase:+phase,before,after});return head+body.slice(0,at)+after+body.slice(end+8);
 });return{out,changes};
}
