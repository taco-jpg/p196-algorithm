
function leanTypeAST(s) {
 const tokens=s.match(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-])/g)||[];
 const rest=s.replace(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-]|\s)/g,"");
 if(rest)throw Error("Unsupported type text "+rest.slice(0,50));
 const prec={"→":20,"↔":20,"∨":30,"∧":35,"=":40,"≠":40,"<":40,"≤":40,">":40,"≥":40,"+":65,"-":65,"*":70,"/":70,"%":70};
 const right=new Set(["→","↔","∨","∧"]);let at=0;
 const atomStart=t=>!!t&&(t==="("||t==="∀"||t==="∃"||t==="¬"||/^[A-Za-z_0-9]/.test(t));
 function atom(){
  const t=tokens[at++];
  if(t==="("){const x=expr(0);if(tokens[at++]!==")")throw Error("Missing )");return x;}
  if(t==="∀"||t==="∃"){const bind=[];while(at<tokens.length&&tokens[at]!==",")bind.push(tokens[at++]);if(tokens[at++]!==",")throw Error("Missing quantifier comma");return {op:t,bind,body:expr(0)};}
  if(t==="¬")return {op:"¬",arg:expr(80)};
  if(t&&/^[A-Za-z_0-9]/.test(t))return {atom:t};
  throw Error("Unexpected atom "+t);
 }
 function expr(min){
  let left=atom();
  while(at<tokens.length){
   const t=tokens[at];
   if(atomStart(t)&&100>=min){const value=expr(101);left=left.op==="app"?{op:"app",head:left.head,args:[...left.args,value]}:{op:"app",head:left,args:[value]};continue;}
   const p=prec[t];if(p===undefined||p<min)break;at++;const r=expr(p+(right.has(t)?0:1));left={op:t,left,right:r};
  }
  return left;
 }
 const ast=expr(0);if(at!==tokens.length)throw Error("Unconsumed token "+tokens[at]+" at "+at);return ast;
}
