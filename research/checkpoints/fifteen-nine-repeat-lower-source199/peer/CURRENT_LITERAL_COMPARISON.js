
function tokenize(s){
 const tokens=[];let i=0;
 while(i<s.length){
  if(s.startsWith("/-",i)){let d=1;i+=2;while(d&&i<s.length){if(s.startsWith("/-",i)){d++;i+=2;}else if(s.startsWith("-/",i)){d--;i+=2;}else i++;}continue;}
  if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n")i++;continue;}
  if(s[i]==="\n"){tokens.push("\n");i++;continue;}
  if(/\s/.test(s[i])){i++;continue;}
  if(s.startsWith(":=",i)){tokens.push(":=");i+=2;continue;}
  const m=s.slice(i).match(/^(?:[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+)/);
  if(m){tokens.push(m[0]);i+=m[0].length;continue;}
  if("()[]{}:,=≠≤≥<>+*%/−-∧∨→↔∀∃¬".includes(s[i])){tokens.push(s[i++]);continue;}
  throw new Error("unsupported token near "+s.slice(i,i+40));
 }return tokens;
}
function parseTokens(tokens,initialEnv={},initialDepth=0){
 let pos=0;
 const skip=()=>{while(tokens[pos]==="\n")pos++;};
 const peek=()=>{skip();return tokens[pos];};
 const expect=t=>{skip();if(tokens[pos++]!==t)throw new Error("expected "+t+" at "+pos);};
 const precedences={"→":10,"↔":10,"∨":20,"∧":30,"=":40,"≠":40,"≤":40,"≥":40,"<":40,">":40,"+":50,"-":50,"−":50,"*":60,"/":60,"%":60};
 const applicationStart=t=>t==="("||(/^(?:[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+)$/.test(t||"")&&!["let","in"].includes(t));
 function expr(min,env,depth){
  skip();let t=tokens[pos++],left;
  if(t==="("){left=expr(0,env,depth);expect(")");}
  else if(t==="¬"){left=["not",expr(35,env,depth)];}
  else if(t==="∀"||t==="∃"){
   const names=[];skip();while(tokens[pos]!==","){if(!/^[A-Za-z_][A-Za-z_0-9']*$/.test(tokens[pos]||""))throw new Error("unsupported quantified binder "+tokens[pos]);names.push(tokens[pos++]);skip();}
   expect(",");const scope={...env};for(let k=0;k<names.length;k++)scope[names[k]]=["bound",depth+k];
   left=expr(0,scope,depth+names.length);for(let k=names.length-1;k>=0;k--)left=[t==="∀"?"forall":"exists",left];
  }else if(t==="let"){
   skip();const name=tokens[pos++];expect(":=");const begin=pos;let nesting=0;
   while(pos<tokens.length){const q=tokens[pos];if(q==="\n"&&nesting===0)break;if(q==="(")nesting++;else if(q===")")nesting--;pos++;}
   if(pos>=tokens.length)throw new Error("let without newline body");
   const value=parseTokens(tokens.slice(begin,pos),env,depth);pos++;
   left=expr(0,{...env,[name]:value},depth);
  }else if(/^[0-9]+$/.test(t||""))left=["nat",t];
  else if(/^[A-Za-z_][A-Za-z_0-9'.]*$/.test(t||""))left=Object.prototype.hasOwnProperty.call(env,t)?env[t]:["free",t];
  else throw new Error("bad expression prefix "+t+" at "+pos);
  while(true){
   const q=peek();
   if(applicationStart(q)&&70>=min){left=["app",left,expr(71,env,depth)];continue;}
   const pr=precedences[q];
   if(pr===undefined||pr<min)break;
   pos++;const right=expr(pr+(["→","↔","∨","∧"].includes(q)?0:1),env,depth);
   left=["op",q,left,right];
  }
  return left;
 }
 const value=expr(0,initialEnv,initialDepth);skip();if(pos!==tokens.length)throw new Error("unconsumed "+tokens.slice(pos,pos+20).join(" "));
 return value;
}
function parse(text,env={},depth=0){return parseTokens(tokenize(text),env,depth);}
function canonical(text,env={},depth=0){return JSON.stringify(parse(text,env,depth));}
return {tokenize,parseTokens,parse,canonical};
